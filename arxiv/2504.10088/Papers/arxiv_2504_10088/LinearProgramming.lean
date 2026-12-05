module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyanendra K. Verma, Nupur Patanker, Abhay
   Kumar Singh, "Code size constraints in b-symbol read channels: A bound analysis",
   arXiv:2504.10088, https://arxiv.org/abs/2504.10088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbolBounds
public import Papers.arxiv_2504_10088.Preliminaries

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# $b$-Symbol Linear Programming Bound (`arXiv:2504.10088`, §5)

Formalization of Section 5 (`\label{slpbound}`, lines 679–813) of Verma, Patanker, and Singh,
*Code Size Constraints in $b$-symbol Read Channels: A Bound Analysis* (`arXiv:2504.10088`), built on
`Papers.«arxiv-2504.10088».Preliminaries` and `PaperLib.InformationTheory.Coding.BSymbolBounds`:

1. **Simplex code concatenation & parameters** (`Nupur_trial.tex:683–695`): parameter formulas
   for `TauCeti.simplexCode F (Fin b → F)` (`simplex_code_parameters`) and its $b$-symbol
   concatenation `TauCeti.bSymbolSimplexConcat F b n` (`lemma_concat_parameters`), using
   `TauCeti.simplexEncode F b`.
2. **Weight enumerator identity** (`Nupur_trial.tex:697–702`): composition identity and exact
   polynomial-expansion `iff` for `Set.weightPolynomial` of the concatenated code versus
   `bSymbolWeightPolynomial` (`lemma_weight_enumerator_concat`).
3. **Distance distribution correspondence & Erratum 4** (`Nupur_trial.tex:704–730`): normalized
   Hamming distance distribution `hammingDistDist`, refutation of the paper's omitted `i = 0` case
   (`erratum_aeqb_zero_omitted`), and the repaired distance-distribution relation (`lemma_aeqb`).
4. **Root-of-unity Krawtchouk character sum & Erratum 3** (`Nupur_trial.tex:734–740`): refutation of
   non-primitive roots of unity (`erratum_rootunity_nonprimitive`), the repaired `ZMod q` identity
   under `IsPrimitiveRoot ξ q` (`lemma_rootunity`), and the finite-field character-sum identity
   valid for every prime power `q = p ^ r` (`lemma_rootunity_field`).
5. **$b$-symbol Krawtchouk positivity** (`Nupur_trial.tex:741–757`): nonnegativity of the
   distance-distribution Krawtchouk transform (`lemma_bSymbol_krawtchouk_positivity`).
6. **$b$-symbol Delsarte linear programming bound & Erratum 2** (`Nupur_trial.tex:759–770`):
   unboundedness of the paper's truncated (`0 ≤ k ≤ n`) LP at `(3, 2, 5, 2)` and `(2, 2, 3, 1)`
   (`erratum_lpbound_unbounded`), the repaired `0 ≤ k ≤ N` LP bound with `IsGreatest` attainment
   (`thm_lpbound`), and the conditional truncated LP bound (`thm_lpbound_truncated_of_bddAbove`).
7. **Hamming LP bound corollary** (`Nupur_trial.tex:771–780`): specialization of `thm_lpbound` at
   `b = 1` (`cor_hamming_lpbound`, `cor_hamming_lpbound_primePow`).
8. **Worked example `(b, q, n, d_b) = (2, 2, 11, 10)`** (`Nupur_trial.tex:783–813`): exact
   Krawtchouk linear forms for `0 ≤ k ≤ 11`, exact full and truncated LP optimum `40 / 7`,
   sphere-packing ball volume `bSymbolBallVolume 2 2 11 4 = 78` (`⌊2^11 / 78⌋ = 26`), and the
   exact extremal code size `maxBSymbolCodeCard 2 2 11 10 = 4` (`example_lp_two_two_eleven_ten`).

## Main declarations

* `Papers.arxiv_2504_10088.hammingDistDist`,
  `Papers.arxiv_2504_10088.hammingDistDist_def`,
  `Papers.arxiv_2504_10088.hammingDistDist_nonneg`,
  `Papers.arxiv_2504_10088.hammingDistDist_zero`.
* `Papers.arxiv_2504_10088.simplex_code_parameters`,
  `Papers.arxiv_2504_10088.lemma_concat_parameters`,
  `Papers.arxiv_2504_10088.lemma_weight_enumerator_concat`.
* `Papers.arxiv_2504_10088.erratum_aeqb_zero_omitted`,
  `Papers.arxiv_2504_10088.lemma_aeqb`.
* `Papers.arxiv_2504_10088.erratum_rootunity_nonprimitive`,
  `Papers.arxiv_2504_10088.lemma_rootunity`,
  `Papers.arxiv_2504_10088.lemma_rootunity_field`.
* `Papers.arxiv_2504_10088.lemma_bSymbol_krawtchouk_positivity`.
* `Papers.arxiv_2504_10088.erratum_lpbound_unbounded`,
  `Papers.arxiv_2504_10088.thm_lpbound`,
  `Papers.arxiv_2504_10088.thm_lpbound_truncated_of_bddAbove`,
  `Papers.arxiv_2504_10088.cor_hamming_lpbound`,
  `Papers.arxiv_2504_10088.cor_hamming_lpbound_primePow`.
* `Papers.arxiv_2504_10088.example_lp_two_two_eleven_ten`.

## Source correspondence

`Nupur_trial.tex` (Section 5, `\label{slpbound}`, lines 679–813):
* Lines 683–695 (simplex code $C_s$, map $\Phi$, concatenated code $C_H$, unnumbered Lemma):
  `simplex_code_parameters`, `lemma_concat_parameters`.
* Lines 697–702 (unnumbered Lemma citing `[Luo2024]`): `lemma_weight_enumerator_concat`.
* Lines 704–730 ($B_i^b$, $B_i^H$, Lemma `\label{aeqb}`): `hammingDistDist`,
  `erratum_aeqb_zero_omitted`, `lemma_aeqb`.
* Lines 734–740 (Lemma `\label{rootunity}`): `erratum_rootunity_nonprimitive`,
  `lemma_rootunity`, `lemma_rootunity_field`.
* Lines 741–757 (unnumbered Krawtchouk positivity Lemma): `lemma_bSymbol_krawtchouk_positivity`.
* Lines 759–770 (Theorem `\label{lpbound}`): `erratum_lpbound_unbounded`, `thm_lpbound`,
  `thm_lpbound_truncated_of_bddAbove`.
* Lines 771–780 (unnumbered Hamming LP Corollary): `cor_hamming_lpbound`,
  `cor_hamming_lpbound_primePow`.
* Lines 783–813 (unnumbered Example `(b, q, n, d_b) = (2, 2, 11, 10)`):
  `example_lp_two_two_eleven_ten`.

-/

@[expose] public section

namespace Papers.arxiv_2504_10088

open TauCeti

/-! ### Normalized Hamming distance distribution API -/

section HammingDistDist

/-- The normalized Hamming distance distribution
`B_i^H(C) = |{(x, y) ∈ C² : d_H(x, y) = i}| / |C|` of a finite code `C : Finset (ι → Ω)` (`0` when
`C = ∅`). -/
noncomputable def hammingDistDist {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    (C : Finset (ι → Ω)) (i : ℕ) : ℝ :=
  (codeDistCount C i : ℝ) / C.card

/-- Definitional expansion of `Papers.arxiv_2504_10088.hammingDistDist`. -/
theorem hammingDistDist_def {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    (C : Finset (ι → Ω)) (i : ℕ) :
    hammingDistDist C i = (codeDistCount C i : ℝ) / C.card := rfl

/-- Every entry of `hammingDistDist C i` is nonnegative. -/
theorem hammingDistDist_nonneg {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    (C : Finset (ι → Ω)) (i : ℕ) :
    0 ≤ hammingDistDist C i := by
  rw [hammingDistDist_def]
  positivity

/-- For any nonempty code `C`, `hammingDistDist C 0 = 1`. -/
theorem hammingDistDist_zero {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    {C : Finset (ι → Ω)} (hC : C.Nonempty) :
    hammingDistDist C 0 = 1 := by
  have hpos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
  rw [hammingDistDist_def, codeDistCount_zero, div_self hpos.ne']

end HammingDistDist

/-! ### 1. Simplex code concatenation & parameters (`Nupur_trial.tex:683–695`) -/

section SimplexConcat

/-- Parameters of the `q`-ary simplex code `simplexCode F (Fin b → F)` over a finite field `F` for
`1 ≤ b` (`q := Fintype.card F`): coordinate length `(q ^ b - 1) / (q - 1)`, dimension `b`,
cardinality `q ^ b`, constant nonzero Hamming weight `q ^ (b - 1)`, and minimum Hamming distance
`q ^ (b - 1)`. -/
theorem simplex_code_parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (hb : 1 ≤ b) [Fintype (Projectivization F (Fin b → F))] :
    Fintype.card (Projectivization F (Fin b → F)) =
        (Fintype.card F ^ b - 1) / (Fintype.card F - 1) ∧
      Module.finrank F (simplexCode F (Fin b → F)) = b ∧
      Nat.card (simplexCode F (Fin b → F)) = Fintype.card F ^ b ∧
      (∀ w ∈ simplexCode F (Fin b → F), w ≠ 0 →
        hammingNorm w = Fintype.card F ^ (b - 1)) ∧
      (simplexCode F (Fin b → F) : Set (Projectivization F (Fin b → F) → F)).hammingMinDist =
        Fintype.card F ^ (b - 1) := by
  have hlen : Fintype.card (Projectivization F (Fin b → F)) =
      (Fintype.card F ^ b - 1) / (Fintype.card F - 1) := by
    have h := card_bSymbolSimplexConcat_coords F b 1
    simpa [Fintype.card_prod] using h
  have hdim : Module.finrank F (simplexCode F (Fin b → F)) = b := by
    rw [← (simplexEncode F b).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcard : Nat.card (simplexCode F (Fin b → F)) = Fintype.card F ^ b := by
    rw [Nat.card_congr (simplexEncode F b).symm.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have : Nontrivial (Fin b → F) :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h ⟨0, hb⟩)⟩⟩
  have hwt : ∀ w ∈ simplexCode F (Fin b → F), w ≠ 0 →
      hammingNorm w = Fintype.card F ^ (b - 1) := by
    intro w hw hw0
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      hammingNorm_eq_of_mem_simplexCode hw hw0
  have hmin : (simplexCode F (Fin b → F) :
      Set (Projectivization F (Fin b → F) → F)).hammingMinDist = Fintype.card F ^ (b - 1) := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact ⟨hlen, hdim, hcard, hwt, hmin⟩

/-- Parameters of the simplex-concatenated code `C_H := C.image (bSymbolSimplexConcat F b n)` for
`1 ≤ b` (`Nupur_trial.tex:690–695`): `C_H` has coordinate length `((q ^ b - 1) / (q - 1)) * n`,
cardinality `C.card`, and `Set.hammingMinDist (C_H : Set _) = q ^ (b - 1) * bSymbolMinDist b C`. -/
theorem lemma_concat_parameters {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) [Fintype (Projectivization F (Fin b → F))]
    (C : Finset (Fin n → F)) :
    Fintype.card (Fin n × Projectivization F (Fin b → F)) =
        ((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n ∧
      (C.image (bSymbolSimplexConcat F b n)).card = C.card ∧
      Set.hammingMinDist ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
          Set (Fin n × Projectivization F (Fin b → F) → F)) =
        Fintype.card F ^ (b - 1) * bSymbolMinDist b (C : Set (Fin n → F)) := by
  have hinj := bSymbolSimplexConcat_injective (F := F) hb n
  refine ⟨card_bSymbolSimplexConcat_coords F b n, Finset.card_image_of_injective C hinj, ?_⟩
  rcases (C : Set (Fin n → F)).subsingleton_or_nontrivial with hsub | hnt
  · have hsubH : ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
        Set (Fin n × Projectivization F (Fin b → F) → F)).Subsingleton := by
      rw [Finset.coe_image]
      exact hsub.image (bSymbolSimplexConcat F b n)
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsubH,
      bSymbolMinDist_eq_zero_of_subsingleton hsub, mul_zero]
  · have hntH : ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
        Set (Fin n × Projectivization F (Fin b → F) → F)).Nontrivial := by
      rw [Finset.coe_image]
      exact hnt.image hinj
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_bSymbolDist_eq_bSymbolMinDist (b := b) hnt
      have hle := Set.hammingMinDist_le (C := ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
          Set (Fin n × Projectivization F (Fin b → F) → F)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (hinj.ne hxy)
      rw [hammingDist_bSymbolSimplexConcat, hdist] at hle
      exact hle
    · rw [Set.le_hammingMinDist_iff hntH]
      intro u hu v hv huv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h ↦ huv (congrArg (bSymbolSimplexConcat F b n) h)
      rw [hammingDist_bSymbolSimplexConcat]
      exact Nat.mul_le_mul_left _ (bSymbolMinDist_le hx hy hxy)

end SimplexConcat

/-! ### 2. Weight enumerator lemma (`Nupur_trial.tex:697–702`) -/

section WeightEnumerator

private lemma comp_X_pow_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun P : Polynomial ℤ ↦ P.comp (Polynomial.X ^ m)) := by
  intro P Q hPQ
  have hcoeff : ∀ (R : Polynomial ℤ) (i : ℕ), (R.comp (Polynomial.X ^ m)).coeff (i * m) =
      R.coeff i := by
    intro R i
    conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
      mul_comm m]
    have huniq : ∀ j ∈ R.support,
        (if j * m = i * m then R.coeff j else 0) = if j = i then R.coeff i else 0 := by
      intro j _
      by_cases hji : j = i
      · subst hji; simp
      · have hne : j * m ≠ i * m := fun h ↦ hji (Nat.eq_of_mul_eq_mul_right hm h)
        simp [hji, hne]
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq', ite_eq_left_iff]
    exact fun hi ↦ (Polynomial.notMem_support_iff.mp hi).symm
  ext i
  have hP := hcoeff P i
  have hQ := hcoeff Q i
  change P.comp (Polynomial.X ^ m) = Q.comp (Polynomial.X ^ m) at hPQ
  rw [← hP, hPQ, hQ]

/-- Weight enumerator correspondence under simplex concatenation (`Nupur_trial.tex:697–702`):
for `1 ≤ b` and `C : Finset (Fin n → F)`, the Hamming weight polynomial of
`C_H := C.image (bSymbolSimplexConcat F b n)` equals
`(bSymbolWeightPolynomial b C).comp (X ^ q^(b-1))`,
and `bSymbolWeightPolynomial b C = 1 + ∑ i ∈ Icc 1 n, C (A i) * X ^ i` holds iff
`Set.weightPolynomial (C_H : Set _) = 1 + ∑ i ∈ Icc 1 n, C (A i) * X ^ (i * q^(b-1))`. -/
theorem lemma_weight_enumerator_concat {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) [Fintype (Projectivization F (Fin b → F))]
    (C : Finset (Fin n → F)) :
    Set.weightPolynomial ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
        Set (Fin n × Projectivization F (Fin b → F) → F)) =
      (bSymbolWeightPolynomial b (C : Set (Fin n → F))).comp
        (Polynomial.X ^ (Fintype.card F ^ (b - 1))) ∧
    ∀ A : ℕ → ℤ,
      (bSymbolWeightPolynomial b (C : Set (Fin n → F)) =
          1 + ∑ i ∈ Finset.Icc 1 n, Polynomial.C (A i) * Polynomial.X ^ i ↔
        Set.weightPolynomial ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
            Set (Fin n × Projectivization F (Fin b → F) → F)) =
          1 + ∑ i ∈ Finset.Icc 1 n,
            Polynomial.C (A i) * Polynomial.X ^ (i * Fintype.card F ^ (b - 1))) := by
  have hcomp : Set.weightPolynomial ((C.image (bSymbolSimplexConcat F b n) : Finset _) :
      Set (Fin n × Projectivization F (Fin b → F) → F)) =
      (bSymbolWeightPolynomial b (C : Set (Fin n → F))).comp
        (Polynomial.X ^ (Fintype.card F ^ (b - 1))) := by
    rw [Finset.coe_image]
    exact weightPolynomial_image_bSymbolSimplexConcat hb (C : Set (Fin n → F))
  refine ⟨hcomp, fun A ↦ ?_⟩
  set m := Fintype.card F ^ (b - 1)
  have hm : 0 < m := pow_pos Fintype.card_pos _
  set Q : Polynomial ℤ := 1 + ∑ i ∈ Finset.Icc 1 n, Polynomial.C (A i) * Polynomial.X ^ i
  have hQ : Q.comp (Polynomial.X ^ m) =
      1 + ∑ i ∈ Finset.Icc 1 n, Polynomial.C (A i) * Polynomial.X ^ (i * m) := by
    simp only [Q, Polynomial.add_comp, Polynomial.one_comp, Polynomial.sum_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul, mul_comm m]
  rw [hcomp, ← hQ]
  exact (comp_X_pow_injective hm).eq_iff.symm

end WeightEnumerator

/-! ### 3. Distance distribution lemma `\label{aeqb}` & Erratum 4 (`Nupur_trial.tex:704–730`) -/

section DistanceDistribution

/-- **Erratum 4 disproof** (`Nupur_trial.tex:711–714`, Lemma `\label{aeqb}`(i)): for `q = 2`,
`b = 2`, `n = 2`, and `C = ({0} : Finset (Fin 2 → ZMod 2))`, the concatenated code `C_H` satisfies
`hammingDistDist C_H 0 = 1`, whereas the source's literal piecewise specification restricted to
`1 ≤ i ≤ n` gives `0` at `j = 0`. -/
theorem erratum_aeqb_zero_omitted :
    ∃ inst : Fintype (Projectivization (ZMod 2) (Fin 2 → ZMod 2)),
      let C : Finset (Fin 2 → ZMod 2) := {0}
      let C_H := C.image (bSymbolSimplexConcat (ZMod 2) 2 2)
      @hammingDistDist _ (ZMod 2) (@instFintypeProd _ _ _ inst) _ C_H 0 = 1 ∧
        (if ∃ i ∈ Finset.Icc 1 2, (0 : ℕ) = i * Fintype.card (ZMod 2) ^ (2 - 1)
          then bSymbolDistDist 2 C (0 / Fintype.card (ZMod 2) ^ (2 - 1)) else 0) = 0 ∧
        @hammingDistDist _ (ZMod 2) (@instFintypeProd _ _ _ inst) _ C_H 0 ≠
          if ∃ i ∈ Finset.Icc 1 2, (0 : ℕ) = i * Fintype.card (ZMod 2) ^ (2 - 1)
            then bSymbolDistDist 2 C (0 / Fintype.card (ZMod 2) ^ (2 - 1)) else 0 := by
  let inst : Fintype (Projectivization (ZMod 2) (Fin 2 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨inst, ?_⟩
  intro C C_H
  have h1 : hammingDistDist C_H 0 = 1 :=
    hammingDistDist_zero (Finset.image_nonempty.mpr (Finset.singleton_nonempty 0))
  have hno : ¬ ∃ i ∈ Finset.Icc 1 2, (0 : ℕ) = i * Fintype.card (ZMod 2) ^ (2 - 1) := by
    rintro ⟨i, hi, heq⟩
    rw [Finset.mem_Icc] at hi
    rw [ZMod.card] at heq
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno]
  exact ⟨h1, rfl, by rw [h1]; norm_num⟩

/-- **Repaired Lemma `\label{aeqb}`** (`Nupur_trial.tex:708–729`): for `1 ≤ b`, a nonempty code
`C : Finset (Fin n → F)`, `C_H := C.image (bSymbolSimplexConcat F b n)`, `q := Fintype.card F`,
and `N := ((q ^ b - 1) / (q - 1)) * n`:
(i) `hammingDistDist C_H j =
      if ∃ i ≤ n, j = i * q^(b-1) then bSymbolDistDist b C (j / q^(b-1)) else 0`
    (in particular `hammingDistDist C_H (i * q^(b-1)) = bSymbolDistDist b C i` for `i ≤ n`);
(ii) `∑ i ∈ range (n + 1), bSymbolDistDist b C i = C.card`,
     `C.card = ∑ i ∈ range (N + 1), hammingDistDist C_H i`, and
     `∑ i ∈ range (N + 1), hammingDistDist C_H i =
       ∑ j ∈ range (n + 1), hammingDistDist C_H (j * q^(b-1))`. -/
theorem lemma_aeqb {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) [Fintype (Projectivization F (Fin b → F))]
    {C : Finset (Fin n → F)} (hC : C.Nonempty) :
    let C_H := C.image (bSymbolSimplexConcat F b n)
    let q := Fintype.card F
    let N := ((q ^ b - 1) / (q - 1)) * n
    ((∀ j : ℕ, hammingDistDist C_H j =
        if ∃ i ≤ n, j = i * q ^ (b - 1) then bSymbolDistDist b C (j / q ^ (b - 1)) else 0) ∧
      (∀ i ≤ n, hammingDistDist C_H (i * q ^ (b - 1)) = bSymbolDistDist b C i)) ∧
    (∑ i ∈ Finset.range (n + 1), bSymbolDistDist b C i = (C.card : ℝ) ∧
      (C.card : ℝ) = ∑ i ∈ Finset.range (N + 1), hammingDistDist C_H i ∧
      ∑ i ∈ Finset.range (N + 1), hammingDistDist C_H i =
        ∑ j ∈ Finset.range (n + 1), hammingDistDist C_H (j * q ^ (b - 1))) := by
  intro C_H q N
  have hinj := bSymbolSimplexConcat_injective (F := F) hb n
  have hcard_eq : C_H.card = C.card := Finset.card_image_of_injective C hinj
  have hpow : 0 < q ^ (b - 1) := pow_pos Fintype.card_pos _
  have hmul_eq : ∀ i : ℕ, hammingDistDist C_H (i * q ^ (b - 1)) = bSymbolDistDist b C i := by
    intro i
    rw [hammingDistDist_def, bSymbolDistDist_def, hcard_eq,
      codeDistCount_image_bSymbolSimplexConcat hb C i]
  have hi_piece : ∀ j : ℕ, hammingDistDist C_H j =
      if ∃ i ≤ n, j = i * q ^ (b - 1) then bSymbolDistDist b C (j / q ^ (b - 1)) else 0 := by
    intro j
    split_ifs with hj
    · obtain ⟨i, _, rfl⟩ := hj
      rw [Nat.mul_div_cancel _ hpow]
      exact hmul_eq i
    · have h0 : codeDistCount C_H j = 0 := by
        rw [codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨u, v⟩ huv hdist
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
        rw [hammingDist_bSymbolSimplexConcat] at hdist
        exact hj ⟨bSymbolDist b x y, bSymbolDist_le b x y, by rw [← hdist, mul_comm]⟩
      rw [hammingDistDist_def, h0, Nat.cast_zero, zero_div]
  have hC_pos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
  have hsum_b : ∑ i ∈ Finset.range (n + 1), bSymbolDistDist b C i = (C.card : ℝ) := by
    have hsq : ∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℝ) = (C.card : ℝ) ^ 2 := by
      exact_mod_cast sum_bSymbolDistCount_eq_sq b C
    calc
      ∑ i ∈ Finset.range (n + 1), bSymbolDistDist b C i
          = (∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℝ)) / C.card := by
            simp_rw [bSymbolDistDist_def, Finset.sum_div]
      _ = (C.card : ℝ) ^ 2 / C.card := by rw [hsq]
      _ = (C.card : ℝ) := by field_simp
  have hsum_H : (C.card : ℝ) = ∑ i ∈ Finset.range (N + 1), hammingDistDist C_H i := by
    have hsq : ∑ i ∈ Finset.range (N + 1), (codeDistCount C_H i : ℝ) = (C.card : ℝ) ^ 2 := by
      have h := sum_codeDistCount_eq_sq C_H
      rw [card_bSymbolSimplexConcat_coords F b n, hcard_eq] at h
      exact_mod_cast h
    calc
      (C.card : ℝ) = (C.card : ℝ) ^ 2 / C.card := by field_simp
      _ = (∑ i ∈ Finset.range (N + 1), (codeDistCount C_H i : ℝ)) / C.card := by rw [hsq]
      _ = ∑ i ∈ Finset.range (N + 1), hammingDistDist C_H i := by
            simp_rw [hammingDistDist_def, Finset.sum_div, hcard_eq]
  have hsum_sub : ∑ i ∈ Finset.range (N + 1), hammingDistDist C_H i =
      ∑ j ∈ Finset.range (n + 1), hammingDistDist C_H (j * q ^ (b - 1)) := by
    rw [← hsum_H, ← hsum_b]
    exact (Finset.sum_congr rfl fun j _ ↦ hmul_eq j).symm
  exact ⟨⟨hi_piece, fun i _ ↦ hmul_eq i⟩, ⟨hsum_b, hsum_H, hsum_sub⟩⟩

end DistanceDistribution

/-! ### 4. Root-of-unity Krawtchouk lemma (`Nupur_trial.tex:734–740`) & Erratum 3 -/

section RootOfUnity

/-- **Erratum 3 disproof** (`Nupur_trial.tex:735–739`, Lemma `\label{rootunity}`): the non-primitive
`2`-nd root of unity `ξ = (1 : ℂ)` satisfies `1 ^ 2 = 1`, yet for `q = 2, b = 1, N = 3`,
`i = 1, k = 1`, and `u = ![1, 0, 0] : Fin 3 → ZMod 2` (with `hammingNorm u = 1`),
`krawtchouk 2 3 1 1 = 1 ≠ 3 = ∑ v (w_H(v) = 1), (1 : ℂ) ^ (u ⬝ᵥ v).val`. -/
theorem erratum_rootunity_nonprimitive :
    let u : Fin 3 → ZMod 2 := ![1, 0, 0]
    (1 : ℂ) ^ 2 = 1 ∧
      hammingNorm u = 1 * 2 ^ (1 - 1) ∧
      (krawtchouk 2 3 1 1 : ℂ) = 1 ∧
      (∑ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦ hammingNorm v = 1),
          (1 : ℂ) ^ (u ⬝ᵥ v).val) = 3 ∧
      (krawtchouk 2 3 1 1 : ℂ) ≠
        ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦ hammingNorm v = 1),
          (1 : ℂ) ^ (u ⬝ᵥ v).val := by
  intro u
  have hk : krawtchouk 2 3 1 1 = 1 := by
    rw [krawtchouk_def]
    decide
  have hcard : (Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦ hammingNorm v = 1)).card = 3 := by
    decide
  have hsum : (∑ v ∈ Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦ hammingNorm v = 1),
      (1 : ℂ) ^ (u ⬝ᵥ v).val) = 3 := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    norm_num
  have hkC : (krawtchouk 2 3 1 1 : ℂ) = 1 := by exact_mod_cast hk
  refine ⟨by norm_num, by decide, hkC, hsum, ?_⟩
  rw [hkC, hsum]
  norm_num

/-- **Repaired Lemma `\label{rootunity}`** (`Nupur_trial.tex:735–739`): for `[NeZero q]`, any
primitive `q`-th root of unity `ξ : ℂ` (`IsPrimitiveRoot ξ q`), and `u : Fin N → ZMod q` with
`hammingNorm u = i * q ^ (b - 1)`,
`(krawtchouk q N k (i * q ^ (b - 1)) : ℂ) = ∑ v (hammingNorm v = k), ξ ^ (u ⬝ᵥ v).val`. -/
theorem lemma_rootunity {q N b i k : ℕ} [NeZero q] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {u : Fin N → ZMod q} (hu : hammingNorm u = i * q ^ (b - 1)) :
    (krawtchouk q N k (i * q ^ (b - 1)) : ℂ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin N → ZMod q ↦ hammingNorm v = k),
        ξ ^ (u ⬝ᵥ v).val := by
  have h := sum_hammingNorm_eq_zmod_pow_dotProduct (ι := Fin N) hξ u k
  simpa only [Fintype.card_fin, hu] using h.symm

/-- **Finite-field character-sum form of Lemma `\label{rootunity}`**: valid for any finite field
`F` of prime-power cardinality `q = Fintype.card F` (where `ℤ_q` in the source is replaced by the
additive group of `F` via `AddChar.FiniteField.primitiveChar_to_Complex F`). -/
theorem lemma_rootunity_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N b i k : ℕ} {u : Fin N → F} (hu : hammingNorm u = i * Fintype.card F ^ (b - 1)) :
    (krawtchouk (Fintype.card F) N k (i * Fintype.card F ^ (b - 1)) : ℂ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin N → F ↦ hammingNorm v = k),
        AddChar.FiniteField.primitiveChar_to_Complex F (u ⬝ᵥ v) := by
  have h := sum_hammingNorm_eq_primitiveChar_to_Complex_dotProduct (ι := Fin N) u k
  simpa only [Fintype.card_fin, hu] using h.symm

end RootOfUnity

/-! ### 5. $b$-symbol Krawtchouk positivity lemma (`Nupur_trial.tex:741–757`) -/

section KrawtchoukPositivity

/-- **$b$-symbol Krawtchouk positivity** (`Nupur_trial.tex:742–757`): for `1 ≤ b`, any code
`C : Finset (Fin n → F)` over a finite field `F`, and every `k : ℕ` (covering both `0 ≤ k ≤ n`
and `0 ≤ k ≤ N`),
`0 ≤ ∑ i ∈ range (n + 1), bSymbolDistDist b C i * krawtchouk |F| N k (i * |F| ^ (b - 1))`. -/
theorem lemma_bSymbol_krawtchouk_positivity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (C : Finset (Fin n → F)) (k : ℕ) :
    (0 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), bSymbolDistDist b C i *
      (krawtchouk (Fintype.card F) (((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n)
        k (i * Fintype.card F ^ (b - 1)) : ℝ) :=
  sum_bSymbolDistDist_mul_krawtchouk_nonneg hb C k

end KrawtchoukPositivity

/-! ### 6–7. $b$-symbol & Hamming LP bounds and Erratum 2 (`Nupur_trial.tex:759–780`) -/

section LPBounds

private lemma krawtchouk_three_two_five_eval :
    (∀ k : Fin 6, 0 ≤ krawtchouk 2 35 k.1 0) ∧
      (∀ k : Fin 6, 0 ≤ krawtchouk 2 35 k.1 8) ∧
      (∀ k : Fin 4, 0 ≤ krawtchouk 2 9 k.1 0) ∧
      (∀ k : Fin 4, 0 ≤ krawtchouk 2 9 k.1 2) := by
  simp_rw [krawtchouk_def]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **Erratum 2 disproof** (`Nupur_trial.tex:766`, Theorem `\label{lpbound}`): the source's
truncated LP (`0 ≤ k ≤ n`) is unbounded above for `(b, q, n, d_b) = (3, 2, 5, 2)` and
`(2, 2, 3, 1)`. At `(3, 2, 5, 2)`, for every `T ≥ 0`, `B(T) := ![1, 0, T, 0, 0, 0]` satisfies
`IsBSymbolLPTruncatedFeasible 3 2 5 2 (B T)` with objective value `1 + T`. -/
theorem erratum_lpbound_unbounded :
    let B : ℝ → Fin 6 → ℝ := fun T ↦ ![1, 0, T, 0, 0, 0]
    (∀ T : ℝ, 0 ≤ T →
        IsBSymbolLPTruncatedFeasible 3 2 5 2 (B T) ∧ ∑ i : Fin 6, B T i = 1 + T) ∧
      ¬ BddAbove ((fun B' : Fin 6 → ℝ ↦ ∑ i, B' i) ''
        {B' | IsBSymbolLPTruncatedFeasible 3 2 5 2 B'}) ∧
      ¬ BddAbove ((fun B' : Fin 4 → ℝ ↦ ∑ i, B' i) ''
        {B' | IsBSymbolLPTruncatedFeasible 2 2 3 1 B'}) := by
  intro B
  obtain ⟨hk35_0, hk35_8, hk9_0, hk9_2⟩ := krawtchouk_three_two_five_eval
  have hBT : ∀ T : ℝ, 0 ≤ T →
      IsBSymbolLPTruncatedFeasible 3 2 5 2 (B T) ∧ ∑ i : Fin 6, B T i = 1 + T := by
    intro T hT
    have hfeas : IsBSymbolLPTruncatedFeasible 3 2 5 2 (B T) := by
      rw [isBSymbolLPTruncatedFeasible_iff]
      refine ⟨by simp [B], fun i hi1 hi2 ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i <;> simp_all [B]
      · fin_cases i <;> dsimp [B] <;> linarith
      · have h0 : (0 : ℝ) ≤ (krawtchouk 2 35 k.1 0 : ℝ) := by exact_mod_cast hk35_0 k
        have h8 : (0 : ℝ) ≤ (krawtchouk 2 35 k.1 8 : ℝ) := by exact_mod_cast hk35_8 k
        have hsum : ∑ i : Fin 6, B T i * (krawtchouk 2 (((2 ^ 3 - 1) / (2 - 1)) * 5) k.1
            (i.1 * 2 ^ (3 - 1)) : ℝ) =
            (krawtchouk 2 35 k.1 0 : ℝ) + T * (krawtchouk 2 35 k.1 8 : ℝ) := by
          simp [Fin.sum_univ_six, B]
        rw [hsum]
        positivity
    have hobj : ∑ i : Fin 6, B T i = 1 + T := by
      simp [Fin.sum_univ_six, B]
    exact ⟨hfeas, hobj⟩
  have hnot1 : ¬ BddAbove ((fun B' : Fin 6 → ℝ ↦ ∑ i, B' i) ''
      {B' | IsBSymbolLPTruncatedFeasible 3 2 5 2 B'}) := by
    rintro ⟨M, hM⟩
    let T := max M 0
    obtain ⟨hfeas, hobj⟩ := hBT T (le_max_right M 0)
    have hle : ∑ i : Fin 6, B T i ≤ M := hM ⟨B T, hfeas, rfl⟩
    rw [hobj] at hle
    linarith [le_max_left M 0]
  have hnot2 : ¬ BddAbove ((fun B' : Fin 4 → ℝ ↦ ∑ i, B' i) ''
      {B' | IsBSymbolLPTruncatedFeasible 2 2 3 1 B'}) := by
    rintro ⟨M, hM⟩
    let T := max M 0
    let B' : Fin 4 → ℝ := ![1, T, 0, 0]
    have hT : 0 ≤ T := le_max_right M 0
    have hfeas : IsBSymbolLPTruncatedFeasible 2 2 3 1 B' := by
      rw [isBSymbolLPTruncatedFeasible_iff]
      refine ⟨by simp [B'], fun i hi1 hi2 ↦ by omega, fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i <;> dsimp [B'] <;> linarith
      · have h0 : (0 : ℝ) ≤ (krawtchouk 2 9 k.1 0 : ℝ) := by exact_mod_cast hk9_0 k
        have h2 : (0 : ℝ) ≤ (krawtchouk 2 9 k.1 2 : ℝ) := by exact_mod_cast hk9_2 k
        have hsum : ∑ i : Fin 4, B' i * (krawtchouk 2 (((2 ^ 2 - 1) / (2 - 1)) * 3) k.1
            (i.1 * 2 ^ (2 - 1)) : ℝ) =
            (krawtchouk 2 9 k.1 0 : ℝ) + T * (krawtchouk 2 9 k.1 2 : ℝ) := by
          simp [Fin.sum_univ_four, B']
        rw [hsum]
        positivity
    have hle : ∑ i : Fin 4, B' i ≤ M := hM ⟨B', hfeas, rfl⟩
    have hobj : ∑ i : Fin 4, B' i = 1 + T := by simp [Fin.sum_univ_four, B']
    rw [hobj] at hle
    linarith [le_max_left M 0]
  exact ⟨hBT, hnot1, hnot2⟩

/-- **Repaired Theorem `\label{lpbound}`** (`Nupur_trial.tex:760–769`): over any finite field `F`,
for `1 ≤ b` and `1 ≤ d_b ≤ n`, `(maxBSymbolCodeCard b |F| n d_b : ℝ) ≤ bSymbolLPBound b |F| n d_b`
(with full `0 ≤ k ≤ N` Krawtchouk constraints), `2 ≤ maxBSymbolCodeCard b |F| n d_b` (so optimal
codes are nontrivial), and `bSymbolLPBound b |F| n d_b` is attained as `IsGreatest` over
`{B | IsBSymbolLPFeasible b |F| n d_b B}`. -/
theorem thm_lpbound (F : Type*) [Field F] [Fintype F] {b n d_b : ℕ}
    (hb : 1 ≤ b) (hd1 : 1 ≤ d_b) (hdn : d_b ≤ n) :
    (maxBSymbolCodeCard b (Fintype.card F) n d_b : ℝ) ≤
        bSymbolLPBound b (Fintype.card F) n d_b ∧
      2 ≤ maxBSymbolCodeCard b (Fintype.card F) n d_b ∧
      ∃ B : Fin (n + 1) → ℝ, IsBSymbolLPFeasible b (Fintype.card F) n d_b B ∧
        IsGreatest ((fun B' : Fin (n + 1) → ℝ ↦ ∑ i, B' i) ''
          {B' | IsBSymbolLPFeasible b (Fintype.card F) n d_b B'}) (∑ i, B i) ∧
        bSymbolLPBound b (Fintype.card F) n d_b = ∑ i, B i := by
  classical
  obtain ⟨C, _, hmin, hcard⟩ := exists_bSymbolCode_minDist_card_eq_over_field hb hdn F
  have hnt : (C : Set (Fin n → F)).Nontrivial :=
    (bSymbolMinDist_pos_iff hb).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hmin))
  have h2 : 2 ≤ maxBSymbolCodeCard b (Fintype.card F) n d_b := by
    rw [← hcard]
    exact Finset.one_lt_card.mpr hnt
  obtain ⟨B, hB, hmax⟩ :=
    exists_isGreatest_bSymbolLPObjective hb (Fintype.one_lt_card (α := F)) n d_b
  exact ⟨maxBSymbolCodeCard_le_bSymbolLPBound_of_field F hb n d_b, h2,
    ⟨B, hB, hmax, hmax.csSup_eq⟩⟩

/-- **Conditional truncated LP bound** (`Nupur_trial.tex:760–769`): over any finite field `F` with
`1 ≤ b`, whenever the truncated (`0 ≤ k ≤ n`) feasible objective image happens to be bounded above,
it bounds `(maxBSymbolCodeCard b |F| n d_b : ℝ)`. -/
theorem thm_lpbound_truncated_of_bddAbove (F : Type*) [Field F] [Fintype F] {b : ℕ}
    (hb : 1 ≤ b) (n d_b : ℕ)
    (hbdd : BddAbove ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) ''
      {B | IsBSymbolLPTruncatedFeasible b (Fintype.card F) n d_b B})) :
    (maxBSymbolCodeCard b (Fintype.card F) n d_b : ℝ) ≤
      sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) ''
        {B | IsBSymbolLPTruncatedFeasible b (Fintype.card F) n d_b B}) :=
  maxBSymbolCodeCard_le_bSymbolLPTruncatedBound_of_field F hb n d_b hbdd

/-- **Corollary (Hamming LP bound, `Nupur_trial.tex:771–779`)**: specialization of `thm_lpbound` at
`b = 1` over any finite field `F`, showing
`(maxHammingCodeCard |F| n d_H : ℝ) ≤ hammingLPBound |F| n d_H` with `IsGreatest` attainment. -/
theorem cor_hamming_lpbound (F : Type*) [Field F] [Fintype F] {n d_H : ℕ}
    (hd1 : 1 ≤ d_H) (hdn : d_H ≤ n) :
    (maxHammingCodeCard (Fintype.card F) n d_H : ℝ) ≤
        hammingLPBound (Fintype.card F) n d_H ∧
      ∃ B : Fin (n + 1) → ℝ, IsHammingLPFeasible (Fintype.card F) n d_H B ∧
        IsGreatest ((fun B' : Fin (n + 1) → ℝ ↦ ∑ i, B' i) ''
          {B' | IsHammingLPFeasible (Fintype.card F) n d_H B'}) (∑ i, B i) ∧
        hammingLPBound (Fintype.card F) n d_H = ∑ i, B i := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
  obtain ⟨hle, _, B, hB, hmax, hcs⟩ := thm_lpbound F (b := 1) (by omega) hd1 hdn
  rw [maxBSymbolCodeCard_one_eq_maxHammingCodeCard, bSymbolLPBound_one_eq_hammingLPBound hq] at hle
  rw [bSymbolLPBound_one_eq_hammingLPBound hq] at hcs
  have hB' : IsHammingLPFeasible (Fintype.card F) n d_H B :=
    (isBSymbolLPFeasible_one_iff hq n d_H B).mp hB
  have himg : ((fun B' : Fin (n + 1) → ℝ ↦ ∑ i, B' i) ''
      {B' | IsHammingLPFeasible (Fintype.card F) n d_H B'}) =
      ((fun B' : Fin (n + 1) → ℝ ↦ ∑ i, B' i) ''
      {B' | IsBSymbolLPFeasible 1 (Fintype.card F) n d_H B'}) := by
    congr 1
    ext B'
    exact (isBSymbolLPFeasible_one_iff hq n d_H B').symm
  rw [← himg] at hmax
  exact ⟨hle, B, hB', hmax, hcs⟩

/-- Prime-power specialization of `cor_hamming_lpbound` via `GaloisField`. -/
theorem cor_hamming_lpbound_primePow {q n d_H : ℕ} (hq : IsPrimePow q)
    (hd1 : 1 ≤ d_H) (hdn : d_H ≤ n) :
    (maxHammingCodeCard q n d_H : ℝ) ≤ hammingLPBound q n d_H := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  simpa only [hcard] using (cor_hamming_lpbound F hd1 hdn).1

end LPBounds

/-! ### 8. Worked example `(b, q, n, d_b) = (2, 2, 11, 10)` (`Nupur_trial.tex:783–813`) -/

section WorkedExample

private lemma krawtchouk_two_33_zero_vals (k : Fin 12) :
    krawtchouk 2 33 k.1 0 =
      (![1, 33, 528, 5456, 40920, 237336, 1107568, 4272048,
        13884156, 38567100, 92561040, 193536720] : Fin 12 → ℤ) k := by
  simp_rw [krawtchouk_def]
  revert k
  decide

private lemma krawtchouk_two_33_20_vals (k : Fin 12) :
    krawtchouk 2 33 k.1 20 =
      (![1, -7, 8, 56, -160, -112, 904, -456,
        -2652, 3380, 4264, -10088] : Fin 12 → ℤ) k := by
  simp_rw [krawtchouk_def]
  revert k
  decide

private lemma krawtchouk_two_33_22_vals (k : Fin 12) :
    krawtchouk 2 33 k.1 22 =
      (![1, -11, 44, -44, -220, 748, -308, -2508,
        4488, 1760, -13156, 9316] : Fin 12 → ℤ) k := by
  simp_rw [krawtchouk_def]
  revert k
  decide

private lemma krawtchouk_two_33_star_nonneg (k : Fin 34) :
    0 ≤ 7 * krawtchouk 2 33 k.1 0 + 33 * krawtchouk 2 33 k.1 20 := by
  simp_rw [krawtchouk_def]
  revert k
  decide

private lemma sum_krawtchouk_two_33_eq {B : Fin 12 → ℝ} (h0 : B 0 = 1)
    (hvan : ∀ i : Fin 12, 1 ≤ i.1 → i.1 < 10 → B i = 0) (k : Fin 12) :
    ∑ i : Fin 12, B i * (krawtchouk 2 (((2 ^ 2 - 1) / (2 - 1)) * 11) k.1
        (i.1 * 2 ^ (2 - 1)) : ℝ) =
      (krawtchouk 2 33 k.1 0 : ℝ) + B 10 * (krawtchouk 2 33 k.1 20 : ℝ) +
        B 11 * (krawtchouk 2 33 k.1 22 : ℝ) := by
  have hz : ∀ i : Fin 12, i ∉ ({0, 10, 11} : Finset (Fin 12)) → B i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hvan i (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi.1))
      (by fin_cases i <;> simp_all)
  rw [show ((2 ^ 2 - 1) / (2 - 1)) * 11 = 33 from by decide,
    ← Finset.sum_subset (Finset.subset_univ ({0, 10, 11} : Finset (Fin 12)))
      (fun i _ hi ↦ by simp [hz i hi]),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), h0, Fin.val_zero, zero_mul,
    one_mul, show (10 : Fin 12).1 * 2 ^ (2 - 1) = 20 from by decide,
    show (11 : Fin 12).1 * 2 ^ (2 - 1) = 22 from by decide]
  ring

private lemma bSymbolLPTruncated_two_two_eleven_ten_le {B : Fin 12 → ℝ}
    (hB : IsBSymbolLPTruncatedFeasible 2 2 11 10 B) :
    ∑ i : Fin 12, B i ≤ 40 / 7 := by
  obtain ⟨h0, hvan, hnn, hdual⟩ := isBSymbolLPTruncatedFeasible_iff.mp hB
  have hz : ∀ i : Fin 12, i ∉ ({0, 10, 11} : Finset (Fin 12)) → B i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hvan i (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi.1))
      (by fin_cases i <;> simp_all)
  have hsum : ∑ i : Fin 12, B i = 1 + B 10 + B 11 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 10, 11} : Finset (Fin 12)))
        (fun i _ hi ↦ hz i hi), Finset.sum_insert (by decide), Finset.sum_pair (by decide), h0]
    ring
  have hk1 := hdual 1
  rw [sum_krawtchouk_two_33_eq h0 hvan 1, krawtchouk_two_33_zero_vals 1,
    krawtchouk_two_33_20_vals 1, krawtchouk_two_33_22_vals 1] at hk1
  have hB11 := hnn 11
  norm_num at hk1
  linarith

private lemma bSymbolWeight_two_eleven_le_four_imp_hammingNorm_le_three
    {y : Fin 11 → Fin 2} (hy : bSymbolWeight 2 y ≤ 4) :
    hammingNorm y ≤ 3 := by
  by_contra hgt
  push Not at hgt
  by_cases hle10 : hammingNorm y ≤ 10
  · have hlb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := 11) (y := y)
      (by omega) (by omega) (by omega) hle10
    omega
  · have h11 : hammingNorm y = 11 := le_antisymm
      (by simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := y)) (by omega)
    have hfilt : (Finset.univ.filter fun k : Fin 11 ↦ y k ≠ 0) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      simpa [hammingNorm, Fintype.card_fin] using h11
    have hy_ne : ∀ k : Fin 11, y k ≠ 0 := fun k ↦ by
      have hk : k ∈ Finset.univ.filter (fun k : Fin 11 ↦ y k ≠ 0) :=
        hfilt.symm ▸ Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2
    have hfull : (Finset.univ.filter fun i : Fin 11 ↦ bSymbolRead 2 11 y i ≠ 0) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hz
      have h0 := congrFun hz 0
      simp only [bSymbolRead_apply, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
        Pi.zero_apply] at h0
      exact hy_ne i h0
    have hwt11 : bSymbolWeight 2 y = 11 := by
      rw [bSymbolWeight_def, hammingNorm, hfull, Finset.card_univ, Fintype.card_fin]
    omega

private lemma bSymbolWeight_two_eleven_eq_card_union {y : Fin 11 → Fin 2} :
    bSymbolWeight 2 y = ((Finset.univ.filter fun k : Fin 11 ↦ y k ≠ 0) ∪
      (Finset.univ.filter fun k : Fin 11 ↦ y k ≠ 0).image (cyclicShiftPerm 11).symm).card := by
  rw [bSymbolWeight_def, hammingNorm]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
    ne_eq]
  constructor
  · intro hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    fin_cases j
    · refine Or.inl ?_
      simpa [bSymbolRead_apply] using hj
    · refine Or.inr ⟨cyclicShiftPerm 11 m, ?_, Equiv.symm_apply_apply _ m⟩
      simpa [bSymbolRead_apply] using hj
  · rintro (hm | ⟨k, hk, rfl⟩) hz
    · have h0 := congrFun hz 0
      simp only [bSymbolRead_apply, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
        Pi.zero_apply] at h0
      exact hm h0
    · have h1 := congrFun hz 1
      simp only [bSymbolRead_apply, Fin.val_one, pow_one, Equiv.apply_symm_apply,
        Pi.zero_apply] at h1
      exact hk h1

private lemma triple_support_of_hammingNorm_three_bSymbolWeight_le_four {y : Fin 11 → Fin 2}
    (hnorm : hammingNorm y = 3) (hy : bSymbolWeight 2 y ≤ 4) :
    ∃ i : Fin 11, Finset.univ.filter (fun k : Fin 11 ↦ y k ≠ 0) =
      {i, cyclicShiftPerm 11 i, (cyclicShiftPerm 11 ^ 2) i} := by
  let S := Finset.univ.filter fun k : Fin 11 ↦ y k ≠ 0
  let σ := cyclicShiftPerm 11
  have hS_card : S.card = 3 := hnorm
  have himg_card : (S.image σ.symm).card = 3 := by
    rw [Finset.card_image_of_injective S σ.symm.injective, hS_card]
  have hunion : (S ∪ S.image σ.symm).card ≤ 4 := by
    rwa [← bSymbolWeight_two_eleven_eq_card_union]
  have hinter_card : 2 ≤ (S ∩ S.image σ.symm).card := by
    have hci := Finset.card_union_add_card_inter S (S.image σ.symm)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ S.image σ.symm).card)
  have haS : a ∈ S := (Finset.mem_inter.mp ha).1
  have hbS : b ∈ S := (Finset.mem_inter.mp hb).1
  obtain ⟨a', ha'S, ha'eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
  obtain ⟨b', hb'S, hb'eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).2
  have ha' : σ a = a' := by rw [← ha'eq, Equiv.apply_symm_apply]
  have hb' : σ b = b' := by rw [← hb'eq, Equiv.apply_symm_apply]
  have hσaS : σ a ∈ S := ha' ▸ ha'S
  have hσbS : σ b ∈ S := hb' ▸ hb'S
  have hσ_ne : ∀ x : Fin 11, σ x ≠ x := by decide
  have hnot_disj : σ a ∈ ({a, b} : Finset (Fin 11)) ∨ σ b ∈ ({a, b} : Finset (Fin 11)) := by
    by_contra hnone
    push Not at hnone
    have hsub4 : ({a, b, σ a, σ b} : Finset (Fin 11)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hσa_ne : σ a ≠ a ∧ σ a ≠ b := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hnone.1
    have hσb_ne : σ b ≠ a ∧ σ b ≠ b := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hnone.2
    have ha_not : a ∉ ({b, σ a, σ b} : Finset (Fin 11)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hσa_ne.1.symm, hσb_ne.1.symm⟩
    have hb_not : b ∉ ({σ a, σ b} : Finset (Fin 11)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hσa_ne.2.symm, hσb_ne.2.symm⟩
    have hcard4 : ({a, b, σ a, σ b} : Finset (Fin 11)).card = 4 := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_pair (σ.injective.ne hab)]
    have := Finset.card_le_card hsub4
    omega
  have hex_step : ∃ i : Fin 11, i ∈ S ∧ σ i ∈ S ∧ (σ ^ 2) i ∈ S := by
    rcases hnot_disj with hmem | hmem
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hσab : σ a = b := hmem.resolve_left (hσ_ne a)
      refine ⟨a, haS, hσaS, ?_⟩
      simpa [pow_two, Equiv.Perm.mul_apply, hσab] using hσbS
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hσba : σ b = a := hmem.resolve_right (hσ_ne b)
      refine ⟨b, hbS, hσbS, ?_⟩
      simpa [pow_two, Equiv.Perm.mul_apply, hσba] using hσaS
  obtain ⟨i, hi0, hi1, hi2⟩ := hex_step
  have hcard3 : ({i, σ i, (σ ^ 2) i} : Finset (Fin 11)).card = 3 := by
    have h1 : ∀ x : Fin 11, ({x, σ x, (σ ^ 2) x} : Finset (Fin 11)).card = 3 := by decide
    exact h1 i
  have hsub3 : {i, σ i, (σ ^ 2) i} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨i, (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm⟩

private lemma bSymbolBallVolume_two_two_eleven_four :
    bSymbolBallVolume 2 2 11 4 = 78 := by
  rw [bSymbolBallVolume_eq_card]
  let tripleAdj : Fin 11 → Fin 11 → Fin 2 := fun i k ↦
    if k = i ∨ k = cyclicShiftPerm 11 i ∨ k = (cyclicShiftPerm 11 ^ 2) i then 1 else 0
  let S₃ : Finset (Fin 11 → Fin 2) := Finset.univ.image tripleAdj
  have htriple_inj : Function.Injective tripleAdj := fun i₁ i₂ h ↦ by
    have hdec : ∀ a b : Fin 11,
        (fun k ↦ if k = a ∨ k = cyclicShiftPerm 11 a ∨ k = (cyclicShiftPerm 11 ^ 2) a
          then (1 : Fin 2) else 0) =
        (fun k ↦ if k = b ∨ k = cyclicShiftPerm 11 b ∨ k = (cyclicShiftPerm 11 ^ 2) b
          then (1 : Fin 2) else 0) → a = b := by
      decide
    exact hdec i₁ i₂ h
  have htriple_norm : ∀ i : Fin 11, hammingNorm (tripleAdj i) = 3 := by decide
  have htriple_wt : ∀ i : Fin 11, bSymbolWeight 2 (tripleAdj i) = 4 := by decide
  have hball_eq : bSymbolBall 2 (0 : Fin 11 → Fin 2) 4 =
      hammingBall (0 : Fin 11 → Fin 2) 2 ∪ S₃ := by
    ext y
    rw [mem_bSymbolBall, bSymbolDist_zero_left, Finset.mem_union, mem_hammingBall,
      hammingDist_zero_left]
    constructor
    · intro hy
      have hnorm := bSymbolWeight_two_eleven_le_four_imp_hammingNorm_le_three hy
      by_cases hle2 : hammingNorm y ≤ 2
      · exact Or.inl hle2
      · refine Or.inr ?_
        obtain ⟨i, hi⟩ := triple_support_of_hammingNorm_three_bSymbolWeight_le_four
          (by omega) hy
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        ext k
        have hk := Finset.ext_iff.mp hi k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hk
        by_cases hmem : k = i ∨ k = cyclicShiftPerm 11 i ∨ k = (cyclicShiftPerm 11 ^ 2) i
        · have hy1 : y k = 1 := by
            have hne : (y k).1 ≠ 0 := fun h0 ↦ hk.mpr hmem (Fin.ext h0)
            have hval := (y k).2
            exact Fin.ext (by omega)
          simp [tripleAdj, hmem, hy1]
        · have hy0 : y k = 0 := not_not.mp (mt hk.mp hmem)
          simp [tripleAdj, hmem, hy0]
    · rintro (hle2 | hy3)
      · exact (bSymbolWeight_le_mul_hammingNorm 2 y).trans (by omega)
      · rcases Finset.mem_image.mp hy3 with ⟨i, -, rfl⟩
        rw [htriple_wt i]
  have hdisj : Disjoint (hammingBall (0 : Fin 11 → Fin 2) 2) S₃ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy3
    rcases Finset.mem_image.mp hy3 with ⟨i, -, rfl⟩
    have h1 := mem_hammingBall.mp hy1
    rw [hammingDist_zero_left, htriple_norm i] at h1
    omega
  have hvol2 : (hammingBall (0 : Fin 11 → Fin 2) 2).card = 67 := by
    rw [card_hammingBall, Fintype.card_fin, Fintype.card_fin, hammingBallVolume_def]
    decide
  rw [hball_eq, Finset.card_union_of_disjoint hdisj, hvol2,
    Finset.card_image_of_injective _ htriple_inj, Finset.card_univ, Fintype.card_fin]

private lemma maxBSymbolCodeCard_two_two_eleven_ten_eq_four :
    maxBSymbolCodeCard 2 2 11 10 = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, _, hdist, hcard⟩ :=
      exists_bSymbolCode_card_eq_maxBSymbolCodeCard 2 (by omega : 1 ≤ 2) 11 10
    rw [← hcard]
    by_contra hgt
    push Not at hgt
    obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq (show 5 ≤ C.card by omega)
    have hread_eq : ∀ i : Fin 11, ∃ p ∈ C₀.powersetCard 2,
        ∀ x ∈ p, ∀ y ∈ p, x ≠ y → bSymbolRead 2 11 x i = bSymbolRead 2 11 y i := by
      intro i
      let f : (Fin 11 → Fin 2) → Fin 2 × Fin 2 := fun x ↦ (x i, x (cyclicShiftPerm 11 i))
      have hcard_lt : (Finset.univ : Finset (Fin 2 × Fin 2)).card < C₀.card := by
        rw [hC₀_card]
        decide
      obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        hcard_lt (f := f) (fun _ _ ↦ Finset.mem_univ _)
      refine ⟨{x, y}, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩, ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · rw [Finset.mem_singleton.mp hz]; exact hy
      · intro u hu v hv huv
        have heq_f : f u = f v := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact hf
          · exact hf.symm
          · exact absurd rfl huv
        funext j
        fin_cases j
        · simpa [f, bSymbolRead_apply] using congrArg Prod.fst heq_f
        · simpa [f, bSymbolRead_apply] using congrArg Prod.snd heq_f
    choose pair hpair_mem hpair_eq using hread_eq
    have hpair_lt : (C₀.powersetCard 2).card < (Finset.univ : Finset (Fin 11)).card := by
      rw [Finset.card_powersetCard, hC₀_card, Finset.card_univ, Fintype.card_fin]
      decide
    obtain ⟨i₁, -, i₂, -, hi12, hp_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      hpair_lt (f := pair) (fun i _ ↦ hpair_mem i)
    have hp_card := (Finset.mem_powersetCard.mp (hpair_mem i₁)).2
    obtain ⟨x, y, hxy, hpair_xy⟩ := Finset.card_eq_two.mp hp_card
    have hxC₀ : x ∈ C₀ := (Finset.mem_powersetCard.mp (hpair_mem i₁)).1
      (hpair_xy ▸ Finset.mem_insert_self x {y})
    have hyC₀ : y ∈ C₀ := (Finset.mem_powersetCard.mp (hpair_mem i₁)).1
      (hpair_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have h1 : bSymbolRead 2 11 x i₁ = bSymbolRead 2 11 y i₁ :=
      hpair_eq i₁ x (hpair_xy ▸ Finset.mem_insert_self x {y})
        y (hpair_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy
    have h2 : bSymbolRead 2 11 x i₂ = bSymbolRead 2 11 y i₂ :=
      hpair_eq i₂ x (hp_eq ▸ hpair_xy ▸ Finset.mem_insert_self x {y})
        y (hp_eq ▸ hpair_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy
    have hsub : (Finset.univ.filter fun i : Fin 11 ↦
        bSymbolRead 2 11 x i ≠ bSymbolRead 2 11 y i) ⊆ Finset.univ \ {i₁, i₂} := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun him ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at him
      rcases him with rfl | rfl
      · exact (Finset.mem_filter.mp hi).2 h1
      · exact (Finset.mem_filter.mp hi).2 h2
    have hle9 : bSymbolDist 2 x y ≤ 9 := by
      rw [bSymbolDist_def, hammingDist]
      calc
        (Finset.univ.filter fun i : Fin 11 ↦
            bSymbolRead 2 11 x i ≠ bSymbolRead 2 11 y i).card
            ≤ (Finset.univ \ {i₁, i₂} : Finset (Fin 11)).card := Finset.card_le_card hsub
        _ = 11 - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hi12]
        _ = 9 := rfl
    have h10 := hdist x (hC₀_sub hxC₀) y (hC₀_sub hyC₀) hxy
    omega
  · let w : Fin 4 → Fin 11 → ZMod 2 :=
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
        ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
        ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
    have hinj : Function.Injective w := by decide
    have hsep : ∀ i j : Fin 4, i ≠ j → 10 ≤ bSymbolDist 2 (w i) (w j) := by decide
    have hcard4 : (Finset.univ.image w).card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle := card_le_maxBSymbolCodeCard_over_field (b := 2) (n := 11) (d := 10)
      (C := Finset.univ.image w) (fun x hx y hy hxy ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
        exact hsep i j (fun h ↦ hxy (congrArg w h)))
    rw [ZMod.card, hcard4] at hle
    exact hle

/-- **Worked Example (`Nupur_trial.tex:783–813`)**: for `b = 2, q = 2, n = 11, d_b = 10` (`N = 33`):
1. Every vector `B` with `B 0 = 1` and `B i = 0` (`1 ≤ i < 10`) has its `12` Krawtchouk linear
   forms (`0 ≤ k ≤ 11`) equal to the exact expressions in `Nupur_trial.tex:798–809`.
2. Both the full LP bound `bSymbolLPBound 2 2 11 10` and the truncated (`0 ≤ k ≤ 11`) LP supremum
   equal `40 / 7`, attained at `(B₁₀, B₁₁) = (33 / 7, 0)`,
   yielding `maxBSymbolCodeCard 2 2 11 10 ≤ 5`.
3. Sphere-packing comparison: `bSymbolBallVolume 2 2 11 4 = 78` and
   `Nat.floor ((2 : ℝ) ^ 11 / 78) = 26`.
4. Exact extremal size: `maxBSymbolCodeCard 2 2 11 10 = 4`, witnessed by an explicit `4`-word
   binary code in `Fin 11 → ZMod 2` with `2`-symbol distance `≥ 10`. -/
theorem example_lp_two_two_eleven_ten :
    (∀ B : Fin 12 → ℝ, B 0 = 1 → (∀ i : Fin 12, 1 ≤ i.1 → i.1 < 10 → B i = 0) →
      let L : Fin 12 → ℝ := fun k ↦ ∑ i : Fin 12, B i *
        (krawtchouk 2 (((2 ^ 2 - 1) / (2 - 1)) * 11) k.1 (i.1 * 2 ^ (2 - 1)) : ℝ)
      L 0 = 1 + B 10 + B 11 ∧
      L 1 = 33 - 7 * B 10 - 11 * B 11 ∧
      L 2 = 528 + 8 * B 10 + 44 * B 11 ∧
      L 3 = 5456 + 56 * B 10 - 44 * B 11 ∧
      L 4 = 40920 - 160 * B 10 - 220 * B 11 ∧
      L 5 = 237336 - 112 * B 10 + 748 * B 11 ∧
      L 6 = 1107568 + 904 * B 10 - 308 * B 11 ∧
      L 7 = 4272048 - 456 * B 10 - 2508 * B 11 ∧
      L 8 = 13884156 - 2652 * B 10 + 4488 * B 11 ∧
      L 9 = 38567100 + 3380 * B 10 + 1760 * B 11 ∧
      L 10 = 92561040 + 4264 * B 10 - 13156 * B 11 ∧
      L 11 = 193536720 - 10088 * B 10 + 9316 * B 11) ∧
    (bSymbolLPBound 2 2 11 10 = 40 / 7 ∧
      sSup ((fun B : Fin 12 → ℝ ↦ ∑ i, B i) ''
        {B | IsBSymbolLPTruncatedFeasible 2 2 11 10 B}) = 40 / 7 ∧
      maxBSymbolCodeCard 2 2 11 10 ≤ 5) ∧
    (bSymbolBallVolume 2 2 11 4 = 78 ∧
      Nat.floor ((2 : ℝ) ^ 11 / (bSymbolBallVolume 2 2 11 4 : ℝ)) = 26) ∧
    (maxBSymbolCodeCard 2 2 11 10 = 4 ∧
      ∃ C : Finset (Fin 11 → ZMod 2), C.card = 4 ∧
        10 ≤ bSymbolMinDist 2 (C : Set (Fin 11 → ZMod 2))) := by
  have hforms : ∀ B : Fin 12 → ℝ, B 0 = 1 → (∀ i : Fin 12, 1 ≤ i.1 → i.1 < 10 → B i = 0) →
      let L : Fin 12 → ℝ := fun k ↦ ∑ i : Fin 12, B i *
        (krawtchouk 2 (((2 ^ 2 - 1) / (2 - 1)) * 11) k.1 (i.1 * 2 ^ (2 - 1)) : ℝ)
      L 0 = 1 + B 10 + B 11 ∧ L 1 = 33 - 7 * B 10 - 11 * B 11 ∧
      L 2 = 528 + 8 * B 10 + 44 * B 11 ∧ L 3 = 5456 + 56 * B 10 - 44 * B 11 ∧
      L 4 = 40920 - 160 * B 10 - 220 * B 11 ∧ L 5 = 237336 - 112 * B 10 + 748 * B 11 ∧
      L 6 = 1107568 + 904 * B 10 - 308 * B 11 ∧ L 7 = 4272048 - 456 * B 10 - 2508 * B 11 ∧
      L 8 = 13884156 - 2652 * B 10 + 4488 * B 11 ∧ L 9 = 38567100 + 3380 * B 10 + 1760 * B 11 ∧
      L 10 = 92561040 + 4264 * B 10 - 13156 * B 11 ∧
      L 11 = 193536720 - 10088 * B 10 + 9316 * B 11 := by
    intro B h0 hvan L
    have heval (k : Fin 12) : L k = (krawtchouk 2 33 k.1 0 : ℝ) +
        B 10 * (krawtchouk 2 33 k.1 20 : ℝ) + B 11 * (krawtchouk 2 33 k.1 22 : ℝ) :=
      sum_krawtchouk_two_33_eq h0 hvan k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [heval, krawtchouk_two_33_zero_vals, krawtchouk_two_33_20_vals,
          krawtchouk_two_33_22_vals]
        dsimp
        ring
  let Bstar : Fin 12 → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 10 then 33 / 7 else 0
  have hBstar_zero : ∀ i : Fin 12, i ∉ ({0, 10} : Finset (Fin 12)) → Bstar i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h0' : i.1 ≠ 0 := Fin.val_ne_zero_iff.mpr hi.1
    have h10' : i.1 ≠ 10 := fun h ↦ hi.2 (Fin.ext h)
    dsimp only [Bstar]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0',
      ite_eq_right_iff.mpr fun h ↦ absurd h h10']
  have hBstar_feas : IsBSymbolLPFeasible 2 2 11 10 Bstar := by
    rw [isBSymbolLPFeasible_iff]
    refine ⟨by simp [Bstar], fun i hi1 hi10 ↦ ?_, fun i ↦ ?_, fun k hk ↦ ?_⟩
    · refine hBstar_zero i ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by simp [h] at hi1, fun h ↦ by subst h; norm_num at hi10⟩
    · dsimp only [Bstar]
      split_ifs <;> norm_num
    · have hk34 : k < 34 := by simpa using Finset.mem_range.mp hk
      rw [show ((2 ^ 2 - 1) / (2 - 1)) * 11 = 33 from by decide,
        ← Finset.sum_subset (Finset.subset_univ ({0, 10} : Finset (Fin 12)))
          (fun i _ hi ↦ by simp [hBstar_zero i hi]),
        Finset.sum_pair (by decide), Fin.val_zero, zero_mul,
        show (10 : Fin 12).1 * 2 ^ (2 - 1) = 20 from by decide]
      have hB0 : Bstar 0 = 1 := by simp [Bstar]
      have hB10 : Bstar 10 = 33 / 7 := by norm_num [Bstar]
      rw [hB0, hB10, one_mul]
      have hpos : (0 : ℝ) ≤ 7 * (krawtchouk 2 33 k 0 : ℝ) +
          33 * (krawtchouk 2 33 k 20 : ℝ) := by
        exact_mod_cast krawtchouk_two_33_star_nonneg ⟨k, hk34⟩
      linarith
  have hBstar_sum : ∑ i : Fin 12, Bstar i = 40 / 7 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 10} : Finset (Fin 12)))
        (fun i _ hi ↦ hBstar_zero i hi),
      Finset.sum_pair (by decide)]
    norm_num [Bstar]
  have hBstar_trunc : IsBSymbolLPTruncatedFeasible 2 2 11 10 Bstar := by
    obtain ⟨h0, hvan, hnn, hdual⟩ := isBSymbolLPFeasible_iff.mp hBstar_feas
    refine ⟨h0, hvan, hnn, fun k ↦ hdual k.1 (Finset.mem_range.mpr (by omega))⟩
  have hfull_eq : bSymbolLPBound 2 2 11 10 = 40 / 7 := by
    refine le_antisymm bSymbolLPBound_witness_two_two_eleven_ten.1 ?_
    exact hBstar_sum ▸ le_bSymbolLPBound_of_isBSymbolLPFeasible (by decide) (by decide) hBstar_feas
  have hbdd_trunc : BddAbove ((fun B : Fin 12 → ℝ ↦ ∑ i, B i) ''
      {B | IsBSymbolLPTruncatedFeasible 2 2 11 10 B}) := by
    refine ⟨40 / 7, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    exact bSymbolLPTruncated_two_two_eleven_ten_le hB
  have htrunc_eq : sSup ((fun B : Fin 12 → ℝ ↦ ∑ i, B i) ''
      {B | IsBSymbolLPTruncatedFeasible 2 2 11 10 B}) = 40 / 7 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨40 / 7, Bstar, hBstar_trunc, hBstar_sum⟩ ?_
      rintro _ ⟨B, hB, rfl⟩
      exact bSymbolLPTruncated_two_two_eleven_ten_le hB
    · exact hBstar_sum ▸ le_csSup hbdd_trunc ⟨Bstar, hBstar_trunc, rfl⟩
  have hfloor : Nat.floor ((2 : ℝ) ^ 11 / (bSymbolBallVolume 2 2 11 4 : ℝ)) = 26 := by
    rw [bSymbolBallVolume_two_two_eleven_four, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hwitness : ∃ C : Finset (Fin 11 → ZMod 2), C.card = 4 ∧
      10 ≤ bSymbolMinDist 2 (C : Set (Fin 11 → ZMod 2)) := by
    let w : Fin 4 → Fin 11 → ZMod 2 :=
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
        ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
        ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
    have hinj : Function.Injective w := by decide
    have hsep : ∀ i j : Fin 4, i ≠ j → 10 ≤ bSymbolDist 2 (w i) (w j) := by decide
    let C := Finset.univ.image w
    have hcard4 : C.card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hnt : (C : Set (Fin 11 → ZMod 2)).Nontrivial :=
      Finset.one_lt_card.mp (by omega)
    refine ⟨C, hcard4, (le_bSymbolMinDist_iff hnt).mpr fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, -, rfl⟩
    exact hsep i j (fun h ↦ hxy (congrArg w h))
  exact ⟨hforms, ⟨hfull_eq, htrunc_eq, bSymbolLPBound_witness_two_two_eleven_ten.2⟩,
    ⟨bSymbolBallVolume_two_two_eleven_four, hfloor⟩,
    ⟨maxBSymbolCodeCard_two_two_eleven_ten_eq_four, hwitness⟩⟩

end WorkedExample

end Papers.arxiv_2504_10088

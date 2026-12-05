module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2510_22355.Examples.ProductAndLocalizationSpectra

import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Construction and Prime Spectra of the Tree Local Rings $R_{[n]}$

This module formalizes the tree local ring construction $R_{[n]}$ and its prime spectrum, Krull
dimension, poset tree structure, and Zariski lower separation properties from Section 3 of
J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`,
under standard Lean axioms:

- For any field `F` and `n : ℕ`, the localization `TreeLocalRing F n` of
  `F[x₁, ..., x_n] / (x_i x_j | i ≠ j)` at `(x₁, ..., x_n)` has exact prime spectrum consisting of
  `n` pairwise incomparable minimal primes `treeMinPrime F n i` strictly below the closed point
  `treeClosedPoint F n` (`Nat.card = n + 1`, `ringKrullDim = 1` for `1 ≤ n`), forms a poset tree
  $\mathcal{T}_n$ for `1 ≤ n`, and satisfies `TThreeQuarterSpace ∧ ¬ T1Space` for `2 ≤ n` (while
  collapsing to $\mathcal{V}_1$ with `THalfSpace ∧ ¬ TThreeQuarterSpace` for `n = 1`).

## Main declarations

- `Papers.«arxiv-2510.22355».treeIdeal`,
  `Papers.«arxiv-2510.22355».TreePolyQuot`,
  `Papers.«arxiv-2510.22355».treeQuotMk`,
  `Papers.«arxiv-2510.22355».treeMaxIdeal`,
  `Papers.«arxiv-2510.22355».treeQuotientMaxIdealEquiv`,
  `Papers.«arxiv-2510.22355».TreeLocalRing`.
- `Papers.«arxiv-2510.22355».treeMinQuotPrime`,
  `Papers.«arxiv-2510.22355».treeQuotientMinPrimeEquiv`,
  `Papers.«arxiv-2510.22355».treeMinPrime`,
  `Papers.«arxiv-2510.22355».treeClosedPoint`.
- `Papers.«arxiv-2510.22355».TreeLocalRing.minPrime_injective`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.minPrime_lt_closedPoint`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.not_minPrime_le`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.primeSpectrum_eq`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.natCard_primeSpectrum`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.isTreePoset_univ`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.ringKrullDim_eq_one`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.tThreeQuarterSpace_and_not_t1Space`,
  `Papers.«arxiv-2510.22355».TreeLocalRing.tHalfSpace_and_not_tThreeQuarterSpace_one`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 2173--2195, 2262--2265):
  - Punto `\label{Rn}` (lines 2173--2195, 2262--2265): `treeIdeal`, `TreePolyQuot`,
    `treeMaxIdeal`, `TreeLocalRing`, `treeMinQuotPrime`, `treeMinPrime`, `treeClosedPoint`,
    `TreeLocalRing.primeSpectrum_eq`, `TreeLocalRing.natCard_primeSpectrum`,
    `TreeLocalRing.isTreePoset_univ`, `TreeLocalRing.ringKrullDim_eq_one`,
    `TreeLocalRing.tThreeQuarterSpace_and_not_t1Space`,
    `TreeLocalRing.tHalfSpace_and_not_tThreeQuarterSpace_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Topology TopologicalSpace

section TreeLocalRingSection

/-- The ideal `(x_i x_j | i ≠ j)` in `F[x₁, ..., x_n]`. -/
noncomputable def treeIdeal (F : Type*) [CommRing F] (n : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span {MvPolynomial.X i * MvPolynomial.X j | (i : Fin n) (j : Fin n) (_ : i ≠ j)}

/-- Explicit unfolding of `treeIdeal`. -/
theorem treeIdeal_def (F : Type*) [CommRing F] (n : ℕ) :
    treeIdeal F n =
      Ideal.span {MvPolynomial.X i * MvPolynomial.X j | (i : Fin n) (j : Fin n) (_ : i ≠ j)} := by
  rfl

/-- The affine quotient ring `A_n = F[x₁, ..., x_n] / (x_i x_j | i ≠ j)`. -/
abbrev TreePolyQuot (F : Type*) [CommRing F] (n : ℕ) : Type _ :=
  MvPolynomial (Fin n) F ⧸ treeIdeal F n

/-- The canonical quotient homomorphism `F[x₁, ..., x_n] →+* A_n`. -/
noncomputable abbrev treeQuotMk (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin n) F →+* TreePolyQuot F n :=
  Ideal.Quotient.mk (treeIdeal F n)

/-- The maximal ideal `\mathfrak{m}_n = (\overline{x₁}, ..., \overline{x_n})` in `A_n`. -/
noncomputable def treeMaxIdeal (F : Type*) [CommRing F] (n : ℕ) : Ideal (TreePolyQuot F n) :=
  Ideal.span {treeQuotMk F n (MvPolynomial.X i) | i : Fin n}

/-- Explicit unfolding of `treeMaxIdeal`. -/
theorem treeMaxIdeal_def (F : Type*) [CommRing F] (n : ℕ) :
    treeMaxIdeal F n = Ideal.span {treeQuotMk F n (MvPolynomial.X i) | i : Fin n} := by rfl

private theorem treeIdeal_le_ker_constantCoeff (F : Type*) [CommRing F] (n : ℕ) :
    treeIdeal F n ≤ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) F →+* F) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, j, _, rfl⟩
  simp [RingHom.mem_ker]

private noncomputable def treeConstantCoeffQuot (F : Type*) [CommRing F] (n : ℕ) :
    TreePolyQuot F n →+* F :=
  Ideal.Quotient.lift (treeIdeal F n) MvPolynomial.constantCoeff
    (fun _ hf ↦ RingHom.mem_ker.mp (treeIdeal_le_ker_constantCoeff F n hf))

private lemma treeConstantCoeffQuot_mk (F : Type*) [CommRing F] (n : ℕ)
    (f : MvPolynomial (Fin n) F) :
    treeConstantCoeffQuot F n (treeQuotMk F n f) = MvPolynomial.constantCoeff f := by
  rfl

private theorem comap_treeMaxIdeal (F : Type*) [CommRing F] (n : ℕ) :
    (treeMaxIdeal F n).comap (treeQuotMk F n) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) F →+* F) := by
  have hle_ker : treeMaxIdeal F n ≤ RingHom.ker (treeConstantCoeffQuot F n) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker, treeConstantCoeffQuot_mk]
  refine le_antisymm (fun f hf ↦ hle_ker hf) (fun f hf ↦ ?_)
  have hker : RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) F →+* F) =
      Ideal.span {MvPolynomial.X i | i : Fin n} := by
    refine le_antisymm (fun g hg ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [RingHom.mem_ker] at hg
      rw [g.as_sum]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (MvPolynomial.mem_support_iff.mp hm) hg
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      have hi0 : m i ≠ 0 := by simpa using hi
      have hmon : MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single i 1) (g.coeff m) * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          Finsupp.sub_add_single_one_cancel hi0]
      rw [hmon]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
  have hf_span : f ∈ Ideal.span {MvPolynomial.X i | i : Fin n} := hker ▸ hf
  have hmap := Ideal.mem_map_of_mem (treeQuotMk F n) hf_span
  rw [Ideal.map_span] at hmap
  have himg : (treeQuotMk F n '' {x : MvPolynomial (Fin n) F | ∃ i, MvPolynomial.X i = x}) =
      {y : TreePolyQuot F n | ∃ i, treeQuotMk F n (MvPolynomial.X i) = y} := by ext y; simp
  rw [himg, ← treeMaxIdeal_def] at hmap
  exact hmap

/-- The quotient `TreePolyQuot F n ⧸ treeMaxIdeal F n` is canonically isomorphic to `F`. -/
noncomputable def treeQuotientMaxIdealEquiv (F : Type*) [CommRing F] (n : ℕ) :
    (TreePolyQuot F n ⧸ treeMaxIdeal F n) ≃+* F := by
  have hsurj : Function.Surjective (treeConstantCoeffQuot F n) := fun r ↦
    ⟨treeQuotMk F n (MvPolynomial.C r), by
      rw [treeConstantCoeffQuot_mk, MvPolynomial.constantCoeff_C]⟩
  have hker : RingHom.ker (treeConstantCoeffQuot F n) = treeMaxIdeal F n := by
    ext x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, ← Ideal.mem_comap, comap_treeMaxIdeal, RingHom.mem_ker]
    rfl
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- The ideal `treeMaxIdeal F n` is maximal in `TreePolyQuot F n` for every field `F`. -/
instance isMaximal_treeMaxIdeal (F : Type*) [Field F] (n : ℕ) :
    (treeMaxIdeal F n).IsMaximal := by
  have hsurj : Function.Surjective (MvPolynomial.constantCoeff : MvPolynomial (Fin n) F →+* F) :=
    fun r ↦ ⟨MvPolynomial.C r, by simp⟩
  have hmax_ker :
      (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) F →+* F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  rw [← comap_treeMaxIdeal F n] at hmax_ker
  have hmap : ((treeMaxIdeal F n).comap (treeQuotMk F n)).map (treeQuotMk F n) =
      treeMaxIdeal F n :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  rw [← hmap]
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker, comap_treeMaxIdeal]; exact treeIdeal_le_ker_constantCoeff F n)

/-- The tree local ring `R_{[n]} = (A_n)_{\mathfrak{m}_n}`. -/
abbrev TreeLocalRing (F : Type*) [Field F] (n : ℕ) : Type _ :=
  Localization.AtPrime (treeMaxIdeal F n)

/-- The `i`-th minimal prime ideal `P_i = (\overline{x_j} | j ≠ i)` inside `A_n`. -/
noncomputable def treeMinQuotPrime (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    Ideal (TreePolyQuot F n) :=
  Ideal.span {treeQuotMk F n (MvPolynomial.X j) | (j : Fin n) (_ : j ≠ i)}

/-- Explicit unfolding of `treeMinQuotPrime`. -/
theorem treeMinQuotPrime_def (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    treeMinQuotPrime F n i =
      Ideal.span {treeQuotMk F n (MvPolynomial.X j) | (j : Fin n) (_ : j ≠ i)} := by rfl

private noncomputable def treeQuotProjPoly (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    TreePolyQuot F n →+* Polynomial F :=
  Ideal.Quotient.lift (treeIdeal F n)
    (MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else 0)) <| by
    intro f hf
    refine Submodule.span_induction (fun _ hx ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
    rcases hx with ⟨a, b, hab, rfl⟩
    simp only [map_mul, MvPolynomial.eval₂Hom_X']
    split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · simp
    · simp
    · simp

private lemma treeQuotProjPoly_mk (F : Type*) [CommRing F] (n : ℕ) (i : Fin n)
    (f : MvPolynomial (Fin n) F) :
    treeQuotProjPoly F n i (treeQuotMk F n f) =
      MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else 0) f :=
  rfl

private lemma treeQuotProjPoly_surjective (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    Function.Surjective (treeQuotProjPoly F n i) := fun p ↦ by
  refine Polynomial.induction_on' p ?_ ?_
  · rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy]⟩
  · intro k c
    refine ⟨treeQuotMk F n (MvPolynomial.C c * MvPolynomial.X i ^ k), ?_⟩
    simp [treeQuotProjPoly_mk, Polynomial.C_mul_X_pow_eq_monomial]

private lemma ker_treeQuotProjPoly (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    RingHom.ker (treeQuotProjPoly F n i) = treeMinQuotPrime F n i := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro z hz
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, treeQuotProjPoly_mk] at hz
    let π : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j ↦ if j = i then MvPolynomial.X i else 0)
    have hπ_zero : π f = 0 := by
      let lift1 : Polynomial F →+* MvPolynomial (Fin n) F :=
        Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
      have hleft : lift1.comp
          (MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else 0)) =
          π := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [lift1, π]
        · intro j
          simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X', π]
          split_ifs <;> simp [lift1]
      have hfl := congrArg (fun φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F ↦ φ f) hleft
      dsimp only [RingHom.coe_comp, Function.comp_apply] at hfl
      rw [← hfl, hz, map_zero]
    have hgen : ∀ g : MvPolynomial (Fin n) F,
        g - π g ∈ Ideal.span {MvPolynomial.X j | (j : Fin n) (_ : j ≠ i)} := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | monomial d c =>
        simp only [π, MvPolynomial.eval₂Hom_monomial]
        by_cases hd : ∃ j ∈ d.support, j ≠ i
        · obtain ⟨j, hj, hji⟩ := hd
          have h0 : (d.prod fun s e ↦
              (if s = i then (MvPolynomial.X i : MvPolynomial (Fin n) F) else 0) ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero hj ?_
            simp [hji, zero_pow (Finsupp.mem_support_iff.mp hj)]
          rw [h0, mul_zero, sub_zero]
          have hX : MvPolynomial.X j ∣ MvPolynomial.monomial d c := by
            refine ⟨MvPolynomial.monomial (d - Finsupp.single j 1) c, ?_⟩
            rw [mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
              Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)]
          rcases hX with ⟨q, hq⟩
          rw [hq]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hji, rfl⟩)
        · push Not at hd
          have hprod : (d.prod fun s e ↦
              (if s = i then (MvPolynomial.X i : MvPolynomial (Fin n) F) else 0) ^ e) =
              d.prod fun s e ↦ MvPolynomial.X s ^ e :=
            Finset.prod_congr rfl fun s hs ↦ by simp [hd s hs]
          rw [hprod, ← MvPolynomial.monomial_eq, sub_self]
          exact Ideal.zero_mem _
      | add g₁ g₂ hg₁ hg₂ =>
        rw [map_add, add_sub_add_comm]
        exact Ideal.add_mem _ hg₁ hg₂
    have hf_sub : treeQuotMk F n f = treeQuotMk F n (f - π f) := by rw [hπ_zero, sub_zero]
    rw [hf_sub]
    have hmap := Ideal.mem_map_of_mem (treeQuotMk F n) (hgen f)
    rw [Ideal.map_span] at hmap
    have himg : (treeQuotMk F n ''
          {x : MvPolynomial (Fin n) F | ∃ j : Fin n, ∃ _ : j ≠ i, MvPolynomial.X j = x}) =
        {y : TreePolyQuot F n | ∃ j : Fin n, ∃ _ : j ≠ i, treeQuotMk F n (MvPolynomial.X j) = y} :=
      by ext y; simp
    rwa [himg, ← treeMinQuotPrime_def] at hmap
  · rintro _ ⟨j, hji, rfl⟩
    simp [RingHom.mem_ker, treeQuotProjPoly_mk, hji]

/-- For each `i : Fin n`, `treeMinQuotPrime F n i` is a prime ideal of `TreePolyQuot F n`. -/
instance isPrime_treeMinQuotPrime (F : Type*) [Field F] (n : ℕ) (i : Fin n) :
    (treeMinQuotPrime F n i).IsPrime := by
  rw [← ker_treeQuotProjPoly F n i]
  exact RingHom.ker_isPrime _

/-- `treeMinQuotPrime F n i` is contained in `treeMaxIdeal F n`. -/
theorem treeMinQuotPrime_le_treeMaxIdeal (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    treeMinQuotPrime F n i ≤ treeMaxIdeal F n :=
  Ideal.span_le.mpr fun _ ⟨j, _, hj⟩ ↦ hj ▸ Ideal.subset_span ⟨j, rfl⟩

/-- The quotient `TreePolyQuot F n ⧸ treeMinQuotPrime F n i` is isomorphic to `F[X]`. -/
noncomputable def treeQuotientMinPrimeEquiv (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    (TreePolyQuot F n ⧸ treeMinQuotPrime F n i) ≃+* Polynomial F :=
  (Ideal.quotEquivOfEq (ker_treeQuotProjPoly F n i).symm).trans
    (RingHom.quotientKerEquivOfSurjective (treeQuotProjPoly_surjective F n i))

/-- The `i`-th minimal prime ideal `P_i R_{[n]}` in `PrimeSpectrum (TreeLocalRing F n)`. -/
noncomputable def treeMinPrime (F : Type*) [Field F] (n : ℕ) (i : Fin n) :
    PrimeSpectrum (TreeLocalRing F n) :=
  ⟨(treeMinQuotPrime F n i).map (algebraMap (TreePolyQuot F n) (TreeLocalRing F n)),
    IsLocalization.isPrime_of_isPrime_disjoint (treeMaxIdeal F n).primeCompl _ _
      (isPrime_treeMinQuotPrime F n i)
      (Set.disjoint_left.mpr fun _ hxmem hxP ↦
        hxmem (treeMinQuotPrime_le_treeMaxIdeal F n i hxP))⟩

/-- Underlying ideal of `treeMinPrime F n i`. -/
theorem treeMinPrime_asIdeal (F : Type*) [Field F] (n : ℕ) (i : Fin n) :
    (treeMinPrime F n i).asIdeal =
      (treeMinQuotPrime F n i).map (algebraMap (TreePolyQuot F n) (TreeLocalRing F n)) := by rfl

/-- The unique closed point `\mathfrak{m}_n R_{[n]}` in `PrimeSpectrum (TreeLocalRing F n)`. -/
noncomputable def treeClosedPoint (F : Type*) [Field F] (n : ℕ) :
    PrimeSpectrum (TreeLocalRing F n) :=
  IsLocalRing.closedPoint (TreeLocalRing F n)

/-- Explicit unfolding of `treeClosedPoint`. -/
theorem treeClosedPoint_def (F : Type*) [Field F] (n : ℕ) :
    treeClosedPoint F n = IsLocalRing.closedPoint (TreeLocalRing F n) := by rfl

private lemma treeQuotMk_X_mem_treeMinQuotPrime_iff (F : Type*) [Field F] (n : ℕ) (i j : Fin n) :
    treeQuotMk F n (MvPolynomial.X j) ∈ treeMinQuotPrime F n i ↔ j ≠ i := by
  rw [← ker_treeQuotProjPoly F n i, RingHom.mem_ker, treeQuotProjPoly_mk, MvPolynomial.eval₂Hom_X']
  split_ifs with h
  · simp [h, Polynomial.X_ne_zero]
  · simp [h]

private lemma treeQuotMk_X_notMem_treeMinQuotPrime (F : Type*) [Field F] (n : ℕ) (i : Fin n) :
    treeQuotMk F n (MvPolynomial.X i) ∉ treeMinQuotPrime F n i := by
  rw [treeQuotMk_X_mem_treeMinQuotPrime_iff]
  exact not_not.mpr rfl

namespace TreeLocalRing

/-- Distinct indices `i ≠ j` yield distinct minimal primes in
`PrimeSpectrum (TreeLocalRing F n)`. -/
theorem minPrime_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (treeMinPrime F n) := by
  intro i j hij
  by_contra hne
  have hmem : treeQuotMk F n (MvPolynomial.X i) ∈ treeMinQuotPrime F n j :=
    (treeQuotMk_X_mem_treeMinQuotPrime_iff F n j i).mpr hne
  have hmap : algebraMap (TreePolyQuot F n) (TreeLocalRing F n) (treeQuotMk F n (MvPolynomial.X i))
      ∈ (treeMinPrime F n j).asIdeal :=
    Ideal.mem_map_of_mem _ hmem
  rw [← hij] at hmap
  have hunder : (treeMinPrime F n i).asIdeal.under (TreePolyQuot F n) = treeMinQuotPrime F n i :=
    IsLocalization.under_map_of_isPrime_disjoint (treeMaxIdeal F n).primeCompl _
      (isPrime_treeMinQuotPrime F n i)
      (Set.disjoint_left.mpr fun _ hxmem hxP ↦
        hxmem (treeMinQuotPrime_le_treeMaxIdeal F n i hxP))
  exact treeQuotMk_X_notMem_treeMinQuotPrime F n i (hunder ▸ hmap)

/-- For every `i : Fin n`, `treeMinPrime F n i` is strictly below `treeClosedPoint F n`. -/
theorem minPrime_lt_closedPoint (F : Type*) [Field F] (n : ℕ) (i : Fin n) :
    treeMinPrime F n i < treeClosedPoint F n := by
  have hle : treeMinPrime F n i ≤ treeClosedPoint F n := by
    rw [treeClosedPoint_def]
    exact IsLocalRing.le_maximalIdeal (treeMinPrime F n i).isPrime.ne_top
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 : algebraMap (TreePolyQuot F n) (TreeLocalRing F n) (treeQuotMk F n (MvPolynomial.X i)) ∈
      (treeClosedPoint F n).asIdeal := by
    rw [treeClosedPoint_def, IsLocalRing.closedPoint]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (TreeLocalRing F n)
      (treeMaxIdeal F n) _).mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [← heq] at h1
  have hunder : (treeMinPrime F n i).asIdeal.under (TreePolyQuot F n) = treeMinQuotPrime F n i :=
    IsLocalization.under_map_of_isPrime_disjoint (treeMaxIdeal F n).primeCompl _
      (isPrime_treeMinQuotPrime F n i)
      (Set.disjoint_left.mpr fun _ hxmem hxP ↦
        hxmem (treeMinQuotPrime_le_treeMaxIdeal F n i hxP))
  exact treeQuotMk_X_notMem_treeMinQuotPrime F n i (hunder ▸ h1)

/-- Distinct minimal primes `treeMinPrime F n i` and `treeMinPrime F n j` (`i ≠ j`) are
incomparable. -/
theorem not_minPrime_le (F : Type*) [Field F] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ treeMinPrime F n i ≤ treeMinPrime F n j := by
  intro hle
  have hmem : treeQuotMk F n (MvPolynomial.X j) ∈ treeMinQuotPrime F n i :=
    (treeQuotMk_X_mem_treeMinQuotPrime_iff F n i j).mpr hij.symm
  have hmap : algebraMap (TreePolyQuot F n) (TreeLocalRing F n) (treeQuotMk F n (MvPolynomial.X j))
      ∈ (treeMinPrime F n j).asIdeal :=
    hle (Ideal.mem_map_of_mem _ hmem)
  have hunder : (treeMinPrime F n j).asIdeal.under (TreePolyQuot F n) = treeMinQuotPrime F n j :=
    IsLocalization.under_map_of_isPrime_disjoint (treeMaxIdeal F n).primeCompl _
      (isPrime_treeMinQuotPrime F n j)
      (Set.disjoint_left.mpr fun _ hxmem hxP ↦
        hxmem (treeMinQuotPrime_le_treeMaxIdeal F n j hxP))
  exact treeQuotMk_X_notMem_treeMinQuotPrime F n j (hunder ▸ hmap)

/-- Complete classification of `PrimeSpectrum (TreeLocalRing F n)`: every prime ideal is either the
closed point `\mathfrak{m}_n R_{[n]}` or one of the `n` minimal primes `P_i R_{[n]}`. -/
theorem primeSpectrum_eq (F : Type*) [Field F] (n : ℕ) (p : PrimeSpectrum (TreeLocalRing F n)) :
    p = treeClosedPoint F n ∨ ∃ i : Fin n, p = treeMinPrime F n i := by
  let q : Ideal (TreePolyQuot F n) := p.asIdeal.under (TreePolyQuot F n)
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hq_le : q ≤ treeMaxIdeal F n :=
    (IsLocalization.AtPrime.orderIsoOfPrime (TreeLocalRing F n) (treeMaxIdeal F n)
      ⟨p.asIdeal, p.isPrime⟩).2.2
  have hmap_under : q.map (algebraMap (TreePolyQuot F n) (TreeLocalRing F n)) = p.asIdeal :=
    IsLocalization.map_under (treeMaxIdeal F n).primeCompl _ p.asIdeal
  by_cases hnot : ∃ i : Fin n, treeQuotMk F n (MvPolynomial.X i) ∉ q
  · obtain ⟨i, hi⟩ := hnot
    have hPi_le : treeMinQuotPrime F n i ≤ q := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hji, rfl⟩
      have hmul : treeQuotMk F n (MvPolynomial.X j) * treeQuotMk F n (MvPolynomial.X i) = 0 := by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨j, i, hji, rfl⟩
      exact (hq.mem_or_mem (hmul ▸ q.zero_mem)).resolve_right hi
    let Q := q.map (Ideal.Quotient.mk (treeMinQuotPrime F n i))
    have hQ_prime : Q.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker])
    let Qp := Q.map (treeQuotientMinPrimeEquiv F n i).toRingHom
    have hQp_prime : Qp.IsPrime :=
      Ideal.map_isPrime_of_surjective (treeQuotientMinPrimeEquiv F n i).surjective (by simp)
    rcases (Ideal.isPrime_iff_of_isPrincipalIdealRing_of_noZeroDivisors
        (α := Polynomial F)).mp hQp_prime with hQp_bot | ⟨f, hf_prime, hQp_span⟩
    · have hQ_bot : Q = ⊥ :=
        (Ideal.map_eq_bot_iff_of_injective (treeQuotientMinPrimeEquiv F n i).injective).mp hQp_bot
      have hq_eq : q = treeMinQuotPrime F n i := by
        have hcom := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (treeMinQuotPrime F n i))
          Ideal.Quotient.mk_surjective q
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPi_le] at hcom
        rw [← hcom, show q.map (Ideal.Quotient.mk (treeMinQuotPrime F n i)) = Q from rfl, hQ_bot,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact Or.inr ⟨i, PrimeSpectrum.ext (by rw [← hmap_under, hq_eq]; rfl)⟩
    · have hcomp_eq : (treeQuotientMinPrimeEquiv F n i).toRingHom.comp
          (Ideal.Quotient.mk (treeMinQuotPrime F n i)) = treeQuotProjPoly F n i := by
        apply RingHom.ext
        intro x
        change (RingHom.quotientKerEquivOfSurjective (treeQuotProjPoly_surjective F n i))
            (Ideal.quotEquivOfEq (ker_treeQuotProjPoly F n i).symm
              (Ideal.Quotient.mk (treeMinQuotPrime F n i) x)) =
          treeQuotProjPoly F n i x
        rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
      have hm_max : (treeMaxIdeal F n).map (treeQuotProjPoly F n i) =
          Ideal.span {(Polynomial.X : Polynomial F)} := by
        rw [treeMaxIdeal_def, Ideal.map_span]
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          rw [treeQuotProjPoly_mk, MvPolynomial.eval₂Hom_X']
          split_ifs
          · exact Ideal.subset_span (Set.mem_singleton _)
          · exact Ideal.zero_mem _
        · rintro _ rfl
          exact Ideal.subset_span ⟨_, ⟨i, rfl⟩, by simp [treeQuotProjPoly_mk]⟩
      have hle_X : Qp ≤ Ideal.span {(Polynomial.X : Polynomial F)} := by
        have h := Ideal.map_mono (f := treeQuotProjPoly F n i) hq_le
        rw [hm_max] at h
        have hQp_eq : Qp = q.map (treeQuotProjPoly F n i) := by
          rw [← hcomp_eq, ← Ideal.map_map]
        rwa [hQp_eq]
      have hX_isMax : (Ideal.span {(Polynomial.X : Polynomial F)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
      have hf_isMax : Qp.IsMaximal := by
        rw [hQp_span]
        exact PrincipalIdealRing.isMaximal_of_irreducible hf_prime.irreducible
      have hQp_eq_X : Qp = Ideal.span {(Polynomial.X : Polynomial F)} :=
        hf_isMax.eq_of_le hX_isMax.ne_top hle_X
      have hcom_mem : treeQuotMk F n (MvPolynomial.X i) ∈
          Ideal.comap (treeQuotProjPoly F n i) Qp := by
        rw [Ideal.mem_comap, hQp_eq_X]
        simp [treeQuotProjPoly_mk]
      have hcom_q : Ideal.comap (treeQuotProjPoly F n i) Qp = q := by
        rw [← hcomp_eq, ← Ideal.comap_comap]
        have h1 : Qp.comap (treeQuotientMinPrimeEquiv F n i).toRingHom = Q := by
          have hc := Ideal.comap_map_of_surjective (treeQuotientMinPrimeEquiv F n i).toRingHom
            (treeQuotientMinPrimeEquiv F n i).surjective Q
          rwa [← RingHom.ker_eq_comap_bot, RingEquiv.toRingHom_eq_coe, RingHom.ker_coe_equiv,
            sup_bot_eq] at hc
        rw [h1]
        have h2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (treeMinQuotPrime F n i))
          Ideal.Quotient.mk_surjective q
        rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPi_le] at h2
      exact absurd (hcom_q ▸ hcom_mem) hi
  · push Not at hnot
    have hmax_le : treeMaxIdeal F n ≤ q := Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hnot i
    have hq_eq : q = treeMaxIdeal F n := le_antisymm hq_le hmax_le
    refine Or.inl (PrimeSpectrum.ext ?_)
    rw [← hmap_under, hq_eq, Localization.AtPrime.map_eq_maximalIdeal]
    rfl

/-- `PrimeSpectrum (TreeLocalRing F n)` has exact cardinality `n + 1`. -/
theorem natCard_primeSpectrum (F : Type*) [Field F] (n : ℕ) :
    Nat.card (PrimeSpectrum (TreeLocalRing F n)) = n + 1 := by
  let f : Option (Fin n) → PrimeSpectrum (TreeLocalRing F n)
    | none => treeClosedPoint F n
    | some i => treeMinPrime F n i
  have hinj : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (minPrime_lt_closedPoint F n j).ne
    · exact absurd h (minPrime_lt_closedPoint F n i).ne
    · exact congrArg some (minPrime_injective F n h)
  have hsurj : Function.Surjective f := fun p ↦ by
    rcases primeSpectrum_eq F n p with rfl | ⟨i, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm]
  simp

/-- `PrimeSpectrum (TreeLocalRing F n)` is finite for every field `F` and `n : ℕ`. -/
instance instFinitePrimeSpectrum (F : Type*) [Field F] (n : ℕ) :
    Finite (PrimeSpectrum (TreeLocalRing F n)) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_primeSpectrum]; omega)

/-- For `1 ≤ n`, `Set.univ : Set (PrimeSpectrum (TreeLocalRing F n))` forms a poset tree
$\mathcal{T}_n$. -/
theorem isTreePoset_univ (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    IsTreePoset n (Set.univ : Set (PrimeSpectrum (TreeLocalRing F n))) := by
  rw [isTreePoset_iff]
  let f : Fin n → {x : PrimeSpectrum (TreeLocalRing F n) // x ∈ Set.univ ∧ x ≠ treeClosedPoint F n}
      := fun i ↦ ⟨treeMinPrime F n i, trivial, (minPrime_lt_closedPoint F n i).ne⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ minPrime_injective F n (congrArg Subtype.val hij), fun ⟨p, _, hne⟩ ↦ ?_⟩
    rcases primeSpectrum_eq F n p with rfl | ⟨i, rfl⟩
    · exact absurd rfl hne
    · exact ⟨i, rfl⟩
  refine ⟨hn, treeClosedPoint F n, trivial,
    fun p _ ↦ by rw [treeClosedPoint_def]; exact IsLocalRing.le_maximalIdeal p.isPrime.ne_top,
    ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_fin]
  · intro x _ hxm y _ hym hxy
    rcases (primeSpectrum_eq F n x).resolve_left hxm with ⟨i, rfl⟩
    rcases (primeSpectrum_eq F n y).resolve_left hym with ⟨j, rfl⟩
    by_cases hij : i = j
    · exact congrArg (treeMinPrime F n) hij
    · exact absurd hxy (not_minPrime_le F hij)

/-- For `1 ≤ n`, `TreeLocalRing F n` has Krull dimension `1`. -/
theorem ringKrullDim_eq_one (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    ringKrullDim (TreeLocalRing F n) = 1 := by
  have hle : ringKrullDim (TreeLocalRing F n) ≤ 1 := by
    rw [ringKrullDim, Order.krullDim_le_one_iff]
    intro p
    rcases primeSpectrum_eq F n p with rfl | ⟨i, rfl⟩
    · refine Or.inr fun q _ ↦ ?_
      rw [treeClosedPoint_def]
      exact IsLocalRing.le_maximalIdeal q.isPrime.ne_top
    · refine Or.inl fun q hqp ↦ ?_
      rcases primeSpectrum_eq F n q with rfl | ⟨j, rfl⟩
      · exact absurd hqp (minPrime_lt_closedPoint F n i).not_ge
      · by_cases hij : j = i
        · subst hij; exact le_rfl
        · exact absurd hqp (not_minPrime_le F hij)
  have hge : (1 : WithBot ℕ∞) ≤ ringKrullDim (TreeLocalRing F n) := by
    rw [ringKrullDim, Order.one_le_krullDim_iff]
    let i₀ : Fin n := ⟨0, by omega⟩
    exact ⟨treeMinPrime F n i₀, treeClosedPoint F n, minPrime_lt_closedPoint F n i₀⟩
  exact le_antisymm hle hge

/-- For `2 ≤ n`, `PrimeSpectrum (TreeLocalRing F n)` is $T_{\frac{3}{4}}$ and not $T_1$. -/
theorem tThreeQuarterSpace_and_not_t1Space (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    TThreeQuarterSpace (PrimeSpectrum (TreeLocalRing F n)) ∧
      ¬ T1Space (PrimeSpectrum (TreeLocalRing F n)) := by
  obtain ⟨ht34, _, hnot1⟩ := tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_isTreePoset hn
    (isTreePoset_univ F (by omega))
  exact ⟨ht34, hnot1⟩

/-- Boundary case `n = 1`: `PrimeSpectrum (TreeLocalRing F 1)` is a 2-element chain
$\mathcal{T}_1 = \mathcal{C}_2 = \mathcal{V}_1$, hence $T_{\frac{1}{2}}$ and not
$T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace_one (F : Type*) [Field F] :
    IsDualTreePoset 1 (Set.univ : Set (PrimeSpectrum (TreeLocalRing F 1))) ∧
      THalfSpace (PrimeSpectrum (TreeLocalRing F 1)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (TreeLocalRing F 1)) := by
  have hdual : IsDualTreePoset 1 (Set.univ : Set (PrimeSpectrum (TreeLocalRing F 1))) :=
    isTreePoset_one_iff_isDualTreePoset_one.mp (isTreePoset_univ F le_rfl)
  obtain ⟨_, hhalf, hnot34⟩ :=
    tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_isDualTreePoset hdual
  exact ⟨hdual, hhalf, hnot34⟩

end TreeLocalRing

end TreeLocalRingSection

end Papers.arxiv_2510_22355

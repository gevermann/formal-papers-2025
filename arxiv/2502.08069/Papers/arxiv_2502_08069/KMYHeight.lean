module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CohenMacaulay.Equidimensional
public import Papers.arxiv_2502_08069.KMYDecomposition

import Mathlib.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.MvPolynomial.Initial.Degeneration

/-!
# Height and Equidimensionality under Weight Degeneration and KMY Decomposition

This module formalizes Theorem 1.2 (`\label{theorem: new KR 2.8}`) of
`RevisedManuscript.tex` (`arXiv:2502.08069v2`), inside
`namespace Papers.«arxiv-2502.08069»`, establishing the invariance of equidimensionality and Krull
dimension under flat weight degeneration and the height and equidimensionality properties of
nondegenerate Knutson–Miller–Yong decompositions:

1. **Height–dimension identity and variable-inclusion height invariance**:
   `height_add_ringKrullDim_quotient_mvPolynomial` and `height_map_rename_subtype_ne`.
2. **Flat weight degeneration**:
   `isEquidimensional_quotient_weightInitialIdeal` proves that if `I ≠ ⊤` and `K[σ] ⧸ I` is
   equidimensional, then `K[σ] ⧸ I.weightInitialIdeal w` is equidimensional of the same Krull
   dimension, by comparing the generic fibre (`t ≠ 0`) of the Rees family `I.weightReesIdeal w` via
   Laurent polynomials with the special fibre (`t = 0`) via Krull's principal ideal theorem.
3. **KMY height and equidimensionality (`nondegenerateKMY_height_and_equidimensional`) and
   witness**:
   For equidimensional `K[σ] ⧸ I` and a nondegenerate KMY decomposition at `y`,
   `height (kmyCIdeal y I) = height I = height (kmyNIdeal y I) + 1` and
   `K[σ] ⧸ kmyCIdeal y I` is equidimensional, illustrated on the 4-cycle toric ideal
   `I_C4 = ⟨X 0 * X 2 - X 1 * X 3⟩` (`nondegenerateKMY_c4_witness`).

## Main declarations

* `height_add_ringKrullDim_quotient_mvPolynomial`.
* `height_map_rename_subtype_ne`.
* `isEquidimensional_quotient_weightInitialIdeal`.
* `nondegenerateKMY_height_and_equidimensional`, `height_kmyCIdeal_eq`,
  `height_eq_height_kmyNIdeal_add_one`, `isEquidimensional_quotient_kmyCIdeal`.
* `nondegenerateKMY_c4_witness`.

## Source correspondence

Corresponds to `RevisedManuscript.tex` (`arXiv:2502.08069v2`):
* Theorem 1.2 (`\label{theorem: new KR 2.8}`): `isEquidimensional_quotient_weightInitialIdeal`,
  `height_kmyCIdeal_eq`, `height_eq_height_kmyNIdeal_add_one`,
  `isEquidimensional_quotient_kmyCIdeal`, `nondegenerateKMY_height_and_equidimensional`,
  `nondegenerateKMY_c4_witness`.
-/

public section

namespace Papers.arxiv_2502_08069

open MvPolynomial Ideal
open scoped MonomialOrder Polynomial

/-! ### Height–dimension identity and variable-inclusion height invariance -/

section HeightAndEquidimensionality

private lemma eq_of_height_add_dim_eq {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} {d₁ d₂ n₁ n₂ : ℕ}
    (h₁ : (I.height : WithBot ℕ∞) + d₁ = n₁)
    (h₂ : (J.height : WithBot ℕ∞) + d₂ = n₂)
    (h : n₁ + d₂ = n₂ + d₁) : I.height = J.height := by
  cases ha : I.height using ENat.recTopCoe with
  | top =>
    rw [ha] at h₁
    change ((⊤ + (d₁ : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((n₁ : ℕ∞) : WithBot ℕ∞) at h₁
    exact absurd (WithBot.coe_injective h₁) (by simp)
  | coe a =>
    cases hb : J.height using ENat.recTopCoe with
    | top =>
      rw [hb] at h₂
      change ((⊤ + (d₂ : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((n₂ : ℕ∞) : WithBot ℕ∞) at h₂
      exact absurd (WithBot.coe_injective h₂) (by simp)
    | coe b =>
      rw [ha] at h₁; rw [hb] at h₂
      have h₁' : a + d₁ = n₁ := by exact_mod_cast h₁
      have h₂' : b + d₂ = n₂ := by exact_mod_cast h₂
      congr 1; omega

private lemma eq_add_one_of_height_add_dim_eq {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} {d n : ℕ}
    (h₁ : (I.height : WithBot ℕ∞) + d = (n + 1 : ℕ))
    (h₂ : (J.height : WithBot ℕ∞) + d = n) : I.height = J.height + 1 := by
  cases ha : I.height using ENat.recTopCoe with
  | top =>
    rw [ha] at h₁
    change ((⊤ + (d : ℕ∞) : ℕ∞) : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) at h₁
    have htop := WithBot.coe_injective h₁
    rw [top_add] at htop
    exact absurd htop (ENat.top_ne_natCast _)
  | coe a =>
    cases hb : J.height using ENat.recTopCoe with
    | top =>
      rw [hb] at h₂
      change ((⊤ + (d : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) at h₂
      exact absurd (WithBot.coe_injective h₂) (by simp)
    | coe b =>
      rw [ha] at h₁; rw [hb] at h₂
      have h₁' : a + d = n + 1 := by exact_mod_cast h₁
      have h₂' : b + d = n := by exact_mod_cast h₂
      exact_mod_cast (by omega : a = b + 1)

private lemma exists_nat_ringKrullDim_of_finiteType (K A : Type*) [Field K] [CommRing A]
    [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) := by
  have := TauCeti.finiteRingKrullDim_of_finiteType K A
  have hbot := ringKrullDim_ne_bot (R := A)
  have htop := ringKrullDim_ne_top (R := A)
  lift ringKrullDim A to ℕ∞ using hbot with d₀
  lift d₀ to ℕ using by simpa using htop
  exact ⟨d₀, rfl⟩

private noncomputable def optionSubtypeNeEquiv {σ : Type*} (y : σ) :
    Option {i : σ // i ≠ y} ≃ σ where
  toFun := Option.elim' y Subtype.val
  invFun i := by classical exact if h : i = y then none else some ⟨i, h⟩
  left_inv x := by cases x with | none => simp | some a => simp [a.2]
  right_inv i := by classical by_cases h : i = y <;> simp [h]

private lemma natCard_eq_subtype_ne_add_one {σ : Type*} [Finite σ] (y : σ) :
    Nat.card σ = Nat.card {i : σ // i ≠ y} + 1 := by
  rw [← Nat.card_congr (optionSubtypeNeEquiv y), Finite.card_option]

private lemma comap_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : (I.map e.toRingHom).comap e.toRingHom = I := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma map_quotientMk_mem_minimalPrimes {R : Type*} [CommRing R] {I P : Ideal R}
    (hP : P ∈ I.minimalPrimes) : P.map (Ideal.Quotient.mk I) ∈ minimalPrimes (R ⧸ I) := by
  have hm := Ideal.minimalPrimes_map_of_surjective (Ideal.Quotient.mk_surjective (I := I)) I
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  rw [hker, sup_idem] at hm
  have hbot : Ideal.map (Ideal.Quotient.mk I) I = ⊥ := by
    ext x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; simp
  change P.map (Ideal.Quotient.mk I) ∈ (⊥ : Ideal (R ⧸ I)).minimalPrimes
  rw [← hbot, hm]
  exact ⟨P, hP, rfl⟩

private lemma eq_map_C_of_mem_minimalPrimes_map_C {R : Type*} [CommRing R] {I : Ideal R}
    {P : Ideal R[X]} (hP : P ∈ (I.map Polynomial.C).minimalPrimes) :
    ∃ p ∈ I.minimalPrimes, P = p.map Polynomial.C := by
  have hP_prime : P.IsPrime := hP.isPrime
  obtain ⟨p, hp_min, hp_le⟩ :=
    Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.mp hP.le)
  have hp_prime : p.IsPrime := hp_min.isPrime
  have hpC_prime : (p.map Polynomial.C).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (Ideal.isDomain_map_C_quotient hp_prime)
  exact ⟨p, hp_min, le_antisymm (hP.2 ⟨hpC_prime, Ideal.map_mono hp_min.le⟩
    ((Ideal.map_mono hp_le).trans Ideal.map_comap_le))
    ((Ideal.map_mono hp_le).trans Ideal.map_comap_le)⟩

/-- Over a field `K` and finite variable set `σ`, every proper ideal `J` of `MvPolynomial σ K`
satisfies `J.height + ringKrullDim (MvPolynomial σ K ⧸ J) = Nat.card σ`. -/
theorem height_add_ringKrullDim_quotient_mvPolynomial {σ K : Type*} [Field K] [Finite σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : J ≠ ⊤) :
    (J.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ K ⧸ J) = Nat.card σ := by
  classical
  let R := MvPolynomial σ K
  have hR_irr : IrreducibleSpace (PrimeSpectrum R) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
  have hdimR : ringKrullDim R = (Nat.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]
  have hmin_fin : J.minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact (minimalPrimes.finite_of_isNoetherianRing (R ⧸ J)).image _
  let s : Finset (Ideal R) := hmin_fin.toFinset
  obtain ⟨P₀, hP₀⟩ := Ideal.nonempty_minimalPrimes hJ
  have hs_ne : s.Nonempty := ⟨P₀, hmin_fin.mem_toFinset.2 hP₀⟩
  let deg : Ideal R → ℕ := fun P ↦ (Algebra.trdeg K (R ⧸ P)).toNat
  have hP_dim : ∀ P ∈ J.minimalPrimes, ringKrullDim (R ⧸ P) = (deg P : WithBot ℕ∞) ∧
      P.height = ((Nat.card σ - deg P : ℕ) : ℕ∞) ∧ deg P ≤ Nat.card σ := by
    intro P hP
    have : P.IsPrime := hP.isPrime
    have : IsDomain (R ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr inferInstance
    have hd : ringKrullDim (R ⧸ P) = (deg P : WithBot ℕ∞) :=
      TauCeti.ringKrullDim_eq_toNat_trdeg K (R ⧸ P)
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
    rw [hd, hdimR] at hsum
    cases hPht : P.height using ENat.recTopCoe with
    | top =>
      rw [hPht] at hsum
      change ((⊤ + (deg P : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((Nat.card σ : ℕ∞) : WithBot ℕ∞) at hsum
      exact absurd (WithBot.coe_injective hsum) (by simp)
    | coe m =>
      rw [hPht] at hsum
      have hmn : m + deg P = Nat.card σ := by exact_mod_cast hsum
      exact ⟨hd, by rw [show m = Nat.card σ - deg P by omega], by omega⟩
  have hdim_J : ringKrullDim (R ⧸ J) = ((s.sup deg : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [ringKrullDim_quotient, Order.krullDim]
      refine iSup_le fun l ↦ ?_
      obtain ⟨P, hP, hPl⟩ := Ideal.exists_minimalPrimes_le
        ((PrimeSpectrum.mem_zeroLocus _ _).1 (l 0).2)
      let l' : LTSeries (PrimeSpectrum.zeroLocus (P : Set R)) :=
        .mk l.length (fun k ↦ ⟨(l k).1, (PrimeSpectrum.mem_zeroLocus _ _).2
          (hPl.trans (l.monotone (Fin.zero_le k)))⟩)
          fun _ _ hlt ↦ Subtype.mk_lt_mk.mpr (l.strictMono hlt)
      have h1 : (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
        rw [ringKrullDim_quotient]; exact Order.LTSeries.length_le_krullDim l'
      rw [(hP_dim P hP).1] at h1
      exact h1.trans (by exact_mod_cast Finset.le_sup (f := deg) (hmin_fin.mem_toFinset.2 hP))
    · obtain ⟨P₁, hP₁s, hP₁_sup⟩ := Finset.exists_mem_eq_sup s hs_ne deg
      have hP₁ := hmin_fin.mem_toFinset.1 hP₁s
      rw [hP₁_sup, ← (hP_dim P₁ hP₁).1]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP₁.le)
  have hht_J : J.height = ((Nat.card σ - s.sup deg : ℕ) : ℕ∞) := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_antisymm ?_ (le_iInf₂ fun P hP ↦ ?_)
    · obtain ⟨P₁, hP₁s, hP₁_sup⟩ := Finset.exists_mem_eq_sup s hs_ne deg
      have hP₁ := hmin_fin.mem_toFinset.1 hP₁s
      refine iInf₂_le_of_le P₁ hP₁ ?_
      rw [(hP_dim P₁ hP₁).2.1, hP₁_sup]
    · rw [(hP_dim P hP).2.1]
      exact_mod_cast Nat.sub_le_sub_left
        (Finset.le_sup (f := deg) (hmin_fin.mem_toFinset.2 hP)) (Nat.card σ)
  obtain ⟨P₁, hP₁s, hP₁_sup⟩ := Finset.exists_mem_eq_sup s hs_ne deg
  have hM_le : s.sup deg ≤ Nat.card σ := by
    rw [hP₁_sup]; exact (hP_dim P₁ (hmin_fin.mem_toFinset.1 hP₁s)).2.2
  rw [hdim_J, hht_J]; norm_cast; omega

private noncomputable def mvPolySplitEquiv (K : Type*) [Field K] {σ : Type*} (y : σ) :
    (MvPolynomial {i : σ // i ≠ y} K)[X] ≃ₐ[K] MvPolynomial σ K :=
  (MvPolynomial.optionEquivLeft K {i : σ // i ≠ y}).symm.trans
    (MvPolynomial.renameEquiv K (optionSubtypeNeEquiv y))

private lemma mvPolySplitEquiv_C {K : Type*} [Field K] {σ : Type*} (y : σ)
    (p : MvPolynomial {i : σ // i ≠ y} K) :
    mvPolySplitEquiv K y (Polynomial.C p) = rename Subtype.val p := by
  let f : MvPolynomial {i : σ // i ≠ y} K →ₐ[K] MvPolynomial σ K :=
    { toRingHom := (mvPolySplitEquiv K y).toRingHom.comp Polynomial.C
      commutes' := fun r ↦ by
        change mvPolySplitEquiv K y (Polynomial.C (C r)) = C r
        simp [mvPolySplitEquiv] }
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := f) (g := rename Subtype.val) fun i ↦ by
    change mvPolySplitEquiv K y (Polynomial.C (X i)) = rename Subtype.val (X i)
    simp [mvPolySplitEquiv]; rfl) p

private lemma mvPolySplitEquiv_X {K : Type*} [Field K] {σ : Type*} (y : σ) :
    mvPolySplitEquiv K y Polynomial.X = X y := by
  simp only [mvPolySplitEquiv, AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_symm_X]
  change rename _ (X none) = X y; rw [rename_X]; rfl

/-- Extending an ideal along `rename Subtype.val : MvPolynomial {i // i ≠ y} K → MvPolynomial σ K`
preserves its height. -/
theorem height_map_rename_subtype_ne {σ K : Type*} [Field K] [Finite σ] (y : σ)
    (J : Ideal (MvPolynomial {i : σ // i ≠ y} K)) :
    (J.map (rename (Subtype.val : {i : σ // i ≠ y} → σ)).toRingHom).height = J.height := by
  classical
  by_cases hJ : J = ⊤
  · subst hJ; rw [Ideal.map_top, Ideal.height_top, Ideal.height_top]
  let e : {i : σ // i ≠ y} → σ := Subtype.val
  let Ψ := mvPolySplitEquiv K y
  have hcomp : Ψ.toRingHom.comp Polynomial.C = (rename e).toRingHom :=
    RingHom.ext fun p ↦ mvPolySplitEquiv_C y p
  have hmap_eq : (J.map Polynomial.C).map Ψ.toRingHom = J.map (rename e).toRingHom := by
    rw [Ideal.map_map, hcomp]
  have hne_top : J.map (rename e).toRingHom ≠ ⊤ := fun htop ↦ by
    rw [← hmap_eq] at htop
    have h1_top : (1 : MvPolynomial σ K) ∈ (J.map Polynomial.C).map Ψ.toRingHom := htop ▸ trivial
    have h1_C : (1 : (MvPolynomial {i : σ // i ≠ y} K)[X]) ∈ J.map Polynomial.C := by
      have h1_comap : (1 : (MvPolynomial {i : σ // i ≠ y} K)[X]) ∈
          ((J.map Polynomial.C).map Ψ.toRingHom).comap Ψ.toRingHom := by
        rw [Ideal.mem_comap, map_one]; exact h1_top
      rwa [comap_map_ringEquiv Ψ.toRingEquiv] at h1_comap
    rw [← Polynomial.C_1, Ideal.mem_map_C_iff] at h1_C
    exact hJ ((Ideal.eq_top_iff_one J).mpr (by simpa using h1_C 0))
  let e_quot : (MvPolynomial σ K ⧸ J.map (rename e).toRingHom) ≃+*
      (MvPolynomial {i : σ // i ≠ y} K ⧸ J)[X] :=
    (Ideal.quotEquivOfEq hmap_eq.symm).trans
      ((Ideal.quotientEquiv (J.map Polynomial.C) ((J.map Polynomial.C).map Ψ.toRingHom)
        Ψ.toRingEquiv rfl).symm.trans
        (Ideal.polynomialQuotientEquivQuotientPolynomial J).symm)
  have hdim_eq : ringKrullDim (MvPolynomial σ K ⧸ J.map (rename e).toRingHom) =
      ringKrullDim (MvPolynomial {i : σ // i ≠ y} K ⧸ J) + 1 := by
    have : IsNoetherianRing (MvPolynomial {i : σ // i ≠ y} K ⧸ J) :=
      isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    rw [ringKrullDim_eq_of_ringEquiv e_quot, Polynomial.ringKrullDim_of_isNoetherianRing]
  have : Nontrivial (MvPolynomial {i : σ // i ≠ y} K ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_of_finiteType K (MvPolynomial {i : σ // i ≠ y} K ⧸ J)
  have h1 := height_add_ringKrullDim_quotient_mvPolynomial hne_top
  have h2 := height_add_ringKrullDim_quotient_mvPolynomial hJ
  rw [hdim_eq, hd, natCard_eq_subtype_ne_add_one y] at h1
  rw [hd] at h2
  have h1' : ((J.map (rename e).toRingHom).height : WithBot ℕ∞) + ((d + 1 : ℕ) : WithBot ℕ∞) =
      ((Nat.card {i : σ // i ≠ y} + 1 : ℕ) : WithBot ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  exact eq_of_height_add_dim_eq h1' h2 (by omega)

/-! ### Flat weight degeneration -/

private lemma weightInitialIdeal_eq_top_iff {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ R)) :
    I.weightInitialIdeal w = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, weightInitialIdeal_top]⟩
  rw [Ideal.eq_top_iff_one] at h ⊢
  have hspan_range : I.weightInitialIdeal w =
      Ideal.span (Set.range fun g : I ↦ weightInitialForm w (g : MvPolynomial σ R)) := by
    rw [weightInitialIdeal_def]; congr 1; ext q; simp
  rw [hspan_range] at h
  obtain ⟨h0, hsum, hdeg⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
    (fun g : I ↦ isWeightedHomogeneous_weightInitialForm w (g : MvPolynomial σ R)) h 0
  rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_one R w)] at hsum
  rw [← hsum, Finsupp.sum]
  refine Submodule.sum_mem I fun g hg ↦ ?_
  obtain ⟨x, hx⟩ := support_nonempty.mpr (Finsupp.mem_support_iff.mp hg)
  have hwx : Finsupp.weight w x + (g : MvPolynomial σ R).weightedTotalDegree w = 0 := hdeg g x hx
  have hhom : (g : MvPolynomial σ R).IsWeightedHomogeneous w 0 := fun d hd ↦ by
    have := le_weightedTotalDegree w (mem_support_iff.mpr hd); omega
  rw [hhom.weightInitialForm w]; exact mul_mem_left _ _ g.2

private lemma weightReesLaurentFun_hg₁ {σ : Type*} (K : Type*) [Field K] (w : σ → ℕ) :
    IsUnit ((Polynomial.toLaurent.comp (TauCeti.MvPolynomial.weightReesHom K w).toRingHom)
      Polynomial.X) := by
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    TauCeti.MvPolynomial.weightReesHom_X, Polynomial.toLaurent_X]
  exact LaurentPolynomial.isUnit_T 1

private noncomputable def weightReesLaurentFun {σ K : Type*} [Field K] (w : σ → ℕ) :
    LaurentPolynomial (MvPolynomial σ K) →+* LaurentPolynomial (MvPolynomial σ K) :=
  IsLocalization.Away.lift Polynomial.X (weightReesLaurentFun_hg₁ K w)

private lemma weightReesLaurentFun_comp_toLaurent {σ K : Type*} [Field K] (w : σ → ℕ) :
    (weightReesLaurentFun (σ := σ) (K := K) w).comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (TauCeti.MvPolynomial.weightReesHom K w).toRingHom := by
  have hL_eq : (algebraMap (MvPolynomial σ K)[X] (LaurentPolynomial (MvPolynomial σ K)) :
      (MvPolynomial σ K)[X] →+* LaurentPolynomial (MvPolynomial σ K)) = Polynomial.toLaurent :=
    RingHom.ext LaurentPolynomial.algebraMap_eq_toLaurent
  exact hL_eq ▸ IsLocalization.Away.lift_comp Polynomial.X (weightReesLaurentFun_hg₁ K w)

private noncomputable def weightReesLaurentEquiv {σ K : Type*} [Field K] (w : σ → ℕ) :
    LaurentPolynomial (MvPolynomial σ K) ≃+* LaurentPolynomial (MvPolynomial σ K) := by
  let R := MvPolynomial σ K; let A := R[X]; let L := LaurentPolynomial R
  let g₁ : A →+* L := Polynomial.toLaurent.comp (TauCeti.MvPolynomial.weightReesHom K w).toRingHom
  let f₀ : R →+* L := MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C)
    fun i ↦ LaurentPolynomial.C (X i) * LaurentPolynomial.T (-(w i : ℤ))
  let g₂ : A →+* L := Polynomial.eval₂RingHom f₀ (LaurentPolynomial.T 1)
  have hg₁X : g₁ Polynomial.X = LaurentPolynomial.T 1 := by
    dsimp [g₁]; rw [TauCeti.MvPolynomial.weightReesHom_X, Polynomial.toLaurent_X]
  have hg₂X : g₂ Polynomial.X = LaurentPolynomial.T 1 := by
    dsimp [g₂]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hg₂ : IsUnit (g₂ Polynomial.X) := hg₂X ▸ LaurentPolynomial.isUnit_T (R := R) 1
  let Φ : L →+* L := weightReesLaurentFun (σ := σ) (K := K) w
  let Ψ : L →+* L := IsLocalization.Away.lift Polynomial.X hg₂
  have hL_eq : (algebraMap A L : A →+* L) = Polynomial.toLaurent :=
    RingHom.ext LaurentPolynomial.algebraMap_eq_toLaurent
  have hΦ_comp : Φ.comp Polynomial.toLaurent = g₁ := weightReesLaurentFun_comp_toLaurent w
  have hΨ_comp : Ψ.comp Polynomial.toLaurent = g₂ :=
    hL_eq ▸ IsLocalization.Away.lift_comp Polynomial.X hg₂
  have hg₂_C (p : R) : g₂ (Polynomial.C p) = f₀ p := by
    dsimp [g₂]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hΦ_inv : Ψ.comp Φ = RingHom.id L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : A)) ?_
    change (Ψ.comp Φ).comp Polynomial.toLaurent = (RingHom.id L).comp Polynomial.toLaurent
    rw [RingHom.comp_assoc, hΦ_comp, RingHom.id_comp]
    change Ψ.comp (Polynomial.toLaurent.comp (TauCeti.MvPolynomial.weightReesHom K w).toRingHom) =
      Polynomial.toLaurent
    rw [← RingHom.comp_assoc, hΨ_comp]
    refine Polynomial.ringHom_ext' ?_ (by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TauCeti.MvPolynomial.weightReesHom_X, hg₂X, Polynomial.toLaurent_X])
    rw [RingHom.comp_assoc]
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TauCeti.MvPolynomial.weightReesHom_C, aeval_C]
      change g₂ (Polynomial.C (C r)) = (Polynomial.toLaurent.comp Polynomial.C) (C r)
      rw [hg₂_C]; dsimp [f₀]; rw [eval₂Hom_C, RingHom.comp_apply, Polynomial.toLaurent_C]
    · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TauCeti.MvPolynomial.weightReesHom_C, aeval_X, map_mul, map_pow, hg₂_C]
      dsimp [f₀]; rw [hg₂X, eval₂Hom_X', LaurentPolynomial.T_pow, mul_one,
        LaurentPolynomial.mul_T_assoc, neg_add_cancel, LaurentPolynomial.T_zero, mul_one,
        Polynomial.toLaurent_C]
  have hΨ_inv : Φ.comp Ψ = RingHom.id L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : A)) ?_
    change (Φ.comp Ψ).comp Polynomial.toLaurent = (RingHom.id L).comp Polynomial.toLaurent
    rw [RingHom.comp_assoc, hΨ_comp, RingHom.id_comp]
    refine Polynomial.ringHom_ext' ?_ (by
      rw [RingHom.comp_apply, hg₂X, ← Polynomial.toLaurent_X]
      change (Φ.comp Polynomial.toLaurent) Polynomial.X = _
      rw [hΦ_comp]; exact hg₁X.trans Polynomial.toLaurent_X.symm)
    rw [RingHom.comp_assoc]
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hg₂_C]
      dsimp [f₀]; rw [eval₂Hom_C, RingHom.comp_apply, ← Polynomial.toLaurent_C]
      change (Φ.comp Polynomial.toLaurent) (Polynomial.C (C r)) = _
      rw [hΦ_comp]; dsimp [g₁]; rw [TauCeti.MvPolynomial.weightReesHom_C, aeval_C]
      rfl
    · have hT_pos : Φ (LaurentPolynomial.T (w i : ℤ)) = LaurentPolynomial.T (w i : ℤ) := by
        rw [← Polynomial.toLaurent_X_pow (w i)]
        change (Φ.comp Polynomial.toLaurent) (Polynomial.X ^ w i) = _
        rw [hΦ_comp]; dsimp [g₁]; rw [map_pow, TauCeti.MvPolynomial.weightReesHom_X,
          Polynomial.toLaurent_X_pow]
      have hT_neg : Φ (LaurentPolynomial.T (-(w i : ℤ))) = LaurentPolynomial.T (-(w i : ℤ)) := by
        have hprod : Φ (LaurentPolynomial.T (-(w i : ℤ))) * LaurentPolynomial.T (w i : ℤ) = 1 := by
          rw [← hT_pos, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
            LaurentPolynomial.T_zero, map_one]
        exact (IsUnit.mul_left_inj (LaurentPolynomial.isUnit_T (w i : ℤ))).mp
          (hprod.trans (by
            rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]))
      have hC_X : Φ (LaurentPolynomial.C (X i)) =
          LaurentPolynomial.C (X i) * LaurentPolynomial.T (w i : ℤ) := by
        rw [← Polynomial.toLaurent_C]
        change (Φ.comp Polynomial.toLaurent) (Polynomial.C (X i)) = _
        rw [hΦ_comp]; dsimp [g₁]; rw [TauCeti.MvPolynomial.weightReesHom_C, aeval_X, map_mul,
          map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
      rw [RingHom.comp_apply, RingHom.comp_apply, hg₂_C]
      dsimp [f₀]; rw [eval₂Hom_X', map_mul, hC_X, hT_neg, LaurentPolynomial.mul_T_assoc,
        add_neg_cancel, LaurentPolynomial.T_zero, mul_one, Polynomial.toLaurent_C]
  exact
    { toFun := Φ
      invFun := Ψ
      left_inv := RingHom.congr_fun hΦ_inv
      right_inv := RingHom.congr_fun hΨ_inv
      map_mul' := Φ.map_mul
      map_add' := Φ.map_add }

private lemma weightReesLaurentEquiv_comp_toLaurent {σ K : Type*} [Field K] (w : σ → ℕ) :
    (weightReesLaurentEquiv (σ := σ) (K := K) w).toRingHom.comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (TauCeti.MvPolynomial.weightReesHom K w).toRingHom :=
  weightReesLaurentFun_comp_toLaurent w

private lemma map_toLaurent_weightReesIdeal {σ K : Type*} [Field K] (w : σ → ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    ((I.weightReesIdeal w).map Polynomial.toLaurent).map
        (weightReesLaurentEquiv (K := K) w).toRingHom =
      (I.map Polynomial.C).map Polynomial.toLaurent := by
  rw [Ideal.map_map, weightReesLaurentEquiv_comp_toLaurent, ← Ideal.map_map]
  refine le_antisymm ?_ ?_
  · exact Ideal.map_mono (by rw [Ideal.weightReesIdeal_def]; exact Ideal.map_comap_le)
  · rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro p hp
    have hp_filt : p ∈ TauCeti.MvPolynomial.weightFiltration K w (p.weightedTotalDegree w) :=
      TauCeti.MvPolynomial.mem_weightFiltration_iff_weightedTotalDegree_le.mpr le_rfl
    have hmem := Ideal.mem_map_of_mem (Polynomial.toLaurent.comp
      (TauCeti.MvPolynomial.weightReesHom K w).toRingHom)
      (Ideal.weightHomogenization_mem_weightReesIdeal hp hp_filt)
    rw [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TauCeti.MvPolynomial.weightReesHom_weightHomogenization hp_filt,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one] at hmem
    have hmul := Ideal.mul_mem_left _
      (LaurentPolynomial.T (-((p.weightedTotalDegree w : ℕ) : ℤ))) hmem
    rw [mul_comm, LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one] at hmul
    rw [Ideal.mem_comap, RingHom.comp_apply, Polynomial.toLaurent_C, Ideal.map_map]
    exact hmul

private lemma notMem_minimalPrimes_weightReesIdeal_X {σ K : Type*} [Field K] (w : σ → ℕ)
    (I : Ideal (MvPolynomial σ K)) {P : Ideal (MvPolynomial σ K)[X]}
    (hP : P ∈ (I.weightReesIdeal w).minimalPrimes) : Polynomial.X ∉ P := fun hx ↦ by
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hx
  exact hy (Ideal.X_mul_mem_weightReesIdeal_iff.mp hxy)

private lemma ringKrullDim_quotient_mem_minimalPrimes_weightReesIdeal {σ K : Type*} [Field K]
    [Finite σ] (w : σ → ℕ) {I : Ideal (MvPolynomial σ K)}
    (heq : Ring.IsEquidimensional (MvPolynomial σ K ⧸ I))
    {P : Ideal (MvPolynomial σ K)[X]} (hP : P ∈ (I.weightReesIdeal w).minimalPrimes) :
    ringKrullDim ((MvPolynomial σ K)[X] ⧸ P) = ringKrullDim (MvPolynomial σ K ⧸ I) + 1 := by
  let R := MvPolynomial σ K; let A := R[X]; let L := LaurentPolynomial R
  have hP_prime : P.IsPrime := hP.isPrime
  have hdisj : Disjoint (Submonoid.powers (Polynomial.X : A) : Set A) P := by
    rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hn
    exact notMem_minimalPrimes_weightReesIdeal_X w I hP (hP_prime.mem_of_pow_mem n hn)
  have hL_eq : (algebraMap A L : A →+* L) = Polynomial.toLaurent := rfl
  have hP_L_prime : (P.map Polynomial.toLaurent).IsPrime :=
    hL_eq ▸ IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Polynomial.X : A)) L P
      hP_prime hdisj
  have hP_L : P.map Polynomial.toLaurent ∈
      ((I.weightReesIdeal w).map Polynomial.toLaurent).minimalPrimes := by
    rw [← hL_eq, IsLocalization.minimalPrimes_map (Submonoid.powers (Polynomial.X : A)) L
        (I.weightReesIdeal w), Set.mem_preimage]
    rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (Polynomial.X : A)) L
      hP_prime hdisj]
  have hft_A : Algebra.FiniteType K A :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hft_AP : Algebra.FiniteType K (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  have : IsDomain (A ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP_prime
  have hx_ne0 : Ideal.Quotient.mk P Polynomial.X ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact notMem_minimalPrimes_weightReesIdeal_X w I hP
  have hdim_loc1 : ringKrullDim (L ⧸ P.map Polynomial.toLaurent) = ringKrullDim (A ⧸ P) :=
    TauCeti.ringKrullDim_localization_away K hx_ne0 (L ⧸ P.map (algebraMap A L))
  let Φ := weightReesLaurentEquiv (σ := σ) (K := K) w
  let P' : Ideal L := (P.map Polynomial.toLaurent).map Φ.toRingHom
  have hP'_min : P' ∈ ((I.map Polynomial.C).map Polynomial.toLaurent).minimalPrimes := by
    rw [← map_toLaurent_weightReesIdeal w I]
    refine ⟨⟨Ideal.map_isPrime_of_equiv Φ, Ideal.map_mono hP_L.le⟩, fun Q ⟨hQ, hle⟩ hQP' ↦ ?_⟩
    have hle' : (I.weightReesIdeal w).map Polynomial.toLaurent ≤ Q.comap Φ.toRingHom :=
      Ideal.map_le_iff_le_comap.mp hle
    have hQ₀_min := hP_L.2 ⟨hQ.comap Φ.toRingHom, hle'⟩
      ((Ideal.comap_mono hQP').trans_eq (comap_map_ringEquiv Φ _))
    have : Q = (Q.comap Φ.toRingHom).map Φ.toRingHom :=
      (Ideal.map_comap_of_surjective Φ.toRingHom Φ.surjective Q).symm
    rw [this]; exact Ideal.map_mono hQ₀_min
  have hdim_Φ : ringKrullDim (L ⧸ P') = ringKrullDim (L ⧸ P.map Polynomial.toLaurent) :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ P' Φ rfl)).symm
  have hP'_under_min : P'.under A ∈ (I.map Polynomial.C).minimalPrimes := by
    have hmem : P' ∈ ((I.map Polynomial.C).map (algebraMap A L)).minimalPrimes := hP'_min
    rwa [IsLocalization.minimalPrimes_map (Submonoid.powers (Polynomial.X : A)) L
      (I.map Polynomial.C), Set.mem_preimage] at hmem
  obtain ⟨p₀, hp₀_min, hp₀C_eq⟩ := eq_map_C_of_mem_minimalPrimes_map_C hP'_under_min
  have hp₀_prime : p₀.IsPrime := hp₀_min.isPrime
  have hP'_eq : P' = (p₀.map Polynomial.C).map Polynomial.toLaurent := by
    rw [← hp₀C_eq]; exact (IsLocalization.map_under (Submonoid.powers (Polynomial.X : A)) L P').symm
  have hft_Ap₀ : Algebra.FiniteType K (A ⧸ p₀.map Polynomial.C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have : IsDomain (A ⧸ p₀.map Polynomial.C) := Ideal.isDomain_map_C_quotient hp₀_prime
  have hx_ne0' : Ideal.Quotient.mk (p₀.map Polynomial.C) Polynomial.X ≠ 0 := fun h ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_C_iff] at h
    exact hp₀_prime.ne_top ((Ideal.eq_top_iff_one p₀).mpr (by simpa using h 1))
  have hdim_loc2 : ringKrullDim (L ⧸ P') = ringKrullDim (A ⧸ p₀.map Polynomial.C) := by
    rw [hP'_eq]; exact TauCeti.ringKrullDim_localization_away K hx_ne0'
      (L ⧸ (p₀.map Polynomial.C).map (algebraMap A L))
  have hdim_p₀C : ringKrullDim (A ⧸ p₀.map Polynomial.C) = ringKrullDim (R ⧸ p₀) + 1 := by
    have : IsNoetherianRing (R ⧸ p₀) :=
      isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk p₀) Ideal.Quotient.mk_surjective
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.polynomialQuotientEquivQuotientPolynomial p₀).symm,
      Polynomial.ringKrullDim_of_isNoetherianRing]
  have hdim_p₀ : ringKrullDim (R ⧸ p₀) = ringKrullDim (R ⧸ I) := by
    rw [← heq _ (map_quotientMk_mem_minimalPrimes hp₀_min)]
    exact (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hp₀_min.le)).symm
  rw [← hdim_loc1, ← hdim_Φ, hdim_loc2, hdim_p₀C, hdim_p₀]

/-- **Equidimensionality and dimension invariance under flat weight degeneration.**
Over a field `K` and finite variable set `σ`, if `I ≠ ⊤` and `K[σ] ⧸ I` is equidimensional,
then `K[σ] ⧸ I.weightInitialIdeal w` is equidimensional of the same Krull dimension. -/
theorem isEquidimensional_quotient_weightInitialIdeal {σ K : Type*} [Field K] [Finite σ]
    (w : σ → ℕ) {I : Ideal (MvPolynomial σ K)} (hI : I ≠ ⊤)
    (heq : Ring.IsEquidimensional (MvPolynomial σ K ⧸ I)) :
    Ring.IsEquidimensional (MvPolynomial σ K ⧸ I.weightInitialIdeal w) ∧
      ringKrullDim (MvPolynomial σ K ⧸ I.weightInitialIdeal w) =
        ringKrullDim (MvPolynomial σ K ⧸ I) := by
  let R := MvPolynomial σ K; let A := R[X]; let J := I.weightReesIdeal w
  have hInit_ne : I.weightInitialIdeal w ≠ ⊤ := (weightInitialIdeal_eq_top_iff w I).not.mpr hI
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial (R ⧸ I.weightInitialIdeal w) := Ideal.Quotient.nontrivial_iff.mpr hInit_ne
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_of_finiteType K (R ⧸ I)
  have hmin : ∀ q ∈ minimalPrimes (R ⧸ I.weightInitialIdeal w),
      ringKrullDim ((R ⧸ I.weightInitialIdeal w) ⧸ q) = (d : WithBot ℕ∞) := by
    intro q hq
    let Q := q.comap (Ideal.Quotient.mk (I.weightInitialIdeal w))
    have hQ_min : Q ∈ (I.weightInitialIdeal w).minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_comap]; exact ⟨q, hq, rfl⟩
    let Q' : Ideal A := Q.comap Polynomial.constantCoeff
    have hQ'_prime : Q'.IsPrime := hQ_min.isPrime.comap _
    have hsurj : Function.Surjective (Polynomial.constantCoeff : A →+* R) :=
      fun r ↦ ⟨Polynomial.C r, by simp [Polynomial.constantCoeff_apply]⟩
    have hker : RingHom.ker (Polynomial.constantCoeff : A →+* R) = Ideal.span {Polynomial.X} := by
      ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
        Polynomial.constantCoeff_apply]
    have hJQ' : J ≤ Q' := fun f hf ↦ by
      have hmem := Ideal.mem_map_of_mem Polynomial.constantCoeff hf
      rw [Ideal.map_constantCoeff_weightReesIdeal] at hmem
      exact hQ_min.le hmem
    have hXQ' : Polynomial.X ∈ Q' := by
      change Polynomial.constantCoeff Polynomial.X ∈ Q; simp [Q.zero_mem]
    have hQ'_min : Q' ∈ (J ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
      refine ⟨⟨hQ'_prime, sup_le hJQ' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXQ'))⟩, ?_⟩
      rintro K₀ ⟨hK₀_prime, hle⟩ hK₀Q'
      have hkerK₀ : RingHom.ker (Polynomial.constantCoeff : A →+* R) ≤ K₀ :=
        hker ▸ le_sup_right.trans hle
      have hInit_le : I.weightInitialIdeal w ≤ K₀.map Polynomial.constantCoeff := by
        rw [← Ideal.map_constantCoeff_weightReesIdeal I w]
        exact Ideal.map_mono (le_sup_left.trans hle)
      have hK₀_map_le : K₀.map Polynomial.constantCoeff ≤ Q := by
        have := Ideal.map_mono hK₀Q' (f := Polynomial.constantCoeff)
        rwa [Ideal.map_comap_of_surjective _ hsurj] at this
      have hQ_eq : K₀.map Polynomial.constantCoeff = Q :=
        le_antisymm hK₀_map_le
          (hQ_min.2 ⟨Ideal.map_isPrime_of_surjective hsurj hkerK₀, hInit_le⟩ hK₀_map_le)
      have hcomap := congrArg (Ideal.comap Polynomial.constantCoeff) hQ_eq
      rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr hkerK₀] at hcomap
      exact hcomap.ge
    obtain ⟨P, hP_min, hPQ'⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQ'_min.le)
    have hP_prime : P.IsPrime := hP_min.isPrime
    have hft_A : Algebra.FiniteType K A :=
      Algebra.FiniteType.trans (S := R) inferInstance inferInstance
    have hft_AP : Algebra.FiniteType K (A ⧸ P) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
    have : IsDomain (A ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP_prime
    have hdim_AP : ringKrullDim (A ⧸ P) = (d + 1 : ℕ) := by
      rw [ringKrullDim_quotient_mem_minimalPrimes_weightReesIdeal w heq hP_min, hd]; norm_cast
    let x_P := Ideal.Quotient.mk P Polynomial.X
    have hx_ne0 : x_P ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact notMem_minimalPrimes_weightReesIdeal_X w I hP_min
    let q_P := Q'.map (Ideal.Quotient.mk P)
    have hq_P_prime : q_P.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ'
    have hq_P_min : q_P ∈ (Ideal.span {x_P}).minimalPrimes := by
      have hm := Ideal.minimalPrimes_map_of_surjective (Ideal.Quotient.mk_surjective (I := P))
        (Ideal.span {Polynomial.X})
      have hkerP : RingHom.ker (Ideal.Quotient.mk P) = P := Ideal.mk_ker
      rw [hkerP] at hm
      have hQ'_min_P : Q' ∈ (Ideal.span {Polynomial.X} ⊔ P).minimalPrimes :=
        ⟨⟨hQ'_prime, sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXQ')) hPQ'⟩,
          fun _ ⟨hK₀, hle⟩ hK₀Q' ↦ hQ'_min.2 ⟨hK₀, sup_le (hP_min.le.trans (le_sup_right.trans hle))
            (le_sup_left.trans hle)⟩ hK₀Q'⟩
      rw [← show (Ideal.span {Polynomial.X} : Ideal A).map (Ideal.Quotient.mk P) =
        Ideal.span {x_P} by rw [Ideal.map_span, Set.image_singleton], hm]
      exact ⟨Q', hQ'_min_P, rfl⟩
    have hht_eq : q_P.height = 1 := le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq_P_min)
      ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hx_ne0)).trans (Ideal.height_mono hq_P_min.le))
    have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType K q_P
    rw [hht_eq, hdim_AP, (WithBot.coe_one : ((1 : ℕ∞) : WithBot ℕ∞) = 1), add_comm] at hform
    have hdim_qP : ringKrullDim ((A ⧸ P) ⧸ q_P) = (d : WithBot ℕ∞) :=
      ENat.WithBot.add_one_cancel.mp (by simpa only [Nat.cast_succ] using hform)
    have e_quot : ((A ⧸ P) ⧸ q_P) ≃+* (R ⧸ I.weightInitialIdeal w) ⧸ q := by
      refine (DoubleQuot.quotQuotEquivQuotOfLE hPQ').trans ?_
      let ψ : A →+* (R ⧸ I.weightInitialIdeal w) ⧸ q :=
        ((Ideal.Quotient.mk q).comp (Ideal.Quotient.mk (I.weightInitialIdeal w))).comp
          Polynomial.constantCoeff
      have hψ_ker : RingHom.ker ψ = Q' := by
        ext f; simp [ψ, Q', Q, Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective
        (Ideal.Quotient.mk_surjective.comp (Ideal.Quotient.mk_surjective.comp hsurj)))
    rw [← ringKrullDim_eq_of_ringEquiv e_quot, hdim_qP]
  obtain ⟨heq_init, hdim_init⟩ :=
    (Ring.isPureDimensional_primeSpectrum_iff_isEquidimensional
      (R := R ⧸ I.weightInitialIdeal w)).mp
      (TauCeti.isPureDimensional_primeSpectrum_iff.mpr hmin)
  exact ⟨heq_init, hdim_init.trans hd.symm⟩

/-! ### Heights and equidimensionality for nondegenerate KMY decompositions -/

private lemma eq_map_rename_of_forall_yDegree_eq_zero {σ R : Type*} [CommSemiring R] (y : σ)
    (S : Set (MvPolynomial σ R)) (hS : ∀ f ∈ S, yDegree y f = 0) :
    Ideal.span S = ((Ideal.span S).comap
      (rename (Subtype.val : {i : σ // i ≠ y} → σ)).toRingHom).map
        (rename (Subtype.val : {i : σ // i ≠ y} → σ)).toRingHom := by
  refine le_antisymm (Ideal.span_le.mpr fun f hf ↦ ?_) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  obtain ⟨g, hg⟩ := exists_rename_eq_of_yDegree_eq_zero (hS f hf)
  rw [← hg]
  exact Ideal.mem_map_of_mem _ (by
    change rename Subtype.val g ∈ Ideal.span S; rw [hg]; exact Ideal.subset_span hf)

/-- **KMY height and equidimensionality.** Over a field `K` and finite variable set `σ`, if
`K[σ] ⧸ I` is equidimensional and `y` defines a nondegenerate KMY decomposition of `I`, then
`height (kmyCIdeal y I) = height I = height (kmyNIdeal y I) + 1`, and `K[σ] ⧸ kmyCIdeal y I` is
equidimensional. -/
theorem nondegenerateKMY_height_and_equidimensional {σ K : Type*} [Field K] [Finite σ]
    (y : σ) {I : Ideal (MvPolynomial σ K)}
    (heq : Ring.IsEquidimensional (MvPolynomial σ K ⧸ I))
    (hnd : IsNondegenerateKMY y I) :
    (kmyCIdeal y I).height = I.height ∧
      I.height = (kmyNIdeal y I).height + 1 ∧
      Ring.IsEquidimensional (MvPolynomial σ K ⧸ kmyCIdeal y I) := by
  classical
  let R := MvPolynomial σ K
  obtain ⟨hrad_ne, hC_ne⟩ := isNondegenerateKMY_iff.mp hnd
  have hI_ne : I ≠ ⊤ := fun htop ↦ hC_ne (by rw [htop, kmyCIdeal_top])
  have hN_ne : kmyNIdeal y I ≠ ⊤ :=
    fun htop ↦ hC_ne (eq_top_iff.mpr (htop ▸ kmyNIdeal_le_kmyCIdeal I))
  have hdeg_wt := isEquidimensional_quotient_weightInitialIdeal (yWeight y) hI_ne heq
  rw [← yInitIdeal_def] at hdeg_wt
  obtain ⟨hyInit_eq, hyInit_dim⟩ := hdeg_wt
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_of_finiteType K (R ⧸ I)
  have hyInit_min_dim : ∀ P ∈ (yInitIdeal y I).minimalPrimes,
      ringKrullDim (R ⧸ P) = (d : WithBot ℕ∞) ∧ P.height = I.height := by
    intro P hP
    have hq_dim : ringKrullDim (R ⧸ P) = (d : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hP.le),
        hyInit_eq _ (map_quotientMk_mem_minimalPrimes hP), hyInit_dim, hd]
    have : P.IsPrime := hP.isPrime
    refine ⟨hq_dim, eq_of_height_add_dim_eq
      (hq_dim ▸ height_add_ringKrullDim_quotient_mvPolynomial Ideal.IsPrime.ne_top')
      (hd ▸ height_add_ringKrullDim_quotient_mvPolynomial hI_ne) rfl⟩
  let e : {i : σ // i ≠ y} → σ := Subtype.val
  let C' := (kmyCIdeal y I).comap (rename e).toRingHom
  have hC_map : kmyCIdeal y I = C'.map (rename e).toRingHom := by
    dsimp only [C']
    rw [kmyCIdeal_def]
    exact eq_map_rename_of_forall_yDegree_eq_zero y _ (by
      rintro _ ⟨f, _, rfl⟩; exact yDegree_yLeadingCoeff_eq_zero y f)
  have hC_min_sub : (kmyCIdeal y I).minimalPrimes ⊆ (yInitIdeal y I).minimalPrimes := by
    intro P hP
    have hX_not : X y ∉ P := by
      let Ψ := mvPolySplitEquiv K y
      have hcomp : Ψ.toRingHom.comp Polynomial.C = (rename e).toRingHom :=
        RingHom.ext fun p ↦ mvPolySplitEquiv_C y p
      have hC_poly : (kmyCIdeal y I).comap Ψ.toRingHom = C'.map Polynomial.C := by
        rw [hC_map, ← hcomp, ← Ideal.map_map, comap_map_ringEquiv Ψ.toRingEquiv]
      have hP_poly_min : P.comap Ψ.toRingHom ∈ (C'.map Polynomial.C).minimalPrimes :=
        hC_poly ▸ Ideal.minimalPrimes_comap_of_surjective Ψ.toRingEquiv.surjective hP
      obtain ⟨p', hp'_min, hP_poly_eq⟩ := eq_map_C_of_mem_minimalPrimes_map_C hP_poly_min
      intro hXP
      have hX_poly : Polynomial.X ∈ P.comap Ψ.toRingHom := by
        change Ψ Polynomial.X ∈ P; rwa [mvPolySplitEquiv_X]
      rw [hP_poly_eq, Ideal.mem_map_C_iff] at hX_poly
      exact hp'_min.isPrime.ne_top ((Ideal.eq_top_iff_one p').mpr (by simpa using hX_poly 1))
    have hP_prime : P.IsPrime := hP.isPrime
    obtain ⟨Q, hQ_min, hQP⟩ :=
      Ideal.exists_minimalPrimes_le ((yInitIdeal_le_kmyCIdeal I).trans hP.le)
    have hQ_prime : Q.IsPrime := hQ_min.isPrime
    have hrad_le : (kmyCIdeal y I).radical ⊓ (kmyNIdeal y I ⊔ Ideal.span {X y}).radical ≤ Q := by
      rw [← radical_yInitIdeal_eq_inf]
      exact hQ_prime.isRadical.radical_le_iff.mpr hQ_min.le
    have hC_le_Q : kmyCIdeal y I ≤ Q := by
      rcases hQ_prime.mul_le.mp (Ideal.mul_le_inf.trans hrad_le) with h1 | h2
      · exact le_radical.trans h1
      · exact absurd (hQP (h2 (le_radical (Ideal.mem_sup_right (Ideal.subset_span rfl))))) hX_not
    exact (le_antisymm (hP.2 ⟨hQ_prime, hC_le_Q⟩ hQP) hQP) ▸ hQ_min
  have hC_ht : (kmyCIdeal y I).height = I.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    obtain ⟨P₀, hP₀⟩ := Ideal.nonempty_minimalPrimes hC_ne
    exact le_antisymm (iInf₂_le_of_le P₀ hP₀ (hyInit_min_dim P₀ (hC_min_sub hP₀)).2.le)
      (le_iInf₂ fun P hP ↦ (hyInit_min_dim P (hC_min_sub hP)).2.ge)
  have hC_eq : Ring.IsEquidimensional (R ⧸ kmyCIdeal y I) := by
    have : Nontrivial (R ⧸ kmyCIdeal y I) := Ideal.Quotient.nontrivial_iff.mpr hC_ne
    have hmin_C : ∀ q ∈ minimalPrimes (R ⧸ kmyCIdeal y I),
        ringKrullDim ((R ⧸ kmyCIdeal y I) ⧸ q) = (d : WithBot ℕ∞) := by
      intro q hq
      let P := q.comap (Ideal.Quotient.mk (kmyCIdeal y I))
      have hP_min : P ∈ (kmyCIdeal y I).minimalPrimes := by
        rw [Ideal.minimalPrimes_eq_comap]; exact ⟨q, hq, rfl⟩
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q,
        ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hP_min.le)]
      exact (hyInit_min_dim P (hC_min_sub hP_min)).1
    exact ((Ring.isPureDimensional_primeSpectrum_iff_isEquidimensional
      (R := R ⧸ kmyCIdeal y I)).mp (TauCeti.isPureDimensional_primeSpectrum_iff.mpr hmin_C)).1
  let J := kmyNIdeal y I ⊔ Ideal.span {X y}
  have hJ_ne : J ≠ ⊤ := fun htop ↦ by
    obtain ⟨n, hn, v, hv, hnv⟩ := Submodule.mem_sup.mp (htop ▸ trivial : (1 : R) ∈ J)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
    let φ : R →ₐ[K] R := aeval (fun i ↦ if i = y then (0 : R) else X i)
    have hφX : φ (X y) = 0 := by change aeval _ (X y) = 0; rw [aeval_X]; simp
    have hφ_eq := congrArg φ hnv
    rw [map_add, map_mul, hφX, zero_mul, add_zero, map_one] at hφ_eq
    exact hN_ne ((Ideal.eq_top_iff_one _).mpr
      (hφ_eq ▸ aeval_mem_kmyNIdeal (fun i hi ↦ by simp [hi]) hn))
  have hJ_dim : ringKrullDim (R ⧸ J) = (d : WithBot ℕ∞) := by
    refine le_antisymm ?_ (by
      by_contra! hlt
      have hC_le_rad : kmyCIdeal y I ≤ (yInitIdeal y I).radical := by
        rw [← Ideal.sInf_minimalPrimes]; refine le_sInf fun P hP ↦ ?_
        have hP_prime : P.IsPrime := hP.isPrime
        have hJ_not_le : ¬ J ≤ P := fun hJP ↦ by
          have hle := ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hJP)
          rw [(hyInit_min_dim P hP).1] at hle; exact hlt.not_ge hle
        have hrad_le : (kmyCIdeal y I).radical ⊓ J.radical ≤ P := by
          rw [← radical_yInitIdeal_eq_inf]
          exact hP_prime.isRadical.radical_le_iff.mpr hP.le
        rcases hP_prime.mul_le.mp (Ideal.mul_le_inf.trans hrad_le) with h1 | h2
        · exact le_radical.trans h1
        · exact absurd (le_radical.trans h2) hJ_not_le
      have hC_le_sup : kmyCIdeal y I ≤ (kmyNIdeal y I).radical ⊔ Ideal.span {X y} :=
        hC_le_rad.trans (by
          rw [radical_yInitIdeal_eq_inf, ← radical_kmyNIdeal_sup_span_X]; exact inf_le_right)
      have hC_le_Nrad : kmyCIdeal y I ≤ (kmyNIdeal y I).radical := by
        rw [kmyCIdeal_def, Ideal.span_le]; rintro _ ⟨f, hf, rfl⟩
        have hmem := hC_le_sup (yLeadingCoeff_mem_kmyCIdeal hf)
        obtain ⟨r, ⟨m, hm⟩, v, hv, hrv⟩ := Submodule.mem_sup.mp hmem
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
        let φ : R →ₐ[K] R := aeval (fun i ↦ if i = y then (0 : R) else X i)
        have hφX : φ (X y) = 0 := by change aeval _ (X y) = 0; rw [aeval_X]; simp
        have hφ_lc := aeval_eq_self_of_yDegree_eq_zero (fun i hi ↦ by simp [hi])
          (yDegree_yLeadingCoeff_eq_zero y f) (g := fun i ↦ if i = y then (0 : R) else X i)
        have hφ_eq := congrArg φ hrv
        rw [map_add, map_mul, hφX, zero_mul, add_zero, hφ_lc] at hφ_eq
        exact hφ_eq ▸ ⟨m, by rw [← map_pow]; exact aeval_mem_kmyNIdeal (fun i hi ↦ by simp [hi]) hm⟩
      exact hrad_ne ((radical_kmyCIdeal_eq_radical_kmyNIdeal_iff y I).mpr hC_le_Nrad))
    rw [← hd, ← hyInit_dim]
    exact ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective (yInitIdeal_le_kmyNIdeal_sup_span_X I))
  have hJ_ht : J.height = I.height := eq_of_height_add_dim_eq
    (hJ_dim ▸ height_add_ringKrullDim_quotient_mvPolynomial hJ_ne)
    (hd ▸ height_add_ringKrullDim_quotient_mvPolynomial hI_ne) rfl
  let N' := (kmyNIdeal y I).comap (rename e).toRingHom
  have hN_map : kmyNIdeal y I = N'.map (rename e).toRingHom := by
    dsimp only [N']
    rw [kmyNIdeal_def]
    exact eq_map_rename_of_forall_yDegree_eq_zero y _ fun _ hf ↦ hf.2
  have hN_ht : (kmyNIdeal y I).height = N'.height := hN_map ▸ height_map_rename_subtype_ne y N'
  have hN'_ne : N' ≠ ⊤ := fun htop ↦
    hN_ne ((Ideal.eq_top_iff_one _).mpr (by simpa [N'] using (htop ▸ trivial : (1 : _) ∈ N')))
  have hdim_N' : ringKrullDim (MvPolynomial {i : σ // i ≠ y} K ⧸ N') = (d : WithBot ℕ∞) := by
    rw [← hJ_dim]; exact (ringKrullDim_eq_of_ringEquiv
      (quotientKmyNIdealSupSpanXEquiv y I).toRingEquiv).symm
  have h1 := height_add_ringKrullDim_quotient_mvPolynomial hJ_ne
  rw [hJ_dim, natCard_eq_subtype_ne_add_one y] at h1
  have hJ_N' : J.height = N'.height + 1 := eq_add_one_of_height_add_dim_eq
    (by simpa only [Nat.cast_add, Nat.cast_one] using h1)
    (hdim_N' ▸ height_add_ringKrullDim_quotient_mvPolynomial hN'_ne)
  exact ⟨hC_ht, hJ_ht.symm.trans (hJ_N'.trans (by rw [hN_ht])), hC_eq⟩

/-- Under the hypotheses of `nondegenerateKMY_height_and_equidimensional`,
`(kmyCIdeal y I).height = I.height`. -/
theorem height_kmyCIdeal_eq {σ K : Type*} [Field K] [Finite σ] (y : σ)
    {I : Ideal (MvPolynomial σ K)} (heq : Ring.IsEquidimensional (MvPolynomial σ K ⧸ I))
    (hnd : IsNondegenerateKMY y I) : (kmyCIdeal y I).height = I.height :=
  (nondegenerateKMY_height_and_equidimensional y heq hnd).1

/-- Under the hypotheses of `nondegenerateKMY_height_and_equidimensional`,
`I.height = (kmyNIdeal y I).height + 1`. -/
theorem height_eq_height_kmyNIdeal_add_one {σ K : Type*} [Field K] [Finite σ] (y : σ)
    {I : Ideal (MvPolynomial σ K)} (heq : Ring.IsEquidimensional (MvPolynomial σ K ⧸ I))
    (hnd : IsNondegenerateKMY y I) : I.height = (kmyNIdeal y I).height + 1 :=
  (nondegenerateKMY_height_and_equidimensional y heq hnd).2.1

/-- Under the hypotheses of `nondegenerateKMY_height_and_equidimensional`,
`MvPolynomial σ K ⧸ kmyCIdeal y I` is equidimensional. -/
theorem isEquidimensional_quotient_kmyCIdeal {σ K : Type*} [Field K] [Finite σ] (y : σ)
    {I : Ideal (MvPolynomial σ K)} (heq : Ring.IsEquidimensional (MvPolynomial σ K ⧸ I))
    (hnd : IsNondegenerateKMY y I) : Ring.IsEquidimensional (MvPolynomial σ K ⧸ kmyCIdeal y I) :=
  (nondegenerateKMY_height_and_equidimensional y heq hnd).2.2

/-- Intended-domain witness for `nondegenerateKMY_height_and_equidimensional` on the 4-cycle
toric ideal `I_C4 = ⟨X 0 * X 2 - X 1 * X 3⟩ ⊆ ℚ[X 0, X 1, X 2, X 3]` at `y = 0`. -/
theorem nondegenerateKMY_c4_witness :
    let I_C4 : Ideal (MvPolynomial (Fin 4) ℚ) := Ideal.span {X 0 * X 2 - X 1 * X 3}
    Ring.IsEquidimensional (MvPolynomial (Fin 4) ℚ ⧸ I_C4) ∧
      IsNondegenerateKMY 0 I_C4 ∧
      (kmyCIdeal 0 I_C4).height = 1 ∧ I_C4.height = 1 ∧ (kmyNIdeal 0 I_C4).height = 0 ∧
      (kmyCIdeal 0 I_C4).height = I_C4.height ∧ I_C4.height = (kmyNIdeal 0 I_C4).height + 1 ∧
      Ring.IsEquidimensional (MvPolynomial (Fin 4) ℚ ⧸ kmyCIdeal 0 I_C4) := by
  intro I_C4
  let p : MvPolynomial (Fin 4) ℚ := X 0 * X 2 - X 1 * X 3
  have hy1 : yDegree 0 ((X 0 : MvPolynomial (Fin 4) ℚ) * X 2) = 1 := by
    rw [yDegree_mul (X_ne_zero 0) (X_ne_zero 2), yDegree_X_self, yDegree_X_of_ne (by decide)]
  have hy2 : yDegree 0 ((X 1 : MvPolynomial (Fin 4) ℚ) * X 3) = 0 := by
    rw [yDegree_mul (X_ne_zero 1) (X_ne_zero 3), yDegree_X_of_ne (by decide),
      yDegree_X_of_ne (by decide)]
  have hydeg_p : yDegree 0 p = 1 := by
    refine le_antisymm ?_ ?_
    · rw [yDegree_def, weightedTotalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      rw [weight_yWeight]
      rcases Finset.mem_union.mp (support_sub (Fin 4) _ _ hd) with h | h
      · exact (le_yDegree h).trans_eq hy1
      · exact (le_yDegree h).trans (by omega : yDegree 0 (X 1 * X 3 : MvPolynomial (Fin 4) ℚ) ≤ 1)
    · let d₀ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
      have hd₀ : d₀ ∈ p.support := by
        rw [mem_support_iff, coeff_sub]
        have h1 : ((X 0 : MvPolynomial (Fin 4) ℚ) * X 2).coeff d₀ = 1 := by
          rw [X, X, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
        have h2 : ((X 1 : MvPolynomial (Fin 4) ℚ) * X 3).coeff d₀ = 0 := by
          rw [X, X, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
          intro h; have h0 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [d₀] at h0
        rw [h1, h2, sub_zero]; exact one_ne_zero
      have hle : d₀ 0 ≤ yDegree 0 p := le_yDegree hd₀
      simpa [d₀] using hle
  have hlc_p : yLeadingCoeff 0 p = X 2 := by
    have hlt : (-(X 1 * X 3 : MvPolynomial (Fin 4) ℚ)).weightedTotalDegree (yWeight 0) <
        (X 0 * X 2 : MvPolynomial (Fin 4) ℚ).weightedTotalDegree (yWeight 0) := by
      have hneg : (-(X 1 * X 3 : MvPolynomial (Fin 4) ℚ)).weightedTotalDegree (yWeight 0) = 0 := by
        rw [weightedTotalDegree, support_neg, ← weightedTotalDegree, ← yDegree_def, hy2]
      rw [hneg, ← yDegree_def, hy1]; exact Nat.zero_lt_one
    have hp_init : yInitForm 0 p = X 0 * X 2 := by
      rw [yInitForm_def, show p = X 0 * X 2 + -(X 1 * X 3) from sub_eq_add_neg _ _,
        weightInitialForm_add_of_gt (yWeight 0) hlt, ← yInitForm_def, yInitForm_mul,
        yInitForm_X, yInitForm_X]
    have h1 := congrArg (yLeadingCoeff 0) (yInitForm_eq_X_pow_mul_yLeadingCoeff 0 p)
    rw [hp_init, hydeg_p, pow_one,
      show (X 0 : MvPolynomial (Fin 4) ℚ) * X 2 = X 0 ^ 1 * X 2 by rw [pow_one],
      yLeadingCoeff_X_pow_mul, yLeadingCoeff_X_of_ne (by decide)] at h1
    have h2 : yLeadingCoeff 0 (X 0 ^ 1 * yLeadingCoeff 0 p) = yLeadingCoeff 0 p := by
      rw [yLeadingCoeff_X_pow_mul, yLeadingCoeff_yLeadingCoeff]
    rw [show (X 0 : MvPolynomial (Fin 4) ℚ) ^ 1 = X 0 from pow_one _] at h2
    exact (h1.trans h2).symm
  have hp_ne0 : p ≠ 0 := fun h0 ↦
    (X_ne_zero (R := ℚ) (σ := Fin 4) 2) (by
      simpa [hlc_p] using congrArg (yLeadingCoeff (R := ℚ) 0) h0)
  have hp_irred : Irreducible p := by
    have hnot_unit : ¬ IsUnit p := by
      rintro ⟨u, hu⟩
      have h1 := congrArg (aeval (fun _ : Fin 4 ↦ (0 : ℚ))) (Units.mul_inv u)
      simp only [map_mul, hu, p] at h1
      simp at h1
    refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h ↦ hp_ne0 (hab.trans (by simp [h]))
    have hb0 : b ≠ 0 := fun h ↦ hp_ne0 (hab.trans (by simp [h]))
    have hdeg_ab : yDegree 0 a + yDegree 0 b = 1 := by rw [← yDegree_mul ha0 hb0, ← hab, hydeg_p]
    have hdiv_X2 : ∀ u v : MvPolynomial (Fin 4) ℚ, p = u * v → yDegree 0 u = 0 → IsUnit u := by
      intro u v huv hu0
      have hdvd : u ∣ X 2 := ⟨yLeadingCoeff 0 v, by
        rw [← yLeadingCoeff_eq_self_of_yDegree_eq_zero hu0, ← yLeadingCoeff_mul, ← huv, hlc_p]⟩
      rcases (MvPolynomial.prime_X (R := ℚ) (σ := Fin 4) (i := 2)).irreducible.dvd_iff.mp hdvd
        with hu_unit | hX2_ass
      · exact hu_unit
      · exfalso
        have hX2_13 : (X 2 : MvPolynomial (Fin 4) ℚ) ∣ X 1 * X 3 := by
          rw [show X 1 * X 3 = X 0 * X 2 - p by dsimp only [p]; ring]
          exact dvd_sub (dvd_mul_left _ _) (hX2_ass.dvd.trans ⟨v, huv⟩)
        obtain ⟨q, hq⟩ := hX2_13
        have heval := congrArg (aeval (fun i : Fin 4 ↦ if i = 2 then (0 : ℚ) else 1)) hq
        simp at heval
    rcases (by omega : yDegree 0 a = 0 ∨ yDegree 0 b = 0) with ha0' | hb0'
    · exact Or.inl (hdiv_X2 a b hab ha0')
    · exact Or.inr (hdiv_X2 b a (hab.trans (mul_comm a b)) hb0')
  have : IsDomain (MvPolynomial (Fin 4) ℚ ⧸ I_C4) :=
    (Ideal.Quotient.isDomain_iff_prime I_C4).mpr
      ((Ideal.span_singleton_prime hp_ne0).mpr hp_irred.prime)
  have heq := Ring.isEquidimensional_of_isDomain (MvPolynomial (Fin 4) ℚ ⧸ I_C4)
  have hm_compat : IsYCompatible (MonomialOrder.lex : MonomialOrder (Fin 4)) 0 :=
    isYCompatible_iff.mpr fun a b hab ↦ by
      rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
      exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hab⟩
  have hG_gb : (MonomialOrder.lex : MonomialOrder (Fin 4)).IsGroebnerBasis {p} I_C4 := by
    let m4 : MonomialOrder (Fin 4) := MonomialOrder.lex
    refine (m4.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun _ _ h0 ↦ m4.isUnit_leadingCoeff.2 h0)).2 ⟨Ideal.subset_span, fun f hf hf0 ↦ ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    refine ⟨p, Set.mem_singleton p, hp_ne0, ?_⟩
    rw [m4.degree_mul hp_ne0 (right_ne_zero_of_mul hf0)]; exact le_self_add
  have hC_eq : kmyCIdeal 0 I_C4 = Ideal.span {X 2} := by
    rw [hm_compat.kmyCIdeal_eq_span hG_gb, Set.image_singleton, hlc_p]
  have hN_eq : kmyNIdeal 0 I_C4 = ⊥ := by
    have hemp : {g ∈ ({p} : Set (MvPolynomial (Fin 4) ℚ)) | yDegree 0 g = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g ⟨hg1, hdeg⟩ ↦ by
        rw [Set.mem_singleton_iff.mp hg1, hydeg_p] at hdeg; exact one_ne_zero hdeg
    rw [hm_compat.kmyNIdeal_eq_span hG_gb, hemp, Ideal.span_empty]
  have hnd : IsNondegenerateKMY 0 I_C4 := by
    rw [isNondegenerateKMY_iff, hC_eq, hN_eq, Ideal.radical_bot_of_isReduced]
    refine ⟨fun hrad ↦ X_ne_zero 2 (Ideal.mem_bot.mp
        (hrad ▸ Ideal.le_radical (Ideal.subset_span rfl))), fun htop ↦ ?_⟩
    have h1 : (1 : MvPolynomial (Fin 4) ℚ) ∈ Ideal.span {(X 2 : MvPolynomial (Fin 4) ℚ)} :=
      htop ▸ trivial
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have heval := congrArg (aeval (fun i : Fin 4 ↦ if i = 2 then (0 : ℚ) else 1)) hq
    simp at heval
  obtain ⟨hht_C, hht_N, heq_C⟩ := nondegenerateKMY_height_and_equidimensional 0 heq hnd
  have hN_ht : (kmyNIdeal 0 I_C4).height = 0 := by rw [hN_eq, Ideal.height_bot]
  have hI_ht : I_C4.height = 1 := by rw [hht_N, hN_ht, zero_add]
  exact ⟨heq, hnd, hht_C.trans hI_ht, hI_ht, hN_ht, hht_C, hht_N, heq_C⟩

end HeightAndEquidimensionality

end Papers.arxiv_2502_08069

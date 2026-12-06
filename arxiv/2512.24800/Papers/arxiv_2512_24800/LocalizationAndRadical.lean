module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaresh Mahato, Sampad Das, and Manasi
   Mandal, "A Study of S-primary Ideals in Commutative Semirings", arXiv:2512.24800v1,
   https://arxiv.org/abs/2512.24800v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24800.Defs
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Mathlib.RingTheory.Localization.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.NatInt

/-!
# Localization Contraction, Minimal `S`-`k`-Primary Decomposition Uniqueness, and `S`-Radicals

Formalization of homomorphic colon transport, localization contraction `sContraction`, minimal
`S`-`k`-primary decompositions and their uniqueness theorem, and the `S`-radical `sRadical` in
commutative semirings from `main.tex` (`arXiv:2512.24800v1`).

## Main declarations

* `IsSKPrimary.colon_map_isKPrimary`, `colon_map_isKPrimary_witness_int`,
  `map_comap_colon_eq_of_surjective`, `map_comap_colon_eq_of_ringEquiv`,
  `IsSKPrimary.colon_mul_isSKPrimary`, `colon_mul_isSKPrimary_witness_int`.
* `sContraction`, `sContraction_def`, `sContraction_eq_saturationBy`, `mem_sContraction_iff`,
  `le_sContraction`, `sContraction_mono`, `sContraction_top`, `sContraction_bot_submonoid`,
  `sContraction_inf`, `sContraction_finsetInf`, `sContraction_colon_singleton`,
  `sContraction_radical`, `isPrime_sContraction_eq`, `isPrime_isPrime_sContraction`,
  `IsSPrime.isPrime_sContraction`, `IsSPrime.isPrime_map_localization`,
  `IsSPrime.sContraction_radical_eq`.
* `IsSKPrimaryDecomposition`, `isSKPrimaryDecomposition_def`, `isSKPrimaryDecomposition_iff`,
  `IsMinimalSKPrimaryDecomposition`, `isMinimalSKPrimaryDecomposition_def`,
  `isMinimalSKPrimaryDecomposition_iff`, `IsSPPrimary.sContraction_isPPrimary`,
  `IsSKPPrimary.sContraction_isPPrimary`, `isSKPrimaryDecomposition_bot_iff`,
  `isMinimalSKPrimaryDecomposition_bot_iff_isMinimalPrimaryDecomposition`,
  `IsMinimalSKPrimaryDecomposition.sContraction_radical_eq_iff`,
  `IsMinimalSKPrimaryDecomposition.setOf_sContraction_radical_eq`,
  `IsMinimalSKPrimaryDecomposition.image_sContraction_radical_eq`,
  `sContraction_isPPrimary_witness_int`, `isMinimalSKPrimaryDecomposition_span_sixty_int`,
  `isMinimalSKPrimaryDecomposition_span_sixty_nat`,
  `exists_redundant_component_satisfying_reversed_inclusion`,
  `exists_redundant_component_pairwise_distinct_radicals`.
* `sRadical`, `sRadical_def`, `mem_sRadical_iff`, `mem_sRadical_iff_pos`,
  `sRadical_eq_sContraction_radical`, `le_sRadical`, `sRadical_mono`, `sRadical_inf`,
  `sRadical_bot_submonoid`, `sRadical_powers_two_span_eighteen_nat`, `IsSPrime.isPrime_sRadical`,
  `IsSPrimary.isPrime_sRadical`, `IsSPPrimary.sRadical_eq`.

## Source correspondence

* `arXiv:2512.24800v1` (`main.tex`):
  - Proposition 1.11 (lines 322–329): `IsSKPrimary.colon_map_isKPrimary`,
    `colon_map_isKPrimary_witness_int`.
  - Note 1.12 (lines 347–362): `map_comap_colon_eq_of_surjective`,
    `map_comap_colon_eq_of_ringEquiv`.
  - Proposition 1.13 (lines 363–369): `IsSKPrimary.colon_mul_isSKPrimary`,
    `colon_mul_isSKPrimary_witness_int`.
  - Localization contraction & minimal `S`-`k`-primary decomposition (lines 379–405):
    `sContraction`, `mem_sContraction_iff`, `sContraction_bot_submonoid`,
    `IsSKPrimaryDecomposition`, `isSKPrimaryDecomposition_bot_iff`,
    `IsMinimalSKPrimaryDecomposition`,
    `isMinimalSKPrimaryDecomposition_bot_iff_isMinimalPrimaryDecomposition`.
  - Lemma 1.14 (lines 408–419): `IsSPPrimary.sContraction_isPPrimary`,
    `IsSKPPrimary.sContraction_isPPrimary`, `sContraction_isPPrimary_witness_int`.
  - Theorem 1.15 (Uniqueness Theorem, lines 420–437): `IsSPrime.isPrime_map_localization`,
    `IsMinimalSKPrimaryDecomposition.sContraction_radical_eq_iff`,
    `IsMinimalSKPrimaryDecomposition.setOf_sContraction_radical_eq`,
    `IsMinimalSKPrimaryDecomposition.image_sContraction_radical_eq`.
  - Section 2, Definition 2.1 & Example 2.2 (lines 440–458): `sRadical`, `mem_sRadical_iff_pos`,
    `sRadical_eq_sContraction_radical`, `sRadical_powers_two_span_eighteen_nat`.
  - Theorem 2.3 (lines 475–494): `IsSPrime.isPrime_sRadical`.
  - Theorem 2.4 (lines 495–512): `IsSPrimary.isPrime_sRadical`.
  - Remark 2.5 (lines 514–516): `IsSPPrimary.sRadical_eq`.

## Formalization notes

* In the definition of a minimal `S`-`k`-primary decomposition (lines 400–401), the irredundancy
  condition is written with reversed inclusion `S(A_i) ⊈ ⋂_{j ≠ i} S(A_j)`, whereas the proof of
  Theorem 1.15 (line 434) uses `x_i ∈ (⋂_{j ≠ i} S(A_j)) \ S(A_i)`, i.e.,
  `¬ (t.erase A).inf (sContraction S) ≤ sContraction S A`. On `ℤ` with `S = Submonoid.powers 2`,
  `exists_redundant_component_satisfying_reversed_inclusion` exhibits `A₁ = span {12}`,
  `A₂ = span {36}`, and `A₃ = span {5}` satisfying the reversed inequality for every component
  while `A₁` is redundant; on `ℚ[X, Y]` (`MvPolynomial (Fin 2) ℚ`) with `S = ⊥`,
  `exists_redundant_component_pairwise_distinct_radicals` shows that the redundant
  `S`-`k`-primary decomposition `(X Y) = (X, Y)^2 ⊓ (X) ⊓ (Y)` has pairwise distinct
  contracted radicals and pairwise incomparable contractions, satisfies the reversed inequality
  for every component, yet `(X, Y)` does not arise as `sContraction ⊥ (I.colon {x}).radical`
  for any `x`. `IsMinimalSKPrimaryDecomposition` uses the irredundancy condition matching
  line 434.
-/

public section

namespace Papers.arxiv_2512_24800

open _root_.Ideal

/-! ### Colon transport under homomorphisms and element multiplication -/

section ColonTransport

/-- If `f : R →+* R'` is a homomorphism of commutative semirings and `A` is an
`(S.map f)`-`k`-primary ideal of `R'`, then there exists `s ∈ S` such that `A.colon {f s}` is
primary and subtractive, and for every `s ∈ S`, `((A.comap f).colon {s}).map f` is contained in
both `A.colon {f s}` and `((A.comap f).map f).colon {f s}`. -/
theorem IsSKPrimary.colon_map_isKPrimary {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (f : R →+* R') {S : Submonoid R} {A : Ideal R'} (hA : IsSKPrimary A (S.map f)) :
    (∃ s ∈ S, (A.colon {f s}).IsPrimary ∧ (A.colon {f s}).IsSubtractive) ∧
      ∀ s ∈ S,
        ((A.comap f).colon {s}).map f ≤ ((A.comap f).map f).colon {f s} ∧
          ((A.comap f).colon {s}).map f ≤ A.colon {f s} := by
  refine ⟨?_, fun s _ ↦ ?_⟩
  · obtain ⟨s', hs', hprim, hsub⟩ :=
      (isSKPrimary_iff_exists_colon_isPrimary hA.isSubtractive hA.disjoint).mp hA
    obtain ⟨s, hsS, rfl⟩ := hs'
    exact ⟨s, hsS, hprim, hsub⟩
  · have hle : ((A.comap f).colon {s}).map f ≤ ((A.comap f).map f).colon {f s} := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
      rw [mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
      exact mem_map_of_mem f hx
    refine ⟨hle, hle.trans (Submodule.colon_mono (Ideal.map_comap_le) Set.Subset.rfl)⟩

/-- When `f : R →+* R'` is surjective, mapping `(A.comap f).colon {s}` along `f` recovers
`A.colon {f s}` (equivalently `((A.comap f).map f).colon {f s}`). -/
theorem map_comap_colon_eq_of_surjective {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (f : R →+* R') (hf : Function.Surjective f) (A : Ideal R') (s : R) :
    ((A.comap f).colon {s}).map f = A.colon {f s} ∧
      ((A.comap f).colon {s}).map f = ((A.comap f).map f).colon {f s} := by
  have heq : ((A.comap f).colon {s}).map f = A.colon {f s} := by
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
      rw [mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
      exact hx
    · obtain ⟨y₁, rfl⟩ := hf y
      rw [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul] at hy
      have hy₁ : y₁ ∈ (A.comap f).colon {s} :=
        Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact hy)
      exact mem_map_of_mem f hy₁
  exact ⟨heq, heq.trans (by rw [Ideal.map_comap_of_surjective f hf A])⟩

/-- For a ring equivalence `e : R ≃+* R'`, mapping `(A.comap e.toRingHom).colon {s}` along `e`
equals `A.colon {e s}` and `((A.comap e.toRingHom).map e.toRingHom).colon {e s}`. -/
theorem map_comap_colon_eq_of_ringEquiv {R R' : Type*} [CommSemiring R] [CommSemiring R']
    (e : R ≃+* R') (A : Ideal R') (s : R) :
    ((A.comap e.toRingHom).colon {s}).map e.toRingHom = A.colon {e s} ∧
      ((A.comap e.toRingHom).colon {s}).map e.toRingHom =
        ((A.comap e.toRingHom).map e.toRingHom).colon {e s} :=
  map_comap_colon_eq_of_surjective e.toRingHom e.surjective A s

/-- If `A` is `S`-`k`-primary and `s * x ∉ A` for all `s ∈ S`, then `A.colon {s * x}` is
`S`-`k`-primary for every `s ∈ S`, and there exists `r ∈ S` such that
`r * y ∈ A.radical` for all `y ∈ (A.colon {s * x}).radical` and
`A.radical ≤ (A.colon {s * x}).radical` for every `s ∈ S`. -/
theorem IsSKPrimary.colon_mul_isSKPrimary {R : Type*} [CommSemiring R] {A : Ideal R}
    {S : Submonoid R} (hA : IsSKPrimary A S) {x : R} (hx : ∀ s ∈ S, s * x ∉ A) :
    (∀ s ∈ S, IsSKPrimary (A.colon {s * x}) S) ∧
      ∃ r ∈ S, ∀ s ∈ S,
        (∀ y ∈ (A.colon {s * x}).radical, r * y ∈ A.radical) ∧
          A.radical ≤ (A.colon {s * x}).radical := by
  obtain ⟨hA_sub, hdisj, r₀, hr₀S, hmul⟩ := hA
  refine ⟨fun s hsS ↦ ⟨isSubtractive_colon_singleton hA_sub (s * x), ?_, r₀, hr₀S, ?_⟩,
    r₀, hr₀S, fun s hsS ↦ ⟨?_, Ideal.radical_mono Ideal.le_colon⟩⟩
  · refine Set.disjoint_left.mpr fun t ht htS ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc] at ht
    exact hx (t * s) (S.mul_mem htS hsS) ht
  · intro a b hab
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hab ⊢
    rcases hmul ((show (s * x * a) * b = (a * b) * (s * x) by ring) ▸ hab) with ha | hb
    · exact Or.inl ((show (r₀ * a) * (s * x) = r₀ * (s * x * a) by ring) ▸ ha)
    · exact Or.inr (Ideal.radical_mono Ideal.le_colon hb)
  · intro y hy
    obtain ⟨n, hn⟩ := mem_radical_iff.mp hy
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hn
    rcases hmul hn with hsx | hryn
    · exfalso
      exact hx (r₀ * s) (S.mul_mem hr₀S hsS)
        ((show (r₀ * s) * x = r₀ * (s * x) by ring) ▸ hsx)
    · obtain ⟨k, hk⟩ := mem_radical_iff.mp hryn
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso
          rw [pow_zero, mul_one] at hn
          exact hx s hsS hn
        · exact hpos
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exfalso
          rw [pow_zero] at hk
          exact Set.disjoint_left.mp hdisj hk S.one_mem
        · exact hpos
      refine mem_radical_iff.mpr ⟨n * k, ?_⟩
      have hpow : (r₀ * y) ^ (n * k) = r₀ ^ (n * k - k) * (r₀ * y ^ n) ^ k := by
        rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add, ← pow_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn_pos)]
      exact hpow ▸ A.mul_mem_left _ hk

/-- Positive non-vacuity witness on `ℤ` for `IsSKPrimary.colon_map_isKPrimary` using
`f = RingHom.id ℤ`, `S = Submonoid.powers 2`, and `A = span {12}`. -/
theorem colon_map_isKPrimary_witness_int :
    let f : ℤ →+* ℤ := RingHom.id ℤ
    let S : Submonoid ℤ := Submonoid.powers 2
    let A : Ideal ℤ := span {(12 : ℤ)}
    IsSKPrimary A (S.map f) ∧
      ((∃ s ∈ S, (A.colon {f s}).IsPrimary ∧ (A.colon {f s}).IsSubtractive) ∧
        ∀ s ∈ S,
          ((A.comap f).colon {s}).map f ≤ ((A.comap f).map f).colon {f s} ∧
            ((A.comap f).colon {s}).map f ≤ A.colon {f s}) := by
  intro f S A
  have hmap : S.map f = S := by ext x; simp [f]
  have hA : IsSKPrimary A (S.map f) := by rw [hmap]; exact isSKPrimary_powers_two_span_twelve_int
  exact ⟨hA, IsSKPrimary.colon_map_isKPrimary f hA⟩

/-- Positive non-vacuity witness on `ℤ` for `IsSKPrimary.colon_mul_isSKPrimary` using
`S = Submonoid.powers 2`, `A = span {36}`, and `x = 3`. -/
theorem colon_mul_isSKPrimary_witness_int :
    let S : Submonoid ℤ := Submonoid.powers 2
    let A : Ideal ℤ := span {(36 : ℤ)}
    let x : ℤ := 3
    IsSKPrimary A S ∧ (∀ s ∈ S, s * x ∉ A) ∧
      ((∀ s ∈ S, IsSKPrimary (A.colon {s * x}) S) ∧
        ∃ r ∈ S, ∀ s ∈ S,
          (∀ y ∈ (A.colon {s * x}).radical, r * y ∈ A.radical) ∧
            A.radical ≤ (A.colon {s * x}).radical) := by
  intro S A x
  have hA : IsSKPrimary A S := isSKPPrimary_inf_witness_int.2.2.1.isSKPrimary
  have hx : ∀ s ∈ S, s * x ∉ A := by
    intro s hs hsx
    rw [Submonoid.mem_powers_iff] at hs
    obtain ⟨k, rfl⟩ := hs
    rw [mem_span_singleton] at hsx
    obtain ⟨q, hq⟩ := hsx
    have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ k :=
      ⟨4 * q, by change (2 : ℤ) ^ k * 3 = 36 * q at hq; linarith⟩
    have h3n : (3 : ℕ) ∣ 2 ^ k := by simpa using Int.natAbs_dvd_natAbs.mpr h3
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3n
    omega
  exact ⟨hA, hx, IsSKPrimary.colon_mul_isSKPrimary hA hx⟩

end ColonTransport

/-! ### Localization contraction and minimal `S`-`k`-primary decomposition -/

section SContraction

variable {R : Type*} [CommSemiring R]

/-- The localization contraction `S(I) = (I.map (algebraMap R (Localization S))).comap
(algebraMap R (Localization S))` of an ideal `I` with respect to `S : Submonoid R`. -/
@[expose] noncomputable def sContraction (S : Submonoid R) (I : Ideal R) : Ideal R :=
  (I.map (algebraMap R (Localization S))).comap (algebraMap R (Localization S))

/-- Definitional expansion of `sContraction`. -/
theorem sContraction_def (S : Submonoid R) (I : Ideal R) :
    sContraction S I =
      (I.map (algebraMap R (Localization S))).comap (algebraMap R (Localization S)) := rfl

/-- `sContraction S I` coincides with the submodule saturation `I.saturationBy S`. -/
theorem sContraction_eq_saturationBy (S : Submonoid R) (I : Ideal R) :
    sContraction S I = I.saturationBy S :=
  comap_map_algebraMap_eq_saturationBy S (Localization S) I

/-- Membership in `sContraction S I`: `x ∈ sContraction S I` iff `s * x ∈ I` for some `s ∈ S`. -/
@[simp, grind =]
theorem mem_sContraction_iff {S : Submonoid R} {I : Ideal R} {x : R} :
    x ∈ sContraction S I ↔ ∃ s ∈ S, s * x ∈ I := by
  rw [sContraction_eq_saturationBy, Submodule.mem_saturationBy_iff]
  simp only [smul_eq_mul]

/-- Every ideal `I` is contained in `sContraction S I`. -/
theorem le_sContraction (S : Submonoid R) (I : Ideal R) : I ≤ sContraction S I :=
  fun x hx ↦ mem_sContraction_iff.mpr ⟨1, S.one_mem, by simpa only [one_mul] using hx⟩

/-- Localization contraction `sContraction S` is monotone in the ideal argument. -/
theorem sContraction_mono (S : Submonoid R) : Monotone (sContraction S) :=
  fun _ _ hIJ _ hx ↦ by
    obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
    exact mem_sContraction_iff.mpr ⟨s, hs, hIJ hsx⟩

/-- Contracting the unit ideal `⊤` yields `⊤`. -/
@[simp]
theorem sContraction_top (S : Submonoid R) : sContraction S ⊤ = ⊤ :=
  eq_top_iff.mpr (le_sContraction S ⊤)

/-- Contracting with respect to the trivial submonoid `⊥ = {1}` leaves every ideal unchanged. -/
@[simp]
theorem sContraction_bot_submonoid (I : Ideal R) : sContraction ⊥ I = I := by
  ext x
  simp only [mem_sContraction_iff, Submonoid.mem_bot, exists_eq_left, one_mul]

/-- Localization contraction distributes over binary ideal intersections. -/
theorem sContraction_inf (S : Submonoid R) (I J : Ideal R) :
    sContraction S (I ⊓ J) = sContraction S I ⊓ sContraction S J := by
  refine le_antisymm
    (le_inf (sContraction_mono S inf_le_left) (sContraction_mono S inf_le_right)) fun x hx ↦ ?_
  obtain ⟨s₁, hs₁, hx₁⟩ := mem_sContraction_iff.mp hx.1
  obtain ⟨s₂, hs₂, hx₂⟩ := mem_sContraction_iff.mp hx.2
  exact mem_sContraction_iff.mpr ⟨s₁ * s₂, S.mul_mem hs₁ hs₂,
    (show (s₁ * s₂) * x = s₂ * (s₁ * x) by ring) ▸ I.mul_mem_left s₂ hx₁,
    (show (s₁ * s₂) * x = s₁ * (s₂ * x) by ring) ▸ J.mul_mem_left s₁ hx₂⟩

/-- Localization contraction distributes over finite infima of ideals. -/
theorem sContraction_finsetInf {ι : Type*} (S : Submonoid R) (t : Finset ι) (f : ι → Ideal R) :
    sContraction S (t.inf f) = t.inf (fun i ↦ sContraction S (f i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, sContraction_top]
  | insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, sContraction_inf, ih]

/-- Localization contraction commutes with singleton colon division. -/
theorem sContraction_colon_singleton (S : Submonoid R) (I : Ideal R) (x : R) :
    sContraction S (I.colon {x}) = (sContraction S I).colon {x} := by
  ext y
  simp only [mem_sContraction_iff, Submodule.mem_colon_singleton, smul_eq_mul,
    mul_left_comm, mul_assoc]

/-- Localization contraction commutes with taking radicals:
`sContraction S I.radical = (sContraction S I).radical`. -/
theorem sContraction_radical (S : Submonoid R) (I : Ideal R) :
    sContraction S I.radical = (sContraction S I).radical := by
  ext x
  simp only [mem_sContraction_iff, mem_radical_iff]
  constructor
  · rintro ⟨s, hs, n, hsn⟩
    rw [mul_pow] at hsn
    exact ⟨n, s ^ n, S.pow_mem hs n, hsn⟩
  · rintro ⟨n, s, hs, hsn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, mul_one] at hsn
      refine ⟨s, hs, 1, ?_⟩
      rw [pow_one]
      exact I.mul_mem_right x hsn
    · refine ⟨s, hs, n, ?_⟩
      have hpow : (s * x) ^ n = s ^ (n - 1) * (s * x ^ n) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      exact hpow ▸ I.mul_mem_left _ hsn

/-- If `P` is a prime ideal disjoint from `S`, then `sContraction S P = P`. -/
theorem isPrime_sContraction_eq {P : Ideal R} (hP : P.IsPrime) {S : Submonoid R}
    (hdisj : Disjoint (P : Set R) S) : sContraction S P = P := by
  refine le_antisymm (fun x hx ↦ ?_) (le_sContraction S P)
  obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
  exact (hP.mem_or_mem hsx).resolve_left fun hsP ↦ Set.disjoint_left.mp hdisj hsP hs

/-- If `P` is a prime ideal disjoint from `S`, then `sContraction S P` is prime. -/
theorem isPrime_isPrime_sContraction {P : Ideal R} (hP : P.IsPrime) {S : Submonoid R}
    (hdisj : Disjoint (P : Set R) S) : (sContraction S P).IsPrime := by
  rw [isPrime_sContraction_eq hP hdisj]
  exact hP

/-- If `P` is `S`-prime, then `sContraction S P` is prime. -/
theorem IsSPrime.isPrime_sContraction {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) :
    (sContraction S P).IsPrime := by
  obtain ⟨hdisj, r, hrS, hmul⟩ := hP
  refine Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨s, hs, hs1⟩ := mem_sContraction_iff.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
    rw [mul_one] at hs1
    exact Set.disjoint_left.mp hdisj hs1 hs
  · obtain ⟨s, hs, hsab⟩ := mem_sContraction_iff.mp hab
    rcases hmul ((show (s * a) * b = s * (a * b) by ring) ▸ hsab) with ha | hb
    · exact Or.inl (mem_sContraction_iff.mpr ⟨r * s, S.mul_mem hrS hs,
        (show (r * s) * a = r * (s * a) by ring) ▸ ha⟩)
    · exact Or.inr (mem_sContraction_iff.mpr ⟨r, hrS, hb⟩)

/-- If `P` is `S`-prime, then its extension `P.map (algebraMap R (Localization S))` is prime. -/
theorem IsSPrime.isPrime_map_localization {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) :
    (P.map (algebraMap R (Localization S))).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : R) ∈ sContraction S P := by
      rw [sContraction_def, mem_comap, map_one, htop]
      exact Submodule.mem_top
    obtain ⟨s, hs, hs1⟩ := mem_sContraction_iff.mp h1
    rw [mul_one] at hs1
    exact Set.disjoint_left.mp hP.disjoint hs1 hs
  · obtain ⟨⟨a, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    obtain ⟨⟨b, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective S y
    dsimp only at hxy ⊢
    have hmem : a * b ∈ sContraction S P := by
      rw [sContraction_def, mem_comap, map_mul]
      have hmul : algebraMap R (Localization S) a * algebraMap R (Localization S) b =
          algebraMap R (Localization S) (s₁ * s₂) *
            (IsLocalization.mk' (Localization S) a s₁ *
              IsLocalization.mk' (Localization S) b s₂) := by
        rw [map_mul, ← IsLocalization.mk'_spec (M := S) (Localization S) a s₁,
          ← IsLocalization.mk'_spec (M := S) (Localization S) b s₂]
        ring
      rw [hmul]
      exact (P.map (algebraMap R (Localization S))).mul_mem_left _ hxy
    rcases hP.isPrime_sContraction.mem_or_mem hmem with ha | hb
    · refine Or.inl ?_
      rw [sContraction_def, mem_comap] at ha
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact (P.map (algebraMap R (Localization S))).mul_mem_right _ ha
    · refine Or.inr ?_
      rw [sContraction_def, mem_comap] at hb
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact (P.map (algebraMap R (Localization S))).mul_mem_right _ hb

/-- If `P` is `S`-prime, then `sContraction S P.radical = sContraction S P`. -/
theorem IsSPrime.sContraction_radical_eq {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) :
    sContraction S P.radical = sContraction S P := by
  refine le_antisymm (fun x hx ↦ ?_) (sContraction_mono S le_radical)
  rw [sContraction_radical] at hx
  obtain ⟨n, hxn⟩ := mem_radical_iff.mp hx
  exact (hP.isPrime_sContraction).mem_of_pow_mem n hxn

/-- If `A` is `S`-`P`-primary, then `sContraction S A` is `(sContraction S P)`-primary. -/
theorem IsSPPrimary.sContraction_isPPrimary {A P : Ideal R} {S : Submonoid R}
    (h : IsSPPrimary A S P) : (sContraction S A).IsPPrimary (sContraction S P) := by
  have hrad : (sContraction S A).radical = sContraction S P := by
    rw [← sContraction_radical, h.radical_eq]
  refine ⟨Ideal.isPrimary_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩, hrad⟩
  · obtain ⟨s, hs, hs1⟩ := mem_sContraction_iff.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
    rw [mul_one] at hs1
    exact Set.disjoint_left.mp h.isSPrimary.disjoint hs1 hs
  · obtain ⟨s, hs, hsab⟩ := mem_sContraction_iff.mp hab
    obtain ⟨_, r, hrS, hmul⟩ := h.isSPrimary
    rcases hmul ((show (s * a) * b = s * (a * b) by ring) ▸ hsab) with ha | hb
    · exact Or.inl (mem_sContraction_iff.mpr ⟨r * s, S.mul_mem hrS hs,
        (show (r * s) * a = r * (s * a) by ring) ▸ ha⟩)
    · rw [← sContraction_radical]
      exact Or.inr (mem_sContraction_iff.mpr ⟨r, hrS, hb⟩)

/-- If `A` is `S`-`k`-`P`-primary, then `sContraction S A` is `(sContraction S P)`-primary. -/
theorem IsSKPPrimary.sContraction_isPPrimary {A P : Ideal R} {S : Submonoid R}
    (h : IsSKPPrimary A S P) : (sContraction S A).IsPPrimary (sContraction S P) :=
  h.isSPPrimary.sContraction_isPPrimary

/-- A finite family `t : Finset (Ideal R)` is an `S`-`k`-primary decomposition of `I` when
`t.inf id = I` and every `Q ∈ t` is `S`-`k`-primary. -/
@[expose] def IsSKPrimaryDecomposition (I : Ideal R) (S : Submonoid R)
    (t : Finset (Ideal R)) : Prop :=
  t.inf id = I ∧ ∀ Q ∈ t, IsSKPrimary Q S

/-- Definitional expansion of `IsSKPrimaryDecomposition`. -/
theorem isSKPrimaryDecomposition_def (I : Ideal R) (S : Submonoid R) (t : Finset (Ideal R)) :
    IsSKPrimaryDecomposition I S t = (t.inf id = I ∧ ∀ Q ∈ t, IsSKPrimary Q S) := rfl

/-- Equivalence characterization of `IsSKPrimaryDecomposition`. -/
@[grind =]
theorem isSKPrimaryDecomposition_iff {I : Ideal R} {S : Submonoid R} {t : Finset (Ideal R)} :
    IsSKPrimaryDecomposition I S t ↔ t.inf id = I ∧ ∀ Q ∈ t, IsSKPrimary Q S := Iff.rfl

/-- A finite family `t : Finset (Ideal R)` is a minimal `S`-`k`-primary decomposition of `I` when
it is an `S`-`k`-primary decomposition of `I`, the contracted radicals `sContraction S A.radical`
for `A ∈ t` are pairwise distinct, and no `sContraction S A` contains the intersection of
`sContraction S B` for `B ∈ t.erase A`. -/
@[expose] def IsMinimalSKPrimaryDecomposition (I : Ideal R) (S : Submonoid R)
    (t : Finset (Ideal R)) : Prop :=
  IsSKPrimaryDecomposition I S t ∧
    (t : Set (Ideal R)).Pairwise (fun A B ↦ sContraction S A.radical ≠ sContraction S B.radical) ∧
    ∀ A ∈ t, ¬ (t.erase A).inf (sContraction S) ≤ sContraction S A

/-- Definitional expansion of `IsMinimalSKPrimaryDecomposition`. -/
theorem isMinimalSKPrimaryDecomposition_def (I : Ideal R) (S : Submonoid R)
    (t : Finset (Ideal R)) :
    IsMinimalSKPrimaryDecomposition I S t =
      (IsSKPrimaryDecomposition I S t ∧
        (t : Set (Ideal R)).Pairwise
          (fun A B ↦ sContraction S A.radical ≠ sContraction S B.radical) ∧
        ∀ A ∈ t, ¬ (t.erase A).inf (sContraction S) ≤ sContraction S A) := rfl

/-- Equivalence characterization of `IsMinimalSKPrimaryDecomposition`. -/
@[grind =]
theorem isMinimalSKPrimaryDecomposition_iff {I : Ideal R} {S : Submonoid R}
    {t : Finset (Ideal R)} :
    IsMinimalSKPrimaryDecomposition I S t ↔
      IsSKPrimaryDecomposition I S t ∧
        (t : Set (Ideal R)).Pairwise
          (fun A B ↦ sContraction S A.radical ≠ sContraction S B.radical) ∧
        ∀ A ∈ t, ¬ (t.erase A).inf (sContraction S) ≤ sContraction S A := Iff.rfl

/-- For `S = ⊥`, `IsSPPrimary A ⊥ P` coincides with `A.IsPPrimary P`. -/
theorem isSPPrimary_bot_iff {A P : Ideal R} : IsSPPrimary A ⊥ P ↔ A.IsPPrimary P := by
  rw [isSPPrimary_iff, Ideal.isPPrimary_iff, isSPrimary_bot_iff_isPrimary]

/-- For `S = ⊥`, an `S`-`k`-primary decomposition is a finite intersection equal to `I` whose
components are primary and subtractive. -/
theorem isSKPrimaryDecomposition_bot_iff {I : Ideal R} {t : Finset (Ideal R)} :
    IsSKPrimaryDecomposition I ⊥ t ↔
      t.inf id = I ∧ ∀ Q ∈ t, Q.IsPrimary ∧ Q.IsSubtractive := by
  simp only [isSKPrimaryDecomposition_iff, isSKPrimary_iff,
    isSPrimary_bot_iff_isPrimary, and_comm]

private lemma prime_mem_of_finsetInf_eq {ι : Type*} (u : Finset ι) (f : ι → Ideal R)
    {Q : Ideal R} (hQ : Q.IsPrime) (hu : u.inf f = Q) : ∃ i ∈ u, f i = Q := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at hu
    exact False.elim (hQ.ne_top hu.symm)
  | insert a s _ ih =>
    rw [Finset.inf_insert] at hu
    have hmul : f a * s.inf f ≤ Q := hu ▸ Ideal.mul_le_inf
    rcases hQ.mul_le.mp hmul with hfa | hs
    · exact ⟨a, Finset.mem_insert_self a s, le_antisymm hfa (hu ▸ inf_le_left)⟩
    · obtain ⟨i, his, hfi⟩ := ih (le_antisymm hs (hu ▸ inf_le_right))
      exact ⟨i, Finset.mem_insert_of_mem his, hfi⟩

/-- **Uniqueness Theorem for Minimal `S`-`k`-Primary Decompositions.**
In a commutative semiring `R` (generalizing the paper's additively cancellative, yoked,
`S`-Noetherian setting), if `t` is a minimal `S`-`k`-primary decomposition of `I`, then an ideal `Q`
equals `sContraction S A.radical` for some `A ∈ t` if and only if `Q` is prime and
`Q = sContraction S (I.colon {x}).radical` for some `x : R`. -/
theorem IsMinimalSKPrimaryDecomposition.sContraction_radical_eq_iff
    {S : Submonoid R} {I : Ideal R} {t : Finset (Ideal R)}
    (ht : IsMinimalSKPrimaryDecomposition I S t) (Q : Ideal R) :
    (∃ A ∈ t, sContraction S A.radical = Q) ↔
      Q.IsPrime ∧ ∃ x : R, sContraction S (I.colon {x}).radical = Q := by
  classical
  obtain ⟨⟨hinf, hskp⟩, hdist, hirred⟩ := ht
  have hpprim : ∀ A ∈ t, (sContraction S A).IsPPrimary (sContraction S A.radical) :=
    fun A hA ↦ (hskp A hA).isSPrimary.isSPPrimary_radical.sContraction_isPPrimary
  have hcolon_rad (x : R) :
      sContraction S (I.colon {x}).radical =
        (t.filter (fun A ↦ x ∉ sContraction S A)).inf (fun A ↦ sContraction S A.radical) := by
    have h1 : sContraction S (I.colon {x}).radical =
        t.inf (fun A ↦ ((sContraction S A).colon {x}).radical) := by
      rw [sContraction_radical, sContraction_colon_singleton, ← hinf, sContraction_finsetInf]
      dsimp only [id_eq]
      have hcolon_inf (u : Finset (Ideal R)) :
          (u.inf (sContraction S)).colon {x} = u.inf (fun A ↦ (sContraction S A).colon {x}) := by
        induction u using Finset.induction_on with
        | empty =>
          rw [Finset.inf_empty, Finset.inf_empty]
          ext y
          simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_top]
        | insert a s _ ih =>
          rw [Finset.inf_insert, Finset.inf_insert, ← ih]
          ext y
          simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_inf]
      have hrad_inf (u : Finset (Ideal R)) :
          (u.inf (fun A ↦ (sContraction S A).colon {x})).radical =
            u.inf (fun A ↦ ((sContraction S A).colon {x}).radical) := by
        induction u using Finset.induction_on with
        | empty => simp only [Finset.inf_empty, radical_top]
        | insert a s _ ih =>
          rw [Finset.inf_insert, Finset.inf_insert, radical_inf, ih]
      rw [hcolon_inf, hrad_inf]
    rw [h1]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf fun A hA ↦ ?_
      obtain ⟨hAt, hxA⟩ := Finset.mem_filter.mp hA
      exact (Finset.inf_le hAt).trans_eq ((hpprim A hAt).colon_singleton_of_notMem hxA).radical_eq
    · refine Finset.le_inf fun A hAt ↦ ?_
      by_cases hxA : x ∈ sContraction S A
      · have htop : (sContraction S A).colon {x} = ⊤ := eq_top_iff.mpr fun r _ ↦
          Submodule.mem_colon_singleton.mpr
            (by rw [smul_eq_mul]; exact (sContraction S A).mul_mem_left r hxA)
        rw [htop, radical_top]
        exact le_top
      · exact (Finset.inf_le (Finset.mem_filter.mpr ⟨hAt, hxA⟩)).trans_eq
          ((hpprim A hAt).colon_singleton_of_notMem hxA).radical_eq.symm
  constructor
  · rintro ⟨A, hAt, rfl⟩
    refine ⟨(hpprim A hAt).isPrime, ?_⟩
    obtain ⟨x, hx_erase, hxA⟩ := IsConcreteLE.not_le_iff_exists.mp (hirred A hAt)
    refine ⟨x, ?_⟩
    rw [hcolon_rad]
    have hfilt : t.filter (fun B ↦ x ∉ sContraction S B) = {A} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hBt, hxB⟩
        by_contra hBA
        exact hxB ((Submodule.mem_finsetInf.mp hx_erase) B (Finset.mem_erase.mpr ⟨hBA, hBt⟩))
      · rintro rfl
        exact ⟨hAt, hxA⟩
    rw [hfilt, Finset.inf_singleton]
  · rintro ⟨hQ, x, hx⟩
    rw [hcolon_rad] at hx
    obtain ⟨A, hAfilt, hAQ⟩ := prime_mem_of_finsetInf_eq _ _ hQ hx
    exact ⟨A, (Finset.mem_filter.mp hAfilt).1, hAQ⟩

/-- Set-equality form of the uniqueness theorem for minimal `S`-`k`-primary decompositions. -/
theorem IsMinimalSKPrimaryDecomposition.setOf_sContraction_radical_eq
    {S : Submonoid R} {I : Ideal R} {t : Finset (Ideal R)}
    (ht : IsMinimalSKPrimaryDecomposition I S t) :
    {Q : Ideal R | ∃ A ∈ t, sContraction S A.radical = Q} =
      {Q : Ideal R | Q.IsPrime ∧ ∃ x : R, sContraction S (I.colon {x}).radical = Q} :=
  Set.ext ht.sContraction_radical_eq_iff

/-- The set `{sContraction S A.radical | A ∈ t}` of contracted prime radicals is independent of the
choice of minimal `S`-`k`-primary decomposition `t` of `I`. -/
theorem IsMinimalSKPrimaryDecomposition.image_sContraction_radical_eq
    {S : Submonoid R} {I : Ideal R} {t₁ t₂ : Finset (Ideal R)}
    (ht₁ : IsMinimalSKPrimaryDecomposition I S t₁)
    (ht₂ : IsMinimalSKPrimaryDecomposition I S t₂) :
    (fun A : Ideal R ↦ sContraction S A.radical) '' (t₁ : Set (Ideal R)) =
      (fun A : Ideal R ↦ sContraction S A.radical) '' (t₂ : Set (Ideal R)) := by
  ext Q
  simp only [Set.mem_image, Finset.mem_coe]
  rw [ht₁.sContraction_radical_eq_iff, ht₂.sContraction_radical_eq_iff]

end SContraction

section MinimalDecompositionBot

/-- In a commutative ring, a minimal `⊥`-`k`-primary decomposition coincides with an ordinary
minimal primary decomposition `I.IsMinimalPrimaryDecomposition t`. -/
theorem isMinimalSKPrimaryDecomposition_bot_iff_isMinimalPrimaryDecomposition
    {R : Type*} [CommRing R] {I : Ideal R} {t : Finset (Ideal R)} :
    IsMinimalSKPrimaryDecomposition I ⊥ t ↔ I.IsMinimalPrimaryDecomposition t := by
  rw [isMinimalSKPrimaryDecomposition_iff, isSKPrimaryDecomposition_bot_iff,
    Ideal.isMinimalPrimaryDecomposition_iff_ideal]
  have hsub : ∀ Q : Ideal R, Q.IsSubtractive := fun _ ↦ inferInstance
  have hsc : sContraction (⊥ : Submonoid R) = id := funext sContraction_bot_submonoid
  simp only [hsub, and_true, sContraction_bot_submonoid, hsc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, fun Q hQ ↦ h4 Q hQ⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, fun A hA ↦ @h4 A hA⟩⟩

end MinimalDecompositionBot

section MinimalDecompositionWitness

/-- Positive non-vacuity witness on `ℤ` for `IsSPPrimary.sContraction_isPPrimary` and
`IsSKPPrimary.sContraction_isPPrimary`: with `S = Submonoid.powers 2`, `A = span {12}`, and
`P = span {6}`, `A` is `S`-`k`-`P`-primary (hence `S`-`P`-primary) and
`sContraction S A = span {3}` is `(sContraction S P)`-primary with `sContraction S P = span {3}`. -/
theorem sContraction_isPPrimary_witness_int :
    let S : Submonoid ℤ := Submonoid.powers 2
    let A : Ideal ℤ := span {(12 : ℤ)}
    let P : Ideal ℤ := span {(6 : ℤ)}
    IsSKPPrimary A S P ∧ IsSPPrimary A S P ∧
      (sContraction S A).IsPPrimary (sContraction S P) ∧
      sContraction S A = span {(3 : ℤ)} ∧ sContraction S P = span {(3 : ℤ)} := by
  intro S A P
  have hskp : IsSKPPrimary A S P := isSKPPrimary_inf_witness_int.2.1
  have h12_sc : sContraction S A = span {(3 : ℤ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
      rw [Submonoid.mem_powers_iff] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [mem_span_singleton] at hsx ⊢
      have hcop : IsCoprime (3 : ℤ) 2 := ⟨-1, 2, by norm_num⟩
      exact (hcop.pow_right (n := k)).dvd_of_dvd_mul_left (dvd_trans ⟨4, by norm_num⟩ hsx)
    · exact mem_sContraction_iff.mpr ⟨4, ⟨2, by norm_num⟩, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩
  have h6_sc : sContraction S P = span {(3 : ℤ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
      rw [Submonoid.mem_powers_iff] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [mem_span_singleton] at hsx ⊢
      have hcop : IsCoprime (3 : ℤ) 2 := ⟨-1, 2, by norm_num⟩
      exact (hcop.pow_right (n := k)).dvd_of_dvd_mul_left (dvd_trans ⟨2, by norm_num⟩ hsx)
    · exact mem_sContraction_iff.mpr
        ⟨2, ⟨1, pow_one 2⟩, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩
  exact ⟨hskp, hskp.isSPPrimary, hskp.sContraction_isPPrimary, h12_sc, h6_sc⟩

/-- Positive non-vacuity witness on `ℤ`: `{span {12}, span {5}}` is a minimal
`(Submonoid.powers 2)`-`k`-primary decomposition of `span {60}`. -/
theorem isMinimalSKPrimaryDecomposition_span_sixty_int :
    IsMinimalSKPrimaryDecomposition (span {(60 : ℤ)}) (Submonoid.powers 2)
      ({span {(12 : ℤ)}, span {(5 : ℤ)}} : Finset (Ideal ℤ)) := by
  have h5_prime : (span {(5 : ℤ)}).IsPrime :=
    (span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr (by decide))
  have h5_disj : Disjoint (span {(5 : ℤ)} : Set ℤ) (Submonoid.powers (2 : ℤ)) := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, mem_span_singleton] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, rfl⟩ := hxS
    have h52 : (5 : ℕ) ∣ 2 ^ n := by
      have := Int.natAbs_dvd_natAbs.mpr hx
      simpa using this
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h52
    omega
  have h5_skp : IsSKPrimary (span {(5 : ℤ)}) (Submonoid.powers 2) :=
    ⟨inferInstance, (Papers.arxiv_2512_24800.IsPrime.isSPrime h5_prime h5_disj).isSPrimary⟩
  have h12_sc : sContraction (Submonoid.powers 2) (span {(12 : ℤ)}) = span {(3 : ℤ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
      rw [Submonoid.mem_powers_iff] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [mem_span_singleton] at hsx ⊢
      have hcop0 : IsCoprime (3 : ℤ) 2 := ⟨-1, 2, by norm_num⟩
      exact (hcop0.pow_right (n := k)).dvd_of_dvd_mul_left (dvd_trans ⟨4, by norm_num⟩ hsx)
    · exact mem_sContraction_iff.mpr ⟨4, ⟨2, by norm_num⟩, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩
  have h12_rad : sContraction (Submonoid.powers 2) (span {(12 : ℤ)}).radical = span {(3 : ℤ)} := by
    have h3_prime : (span {(3 : ℤ)}).IsPrime :=
      (span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr (by decide))
    refine le_antisymm (fun x hx ↦ ?_)
      ((le_of_eq h12_sc.symm).trans (sContraction_mono _ le_radical))
    rw [sContraction_radical, h12_sc] at hx
    exact h3_prime.radical_le_iff.mpr le_rfl hx
  have h5_sc : sContraction (Submonoid.powers 2) (span {(5 : ℤ)}) = span {(5 : ℤ)} :=
    isPrime_sContraction_eq h5_prime h5_disj
  have h5_rad : sContraction (Submonoid.powers 2) (span {(5 : ℤ)}).radical = span {(5 : ℤ)} := by
    rw [h5_prime.radical, h5_sc]
  have hne_35 : span {(3 : ℤ)} ≠ span {(5 : ℤ)} := fun h ↦ by
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (3 : ℤ))
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.inf_insert, Finset.inf_singleton, id_eq]
    ext x
    rw [Submodule.mem_inf, id_eq, mem_span_singleton, mem_span_singleton, mem_span_singleton]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨5 * a - 2 * b, by linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨⟨5 * k, by linarith⟩, ⟨12 * k, by linarith⟩⟩⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact isSKPrimary_powers_two_span_twelve_int
    · exact h5_skp
  · intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact False.elim (hAB rfl)
    · rw [h12_rad, h5_rad]; exact hne_35
    · rw [h5_rad, h12_rad]; exact hne_35.symm
    · exact False.elim (hAB rfl)
  · have hne12_5 : (span {(12 : ℤ)} : Ideal ℤ) ≠ span {(5 : ℤ)} := fun h ↦ by
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (12 : ℤ))
      omega
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · rw [Finset.erase_insert (by simp [hne12_5]), Finset.inf_singleton, h5_sc, h12_sc]
      intro hle
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (hle (mem_span_singleton_self (5 : ℤ)))
      omega
    · have herase : ({span {(12 : ℤ)}, span {(5 : ℤ)}} : Finset (Ideal ℤ)).erase (span {(5 : ℤ)}) =
          {span {(12 : ℤ)}} := by
        ext J
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun h ↦ ⟨h ▸ hne12_5, Or.inl h⟩⟩
      rw [herase, Finset.inf_singleton, h12_sc, h5_sc]
      intro hle
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (hle (mem_span_singleton_self (3 : ℤ)))
      omega

/-- Positive non-vacuity witness on the non-ring semiring `ℕ`: `{span {12}, span {5}}` is a
minimal `(Submonoid.powers 2)`-`k`-primary decomposition of `span {60}`. -/
theorem isMinimalSKPrimaryDecomposition_span_sixty_nat :
    IsMinimalSKPrimaryDecomposition (span {(60 : ℕ)}) (Submonoid.powers 2)
      ({span {(12 : ℕ)}, span {(5 : ℕ)}} : Finset (Ideal ℕ)) := by
  have h12_sub : (span {(12 : ℕ)}).IsSubtractive := isSubtractive_span_singleton_of_isYoked 12
  have h5_sub : (span {(5 : ℕ)}).IsSubtractive := isSubtractive_span_singleton_of_isYoked 5
  have h12_skp : IsSKPrimary (span {(12 : ℕ)}) (Submonoid.powers 2) := by
    refine ⟨h12_sub, IsSPrime.isSPrimary ⟨?_, 4, ⟨2, by norm_num⟩, fun a b hab ↦ ?_⟩⟩
    · refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
      rw [SetLike.mem_coe, mem_span_singleton] at hx
      rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
      obtain ⟨n, rfl⟩ := hxS
      have := (by decide : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans ⟨4, by norm_num⟩ hx)
      omega
    · rw [mem_span_singleton] at hab
      rcases (by decide : Nat.Prime 3).dvd_mul.mp (dvd_trans ⟨4, by norm_num⟩ hab) with ha | hb
      · obtain ⟨k, rfl⟩ := ha
        exact Or.inl (mem_span_singleton.mpr ⟨k, by ring⟩)
      · obtain ⟨k, rfl⟩ := hb
        exact Or.inr (mem_span_singleton.mpr ⟨k, by ring⟩)
  have h5_prime : (span {(5 : ℕ)}).IsPrime :=
    (span_singleton_prime (by decide)).mpr (Nat.prime_iff.mp (by decide))
  have h5_disj : Disjoint (span {(5 : ℕ)} : Set ℕ) (Submonoid.powers (2 : ℕ)) := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, mem_span_singleton] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, rfl⟩ := hxS
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hx
    omega
  have h5_skp : IsSKPrimary (span {(5 : ℕ)}) (Submonoid.powers 2) :=
    ⟨h5_sub, (Papers.arxiv_2512_24800.IsPrime.isSPrime h5_prime h5_disj).isSPrimary⟩
  have h12_sc : sContraction (Submonoid.powers 2) (span {(12 : ℕ)}) = span {(3 : ℕ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
      rw [Submonoid.mem_powers_iff] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [mem_span_singleton] at hsx ⊢
      have h32 : ¬ (3 : ℕ) ∣ 2 ^ k := fun h ↦ by
        have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h
        omega
      exact ((by decide : Nat.Prime 3).dvd_mul.mp (dvd_trans ⟨4, by norm_num⟩ hsx)).resolve_left
        h32
    · exact mem_sContraction_iff.mpr ⟨4, ⟨2, by norm_num⟩, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩
  have h12_rad : sContraction (Submonoid.powers 2) (span {(12 : ℕ)}).radical = span {(3 : ℕ)} := by
    have h3_prime : (span {(3 : ℕ)}).IsPrime :=
      (span_singleton_prime (by decide)).mpr (Nat.prime_iff.mp (by decide))
    refine le_antisymm (fun x hx ↦ ?_)
      ((le_of_eq h12_sc.symm).trans (sContraction_mono _ le_radical))
    rw [sContraction_radical, h12_sc] at hx
    exact h3_prime.radical_le_iff.mpr le_rfl hx
  have h5_sc : sContraction (Submonoid.powers 2) (span {(5 : ℕ)}) = span {(5 : ℕ)} :=
    isPrime_sContraction_eq h5_prime h5_disj
  have h5_rad : sContraction (Submonoid.powers 2) (span {(5 : ℕ)}).radical = span {(5 : ℕ)} := by
    rw [h5_prime.radical, h5_sc]
  have hne_35 : span {(3 : ℕ)} ≠ span {(5 : ℕ)} := fun h ↦ by
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (3 : ℕ))
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.inf_insert, Finset.inf_singleton, id_eq]
    ext x
    simp only [Submodule.mem_inf, id_eq, mem_span_singleton]
    exact ⟨fun ⟨h12, h5⟩ ↦ (by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd h12 h5,
      fun h60 ↦ ⟨dvd_trans ⟨5, by norm_num⟩ h60, dvd_trans ⟨12, by norm_num⟩ h60⟩⟩
  · intro Q hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact h12_skp
    · exact h5_skp
  · intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact False.elim (hAB rfl)
    · rw [h12_rad, h5_rad]; exact hne_35
    · rw [h5_rad, h12_rad]; exact hne_35.symm
    · exact False.elim (hAB rfl)
  · have hne12_5 : (span {(12 : ℕ)} : Ideal ℕ) ≠ span {(5 : ℕ)} := fun h ↦ by
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (12 : ℕ))
      omega
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · rw [Finset.erase_insert (by simp [hne12_5]), Finset.inf_singleton, h5_sc, h12_sc]
      intro hle
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (hle (mem_span_singleton_self (5 : ℕ)))
      omega
    · have herase : ({span {(12 : ℕ)}, span {(5 : ℕ)}} : Finset (Ideal ℕ)).erase (span {(5 : ℕ)}) =
          {span {(12 : ℕ)}} := by
        ext J
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun h ↦ ⟨h ▸ hne12_5, Or.inl h⟩⟩
      rw [herase, Finset.inf_singleton, h12_sc, h5_sc]
      intro hle
      obtain ⟨k, hk⟩ := mem_span_singleton.mp (hle (mem_span_singleton_self (3 : ℕ)))
      omega

/-- **Compiling counterexample for lines 400–401**: on `ℤ` with `S = Submonoid.powers 2`, the
`S`-`k`-primary ideals `A₁ = span {12}`, `A₂ = span {36}`, and `A₃ = span {5}` satisfy the paper's
written condition `∀ B ∈ t, ¬ sContraction S B ≤ (t.erase B).inf (sContraction S)`, yet
`(t.erase A₁).inf (sContraction S) ≤ sContraction S A₁` (so `A₁` is redundant in `A₁ ⊓ A₂ ⊓ A₃`
and `(⋂_{B ∈ t.erase A₁} S(B)) \ S(A₁) = ∅`). -/
theorem exists_redundant_component_satisfying_reversed_inclusion :
    let S := Submonoid.powers (2 : ℤ)
    let A₁ : Ideal ℤ := span {(12 : ℤ)}
    let A₂ : Ideal ℤ := span {(36 : ℤ)}
    let A₃ : Ideal ℤ := span {(5 : ℤ)}
    let t : Finset (Ideal ℤ) := {A₁, A₂, A₃}
    (∀ B ∈ t, ¬ sContraction S B ≤ (t.erase B).inf (sContraction S)) ∧
      (t.erase A₁).inf (sContraction S) ≤ sContraction S A₁ := by
  intro S A₁ A₂ A₃ t
  have h12_sc : sContraction S A₁ = span {(3 : ℤ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
      rw [Submonoid.mem_powers_iff] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [mem_span_singleton] at hsx ⊢
      have hcop : IsCoprime (3 : ℤ) 2 := ⟨-1, 2, by norm_num⟩
      exact (hcop.pow_right (n := k)).dvd_of_dvd_mul_left (dvd_trans ⟨4, by norm_num⟩ hsx)
    · exact mem_sContraction_iff.mpr ⟨4, ⟨2, by norm_num⟩, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩
  have h36_sc : sContraction S A₂ = span {(9 : ℤ)} := by
    refine le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · obtain ⟨s, hs, hsx⟩ := mem_sContraction_iff.mp hx
      rw [Submonoid.mem_powers_iff] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [mem_span_singleton] at hsx ⊢
      have hcop : IsCoprime (9 : ℤ) 2 := ⟨1, -4, by norm_num⟩
      have h936 : (9 : ℤ) ∣ 36 := ⟨4, by norm_num⟩
      exact (hcop.pow_right (n := k)).dvd_of_dvd_mul_left (dvd_trans h936 hsx)
    · exact mem_sContraction_iff.mpr ⟨4, ⟨2, by norm_num⟩, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩
  have h5_prime : (span {(5 : ℤ)}).IsPrime :=
    (span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr (by decide))
  have h5_disj : Disjoint (span {(5 : ℤ)} : Set ℤ) (Submonoid.powers (2 : ℤ)) := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, mem_span_singleton] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, rfl⟩ := hxS
    have h52 : (5 : ℕ) ∣ 2 ^ n := by simpa using Int.natAbs_dvd_natAbs.mpr hx
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h52
    omega
  have h5_sc : sContraction S A₃ = span {(5 : ℤ)} := isPrime_sContraction_eq h5_prime h5_disj
  have hne12 : A₁ ≠ A₂ := fun h ↦ by
    dsimp only [A₁, A₂] at h
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (12 : ℤ))
    omega
  have hne13 : A₁ ≠ A₃ := fun h ↦ by
    dsimp only [A₁, A₃] at h
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (12 : ℤ))
    omega
  have hne23 : A₂ ≠ A₃ := fun h ↦ by
    dsimp only [A₂, A₃] at h
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (36 : ℤ))
    omega
  have herase1 : t.erase A₁ = {A₂, A₃} := by
    ext J
    simp only [t, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have herase2 : t.erase A₂ = {A₁, A₃} := by
    ext J
    simp only [t, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have herase3 : t.erase A₃ = {A₁, A₂} := by
    ext J
    simp only [t, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · simp only [t, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · rw [herase1, Finset.inf_insert, Finset.inf_singleton, h12_sc, h36_sc, h5_sc]
      intro hle
      have hmem := hle (mem_span_singleton_self (3 : ℤ))
      rw [Submodule.mem_inf, mem_span_singleton, mem_span_singleton] at hmem
      obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hmem
      omega
    · rw [herase2, Finset.inf_insert, Finset.inf_singleton, h36_sc, h12_sc, h5_sc]
      intro hle
      have hmem := hle (mem_span_singleton_self (9 : ℤ))
      rw [Submodule.mem_inf, mem_span_singleton, mem_span_singleton] at hmem
      obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hmem
      omega
    · rw [herase3, Finset.inf_insert, Finset.inf_singleton, h5_sc, h12_sc, h36_sc]
      intro hle
      have hmem := hle (mem_span_singleton_self (5 : ℤ))
      rw [Submodule.mem_inf, mem_span_singleton, mem_span_singleton] at hmem
      obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hmem
      omega
  · rw [herase1, Finset.inf_insert, Finset.inf_singleton, h36_sc, h5_sc, h12_sc]
    intro x hx
    rw [Submodule.mem_inf, mem_span_singleton, mem_span_singleton] at hx
    obtain ⟨⟨k, hk⟩, _⟩ := hx
    rw [mem_span_singleton]
    exact ⟨3 * k, by linarith⟩

/-- **Compiling counterexample on `ℚ[X, Y]` (`MvPolynomial (Fin 2) ℚ`) with `S = ⊥` and
pairwise distinct contracted radicals**: the redundant decomposition
`(X Y) = (X, Y)^2 ⊓ (X) ⊓ (Y)` is an `S`-`k`-primary decomposition whose components have
pairwise distinct contracted radicals and pairwise incomparable contractions, satisfying the
paper's reversed irredundancy inequality for every component `A ∈ t`, yet `A₁ = (X, Y)^2` is
redundant and `(I.colon {x}).radical` never equals `(X, Y)` for any `x`. -/
theorem exists_redundant_component_pairwise_distinct_radicals :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := span {MvPolynomial.X 0 * MvPolynomial.X 1}
    let M : Ideal (MvPolynomial (Fin 2) ℚ) := span {MvPolynomial.X 0, MvPolynomial.X 1}
    let A₁ : Ideal (MvPolynomial (Fin 2) ℚ) := M ^ 2
    let A₂ : Ideal (MvPolynomial (Fin 2) ℚ) := span {MvPolynomial.X 0}
    let A₃ : Ideal (MvPolynomial (Fin 2) ℚ) := span {MvPolynomial.X 1}
    let t : Finset (Ideal (MvPolynomial (Fin 2) ℚ)) := {A₁, A₂, A₃}
    IsSKPrimaryDecomposition I (⊥ : Submonoid (MvPolynomial (Fin 2) ℚ)) t ∧
      (t : Set (Ideal (MvPolynomial (Fin 2) ℚ))).Pairwise
        (fun A B ↦ sContraction ⊥ A.radical ≠ sContraction ⊥ B.radical) ∧
      (∀ A ∈ t, ∀ B ∈ t, A ≠ B → ¬ sContraction ⊥ A ≤ sContraction ⊥ B) ∧
      (∀ A ∈ t, ¬ sContraction ⊥ A ≤ (t.erase A).inf (sContraction ⊥)) ∧
      (t.erase A₁).inf (sContraction ⊥) ≤ sContraction ⊥ A₁ ∧
      ¬ ∃ x : MvPolynomial (Fin 2) ℚ,
        sContraction ⊥ (I.colon {x}).radical = sContraction ⊥ A₁.radical := by
  intro I M A₁ A₂ A₃ t
  let ev0 : MvPolynomial (Fin 2) ℚ →+* ℚ := MvPolynomial.eval 0
  have hsurj : Function.Surjective ev0 := fun q ↦ ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩
  have hker : RingHom.ker ev0 = M := by
    refine le_antisymm ?_ ?_
    · have hmod (p : MvPolynomial (Fin 2) ℚ) : p - MvPolynomial.C (ev0 p) ∈ M := by
        refine MvPolynomial.induction_on
          (motive := fun p ↦ p - MvPolynomial.C (ev0 p) ∈ M) p
          (fun a ↦ ?_) (fun p q hp hq ↦ ?_) (fun p i _ ↦ ?_)
        · simp only [ev0, MvPolynomial.eval_C, sub_self, zero_mem]
        · convert M.add_mem hp hq using 1
          simp only [map_add]
          ring
        · have hev : ev0 (p * MvPolynomial.X i) = 0 := by simp [ev0]
          rw [hev, map_zero, sub_zero]
          fin_cases i
          · exact M.mul_mem_left p (subset_span (Set.mem_insert _ _))
          · exact M.mul_mem_left p (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      intro p hp
      rw [RingHom.mem_ker] at hp
      have hm := hmod p
      rwa [hp, map_zero, sub_zero] at hm
    · rw [span_le]
      rintro z (rfl | rfl) <;> simp [ev0]
  have hM_max : M.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective ev0 hsurj
  have hA₁_pprim : A₁.IsPPrimary M :=
    Ideal.isPPrimary_pow_of_isMaximal hM_max (by decide : 2 ≠ 0)
  have hA₁_prim : A₁.IsPrimary := hA₁_pprim.isPrimary
  have hA₁_rad : A₁.radical = M := hA₁_pprim.radical_eq
  have hA₂_prime : A₂.IsPrime :=
    (span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.prime_X
  have hA₃_prime : A₃.IsPrime :=
    (span_singleton_prime (MvPolynomial.X_ne_zero 1)).mpr MvPolynomial.prime_X
  have hX0_M : MvPolynomial.X (0 : Fin 2) ∈ M := subset_span (Set.mem_insert _ _)
  have hX1_M : MvPolynomial.X (1 : Fin 2) ∈ M :=
    subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hX0_not_A₃ : MvPolynomial.X (0 : Fin 2) ∉ A₃ := by
    intro hx
    obtain ⟨q, hq⟩ := mem_span_singleton.mp hx
    have he := congrArg (MvPolynomial.eval ![1, 0]) hq
    simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, map_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at he
    norm_num at he
  have hX1_not_A₂ : MvPolynomial.X (1 : Fin 2) ∉ A₂ := by
    intro hx
    obtain ⟨q, hq⟩ := mem_span_singleton.mp hx
    have he := congrArg (MvPolynomial.eval ![0, 1]) hq
    simp only [MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      Matrix.cons_val_zero] at he
    norm_num at he
  have hM_coeff0 : ∀ p ∈ M, p.coeff 0 = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl <;>
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff]
    | zero => simp
    | add p q _ _ hp hq => simp [hp, hq]
    | smul r p _ hp =>
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal, add_eq_zero] at hx
      rw [hx.2, hp, mul_zero]
  have hX_not_A₁ (i : Fin 2) : MvPolynomial.X i ∉ A₁ := by
    intro hmem
    have hcoeff : ∀ f ∈ M * M, f.coeff (Finsupp.single i 1) = 0 := by
      intro f hf
      refine Submodule.mul_induction_on hf (fun m hm n hn ↦ ?_) (fun x y hx hy ↦ ?_)
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        have hi : x.1 i + x.2 i = 1 := by simpa using DFunLike.congr_fun hx i
        rcases (by omega : x.1 i = 0 ∨ x.2 i = 0) with hx1 | hx2
        · have hx1_zero : x.1 = 0 := Finsupp.ext fun j ↦ by
            by_cases hj : j = i
            · subst hj; simpa using hx1
            · have hj0 := DFunLike.congr_fun hx j
              rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hj] at hj0
              simp only [Finsupp.coe_zero, Pi.zero_apply]
              omega
          rw [hx1_zero, hM_coeff0 m hm, zero_mul]
        · have hx2_zero : x.2 = 0 := Finsupp.ext fun j ↦ by
            by_cases hj : j = i
            · subst hj; simpa using hx2
            · have hj0 := DFunLike.congr_fun hx j
              rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hj] at hj0
              simp only [Finsupp.coe_zero, Pi.zero_apply]
              omega
          rw [hx2_zero, hM_coeff0 n hn, mul_zero]
      · simp [hx, hy]
    have hc := hcoeff (MvPolynomial.X i) (sq M ▸ hmem)
    simp only [MvPolynomial.coeff_X, ↓reduceIte, one_ne_zero] at hc
  have hA₂_inf_A₃ : A₂ ⊓ A₃ = I := by
    refine le_antisymm ?_ ?_
    · intro f ⟨hf2, hf3⟩
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hf2
      have ha3 : a ∈ A₃ := (hA₃_prime.mem_or_mem (by rw [mul_comm]; exact hf3)).resolve_right
        hX0_not_A₃
      obtain ⟨b, rfl⟩ := mem_span_singleton.mp ha3
      exact mem_span_singleton.mpr ⟨b, by ring⟩
    · exact (span_singleton_le_iff_mem _).mpr
        ⟨mem_span_singleton.mpr ⟨MvPolynomial.X 1, by ring⟩,
         mem_span_singleton.mpr ⟨MvPolynomial.X 0, by ring⟩⟩
  have hI_le_A₁ : I ≤ A₁ := by
    rw [span_singleton_le_iff_mem]
    change MvPolynomial.X 0 * MvPolynomial.X 1 ∈ M ^ 2
    rw [sq]
    exact Ideal.mul_mem_mul hX0_M hX1_M
  have hne_M_A₂ : M ≠ A₂ := fun h ↦ hX1_not_A₂ (h ▸ hX1_M)
  have hne_M_A₃ : M ≠ A₃ := fun h ↦ hX0_not_A₃ (h ▸ hX0_M)
  have hne_A₂_A₃ : A₂ ≠ A₃ := fun h ↦ hX0_not_A₃ (h ▸ mem_span_singleton_self _)
  have hne12 : A₁ ≠ A₂ := fun h ↦ hX_not_A₁ 0 (h ▸ mem_span_singleton_self _)
  have hne13 : A₁ ≠ A₃ := fun h ↦ hX_not_A₁ 1 (h ▸ mem_span_singleton_self _)
  have herase1 : t.erase A₁ = {A₂, A₃} := by
    ext J
    simp only [t, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have herase2 : t.erase A₂ = {A₁, A₃} := by
    ext J
    simp only [t, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have herase3 : t.erase A₃ = {A₁, A₂} := by
    ext J
    simp only [t, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hX0_sq_A₁ : MvPolynomial.X (0 : Fin 2) ^ 2 ∈ A₁ := by
    change MvPolynomial.X 0 ^ 2 ∈ M ^ 2
    rw [sq, sq]
    exact Ideal.mul_mem_mul hX0_M hX0_M
  have hX1_sq_A₁ : MvPolynomial.X (1 : Fin 2) ^ 2 ∈ A₁ := by
    change MvPolynomial.X 1 ^ 2 ∈ M ^ 2
    rw [sq, sq]
    exact Ideal.mul_mem_mul hX1_M hX1_M
  have hX0_sq_not_A₃ : MvPolynomial.X (0 : Fin 2) ^ 2 ∉ A₃ :=
    fun h ↦ hX0_not_A₃ (hA₃_prime.mem_of_pow_mem 2 h)
  have hX1_sq_not_A₂ : MvPolynomial.X (1 : Fin 2) ^ 2 ∉ A₂ :=
    fun h ↦ hX1_not_A₂ (hA₂_prime.mem_of_pow_mem 2 h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isSKPrimaryDecomposition_bot_iff.mpr ⟨?_, ?_⟩
    · simp only [t, Finset.inf_insert, Finset.inf_singleton, id_eq, hA₂_inf_A₃]
      exact inf_eq_right.mpr hI_le_A₁
    · intro Q hQ
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact ⟨hA₁_prim, inferInstance⟩
      · exact ⟨hA₂_prime.isPrimary, inferInstance⟩
      · exact ⟨hA₃_prime.isPrimary, inferInstance⟩
  · simp only [sContraction_bot_submonoid]
    intro A hA B hB hAB
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact False.elim (hAB rfl)
    · rw [hA₁_rad, hA₂_prime.radical]; exact hne_M_A₂
    · rw [hA₁_rad, hA₃_prime.radical]; exact hne_M_A₃
    · rw [hA₂_prime.radical, hA₁_rad]; exact hne_M_A₂.symm
    · exact False.elim (hAB rfl)
    · rw [hA₂_prime.radical, hA₃_prime.radical]; exact hne_A₂_A₃
    · rw [hA₃_prime.radical, hA₁_rad]; exact hne_M_A₃.symm
    · rw [hA₃_prime.radical, hA₂_prime.radical]; exact hne_A₂_A₃.symm
    · exact False.elim (hAB rfl)
  · simp only [sContraction_bot_submonoid]
    intro A hA B hB hAB
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact False.elim (hAB rfl)
    · exact fun hle ↦ hX1_sq_not_A₂ (hle hX1_sq_A₁)
    · exact fun hle ↦ hX0_sq_not_A₃ (hle hX0_sq_A₁)
    · exact fun hle ↦ hX_not_A₁ 0 (hle (mem_span_singleton_self _))
    · exact False.elim (hAB rfl)
    · exact fun hle ↦ hX0_not_A₃ (hle (mem_span_singleton_self _))
    · exact fun hle ↦ hX_not_A₁ 1 (hle (mem_span_singleton_self _))
    · exact fun hle ↦ hX1_not_A₂ (hle (mem_span_singleton_self _))
    · exact False.elim (hAB rfl)
  · intro A hA
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · rw [herase1, Finset.inf_insert, Finset.inf_singleton, sContraction_bot_submonoid,
        sContraction_bot_submonoid, sContraction_bot_submonoid]
      exact fun hle ↦ hX0_sq_not_A₃ (hle hX0_sq_A₁).2
    · rw [herase2, Finset.inf_insert, Finset.inf_singleton, sContraction_bot_submonoid,
        sContraction_bot_submonoid, sContraction_bot_submonoid]
      exact fun hle ↦ hX_not_A₁ 0 (hle (mem_span_singleton_self _)).1
    · rw [herase3, Finset.inf_insert, Finset.inf_singleton, sContraction_bot_submonoid,
        sContraction_bot_submonoid, sContraction_bot_submonoid]
      exact fun hle ↦ hX_not_A₁ 1 (hle (mem_span_singleton_self _)).1
  · rw [herase1, Finset.inf_insert, Finset.inf_singleton, sContraction_bot_submonoid,
      sContraction_bot_submonoid, sContraction_bot_submonoid, hA₂_inf_A₃]
    exact hI_le_A₁
  · rintro ⟨x, hx⟩
    simp only [sContraction_bot_submonoid] at hx
    rw [hA₁_rad] at hx
    have hx3 : x ∈ A₃ := by
      obtain ⟨m, hm⟩ := mem_radical_iff.mp (hx ▸ hX0_M)
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hm
      have hmul3 : MvPolynomial.X (0 : Fin 2) ^ m * x ∈ A₃ := (hA₂_inf_A₃ ▸ hm).2
      exact (hA₃_prime.mem_or_mem hmul3).resolve_left
        fun hpow ↦ hX0_not_A₃ (hA₃_prime.mem_of_pow_mem m hpow)
    have hx2 : x ∈ A₂ := by
      obtain ⟨n, hn⟩ := mem_radical_iff.mp (hx ▸ hX1_M)
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hn
      have hmul2 : MvPolynomial.X (1 : Fin 2) ^ n * x ∈ A₂ := (hA₂_inf_A₃ ▸ hn).1
      exact (hA₂_prime.mem_or_mem hmul2).resolve_left
        fun hpow ↦ hX1_not_A₂ (hA₂_prime.mem_of_pow_mem n hpow)
    have hxI : x ∈ I := hA₂_inf_A₃ ▸ ⟨hx2, hx3⟩
    have htop : I.colon {x} = ⊤ := eq_top_iff.mpr fun r _ ↦
      Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact I.mul_mem_left r hxI)
    rw [htop, radical_top] at hx
    exact hM_max.ne_top hx.symm

end MinimalDecompositionWitness

/-! ### The `S`-radical of an ideal -/

section SRadical

variable {R : Type*} [CommSemiring R]

/-- The `S`-radical `√[S]{I} = {a : R | ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I}` of an ideal `I` of a
commutative semiring `R` with respect to `S : Submonoid R`. -/
@[expose] def sRadical (S : Submonoid R) (I : Ideal R) : Ideal R where
  carrier := {a : R | ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I}
  zero_mem' := ⟨1, S.one_mem, 1, by simp only [pow_one, mul_zero, zero_mem]⟩
  add_mem' := by
    rintro a b ⟨s₁, hs₁, m, hm⟩ ⟨s₂, hs₂, n, hn⟩
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, m + n, ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem I fun i hi ↦ ?_
    have hi_le : i ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hmi : m ≤ i
    · have hterm :
          (s₁ * s₂) * (a ^ i * b ^ (m + n - i) * ↑((m + n).choose i)) =
            (s₂ * a ^ (i - m) * b ^ (m + n - i) * ↑((m + n).choose i)) * (s₁ * a ^ m) := by
        have hpow : a ^ i = a ^ m * a ^ (i - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmi]
        rw [hpow]
        ring
      rw [hterm]
      exact I.mul_mem_left _ hm
    · have hni : n ≤ m + n - i := by omega
      have hterm :
          (s₁ * s₂) * (a ^ i * b ^ (m + n - i) * ↑((m + n).choose i)) =
            (s₁ * a ^ i * b ^ (m + n - i - n) * ↑((m + n).choose i)) * (s₂ * b ^ n) := by
        have hpow : b ^ (m + n - i) = b ^ n * b ^ (m + n - i - n) := by
          rw [← pow_add, Nat.add_sub_of_le hni]
        rw [hpow]
        ring
      rw [hterm]
      exact I.mul_mem_left _ hn
  smul_mem' := by
    rintro c a ⟨s, hs, n, hn⟩
    refine ⟨s, hs, n, ?_⟩
    rw [smul_eq_mul, mul_pow]
    have hterm : s * (c ^ n * a ^ n) = c ^ n * (s * a ^ n) := by ring
    rw [hterm]
    exact I.mul_mem_left _ hn

/-- Carrier characterization of `sRadical`. -/
theorem sRadical_def (S : Submonoid R) (I : Ideal R) :
    (sRadical S I : Set R) = {a : R | ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I} := rfl

/-- Membership in `sRadical S I`: `a ∈ sRadical S I` iff `s * a ^ n ∈ I` for some `s ∈ S` and
`n : ℕ`. -/
@[simp, grind =]
theorem mem_sRadical_iff {S : Submonoid R} {I : Ideal R} {a : R} :
    a ∈ sRadical S I ↔ ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I := Iff.rfl

/-- Positive-exponent membership characterization of `sRadical S I` (reconciling `n ≥ 1` with
`n : ℕ`). -/
theorem mem_sRadical_iff_pos {S : Submonoid R} {I : Ideal R} {a : R} :
    a ∈ sRadical S I ↔ ∃ s ∈ S, ∃ n : ℕ, 0 < n ∧ s * a ^ n ∈ I := by
  constructor
  · rintro ⟨s, hs, n, hsn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, mul_one] at hsn
      exact ⟨s, hs, 1, Nat.one_pos, by rw [pow_one]; exact I.mul_mem_right a hsn⟩
    · exact ⟨s, hs, n, hn, hsn⟩
  · rintro ⟨s, hs, n, _, hsn⟩
    exact ⟨s, hs, n, hsn⟩

/-- The `S`-radical `sRadical S I` coincides with the localization contraction
`sContraction S I.radical` of the ordinary radical. -/
theorem sRadical_eq_sContraction_radical (S : Submonoid R) (I : Ideal R) :
    sRadical S I = sContraction S I.radical := by
  ext a
  simp only [mem_sRadical_iff, mem_sContraction_iff, mem_radical_iff]
  constructor
  · rintro ⟨s, hs, n, hsn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, mul_one] at hsn
      refine ⟨s, hs, 1, ?_⟩
      rw [pow_one]
      exact I.mul_mem_right a hsn
    · refine ⟨s, hs, n, ?_⟩
      have hpow : (s * a) ^ n = s ^ (n - 1) * (s * a ^ n) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      exact hpow ▸ I.mul_mem_left _ hsn
  · rintro ⟨s, hs, n, hsn⟩
    rw [mul_pow] at hsn
    exact ⟨s ^ n, S.pow_mem hs n, n, hsn⟩

/-- Every ideal `I` is contained in `sRadical S I`. -/
theorem le_sRadical (S : Submonoid R) (I : Ideal R) : I ≤ sRadical S I :=
  fun a ha ↦ mem_sRadical_iff.mpr ⟨1, S.one_mem, 1, by simpa only [pow_one, one_mul] using ha⟩

/-- The `S`-radical `sRadical S` is monotone in the ideal argument. -/
theorem sRadical_mono (S : Submonoid R) : Monotone (sRadical S) :=
  fun _ _ hIJ _ ha ↦ by
    obtain ⟨s, hs, n, hsan⟩ := mem_sRadical_iff.mp ha
    exact mem_sRadical_iff.mpr ⟨s, hs, n, hIJ hsan⟩

/-- The `S`-radical distributes over binary ideal intersections. -/
theorem sRadical_inf (S : Submonoid R) (I J : Ideal R) :
    sRadical S (I ⊓ J) = sRadical S I ⊓ sRadical S J := by
  rw [sRadical_eq_sContraction_radical, sRadical_eq_sContraction_radical,
    sRadical_eq_sContraction_radical, radical_inf, sContraction_inf]

/-- For `S = ⊥`, `sRadical ⊥ I` coincides with the ordinary radical `I.radical`. -/
@[simp]
theorem sRadical_bot_submonoid (I : Ideal R) : sRadical ⊥ I = I.radical := by
  rw [sRadical_eq_sContraction_radical, sContraction_bot_submonoid]

/-- Concrete witness on `ℕ`: the `(Submonoid.powers 2)`-radical of `Ideal.span {18}` is
`Ideal.span {3}`. -/
theorem sRadical_powers_two_span_eighteen_nat :
    sRadical (Submonoid.powers 2) (span {(18 : ℕ)}) = span {(3 : ℕ)} := by
  refine le_antisymm (fun a ha ↦ ?_) ((span_singleton_le_iff_mem _).mpr ?_)
  · obtain ⟨s, hs, n, hsan⟩ := mem_sRadical_iff.mp ha
    rw [Submonoid.mem_powers_iff] at hs
    obtain ⟨k, rfl⟩ := hs
    rw [mem_span_singleton] at hsan ⊢
    have h3 : (3 : ℕ) ∣ 2 ^ k * a ^ n := dvd_trans ⟨6, by norm_num⟩ hsan
    have h3not : ¬ (3 : ℕ) ∣ 2 ^ k := fun h ↦ by
      have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h
      omega
    exact (by decide : Nat.Prime 3).dvd_of_dvd_pow
      (((by decide : Nat.Prime 3).dvd_mul.mp h3).resolve_left h3not)
  · exact mem_sRadical_iff.mpr
      ⟨2, ⟨1, pow_one 2⟩, 2, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩

/-- The `S`-radical of every `S`-prime ideal is a prime ideal. -/
theorem IsSPrime.isPrime_sRadical {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) :
    (sRadical S P).IsPrime := by
  rw [sRadical_eq_sContraction_radical, hP.sContraction_radical_eq]
  exact hP.isPrime_sContraction

/-- The `S`-radical of every `S`-primary ideal is a prime ideal. -/
theorem IsSPrimary.isPrime_sRadical {A : Ideal R} {S : Submonoid R} (hA : IsSPrimary A S) :
    (sRadical S A).IsPrime := by
  rw [sRadical_eq_sContraction_radical]
  exact hA.isSPrime_radical.isPrime_sContraction

/-- If `A` is `S`-`P`-primary, then `sRadical S A = sRadical S P`. -/
theorem IsSPPrimary.sRadical_eq {A P : Ideal R} {S : Submonoid R} (h : IsSPPrimary A S P) :
    sRadical S A = sRadical S P := by
  rw [sRadical_eq_sContraction_radical, sRadical_eq_sContraction_radical,
    h.radical_eq, h.isSPrime.sContraction_radical_eq]

end SRadical

end Papers.arxiv_2512_24800

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Fathi, "A new characterization of the
   weakly Laskerian (FSF) modules", arXiv:2507.04573 (v1), https://arxiv.org/abs/2507.04573v1,
   DOI: https://doi.org/10.4134/CKMS.c240263. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Support.WeaklyLaskerian

import PaperLib.RingTheory.Support.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Papers.arxiv_2507_04573.AscendingChain

/-!
# A New Characterization of Weakly Laskerian (FSF) Modules

Main theorem and intended-domain non-vacuity checks for Ali Fathi,
*A new characterization of the weakly Laskerian (FSF) modules* (`arXiv:2507.04573v1`,
Communications of the Korean Mathematical Society, 2025).

Over a commutative Noetherian ring $R$ and an $R$-module $M$, the main theorem
(`Papers.arxiv_2507_04573.weaklyLaskerian_tfae`) establishes the equivalence of:
1. $M$ is weakly Laskerian (`Module.IsWeaklyLaskerian R M`);
2. there exists a finitely generated submodule $N \le M$ such that
   $\mathrm{Supp}_R(M / N) = \mathrm{Ass}_R(M / N)$ and $\mathrm{Supp}_R(M / N)$ is finite;
3. $M$ is an FSF module (`Module.IsFSF R M`).

Notice that the source paper's standing hypothesis that $R$ has nonzero identity (`Nontrivial R`)
is not required, because over the zero ring all modules are subsingletons and satisfy all three
conditions vacuously.

## Main declarations

- `Papers.arxiv_2507_04573.associatedPrimes_quotient_of_isMinimalPrimaryDecomposition`,
  `Papers.arxiv_2507_04573.isWeaklyLaskerian_of_isLasker`: Section 1 recalls from
  `Mathlib` and `PaperLib.RingTheory.Support.WeaklyLaskerian`.
- `Papers.arxiv_2507_04573.associatedPrimes_quotient_subset_union`,
  `Papers.arxiv_2507_04573.isWeaklyLaskerian_of_isFSF`: exact-sequence proof of
  `(iii) ⇒ (i)`.
- `Papers.arxiv_2507_04573.weaklyLaskerian_tfae`,
  `Papers.arxiv_2507_04573.isWeaklyLaskerian_iff_exists_fg_support_eq_associatedPrimeSpectrum`,
  `Papers.arxiv_2507_04573.isWeaklyLaskerian_iff_isFSF`,
  `Papers.arxiv_2507_04573.isWeaklyLaskerian_iff_exists_fg_image_support_eq_associatedPrimes`:
  main equivalence theorem and ideal-set formulation.
- `Papers.arxiv_2507_04573.directSum_nat_quotient_span_two_int_tfae_witness`,
  `Papers.arxiv_2507_04573.finsupp_nat_int_contradiction_witness`: intended-domain non-vacuity
  witnesses over $\mathbb{Z}$ for the main theorem and the contradiction construction.

## Source correspondence

- `FSF-new.tex`:
  - Section 1 (Introduction, `FSF-new.tex:95-106`): reuses `Submodule.IsPrimary`,
    `Submodule.IsMinimalPrimaryDecomposition`, `IsLasker`, `Module.IsWeaklyLaskerian`, and
    `Module.IsFSF` from `Mathlib` and `PaperLib.RingTheory.Support.WeaklyLaskerian`, recalled
    via
    `Papers.arxiv_2507_04573.associatedPrimes_quotient_of_isMinimalPrimaryDecomposition`
    and `Papers.arxiv_2507_04573.isWeaklyLaskerian_of_isLasker`.
  - Section 2 (`(iii) ⇒ (i)` and Main Theorem, `FSF-new.tex:113-124`):
    `Papers.arxiv_2507_04573.associatedPrimes_quotient_subset_union`,
    `Papers.arxiv_2507_04573.isWeaklyLaskerian_of_isFSF`,
    `Papers.arxiv_2507_04573.weaklyLaskerian_tfae`,
    `Papers.arxiv_2507_04573.isWeaklyLaskerian_iff_exists_fg_support_eq_associatedPrimeSpectrum`,
    `Papers.arxiv_2507_04573.isWeaklyLaskerian_iff_isFSF`,
    `Papers.arxiv_2507_04573.isWeaklyLaskerian_iff_exists_fg_image_support_eq_associatedPrimes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04573

section IntroductionRecalls

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For a minimal primary decomposition $N = \bigcap_{Q \in t} Q$ of a submodule $N \le M$, the
associated primes of $M / N$ are the radicals $\sqrt{(Q :_R M)}$ of the primary components. -/
theorem associatedPrimes_quotient_of_isMinimalPrimaryDecomposition
    {N : Submodule R M} {t : Finset (Submodule R M)} (ht : N.IsMinimalPrimaryDecomposition t) :
    associatedPrimes R (M ⧸ N) = (fun Q : Submodule R M ↦ (Q.colon Set.univ).radical) '' t := by
  rw [← Submodule.associatedPrimes_eq_quotient, ht.image_radical_eq_associated_primes]

/-- Every Laskerian $R$-module is weakly Laskerian (Section 1 recall of
`Module.IsWeaklyLaskerian.of_isLasker`). -/
theorem isWeaklyLaskerian_of_isLasker (h : IsLasker R M) : Module.IsWeaklyLaskerian R M :=
  Module.IsWeaklyLaskerian.of_isLasker h

end IntroductionRecalls

section ExactSequenceAndFSF

section ExactQuotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- From the short exact sequence $0 \to (N + L) / L \to M / L \to M / (N + L) \to 0$ and the
isomorphisms $(N + L) / L \cong N / (N \cap L)$ and $M / (N + L) \cong (M / N) / ((N + L) / N)$,
the associated primes of $M / L$ lie in
$\mathrm{Ass}_R((M / N) / ((N + L) / N)) \cup \mathrm{Ass}_R(N / (N \cap L))$. -/
theorem associatedPrimes_quotient_subset_union (N L : Submodule R M) :
    associatedPrimes R (M ⧸ L) ⊆
      associatedPrimes R ((M ⧸ N) ⧸ (N ⊔ L).map N.mkQ) ∪
        associatedPrimes R (↥N ⧸ L.submoduleOf N) := by
  let K : Submodule R (M ⧸ L) := (N ⊔ L).map L.mkQ
  have hex := associatedPrimes.subset_union_of_exact K.injective_subtype
    (LinearMap.exact_subtype_mkQ K)
  let eLeft₁ : ((↥(N ⊔ L)) ⧸ L.comap (N ⊔ L).subtype) ≃ₗ[R] K := by
    refine (Submodule.quotEquivOfEq (L.comap (N ⊔ L).subtype)
      (LinearMap.ker (L.mkQ.comp (N ⊔ L).subtype)) ?_).trans
      ((LinearMap.quotKerEquivRange (L.mkQ.comp (N ⊔ L).subtype)).trans
        (LinearEquiv.ofEq _ K ?_))
    · ext x
      simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    · rw [LinearMap.range_comp, Submodule.range_subtype]
  let eLeft₂ : (↥N ⧸ L.submoduleOf N) ≃ₗ[R]
      ((↥N) ⧸ (Submodule.comap N.subtype N ⊓ Submodule.comap N.subtype L)) :=
    Submodule.quotEquivOfEq (L.submoduleOf N) _ (by
      rw [Submodule.comap_subtype_self, top_inf_eq, Submodule.submoduleOf])
  let eLeft : (↥N ⧸ L.submoduleOf N) ≃ₗ[R] K :=
    eLeft₂.trans ((LinearMap.quotientInfEquivSupQuotient N L).trans eLeft₁)
  let eRight : ((M ⧸ L) ⧸ K) ≃ₗ[R] ((M ⧸ N) ⧸ (N ⊔ L).map N.mkQ) :=
    (Submodule.quotientQuotientEquivQuotient L (N ⊔ L) le_sup_right).trans
      (Submodule.quotientQuotientEquivQuotient N (N ⊔ L) le_sup_left).symm
  rw [← LinearEquiv.AssociatedPrimes.eq eLeft, LinearEquiv.AssociatedPrimes.eq eRight] at hex
  exact hex.trans (by rw [Set.union_comm])

end ExactQuotient

section FSFImpliesWeaklyLaskerian

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Every FSF module over a commutative Noetherian ring is weakly Laskerian. -/
theorem isWeaklyLaskerian_of_isFSF (h : Module.IsFSF R M) : Module.IsWeaklyLaskerian R M := by
  rw [Module.isFSF_iff] at h
  obtain ⟨N, hNFG, hNsupp⟩ := h
  rw [Module.isWeaklyLaskerian_iff]
  intro L
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) (associatedPrimes_quotient_subset_union N L)
  · have hsupp_sub : Module.support R ((M ⧸ N) ⧸ (N ⊔ L).map N.mkQ) ⊆ Module.support R (M ⧸ N) :=
      Module.support_subset_of_surjective _ (Submodule.mkQ_surjective _)
    have hass_fin : (Module.associatedPrimeSpectrum R ((M ⧸ N) ⧸ (N ⊔ L).map N.mkQ)).Finite :=
      (hNsupp.subset hsupp_sub).subset Module.associatedPrimeSpectrum_subset_support
    rw [← Module.image_asIdeal_associatedPrimeSpectrum]
    exact hass_fin.image PrimeSpectrum.asIdeal
  · have : Module.Finite R N := Module.finite_def.mpr ((Submodule.fg_top N).mpr hNFG)
    have : Module.Finite R (↥N ⧸ L.submoduleOf N) :=
      Module.Finite.of_surjective (L.submoduleOf N).mkQ (Submodule.mkQ_surjective _)
    exact associatedPrimes.finite R (↥N ⧸ L.submoduleOf N)

end FSFImpliesWeaklyLaskerian

end ExactSequenceAndFSF

section MainTheorem

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- For any module $M$ over a commutative Noetherian ring $R$, the following three conditions are
equivalent: (1) $M$ is weakly Laskerian; (2) there exists a finitely generated submodule $N \le M$
such that $\mathrm{Supp}_R(M / N) = \mathrm{Ass}_R(M / N)$ and $\mathrm{Supp}_R(M / N)$ is
finite; (3) $M$ is an FSF module. -/
theorem weaklyLaskerian_tfae :
    List.TFAE [
      Module.IsWeaklyLaskerian R M,
      ∃ N : Submodule R M, N.FG ∧
        Module.support R (M ⧸ N) = Module.associatedPrimeSpectrum R (M ⧸ N) ∧
        (Module.support R (M ⧸ N)).Finite,
      Module.IsFSF R M
    ] := by
  tfae_have 1 → 2 := exists_fg_support_eq_associatedPrimeSpectrum_of_isWeaklyLaskerian
  tfae_have 2 → 3 := fun ⟨N, hNFG, _, hNsupp⟩ ↦ ⟨N, hNFG, hNsupp⟩
  tfae_have 3 → 1 := isWeaklyLaskerian_of_isFSF
  tfae_finish

/-- Equivalence between `Module.IsWeaklyLaskerian R M` and the existence of a finitely generated
submodule $N \le M$ with finite support equal to its associated primes. -/
theorem isWeaklyLaskerian_iff_exists_fg_support_eq_associatedPrimeSpectrum :
    Module.IsWeaklyLaskerian R M ↔
      ∃ N : Submodule R M, N.FG ∧
        Module.support R (M ⧸ N) = Module.associatedPrimeSpectrum R (M ⧸ N) ∧
        (Module.support R (M ⧸ N)).Finite :=
  weaklyLaskerian_tfae.out 1 2

/-- Equivalence between `Module.IsWeaklyLaskerian R M` and `Module.IsFSF R M` over a commutative
Noetherian ring. -/
theorem isWeaklyLaskerian_iff_isFSF :
    Module.IsWeaklyLaskerian R M ↔ Module.IsFSF R M :=
  weaklyLaskerian_tfae.out 1 3

/-- Ideal-set formulation of the main characterization: $M$ is weakly Laskerian if and only if
there exists a finitely generated submodule $N \le M$ such that
`PrimeSpectrum.asIdeal '' Module.support R (M ⧸ N) = associatedPrimes R (M ⧸ N)` and
$\mathrm{Supp}_R(M / N)$ is finite. -/
theorem isWeaklyLaskerian_iff_exists_fg_image_support_eq_associatedPrimes :
    Module.IsWeaklyLaskerian R M ↔
      ∃ N : Submodule R M, N.FG ∧
        PrimeSpectrum.asIdeal '' Module.support R (M ⧸ N) = associatedPrimes R (M ⧸ N) ∧
        (Module.support R (M ⧸ N)).Finite := by
  rw [isWeaklyLaskerian_iff_exists_fg_support_eq_associatedPrimeSpectrum]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro heq
    rw [heq, Module.image_asIdeal_associatedPrimeSpectrum]
  · intro heq
    ext p
    rw [Module.mem_associatedPrimeSpectrum_iff, ← heq]
    exact ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ PrimeSpectrum.ext hqp ▸ hq⟩

end MainTheorem

section NonVacuityWitnesses

open scoped DirectSum

/-- Intended-domain non-vacuity check for `weaklyLaskerian_tfae`: over the Noetherian ring
$\mathbb{Z}$, the non-finitely-generated module
$M_2 = \bigoplus_{n \in \mathbb{N}} \mathbb{Z} / (2)$ simultaneously satisfies conditions (i),
(ii) (with $N = \bot$), and (iii) of the main characterization. -/
theorem directSum_nat_quotient_span_two_int_tfae_witness :
    let M₂ := ⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)}
    Module.IsWeaklyLaskerian ℤ M₂ ∧
      Module.IsFSF ℤ M₂ ∧
      ¬ Module.Finite ℤ M₂ ∧
      Module.support ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) =
        Module.associatedPrimeSpectrum ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) ∧
      (Module.support ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂))).Finite := by
  intro M₂
  have hWL := Module.isWeaklyLaskerian_directSum_nat_quotient_span_two_int
  have hFSF := Module.isFSF_directSum_nat_quotient_span_two_int
  have hnotFin := Module.not_finite_directSum_nat_quotient_span_two_int
  let φ : (ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] (M₂ ⧸ (⊥ : Submodule ℤ M₂)) :=
    (⊥ : Submodule ℤ M₂).mkQ.comp (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) 0)
  have hφinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun a ha ↦ by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_bot] at ha
    have h0 : (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) 0 a) 0 = 0 :=
      congrArg (fun f : M₂ ↦ f 0) ha
    simpa [DirectSum.lof_eq_of] using h0
  have htwo_supp : Int.primeSpecTwo ∈ Module.support ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) := by
    have hmem : Int.primeSpecTwo ∈ Module.support ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
      rw [Module.support_quotient_ideal, PrimeSpectrum.mem_zeroLocus, Int.primeSpecTwo_asIdeal]
    exact Module.support_subset_of_injective φ hφinj hmem
  have hass : Int.primeSpecTwo ∈
      Module.associatedPrimeSpectrum ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) := by
    rw [Module.mem_associatedPrimeSpectrum_iff, Int.primeSpecTwo_asIdeal]
    have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime Int.prime_two
    have hbot : Ideal.span {(2 : ℤ)} ∈ associatedPrimes ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
      rw [associatedPrimes.eq_singleton_of_isPrimary hp.isPrimary, hp.radical]
      exact Set.mem_singleton _
    exact associatedPrimes.subset_of_injective hφinj hbot
  have hsupp_sub : Module.support ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) ⊆ {Int.primeSpecTwo} := by
    intro p hp
    have h2 : (2 : ℤ) ∈ Module.annihilator ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) := by
      rw [Module.mem_annihilator]
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i y =>
        rw [← DirectSum.of_smul]
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        have h0 : (2 : ℤ) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) a = 0 := by
          rw [← map_zsmul, zsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right a _ (Ideal.subset_span rfl)
        rw [h0, map_zero]
      | add a b ha hb => rw [smul_add, ha, hb, add_zero]
    have hle : Ideal.span {(2 : ℤ)} ≤ p.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Module.annihilator_le_of_mem_support hp h2)
    exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext
      (((PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible).eq_of_le
        p.isPrime.ne_top hle).symm.trans Int.primeSpecTwo_asIdeal.symm))
  have heq : Module.support ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) =
      Module.associatedPrimeSpectrum ℤ (M₂ ⧸ (⊥ : Submodule ℤ M₂)) := by
    refine Set.Subset.antisymm ?_ Module.associatedPrimeSpectrum_subset_support
    intro p hp
    rw [Set.mem_singleton_iff.mp (hsupp_sub hp)]
    exact hass
  exact ⟨hWL, hFSF, hnotFin, heq, (Set.finite_singleton Int.primeSpecTwo).subset hsupp_sub⟩

/-- Intended-domain non-vacuity check for the contradiction hypothesis `hnot` of `lemma_one` and
`lemma_two`: over $\mathbb{Z}$, the infinitely generated free module
$M = \mathbb{N} \to_0 \mathbb{Z}$ satisfies
$\mathrm{Supp}_{\mathbb{Z}}(M / K) \ne \mathrm{Ass}_{\mathbb{Z}}(M / K)$ for every finitely
generated submodule $K \le M$. -/
theorem finsupp_nat_int_contradiction_witness :
    ∀ K : Submodule ℤ (ℕ →₀ ℤ), K.FG →
      Module.support ℤ ((ℕ →₀ ℤ) ⧸ K) ≠
        Module.associatedPrimeSpectrum ℤ ((ℕ →₀ ℤ) ⧸ K) := by
  classical
  intro K hK
  obtain ⟨s, hs⟩ := hK
  let S : Finset ℕ := s.biUnion Finsupp.support
  have hKU : K ≤ Finsupp.supported ℤ ℤ (S : Set ℕ) := by
    rw [← hs, Submodule.span_le]
    intro m hm n hn
    exact Finset.mem_biUnion.mpr ⟨m, hm, hn⟩
  let U : Submodule ℤ (ℕ →₀ ℤ) := Finsupp.supported ℤ ℤ (S : Set ℕ)
  let n₀ : ℕ := S.sup id + 1
  have hn₀ : n₀ ∉ S := fun hmem ↦
    (Nat.lt_succ_self (S.sup id)).not_ge (Finset.le_sup (f := id) hmem)
  have hK_vanish : ∀ y ∈ K, y n₀ = 0 := fun y hy ↦ by
    have hyU : y ∈ U := hKU hy
    by_contra hnz
    exact hn₀ (hyU (Finsupp.mem_support_iff.mpr hnz))
  let ev : ((ℕ →₀ ℤ) ⧸ K) →ₗ[ℤ] ℤ :=
    K.liftQ (Finsupp.lapply n₀) fun y hy ↦ LinearMap.mem_ker.mpr (hK_vanish y hy)
  have hev_surj : Function.Surjective ev := fun a ↦
    ⟨K.mkQ (Finsupp.single n₀ a), by simp [ev]⟩
  have hsupp_univ : Module.support ℤ ((ℕ →₀ ℤ) ⧸ K) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    apply Module.support_subset_of_surjective ev hev_surj
    rw [Module.support_of_algebra, PrimeSpectrum.mem_zeroLocus]
    intro r hr
    have hr0 : r = 0 := by simpa using RingHom.mem_ker.mp hr
    exact hr0 ▸ p.asIdeal.zero_mem
  have : Module.Finite ℤ U :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp (S : Set ℕ)).symm
  have : Module.Finite ℤ (U.map K.mkQ) :=
    Module.Finite.of_surjective (K.mkQ.restrict (p := U) (q := U.map K.mkQ)
      fun _ hx ↦ Submodule.mem_map_of_mem hx) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  let eRight : (((ℕ →₀ ℤ) ⧸ K) ⧸ U.map K.mkQ) ≃ₗ[ℤ] ((ℕ →₀ ℤ) ⧸ U) :=
    Submodule.quotientQuotientEquivQuotient K U hKU
  have hass_tf : associatedPrimes ℤ ((ℕ →₀ ℤ) ⧸ U) ⊆ {⊥} := by
    intro I hI
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hI
    obtain ⟨hI_prime, y, rfl⟩ := hI
    obtain ⟨x, rfl⟩ := U.mkQ_surjective y
    have hxU : x ∉ U := fun hx ↦ hI_prime.ne_top (by
      rw [show U.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hx]
      simp)
    rw [Set.mem_singleton_iff, eq_bot_iff]
    intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr
    by_contra hr0
    apply hxU
    rw [Finsupp.mem_supported'] at hr ⊢
    intro n hn
    exact (mul_eq_zero.mp (by simpa [Finsupp.smul_apply] using hr n hn)).resolve_left hr0
  have hass_fin : (associatedPrimes ℤ ((ℕ →₀ ℤ) ⧸ K)).Finite := by
    have hex := associatedPrimes.subset_union_of_exact (U.map K.mkQ).injective_subtype
      (LinearMap.exact_subtype_mkQ (U.map K.mkQ))
    rw [LinearEquiv.AssociatedPrimes.eq eRight] at hex
    refine Set.Finite.subset (Set.Finite.union (associatedPrimes.finite ℤ (U.map K.mkQ))
      ((Set.finite_singleton (⊥ : Ideal ℤ)).subset Set.Subset.rfl)) ?_
    exact hex.trans (Set.union_subset_union_right _ hass_tf)
  have hass_spec_fin : (Module.associatedPrimeSpectrum ℤ ((ℕ →₀ ℤ) ⧸ K)).Finite :=
    hass_fin.preimage fun _ _ _ _ h ↦ PrimeSpectrum.ext h
  intro heq
  rw [← heq, hsupp_univ] at hass_spec_fin
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  have hinf_spec : (Set.univ : Set (PrimeSpectrum ℤ)).Infinite :=
    (Set.infinite_range_of_injective
      (f := fun p : {p : ℕ // p.Prime} ↦ (⟨Ideal.span {(p.1 : ℤ)},
        Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp p.2)⟩ :
          PrimeSpectrum ℤ)) fun a b hab ↦ by
        have heq_id : Ideal.span {(a.1 : ℤ)} = Ideal.span {(b.1 : ℤ)} :=
          congrArg PrimeSpectrum.asIdeal hab
        have hmem : (b.1 : ℤ) ∈ Ideal.span {(a.1 : ℤ)} := heq_id ▸ Ideal.subset_span rfl
        rw [Ideal.mem_span_singleton] at hmem
        exact Subtype.ext ((b.2.dvd_iff_eq a.2.ne_one).mp (Int.natCast_dvd.mp hmem)).symm).mono
      (Set.subset_univ _)
  exact hinf_spec hass_spec_fin

end NonVacuityWitnesses

end Papers.arxiv_2507_04573

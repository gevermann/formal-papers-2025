module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15748.Preliminaries

/-!
# Section 3 (Part 1): Zariski Topology on `Spec(R)`, Chinese Remainder Theorem, and Irreducibility

This module formalizes the first half of Section 3 (`\label{sec3}`, Remark `\ref{iii-2}` through
Remark `\ref{iii-20}`) of Reza Ameri and Behnam Afshar, *Zariski topology of (Krasner)
hyperrings* (`arXiv:2502.15748v1`), including zero loci `V(S)` and `V_m(S)`, Zariski closed and
basic open sets, continuous pullback `comap`, quotient and product homeomorphisms, the Chinese
Remainder Theorem for hyperrings, idempotent lifting modulo `nil(R)`, characterization of
disconnected and irreducible spectra, and `T₀` separation.
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

open Topology

universe u v

/-- Prime spectrum `Spec(R)` of a commutative Krasner hyperring `R` (Section 3, line 304). -/
abbrev Spec (R : Type u) [CommKrasnerHyperring R] : Type u := KrasnerSpectrum R

/-- Maximal spectrum `mSpec(R)` of a commutative Krasner hyperring `R` (Section 3, line 304). -/
abbrev mSpec (R : Type u) [CommKrasnerHyperring R] : Type u := KrasnerMaxSpectrum R

/-- Canonical isomorphism `R ≃ R ⧸ ⊥` of commutative Krasner hyperrings. -/
noncomputable def quotientBotEquiv (R : Type u) [CommKrasnerHyperring R] :
    KrasnerEquiv R (R ⧸ (⊥ : Hyperideal R)) where
  toFun := Hyperideal.mkQ ⊥
  invFun := Quotient.out
  left_inv r := by
    have hsub : Hyperideal.mkQ (⊥ : Hyperideal R)
        (Quotient.out (Hyperideal.mkQ (⊥ : Hyperideal R) r)) =
        Hyperideal.mkQ (⊥ : Hyperideal R) r :=
      Quotient.out_eq (Hyperideal.mkQ (⊥ : Hyperideal R) r)
    rw [Hyperideal.mkQ_eq_iff] at hsub
    rcases Set.mem_iUnion₂.mp hsub with ⟨a, ha0, hmem⟩
    rw [Hyperideal.mem_bot.mp ha0, Polygroup.zero_hadd, Set.mem_singleton_iff] at hmem
    exact hmem
  right_inv q := Quotient.out_eq q
  map_zero' := rfl
  image_hadd' _ _ := rfl
  map_mul' _ _ := rfl

section SpectrumAndZeroLocus
variable {R : Type u} [CommKrasnerHyperring R]

/-- Residue hyperfield `κ(x)` at a prime hyperideal `x = P ∈ Spec(R)` (Section 3, line 304),
constructed as the hyperfield of fractions of the integral hyperdomain `R ⧸ P`. -/
noncomputable def residueHyperfield (x : Spec R) : Type u :=
  let _ : IsKrasnerDomain (R ⧸ x.asHyperideal) :=
    (prop2_6_prime_iff_domain x.asHyperideal x.isPrime.1).mp x.isPrime
  KrasnerLocalization (KrasnerLocalization.nonZeroSubmonoid (R ⧸ x.asHyperideal))

/-- Remark `\ref{iii-2}`: Every maximal hyperideal is prime (`mSpec(R) ⊆ Spec(R)`), and `R`
extends to a Krasner hyperfield if and only if `⊥ ∈ mSpec(R)` if and only if `⊥` and `⊤` are
the only hyperideals of `R`. -/
theorem rem3_2_mSpec_and_hyperfield_iff [Nontrivial R] :
    (∀ M : mSpec R, (M.toKrasnerSpectrum.asHyperideal).IsPrime) ∧
      ((∃ hf : KrasnerHyperfield R, hf.toCommKrasnerHyperring = ‹CommKrasnerHyperring R›) ↔
        (⊥ : Hyperideal R).IsMaximal) ∧
      ((⊥ : Hyperideal R).IsMaximal ↔ ∀ I : Hyperideal R, I = ⊥ ∨ I = ⊤) := by
  refine ⟨fun M ↦ M.isMaximal.isPrime, ?_, ?_⟩
  · refine ⟨fun ⟨hf, hinst⟩ ↦ ?_, fun hbot ↦ ?_⟩
    · cases hf
      dsimp only at hinst
      subst hinst
      refine ⟨fun htop ↦ zero_ne_one (Hyperideal.mem_bot.mp
          (htop ▸ trivial : (1 : R) ∈ (⊥ : Hyperideal R))).symm, fun J hbotJ ↦ ?_⟩
      obtain ⟨r, hrJ, hr0⟩ := IsConcreteLE.exists_of_lt hbotJ
      have hrne : r ≠ 0 := fun h0 ↦ hr0 (Hyperideal.mem_bot.mpr h0)
      have hu : r * r⁻¹ = 1 :=
        ‹∀ (a : R), a ≠ 0 → a * a⁻¹ = 1› r hrne
      exact Hyperideal.eq_top_iff_one_mem.mpr (hu ▸ J.mul_right_mem r⁻¹ hrJ)
    · obtain ⟨hf, hinst⟩ := (prop2_6_maximal_iff_hyperfield (⊥ : Hyperideal R)).mp hbot
      let e := (quotientBotEquiv R).toEquiv
      cases hf
      dsimp only at hinst
      subst hinst
      let invR : R → R := fun r ↦ e.symm ((e r)⁻¹)
      let _ : Inv R := ⟨invR⟩
      have he_zero : e (0 : R) = (0 : R ⧸ (⊥ : Hyperideal R)) := rfl
      have he_one : e (1 : R) = (1 : R ⧸ (⊥ : Hyperideal R)) := rfl
      have he_mul : ∀ x y : R, e (x * y) = e x * e y := fun _ _ ↦ rfl
      refine ⟨{ toCommKrasnerHyperring := inferInstance
                exists_pair_ne := ‹Nontrivial R›.exists_pair_ne
                inv_zero := by
                  change invR 0 = 0
                  dsimp only [invR]
                  rw [he_zero, ‹(0 : R ⧸ (⊥ : Hyperideal R))⁻¹ = 0›]
                  exact e.symm_apply_eq.mpr he_zero.symm
                mul_inv_cancel := fun a ha ↦ by
                  change a * invR a = 1
                  apply e.injective
                  rw [he_mul, he_one]
                  dsimp only [invR]
                  rw [e.apply_symm_apply]
                  exact ‹∀ (q : R ⧸ (⊥ : Hyperideal R)), q ≠ 0 → q * q⁻¹ = 1› (e a)
                    (fun h0 ↦ ha (e.injective (h0.trans he_zero.symm))) }, rfl⟩
  · refine ⟨fun hbot I ↦ ?_, fun hall ↦ ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩⟩
    · by_cases hI : I = ⊥
      · exact Or.inl hI
      · exact Or.inr (hbot.2 I (lt_of_le_of_ne bot_le (Ne.symm hI)))
    · exact zero_ne_one (Hyperideal.mem_bot.mp
        (htop ▸ trivial : (1 : R) ∈ (⊥ : Hyperideal R))).symm
    · exact (hall J).resolve_left (ne_of_gt hJ)

/-- Definition `\ref{iii-3}` (part 1): Zero locus `V(S) = {P ∈ Spec(R) | S ⊆ P}`. -/
def def3_3_V (S : Set R) : Set (Spec R) := KrasnerSpectrum.zeroLocus S

/-- Definition `\ref{iii-3}` (part 2): Maximal zero locus `V_m(S) = {M ∈ mSpec(R) | S ⊆ M}`. -/
def def3_3_Vm (S : Set R) : Set (mSpec R) :=
  {M : mSpec R | S ⊆ (M.asHyperideal : Set R)}

/-- Lemma `\ref{iii-4}`(i)–(iv): Basic properties of the zero locus operator `V`:
(i) `V(S) = V(span S)`, (ii) `S₁ ⊆ S₂ → V(S₂) ⊆ V(S₁)`, (iii) `V(S) = ∅ ↔ 1 ∈ span S`, and
(iv) `V(P) = {P} ↔ P ∈ mSpec(R)` (written `V(M) = M` in the source). -/
theorem lem3_4_zeroLocus_properties (S S₁ S₂ : Set R) (x : Spec R) :
    (def3_3_V S = def3_3_V (Hyperideal.span S : Set R)) ∧
      (S₁ ⊆ S₂ → def3_3_V S₂ ⊆ def3_3_V S₁) ∧
      (def3_3_V S = ∅ ↔ (1 : R) ∈ Hyperideal.span S) ∧
      (def3_3_V (x.asHyperideal : Set R) = {x} ↔ x.asHyperideal.IsMaximal) := by
  refine ⟨(KrasnerSpectrum.zeroLocus_span S).symm,
    KrasnerSpectrum.zeroLocus_anti,
    KrasnerSpectrum.zeroLocus_eq_empty_iff S, ?_⟩
  dsimp only [def3_3_V]
  rw [← KrasnerSpectrum.closure_singleton, closure_eq_iff_isClosed,
    KrasnerSpectrum.isClosed_singleton_iff_isMaximal]

/-- Theorem `\ref{iii-5}` & subspace topology on `mSpec(R)` (Section 3, lines 342–356):
The family `{V(I)}` satisfies the closed-set axioms for the Zariski topology on `Spec(R)`, and
the closed subsets of `mSpec(R)` in the subspace topology are precisely `{V_m(I)}`. -/
theorem thm3_5_zariski_closed_axioms {ι : Sort*} (I : ι → Hyperideal R) (A B : Hyperideal R)
    (Z : Set (mSpec R)) :
    (def3_3_V ((⊤ : Hyperideal R) : Set R) = ∅) ∧
      (def3_3_V ((⊥ : Hyperideal R) : Set R) = Set.univ) ∧
      (def3_3_V ((⨆ j, I j : Hyperideal R) : Set R) = ⋂ j, def3_3_V (I j : Set R)) ∧
      (def3_3_V ((A * B : Hyperideal R) : Set R) =
        def3_3_V (A : Set R) ∪ def3_3_V (B : Set R)) ∧
      (IsClosed Z ↔ ∃ J : Hyperideal R, Z = def3_3_Vm (J : Set R)) := by
  refine ⟨KrasnerSpectrum.zeroLocus_top,
    KrasnerSpectrum.zeroLocus_bot,
    KrasnerSpectrum.zeroLocus_iSup I,
    KrasnerSpectrum.zeroLocus_mul A B, ?_⟩
  rw [KrasnerMaxSpectrum.isInducing_toKrasnerSpectrum.isClosed_iff]
  refine ⟨fun ⟨F, hF, hFZ⟩ ↦ ?_, fun ⟨J, hJ⟩ ↦
    ⟨def3_3_V (J : Set R), KrasnerSpectrum.isClosed_zeroLocus _, hJ.symm⟩⟩
  rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal F).mp hF with ⟨J, rfl⟩
  refine ⟨J, ?_⟩
  ext M
  have hmem : KrasnerMaxSpectrum.toKrasnerSpectrum M ∈
      KrasnerSpectrum.zeroLocus (J : Set R) ↔ M ∈ Z := Set.ext_iff.mp hFZ M
  exact hmem.symm

/-- Remark `\ref{iii-6}` (valid parts): For any family `{S_j}`,
`V(⋃ j, S_j) = ⋂ j, V(S_j) = V(⨆ j, span(S_j))`, and for hyperideals `I, J`,
`V(I ⊓ J) = V(I) ∪ V(J) = V(I * J)`. -/
theorem rem3_6_valid_identities {ι : Sort*} (S : ι → Set R) (I J : Hyperideal R) :
    (def3_3_V (⋃ j, S j) = ⋂ j, def3_3_V (S j)) ∧
      (def3_3_V (⋃ j, S j) = def3_3_V ((⨆ j, Hyperideal.span (S j) : Hyperideal R) : Set R)) ∧
      (def3_3_V ((I ⊓ J : Hyperideal R) : Set R) =
        def3_3_V (I : Set R) ∪ def3_3_V (J : Set R)) ∧
      (def3_3_V ((I ⊓ J : Hyperideal R) : Set R) =
        def3_3_V ((I * J : Hyperideal R) : Set R)) :=
  ⟨KrasnerSpectrum.zeroLocus_iUnion S,
   (KrasnerSpectrum.zeroLocus_iUnion S).trans (by
     dsimp only [def3_3_V]
     rw [Set.iInter_congr fun j ↦ (KrasnerSpectrum.zeroLocus_span (S j)).symm,
       ← KrasnerSpectrum.zeroLocus_iSup]),
   KrasnerSpectrum.zeroLocus_inf I J,
   (KrasnerSpectrum.zeroLocus_inf I J).trans (KrasnerSpectrum.zeroLocus_mul I J).symm⟩

/-- Proposition `\ref{iii-7}`: For hyperideals `I, J` of `R`, `V(I) = V(√I)` and
`V(I) ⊆ V(J) ↔ √J ≤ √I`. -/
theorem prop3_7_zeroLocus_radical (I J : Hyperideal R) :
    (def3_3_V (I : Set R) = def3_3_V (I.radical : Set R)) ∧
      (def3_3_V (I : Set R) ⊆ def3_3_V (J : Set R) ↔ J.radical ≤ I.radical) :=
  ⟨(KrasnerSpectrum.zeroLocus_radical I).symm, KrasnerSpectrum.zeroLocus_subset_zeroLocus_iff⟩

/-- Theorem `\ref{iii-8}`: A good unital homomorphism `f : UnitalKrasnerHom R S` induces a
continuous map `KrasnerSpectrum.comap f : Spec(S) → Spec(R)` satisfying
`(comap f) ⁻¹' V(I) = V(f(I))`. -/
theorem thm3_8_comap_continuous {S : Type v} [CommKrasnerHyperring S]
    (f : UnitalKrasnerHom R S) (I : Hyperideal R) :
    Continuous (KrasnerSpectrum.comap f) ∧
      KrasnerSpectrum.comap f ⁻¹' def3_3_V (I : Set R) = def3_3_V (f '' (I : Set R)) :=
  ⟨(KrasnerSpectrum.comap f).continuous,
   KrasnerSpectrum.preimage_zeroLocus_eq_zeroLocus_image f (I : Set R)⟩

/-- Theorem `\ref{iii-9}`: For a hyperideal `I` of `R`, `comap (mkUnitalQ I)` is an injective
closed map with image `V(I)`, inducing a homeomorphism `Spec(R ⧸ I) ≃ₜ V(I)`. -/
theorem thm3_9_quotient_homeomorph (I : Hyperideal R) :
    (Set.range (KrasnerSpectrum.comap (Hyperideal.mkUnitalQ I)) = def3_3_V (I : Set R)) ∧
      Function.Injective (KrasnerSpectrum.comap (Hyperideal.mkUnitalQ I)) ∧
      Nonempty (Spec (R ⧸ I) ≃ₜ def3_3_V (I : Set R)) :=
  ⟨KrasnerSpectrum.range_comap_mkUnitalQ I,
   (KrasnerSpectrum.isClosedEmbedding_comap_mkUnitalQ I).injective,
   ⟨KrasnerSpectrum.quotientHomeomorphZeroLocus I⟩⟩

/-- Corollary `\ref{iii-10}`: For every commutative Krasner hyperring `R`,
`Spec(R ⧸ nil(R)) ≃ₜ Spec(R)`. -/
noncomputable def cor3_10_nilradical_quotient_homeomorph :
    Spec (R ⧸ Hyperideal.nilradical R) ≃ₜ Spec R :=
  KrasnerSpectrum.nilradicalQuotientHomeomorph

/-- Theorem `\ref{iii-11}`: Disjoint-union homeomorphism
`Spec(R₁) ⊕ Spec(R₂) ≃ₜ Spec(R₁ × R₂)`. -/
noncomputable def thm3_11_prod_homeomorph (R₁ : Type u) (R₂ : Type v)
    [CommKrasnerHyperring R₁] [CommKrasnerHyperring R₂] :
    Spec R₁ ⊕ Spec R₂ ≃ₜ Spec (KrasnerProd R₁ R₂) :=
  KrasnerSpectrum.prodHomeomorph R₁ R₂

end SpectrumAndZeroLocus

section ChineseRemainderAndConnectedness
variable {R : Type u} [CommKrasnerHyperring R]

/-- Definition `\ref{iii-12}`: Two hyperideals `I` and `J` of `R` are comaximal if
`I + J = R` (`I ⊔ J = ⊤`). -/
def AreComaximal (I J : Hyperideal R) : Prop := I ⊔ J = ⊤

lemma areComaximal_symm {I J : Hyperideal R} (h : AreComaximal I J) : AreComaximal J I :=
  (sup_comm (a := J) (b := I)).trans h

lemma areComaximal_mul_right {I J K : Hyperideal R}
    (hIJ : AreComaximal I J) (hIK : AreComaximal I K) : AreComaximal I (J * K) := by
  have h1J : (1 : R) ∈ I ⊔ J := by rw [hIJ]; trivial
  have h1K : (1 : R) ∈ I ⊔ K := by rw [hIK]; trivial
  rcases Hyperideal.mem_sup_iff.mp h1J with ⟨a, haI, j, hjJ, h1aj⟩
  rcases Hyperideal.mem_sup_iff.mp h1K with ⟨b, hbI, k, hkK, h1bk⟩
  have hmul_ay : a * 1 ∈ I ⊔ (J * K) :=
    (le_sup_left : I ≤ I ⊔ (J * K)) (I.mul_right_mem 1 haI)
  have hmul_jy : j * 1 ∈ (j * ·) '' HyperAdd.hadd b k := ⟨1, h1bk, rfl⟩
  rw [NonUnitalKrasnerHyperring.mul_hadd] at hmul_jy
  have hjb : j * b ∈ I ⊔ (J * K) :=
    (le_sup_left : I ≤ I ⊔ (J * K)) (I.mul_left_mem j hbI)
  have hjk : j * k ∈ I ⊔ (J * K) :=
    (le_sup_right : J * K ≤ I ⊔ (J * K))
      (Hyperideal.mem_mul_iff.mpr ⟨[(j, k)], List.cons_ne_nil _ _, fun p hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; exact ⟨hjJ, hkK⟩, by simp⟩)
  have hj1_mem : j * 1 ∈ I ⊔ (J * K) := (I ⊔ (J * K)).hadd_subset hjb hjk hmul_jy
  have h1_mem : (1 : R) ∈ I ⊔ (J * K) := by
    have h1_in : (1 : R) ∈ HyperAdd.hadd (a * 1) (j * 1) := by simpa using h1aj
    exact (I ⊔ (J * K)).hadd_subset hmul_ay hj1_mem h1_in
  exact Hyperideal.eq_top_iff_one_mem.mpr h1_mem

/-- Diagonal map `r ↦ (r + I, r + J)` into `KrasnerProd (R ⧸ I) (R ⧸ J)` as a Krasner inclusion
homomorphism for the two-factor Chinese Remainder Theorem (Theorem `\ref{iii-13}`). -/
def crtPairInclHom (I J : Hyperideal R) :
    KrasnerInclHom R (KrasnerProd (R ⧸ I) (R ⧸ J)) where
  toFun r := ⟨Hyperideal.mkQ I r, Hyperideal.mkQ J r⟩
  map_zero' := rfl
  image_hadd_subset' a b := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, ⟨c, hc, rfl⟩⟩
  map_mul' _ _ := rfl

/-- Induced quotient inclusion homomorphism `R ⧸ (I * J) → KrasnerProd (R ⧸ I) (R ⧸ J)`. -/
def crtQuotientInclHom (I J : Hyperideal R) :
    KrasnerInclHom (R ⧸ (I * J)) (KrasnerProd (R ⧸ I) (R ⧸ J)) where
  toFun := _root_.Quotient.lift (fun r ↦ crtPairInclHom I J r) fun a b hab ↦ by
    have hab' : a ∈ haddRight ((I * J : Hyperideal R) : Set R) b :=
      AddSubhypergroup.quotientRel_iff_mem_haddRight.mp hab
    rcases Set.mem_iUnion₂.mp hab' with ⟨u, huIJ, haub⟩
    have hu_inf : u ∈ I ⊓ J := Hyperideal.mul_le_inf huIJ
    refine KrasnerProd.ext ?_ ?_
    · change Hyperideal.mkQ I a = Hyperideal.mkQ I b
      rw [Hyperideal.mkQ_eq_iff]
      exact Set.mem_iUnion₂.mpr ⟨u, hu_inf.1, haub⟩
    · change Hyperideal.mkQ J a = Hyperideal.mkQ J b
      rw [Hyperideal.mkQ_eq_iff]
      exact Set.mem_iUnion₂.mpr ⟨u, hu_inf.2, haub⟩
  map_zero' := rfl
  image_hadd_subset' q₁ q₂ := by
    refine _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
    rintro _ ⟨q, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, ⟨c, hc, rfl⟩⟩
  map_mul' q₁ q₂ := by
    refine _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ rfl

/-- Theorem `\ref{iii-13}` (two-factor Chinese Remainder Theorem): If `I` and `J` are comaximal
hyperideals of `R`, then `I * J = I ⊓ J`, the diagonal map `crtPairInclHom I J` is surjective
with zero-fiber `I ⊓ J`, the induced quotient map `crtQuotientInclHom I J` from `R ⧸ (I * J)`
onto `KrasnerProd (R ⧸ I) (R ⧸ J)` is surjective, and whenever `I` or `J` is normal (in
particular for classical rings `DiscreteHyper A`), `crtQuotientInclHom I J` is bijective. -/
theorem thm3_13_chinese_remainder_two {I J : Hyperideal R} (hco : AreComaximal I J) :
    I * J = I ⊓ J ∧
      {r : R | crtPairInclHom I J r = 0} = ((I ⊓ J : Hyperideal R) : Set R) ∧
      Function.Surjective (crtPairInclHom I J) ∧
      Function.Surjective (crtQuotientInclHom I J) ∧
      ((I.IsNormal ∨ J.IsNormal) → Function.Bijective (crtQuotientInclHom I J)) := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hco]; trivial
  rcases Hyperideal.mem_sup_iff.mp h1 with ⟨x, hxI, y, hyJ, h1xy⟩
  have hmul_inf : I * J = I ⊓ J := by
    refine le_antisymm Hyperideal.mul_le_inf fun z ⟨hzI, hzJ⟩ ↦ ?_
    have hz1 : z ∈ (z * ·) '' HyperAdd.hadd x y := ⟨1, h1xy, mul_one z⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd] at hz1
    have hzx : z * x ∈ I * J :=
      Hyperideal.mem_mul_iff.mpr ⟨[(x, z)], List.cons_ne_nil _ _, fun p hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; exact ⟨hxI, hzJ⟩, by simp [mul_comm]⟩
    have hzy : z * y ∈ I * J :=
      Hyperideal.mem_mul_iff.mpr ⟨[(z, y)], List.cons_ne_nil _ _, fun p hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; exact ⟨hzI, hyJ⟩, by simp⟩
    exact (I * J).hadd_subset hzx hzy hz1
  have hker : {r : R | crtPairInclHom I J r = 0} = ((I ⊓ J : Hyperideal R) : Set R) := by
    ext r
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Hyperideal.mem_inf]
    change (⟨Hyperideal.mkQ I r, Hyperideal.mkQ J r⟩ : KrasnerProd (R ⧸ I) (R ⧸ J)) = 0 ↔
      r ∈ I ∧ r ∈ J
    rw [KrasnerProd.ext_iff]
    simp only [KrasnerProd.fst_zero, KrasnerProd.snd_zero, Hyperideal.mkQ_eq_zero_iff]
  have hsurj : Function.Surjective (crtPairInclHom I J) := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨r₁, rfl⟩ := Hyperideal.mkQ_surjective I q₁
    obtain ⟨r₂, rfl⟩ := Hyperideal.mkQ_surjective J q₂
    obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty (r₁ * y) (r₂ * x)
    refine ⟨w, KrasnerProd.ext ?_ ?_⟩
    · change Hyperideal.mkQ I w = Hyperideal.mkQ I r₁
      have hx_zero : Hyperideal.mkQ I x = 0 := Hyperideal.mkQ_eq_zero_iff.mpr hxI
      have hy_one : Hyperideal.mkQ I y = 1 := by
        change Hyperideal.mkQ I y = Hyperideal.mkQ I 1
        rw [Hyperideal.mkQ_eq_iff]
        refine Set.mem_iUnion₂.mpr ⟨-x, I.neg_mem hxI, ?_⟩
        exact AddCanonicalHypergroup.hadd_comm (-x) 1 ▸ (Polygroup.mem_hadd_rev h1xy).2
      have hmem : Hyperideal.mkQ I w ∈
          HyperAdd.hadd (Hyperideal.mkQ I (r₁ * y)) (Hyperideal.mkQ I (r₂ * x)) :=
        ⟨w, hw, rfl⟩
      have hmul1 : Hyperideal.mkQ I (r₁ * y) = Hyperideal.mkQ I r₁ := by
        change Hyperideal.mkQ I r₁ * Hyperideal.mkQ I y = Hyperideal.mkQ I r₁
        rw [hy_one, mul_one]
      have hmul2 : Hyperideal.mkQ I (r₂ * x) = 0 := by
        change Hyperideal.mkQ I r₂ * Hyperideal.mkQ I x = 0
        rw [hx_zero, mul_zero]
      rw [hmul1, hmul2, Polygroup.hadd_zero, Set.mem_singleton_iff] at hmem
      exact hmem
    · change Hyperideal.mkQ J w = Hyperideal.mkQ J r₂
      have hy_zero : Hyperideal.mkQ J y = 0 := Hyperideal.mkQ_eq_zero_iff.mpr hyJ
      have hx_one : Hyperideal.mkQ J x = 1 := by
        change Hyperideal.mkQ J x = Hyperideal.mkQ J 1
        rw [Hyperideal.mkQ_eq_iff]
        refine Set.mem_iUnion₂.mpr ⟨-y, J.neg_mem hyJ, ?_⟩
        exact AddCanonicalHypergroup.hadd_comm (-y) 1 ▸ (Polygroup.mem_hadd_rev h1xy).1
      have hmem : Hyperideal.mkQ J w ∈
          HyperAdd.hadd (Hyperideal.mkQ J (r₁ * y)) (Hyperideal.mkQ J (r₂ * x)) :=
        ⟨w, hw, rfl⟩
      have hmul1 : Hyperideal.mkQ J (r₁ * y) = 0 := by
        change Hyperideal.mkQ J r₁ * Hyperideal.mkQ J y = 0
        rw [hy_zero, mul_zero]
      have hmul2 : Hyperideal.mkQ J (r₂ * x) = Hyperideal.mkQ J r₂ := by
        change Hyperideal.mkQ J r₂ * Hyperideal.mkQ J x = Hyperideal.mkQ J r₂
        rw [hx_one, mul_one]
      rw [hmul1, hmul2, Polygroup.zero_hadd, Set.mem_singleton_iff] at hmem
      exact hmem
  have hq_surj : Function.Surjective (crtQuotientInclHom I J) := fun p ↦ by
    obtain ⟨r, hr⟩ := hsurj p
    exact ⟨Hyperideal.mkQ (I * J) r, hr⟩
  have hq_bij : (I.IsNormal ∨ J.IsNormal) → Function.Bijective (crtQuotientInclHom I J) := by
    intro hnorm
    refine ⟨?_, hq_surj⟩
    refine _root_.Quotient.ind₂ fun a b heq ↦ ?_
    have heqI : Hyperideal.mkQ I a = Hyperideal.mkQ I b := congrArg KrasnerProd.fst heq
    have heqJ : Hyperideal.mkQ J a = Hyperideal.mkQ J b := congrArg KrasnerProd.snd heq
    rw [Hyperideal.mkQ_eq_iff] at heqI heqJ
    rcases Set.mem_iUnion₂.mp heqI with ⟨u₁, hu₁I, haub₁⟩
    rcases Set.mem_iUnion₂.mp heqJ with ⟨u₂, hu₂J, haub₂⟩
    have hu₁_sub : u₁ ∈ HyperAdd.hadd a (-b) := (Polygroup.mem_hadd_rev haub₁).1
    have hu₂_sub : u₂ ∈ HyperAdd.hadd a (-b) := (Polygroup.mem_hadd_rev haub₂).1
    have hgamma : gammaStar R u₁ u₂ := by
      have hm1 : (⟨FundamentalRing.mk u₁⟩ : DiscreteHyper (FundamentalRing R)) =
          ⟨FundamentalRing.mk a + FundamentalRing.mk (-b)⟩ := by
        have hmem : (⟨FundamentalRing.mk u₁⟩ : DiscreteHyper (FundamentalRing R)) ∈
            (FundamentalRing.mkHom (R := R)) '' HyperAdd.hadd a (-b) := ⟨u₁, hu₁_sub, rfl⟩
        rw [(FundamentalRing.mkHom (R := R)).image_hadd] at hmem
        exact Set.mem_singleton_iff.mp hmem
      have hm2 : (⟨FundamentalRing.mk u₂⟩ : DiscreteHyper (FundamentalRing R)) =
          ⟨FundamentalRing.mk a + FundamentalRing.mk (-b)⟩ := by
        have hmem : (⟨FundamentalRing.mk u₂⟩ : DiscreteHyper (FundamentalRing R)) ∈
            (FundamentalRing.mkHom (R := R)) '' HyperAdd.hadd a (-b) := ⟨u₂, hu₂_sub, rfl⟩
        rw [(FundamentalRing.mkHom (R := R)).image_hadd] at hmem
        exact Set.mem_singleton_iff.mp hmem
      exact StronglyRegularRel.mk_eq_mk_iff.mp (DiscreteHyper.ext_iff.mp (hm1.trans hm2.symm))
    have hrel_zero : ∀ x y : R, gammaStar R x y →
        ∃ g ∈ gammaStarZero R, y ∈ HyperAdd.hadd x g := by
      intro x y hxy
      have hyx : gammaStar R y x := (gammaStar R).symm hxy
      have hnorm_rel : gammaStar R =
          StronglyRegularRel.ofNormalHyperideal (gammaStarZero R)
            (gammaStar R).zeroHyperideal_isNormal :=
        (StronglyRegularRel.ofNormalHyperideal_zeroHyperideal (gammaStar R)).symm
      rw [hnorm_rel, StronglyRegularRel.ofNormalHyperideal_apply (gammaStarZero R)
        (gammaStar R).zeroHyperideal_isNormal y x,
        AddSubhypergroup.quotientRel_iff_mem_haddRight] at hyx
      rcases Set.mem_iUnion₂.mp hyx with ⟨g, hg0, hygx⟩
      exact ⟨g, hg0, AddCanonicalHypergroup.hadd_comm g x ▸ hygx⟩
    rcases hnorm with hInorm | hJnorm
    · obtain ⟨g, hg0, hu₂_mem⟩ := hrel_zero u₁ u₂ hgamma
      have hu₂I : u₂ ∈ I :=
        I.hadd_subset hu₁I (Hyperideal.isNormal_iff_gammaStarZero_le.mp hInorm hg0) hu₂_mem
      have hu₂IJ : u₂ ∈ I * J := hmul_inf.symm ▸ ⟨hu₂I, hu₂J⟩
      change Hyperideal.mkQ (I * J) a = Hyperideal.mkQ (I * J) b
      rw [Hyperideal.mkQ_eq_iff]
      exact Set.mem_iUnion₂.mpr ⟨u₂, hu₂IJ, haub₂⟩
    · obtain ⟨g, hg0, hu₁_mem⟩ := hrel_zero u₂ u₁ ((gammaStar R).symm hgamma)
      have hu₁J : u₁ ∈ J :=
        J.hadd_subset hu₂J (Hyperideal.isNormal_iff_gammaStarZero_le.mp hJnorm hg0) hu₁_mem
      have hu₁IJ : u₁ ∈ I * J := hmul_inf.symm ▸ ⟨hu₁I, hu₁J⟩
      change Hyperideal.mkQ (I * J) a = Hyperideal.mkQ (I * J) b
      rw [Hyperideal.mkQ_eq_iff]
      exact Set.mem_iUnion₂.mpr ⟨u₁, hu₁IJ, haub₁⟩
  exact ⟨hmul_inf, hker, hsurj, hq_surj, hq_bij⟩

/-- Product `I₁ * (I₂ * ... * ⊤)` of a finite list of hyperideals (Theorem `\ref{iii-13}`). -/
def crtListProd : List (Hyperideal R) → Hyperideal R
  | [] => ⊤
  | I :: L => I * crtListProd L

/-- Intersection `I₁ ⊓ (I₂ ⊓ ... ⊓ ⊤)` of a finite list of hyperideals (Theorem `\ref{iii-13}`). -/
def crtListInf : List (Hyperideal R) → Hyperideal R
  | [] => ⊤
  | I :: L => I ⊓ crtListInf L

lemma areComaximal_crtListProd {I : Hyperideal R} :
    ∀ {_L : List (Hyperideal R)}, (∀ J ∈ _L, AreComaximal I J) → AreComaximal I (crtListProd _L)
  | [], _ => eq_top_iff.mpr le_sup_right
  | J :: _L, h =>
    areComaximal_mul_right (h J (List.mem_cons_self ..))
      (areComaximal_crtListProd fun K hK ↦ h K (List.mem_cons_of_mem _ hK))

lemma crtListProd_le_crtListInf : ∀ L : List (Hyperideal R), crtListProd L ≤ crtListInf L
  | [] => le_rfl
  | _ :: L =>
    le_inf (le_trans Hyperideal.mul_le_inf inf_le_left)
      (le_trans Hyperideal.mul_le_inf (le_trans inf_le_right (crtListProd_le_crtListInf L)))

/-- Iterated Cartesian product `(R ⧸ I₁) × ((R ⧸ I₂) × ... × PUnit)` for the `k`-fold Chinese
Remainder Theorem (Theorem `\ref{iii-13}`). -/
def crtListTarget : List (Hyperideal R) → Type u
  | [] => DiscreteHyper PUnit.{u + 1}
  | I :: L => KrasnerProd (R ⧸ I) (crtListTarget L)

@[simp] lemma crtListTarget_nil :
    crtListTarget ([] : List (Hyperideal R)) = DiscreteHyper PUnit.{u + 1} := rfl

@[simp] lemma crtListTarget_cons (I : Hyperideal R) (L : List (Hyperideal R)) :
    crtListTarget (I :: L) = KrasnerProd (R ⧸ I) (crtListTarget L) := rfl

/-- Canonical `CommKrasnerHyperring` instance on `crtListTarget L`. -/
instance instCommKrasnerHyperringCrtListTarget :
    ∀ L : List (Hyperideal R), CommKrasnerHyperring (crtListTarget L)
  | [] => DiscreteHyper.instCommKrasnerHyperring
  | _ :: L =>
    let _ := instCommKrasnerHyperringCrtListTarget L
    KrasnerProd.instCommKrasnerHyperring

/-- Diagonal Krasner inclusion homomorphism `r ↦ (r + I₁, ..., r + I_k)` for a finite list of
hyperideals (Theorem `\ref{iii-13}`). -/
def crtListInclHom : ∀ L : List (Hyperideal R), KrasnerInclHom R (crtListTarget L)
  | [] =>
    { toFun := fun _ ↦ 0
      map_zero' := rfl
      image_hadd_subset' := fun _ _ ↦ by
        rintro _ ⟨_, _, rfl⟩
        exact rfl
      map_mul' := fun _ _ ↦ rfl }
  | I :: L =>
    { toFun := fun r ↦ ⟨Hyperideal.mkQ I r, crtListInclHom L r⟩
      map_zero' := KrasnerProd.ext rfl (crtListInclHom L).map_zero
      image_hadd_subset' := fun a b ↦ by
        rintro _ ⟨c, hc, rfl⟩
        exact ⟨⟨c, hc, rfl⟩, (crtListInclHom L).image_hadd_subset a b ⟨c, hc, rfl⟩⟩
      map_mul' := fun a b ↦
        KrasnerProd.ext rfl ((crtListInclHom L).map_mul a b) }

lemma crtListInclHom_nil (r : R) :
    crtListInclHom ([] : List (Hyperideal R)) r = 0 := rfl

lemma crtListInclHom_cons (I : Hyperideal R) (L : List (Hyperideal R)) (r : R) :
    crtListInclHom (I :: L) r = ⟨Hyperideal.mkQ I r, crtListInclHom L r⟩ := rfl

private lemma crtListInclHom_eq_of_mem_inf :
    ∀ (L : List (Hyperideal R)) {a b u : R},
      u ∈ crtListInf L → a ∈ HyperAdd.hadd u b → crtListInclHom L a = crtListInclHom L b
  | [], _, _, _, _, _ => rfl
  | I :: L, a, b, u, hu, haub => by
    simp only [crtListInclHom_cons]
    refine KrasnerProd.ext ?_ (crtListInclHom_eq_of_mem_inf L hu.2 haub)
    rw [Hyperideal.mkQ_eq_iff]
    exact Set.mem_iUnion₂.mpr ⟨u, hu.1, haub⟩

/-- Induced quotient Krasner inclusion homomorphism `R ⧸ (I₁ * ... * I_k) → R ⧸ I₁ × ... × R ⧸ I_k`
(Theorem `\ref{iii-13}`). -/
def crtListQuotientInclHom (L : List (Hyperideal R)) :
    KrasnerInclHom (R ⧸ crtListProd L) (crtListTarget L) where
  toFun := _root_.Quotient.lift (fun r ↦ crtListInclHom L r) fun a b hab ↦ by
    have hab' : a ∈ haddRight ((crtListProd L : Hyperideal R) : Set R) b :=
      AddSubhypergroup.quotientRel_iff_mem_haddRight.mp hab
    rcases Set.mem_iUnion₂.mp hab' with ⟨u, hu_prod, haub⟩
    exact crtListInclHom_eq_of_mem_inf L (crtListProd_le_crtListInf L hu_prod) haub
  map_zero' := (crtListInclHom L).map_zero
  image_hadd_subset' q₁ q₂ := by
    refine _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
    rintro _ ⟨q, ⟨c, hc, rfl⟩, rfl⟩
    exact (crtListInclHom L).image_hadd_subset a b ⟨c, hc, rfl⟩
  map_mul' q₁ q₂ := by
    refine _root_.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ (crtListInclHom L).map_mul a b

@[simp] lemma crtListQuotientInclHom_mkQ (L : List (Hyperideal R)) (r : R) :
    crtListQuotientInclHom L (Hyperideal.mkQ (crtListProd L) r) = crtListInclHom L r := rfl

/-- Theorem `\ref{iii-13}` (`k`-fold Chinese Remainder Theorem): For any pairwise comaximal finite
list `L = [I₁, ..., I_k]` of hyperideals of `R`, `I₁ * ... * I_k = I₁ ⊓ ... ⊓ I_k`, the diagonal
map `crtListInclHom L` is surjective with zero-fiber `I₁ ⊓ ... ⊓ I_k`, the induced quotient map
`crtListQuotientInclHom L` is surjective, and when every `I ∈ L` is normal (in particular for
classical rings `DiscreteHyper A`), `crtListQuotientInclHom L` is bijective. -/
theorem thm3_13_chinese_remainder_list :
    ∀ {L : List (Hyperideal R)}, L.Pairwise AreComaximal →
      crtListProd L = crtListInf L ∧
        {r : R | crtListInclHom L r = 0} = ((crtListInf L : Hyperideal R) : Set R) ∧
        Function.Surjective (crtListInclHom L) ∧
        Function.Surjective (crtListQuotientInclHom L) ∧
        ((∀ I ∈ L, I.IsNormal) → Function.Bijective (crtListQuotientInclHom L))
  | [], _ => by
    have hsub : Subsingleton (DiscreteHyper PUnit.{u + 1}) := ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ ↦ rfl⟩
    refine ⟨rfl, ?_, fun q ↦ ⟨0, hsub.elim _ q⟩, fun q ↦ ⟨0, hsub.elim _ q⟩,
      fun _ ↦ ⟨_root_.Quotient.ind₂ fun a b _ ↦ ?_, fun q ↦ ⟨0, hsub.elim _ q⟩⟩⟩
    · ext r
      simp only [Set.mem_ofPred_eq, crtListInclHom_nil, crtListInf]
      exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
    · change Hyperideal.mkQ (⊤ : Hyperideal R) a = Hyperideal.mkQ (⊤ : Hyperideal R) b
      rw [Hyperideal.mkQ_eq_iff]
      obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a (-b)
      exact Set.mem_iUnion₂.mpr ⟨u, trivial, neg_neg b ▸ (Polygroup.mem_hadd_rev hu).1⟩
  | I :: L, hpair => by
    rw [List.pairwise_cons] at hpair
    obtain ⟨hI_co, hL_pair⟩ := hpair
    obtain ⟨ih_prod, ih_ker, ih_surj, _, ih_bij⟩ := thm3_13_chinese_remainder_list hL_pair
    have hco_tail : AreComaximal I (crtListProd L) := areComaximal_crtListProd hI_co
    obtain ⟨h2_mul, _, h2_surj, _, h2_bij⟩ := thm3_13_chinese_remainder_two hco_tail
    have hprod_eq : crtListProd (I :: L) = crtListInf (I :: L) := by
      change I * crtListProd L = I ⊓ crtListInf L
      rw [h2_mul, ih_prod]
    have hker_eq : {r : R | crtListInclHom (I :: L) r = 0} =
        ((crtListInf (I :: L) : Hyperideal R) : Set R) := by
      ext r
      simp only [Set.mem_ofPred_eq, crtListInclHom_cons, crtListInf, SetLike.mem_coe,
        Hyperideal.mem_inf]
      change (⟨Hyperideal.mkQ I r, crtListInclHom L r⟩ :
          KrasnerProd (R ⧸ I) (crtListTarget L)) = 0 ↔
        r ∈ I ∧ r ∈ crtListInf L
      simp only [KrasnerProd.ext_iff, KrasnerProd.fst_zero, KrasnerProd.snd_zero,
        Hyperideal.mkQ_eq_zero_iff]
      have htail_mem : crtListInclHom L r = 0 ↔ r ∈ crtListInf L :=
        Set.ext_iff.mp ih_ker r
      exact and_congr_right fun _ ↦ htail_mem
    have hsurj_all : Function.Surjective (crtListInclHom (I :: L)) := by
      rintro ⟨q₁, q_tail⟩
      obtain ⟨r₂, rfl⟩ := ih_surj q_tail
      obtain ⟨r, hr⟩ := h2_surj ⟨q₁, Hyperideal.mkQ (crtListProd L) r₂⟩
      have hr1 : Hyperideal.mkQ I r = q₁ := congrArg KrasnerProd.fst hr
      have hq_tail : Hyperideal.mkQ (crtListProd L) r = Hyperideal.mkQ (crtListProd L) r₂ :=
        congrArg KrasnerProd.snd hr
      simp only [crtListInclHom_cons]
      exact ⟨r, KrasnerProd.ext hr1 (congrArg (crtListQuotientInclHom L) hq_tail)⟩
    have hq_surj : Function.Surjective (crtListQuotientInclHom (I :: L)) := fun q ↦ by
      obtain ⟨r, hr⟩ := hsurj_all q
      exact ⟨Hyperideal.mkQ (crtListProd (I :: L)) r, hr⟩
    have hq_bij : (∀ J ∈ I :: L, J.IsNormal) →
        Function.Bijective (crtListQuotientInclHom (I :: L)) := by
      intro hnorm
      refine ⟨?_, hq_surj⟩
      refine _root_.Quotient.ind₂ fun a b heq ↦ ?_
      have heqI : Hyperideal.mkQ I a = Hyperideal.mkQ I b := congrArg KrasnerProd.fst heq
      have heqL : crtListQuotientInclHom L (Hyperideal.mkQ (crtListProd L) a) =
          crtListQuotientInclHom L (Hyperideal.mkQ (crtListProd L) b) :=
        congrArg KrasnerProd.snd heq
      have htail_eq : Hyperideal.mkQ (crtListProd L) a = Hyperideal.mkQ (crtListProd L) b :=
        (ih_bij fun J hJ ↦ hnorm J (List.mem_cons_of_mem _ hJ)).1 heqL
      have hpair_eq : crtQuotientInclHom I (crtListProd L)
            (Hyperideal.mkQ (I * crtListProd L) a) =
          crtQuotientInclHom I (crtListProd L)
            (Hyperideal.mkQ (I * crtListProd L) b) :=
        KrasnerProd.ext heqI htail_eq
      exact (h2_bij (Or.inl (hnorm I (List.mem_cons_self ..)))).1 hpair_eq
    exact ⟨hprod_eq, hker_eq, hsurj_all, hq_surj, hq_bij⟩

/-- Predicate characterizing nontrivial idempotents `e * e = e`, `e ≠ 0`, `e ≠ 1`. -/
def IsNontrivialIdempotent (e : R) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ e ≠ 1

private noncomputable def homeomorphSumOfZeroLocusDecomp {I J : Hyperideal R}
    (hdisj : Disjoint (KrasnerSpectrum.zeroLocus (I : Set R))
      (KrasnerSpectrum.zeroLocus (J : Set R)))
    (huniv : KrasnerSpectrum.zeroLocus (I : Set R) ∪
      KrasnerSpectrum.zeroLocus (J : Set R) = Set.univ) :
    Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ₜ Spec R :=
  let eI := KrasnerSpectrum.quotientHomeomorphZeroLocus I
  let eJ := KrasnerSpectrum.quotientHomeomorphZeroLocus J
  let toFun : Spec (R ⧸ I) ⊕ Spec (R ⧸ J) → Spec R :=
    Sum.elim (fun a ↦ (eI a).1) (fun b ↦ (eJ b).1)
  have hbij : Function.Bijective toFun := by
    refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
    · cases a with
      | inl a₁ =>
        cases b with
        | inl a₂ => exact congrArg Sum.inl (eI.injective (Subtype.ext hab))
        | inr b₂ =>
          exfalso
          have hab' : (eI a₁).1 = (eJ b₂).1 := hab
          exact Set.disjoint_left.mp hdisj (eI a₁).2 (hab' ▸ (eJ b₂).2)
      | inr b₁ =>
        cases b with
        | inl a₂ =>
          exfalso
          have hab' : (eJ b₁).1 = (eI a₂).1 := hab
          exact Set.disjoint_left.mp hdisj (hab' ▸ (eI a₂).2) (eJ b₁).2
        | inr b₂ => exact congrArg Sum.inr (eJ.injective (Subtype.ext hab))
    · rcases (Set.eq_univ_iff_forall.mp huniv x) with hxI | hxJ
      · exact ⟨Sum.inl (eI.symm ⟨x, hxI⟩), congrArg Subtype.val (eI.apply_symm_apply ⟨x, hxI⟩)⟩
      · exact ⟨Sum.inr (eJ.symm ⟨x, hxJ⟩), congrArg Subtype.val (eJ.apply_symm_apply ⟨x, hxJ⟩)⟩
  let eqv : Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ Spec R := Equiv.ofBijective toFun hbij
  have hcont : Continuous toFun :=
    (continuous_subtype_val.comp eI.continuous).sumElim (continuous_subtype_val.comp eJ.continuous)
  have hclosed : IsClosedMap toFun := by
    intro Z hZ
    rw [isClosed_sum_iff] at hZ
    have himg : toFun '' Z =
        (Subtype.val '' (eI '' (Sum.inl ⁻¹' Z))) ∪
          (Subtype.val '' (eJ '' (Sum.inr ⁻¹' Z))) := by
      ext x
      simp only [Set.mem_image, Sum.exists, toFun, Sum.elim_inl, Sum.elim_inr,
        Set.mem_preimage, Set.mem_union, exists_exists_and_eq_and]
    rw [himg]
    exact IsClosed.union
      ((KrasnerSpectrum.isClosed_zeroLocus _).isClosedEmbedding_subtypeVal.isClosedMap _
        (eI.isClosedMap _ hZ.1))
      ((KrasnerSpectrum.isClosed_zeroLocus _).isClosedEmbedding_subtypeVal.isClosedMap _
        (eJ.isClosedMap _ hZ.2))
  { toEquiv := eqv
    continuous_toFun := hcont
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro Z hZ
      have hpre : eqv.invFun ⁻¹' Z = eqv '' Z := by
        ext x
        exact ⟨fun hx ↦ ⟨eqv.symm x, hx, eqv.apply_symm_apply x⟩,
          fun ⟨y, hy, hyx⟩ ↦ by change eqv.symm x ∈ Z; rw [← hyx, eqv.symm_apply_apply]; exact hy⟩
      rw [hpre]
      exact hclosed Z hZ }

/-- Corollary `\ref{iii-14}`:
1. If `R` decomposes as a nontrivial direct product `R₁ × R₂`, then `R` has a nontrivial
   idempotent.
2. Conversely, if `R` has a nontrivial idempotent `e`, there exist comaximal proper hyperideals
   `I, J` with `I * J = ⊥` and a homeomorphism `Spec(R ⧸ I) ⊕ Spec(R ⧸ J) ≃ₜ Spec(R)` decomposing
   `Spec(R)` into two nonempty clopen subspaces `V(I)` and `V(J)`. -/
theorem cor3_14_idempotent_product_and_spectrum_splitting :
    ((∃ (R₁ R₂ : Type u) (_ : CommKrasnerHyperring R₁) (_ : CommKrasnerHyperring R₂),
        Nontrivial R₁ ∧ Nontrivial R₂ ∧ Nonempty (KrasnerEquiv R (KrasnerProd R₁ R₂))) →
      ∃ e : R, IsNontrivialIdempotent e) ∧
    ((∃ e : R, IsNontrivialIdempotent e) →
      ∃ I J : Hyperideal R, AreComaximal I J ∧ I * J = ⊥ ∧ I ≠ ⊤ ∧ J ≠ ⊤ ∧
        Nonempty (Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ₜ Spec R)) := by
  refine ⟨fun ⟨R₁, R₂, _, _, _, _, ⟨iso⟩⟩ ↦ ?_, fun ⟨e, hee, he0, he1⟩ ↦ ?_⟩
  · have h_iso1 : iso 1 = (1 : KrasnerProd R₁ R₂) := by
      have hm := iso.map_mul 1 (iso.symm (1 : KrasnerProd R₁ R₂))
      rw [one_mul, iso.apply_symm_apply, mul_one] at hm
      exact hm.symm
    refine ⟨iso.symm ⟨1, 0⟩, ?_, ?_, ?_⟩
    · apply iso.injective
      change iso (iso.symm ⟨1, 0⟩ * iso.symm ⟨1, 0⟩) = iso (iso.symm ⟨1, 0⟩)
      rw [iso.map_mul, iso.apply_symm_apply]
      exact KrasnerProd.ext (mul_one 1) (zero_mul 0)
    · intro h0
      have h10 : (⟨1, 0⟩ : KrasnerProd R₁ R₂) = 0 := by
        rw [← iso.apply_symm_apply ⟨1, 0⟩, h0, iso.map_zero]
      exact one_ne_zero (congrArg KrasnerProd.fst h10)
    · intro h1
      have h11 : (⟨1, 0⟩ : KrasnerProd R₁ R₂) = (1 : KrasnerProd R₁ R₂) := by
        rw [← iso.apply_symm_apply ⟨1, 0⟩, h1, h_iso1]
      exact zero_ne_one (congrArg KrasnerProd.snd h11)
  · have h0 : (0 : R) ∈ (e * ·) '' HyperAdd.hadd 1 (-e) := by
      rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, mul_neg, hee]
      exact Polygroup.zero_mem_hadd_neg e
    rcases h0 with ⟨f, hf, hef⟩
    dsimp only at hef
    have hf1 : f ≠ 1 := by
      intro hf1'
      have hef1 : e * 1 = 0 := hf1' ▸ hef
      rw [mul_one] at hef1
      exact he0 hef1
    have h1ef : (1 : R) ∈ HyperAdd.hadd e f := by
      rw [AddCanonicalHypergroup.hadd_comm]
      simpa only [neg_neg] using (Polygroup.mem_hadd_rev hf).1
    let I := Hyperideal.span ({e} : Set R)
    let J := Hyperideal.span ({f} : Set R)
    have hco : AreComaximal I J :=
      Hyperideal.eq_top_iff_one_mem.mpr
        ((I ⊔ J).hadd_subset
          ((le_sup_left : I ≤ I ⊔ J) (Hyperideal.subset_span (Set.mem_singleton e)))
          ((le_sup_right : J ≤ I ⊔ J) (Hyperideal.subset_span (Set.mem_singleton f))) h1ef)
    have hIJ_bot : I * J = ⊥ := by
      refine eq_bot_iff.mpr fun z ⟨l, _, hl, hzl⟩ ↦ ?_
      refine (⊥ : Hyperideal R).haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
      obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
      have hprod : p.1 * p.2 = (r₁ * r₂) * (e * f) := by rw [← hr₁, ← hr₂]; ac_rfl
      rw [hprod, hef, mul_zero]
      exact (⊥ : Hyperideal R).zero_mem
    have hI_top : I ≠ ⊤ := fun htop ↦ by
      obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp (htop ▸ trivial : (1 : R) ∈ I)
      have he_eq : e = 1 := calc
        e = 1 * e := (one_mul e).symm
        _ = (r * e) * e := by rw [hr]
        _ = r * (e * e) := mul_assoc r e e
        _ = r * e := by rw [hee]
        _ = 1 := hr
      exact he1 he_eq
    have hJ_top : J ≠ ⊤ := fun htop ↦ by
      obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp (htop ▸ trivial : (1 : R) ∈ J)
      have hff : f * f = f := by
        have hmul : f * f ∈ (· * f) '' HyperAdd.hadd 1 (-e) := ⟨f, hf, rfl⟩
        rw [NonUnitalKrasnerHyperring.hadd_mul, one_mul, neg_mul, hef,
          neg_zero, Polygroup.hadd_zero, Set.mem_singleton_iff] at hmul
        exact hmul
      have hf_eq : f = 1 := calc
        f = 1 * f := (one_mul f).symm
        _ = (r * f) * f := by rw [hr]
        _ = r * (f * f) := mul_assoc r f f
        _ = r * f := by rw [hff]
        _ = 1 := hr
      exact hf1 hf_eq
    have hdisj : Disjoint (KrasnerSpectrum.zeroLocus (I : Set R))
        (KrasnerSpectrum.zeroLocus (J : Set R)) := by
      rw [Set.disjoint_left]
      intro x hxI hxJ
      have h1_in : (1 : R) ∈ x.asHyperideal := by
        have hsup : I ⊔ J ≤ x.asHyperideal := sup_le hxI hxJ
        rw [hco] at hsup
        exact hsup trivial
      exact x.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h1_in)
    have huniv : KrasnerSpectrum.zeroLocus (I : Set R) ∪
        KrasnerSpectrum.zeroLocus (J : Set R) = Set.univ := by
      rw [← KrasnerSpectrum.zeroLocus_mul, hIJ_bot]
      exact KrasnerSpectrum.zeroLocus_bot
    exact ⟨I, J, hco, hIJ_bot, hI_top, hJ_top, ⟨homeomorphSumOfZeroLocusDecomp hdisj huniv⟩⟩

lemma areComaximal_span_pow {x y : R}
    (hco : AreComaximal (Hyperideal.span {x}) (Hyperideal.span {y})) :
    ∀ n : ℕ, AreComaximal (Hyperideal.span {x ^ n}) (Hyperideal.span {y ^ n}) := by
  have hpow_left : ∀ m : ℕ, AreComaximal (Hyperideal.span {x ^ m}) (Hyperideal.span {y}) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact Hyperideal.eq_top_iff_one_mem.mpr
        ((le_sup_left : Hyperideal.span {1} ≤ Hyperideal.span {1} ⊔ Hyperideal.span {y})
          (Hyperideal.subset_span (Set.mem_singleton 1)))
    | succ k ih =>
      rw [pow_succ']
      have hmul_le : Hyperideal.span {x} * Hyperideal.span {x ^ k} ≤
          Hyperideal.span {x * x ^ k} := by
        rintro z ⟨l, _, hl, hzl⟩
        refine (Hyperideal.span {x * x ^ k}).haddList_subset (fun w hw ↦ ?_) hzl
        rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
        obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
        obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
        rw [Hyperideal.mem_span_singleton]
        exact ⟨r₁ * r₂, by rw [← hr₁, ← hr₂]; ac_rfl⟩
      have hco' := areComaximal_symm (areComaximal_mul_right (areComaximal_symm hco)
        (areComaximal_symm ih))
      exact eq_top_iff.mpr (hco' ▸ sup_le_sup_right hmul_le _)
  intro n
  have hpow_right : ∀ m : ℕ, AreComaximal (Hyperideal.span {y ^ m}) (Hyperideal.span {x ^ n}) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact Hyperideal.eq_top_iff_one_mem.mpr
        ((le_sup_left : Hyperideal.span {1} ≤ Hyperideal.span {1} ⊔ Hyperideal.span {x ^ n})
          (Hyperideal.subset_span (Set.mem_singleton 1)))
    | succ k ih =>
      rw [pow_succ']
      have hmul_le : Hyperideal.span {y} * Hyperideal.span {y ^ k} ≤
          Hyperideal.span {y * y ^ k} := by
        rintro z ⟨l, _, hl, hzl⟩
        refine (Hyperideal.span {y * y ^ k}).haddList_subset (fun w hw ↦ ?_) hzl
        rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
        obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
        obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
        rw [Hyperideal.mem_span_singleton]
        exact ⟨r₁ * r₂, by rw [← hr₁, ← hr₂]; ac_rfl⟩
      have hco' := areComaximal_symm (areComaximal_mul_right (hpow_left n) (areComaximal_symm ih))
      exact eq_top_iff.mpr (hco' ▸ sup_le_sup_right hmul_le _)
  exact areComaximal_symm (hpow_right n)

/-- Lemma `\ref{iii-15}` (idempotent lifting modulo `nil(R)`): If `R ⧸ nil(R)` possesses a
nontrivial idempotent, then `R` itself possesses a nontrivial idempotent. -/
theorem lem3_15_lift_idempotent_nilradical
    (h : ∃ q : R ⧸ Hyperideal.nilradical R, IsNontrivialIdempotent q) :
    ∃ e : R, IsNontrivialIdempotent e := by
  rcases h with ⟨q, hqq, hq0, hq1⟩
  obtain ⟨x, rfl⟩ := Hyperideal.mkQ_surjective (Hyperideal.nilradical R) q
  have hxx : Hyperideal.mkQ (Hyperideal.nilradical R) (x * x) =
      Hyperideal.mkQ (Hyperideal.nilradical R) x := hqq
  rw [Hyperideal.mkQ_eq_iff] at hxx
  rcases Set.mem_iUnion₂.mp hxx with ⟨u, hunil, huxx⟩
  have hu_mem : u ∈ (x * ·) '' HyperAdd.hadd x (-1) := by
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_neg_one]
    exact (Polygroup.mem_hadd_rev huxx).1
  rcases hu_mem with ⟨y, hyx1, hxyu⟩
  dsimp only at hxyu
  rw [← hxyu] at hunil
  rcases Hyperideal.mem_nilradical_iff.mp hunil with ⟨n, hpow0⟩
  rw [mul_pow] at hpow0
  have h1xy : (1 : R) ∈ HyperAdd.hadd x (-y) := by
    have h1_neg : (1 : R) ∈ (- ·) '' HyperAdd.hadd (-x) y :=
      ⟨-1, (Polygroup.mem_hadd_rev hyx1).2, neg_neg 1⟩
    rwa [AddCanonicalHypergroup.image_neg_hadd, neg_neg] at h1_neg
  have hco1 : AreComaximal (Hyperideal.span ({x} : Set R)) (Hyperideal.span ({y} : Set R)) := by
    have hny : -y ∈ Hyperideal.span ({y} : Set R) :=
      (Hyperideal.span {y}).neg_mem (Hyperideal.subset_span (Set.mem_singleton y))
    exact Hyperideal.eq_top_iff_one_mem.mpr
      ((Hyperideal.span {x} ⊔ Hyperideal.span {y}).hadd_subset
        ((le_sup_left : Hyperideal.span {x} ≤ Hyperideal.span {x} ⊔ Hyperideal.span {y})
          (Hyperideal.subset_span (Set.mem_singleton x)))
        ((le_sup_right : Hyperideal.span {y} ≤ Hyperideal.span {x} ⊔ Hyperideal.span {y}) hny)
        h1xy)
  have hco_n := areComaximal_span_pow hco1 n
  let I := Hyperideal.span ({x ^ n} : Set R)
  let J := Hyperideal.span ({y ^ n} : Set R)
  have hmul_bot : I * J = ⊥ := by
    refine eq_bot_iff.mpr fun z ⟨l, _, hl, hzl⟩ ↦ ?_
    refine (⊥ : Hyperideal R).haddList_subset (fun w hw ↦ ?_) hzl
    rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
    obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
    have hprod : p.1 * p.2 = (r₁ * r₂) * (x ^ n * y ^ n) := by rw [← hr₁, ← hr₂]; ac_rfl
    rw [hprod, hpow0, mul_zero]
    exact (⊥ : Hyperideal R).zero_mem
  have hI_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp (htop ▸ trivial : (1 : R) ∈ I)
    have hyn0 : y ^ n = 0 := calc
      y ^ n = 1 * y ^ n := (one_mul _).symm
      _ = (r * x ^ n) * y ^ n := by rw [hr]
      _ = r * (x ^ n * y ^ n) := mul_assoc r _ _
      _ = 0 := by rw [hpow0, mul_zero]
    have hy0 : Hyperideal.mkQ (Hyperideal.nilradical R) y = 0 :=
      Hyperideal.mkQ_eq_zero_iff.mpr (Hyperideal.mem_nilradical_iff.mpr ⟨n, hyn0⟩)
    have hmem : Hyperideal.mkQ (Hyperideal.nilradical R) y ∈
        HyperAdd.hadd (Hyperideal.mkQ (Hyperideal.nilradical R) x)
          (-Hyperideal.mkQ (Hyperideal.nilradical R) 1) :=
      ⟨y, hyx1, rfl⟩
    rw [hy0, Polygroup.zero_mem_hadd_iff_left, neg_neg] at hmem
    exact hq1 hmem
  have hJ_top : J ≠ ⊤ := fun htop ↦ by
    obtain ⟨s, hs⟩ := Hyperideal.mem_span_singleton.mp (htop ▸ trivial : (1 : R) ∈ J)
    have hxn0 : x ^ n = 0 := calc
      x ^ n = x ^ n * 1 := (mul_one _).symm
      _ = x ^ n * (s * y ^ n) := by rw [hs]
      _ = (x ^ n * y ^ n) * s := by ac_rfl
      _ = 0 := by rw [hpow0, zero_mul]
    exact hq0 (Hyperideal.mkQ_eq_zero_iff.mpr (Hyperideal.mem_nilradical_iff.mpr ⟨n, hxn0⟩))
  have h1_co : (1 : R) ∈ I ⊔ J := by rw [hco_n]; trivial
  rcases Hyperideal.mem_sup_iff.mp h1_co with ⟨e₁, he₁I, e₂, he₂J, h1_e₁e₂⟩
  have he₁e₂_zero : e₁ * e₂ = 0 := by
    have hmem : e₁ * e₂ ∈ I * J :=
      Hyperideal.mem_mul_iff.mpr ⟨[(e₁, e₂)], List.cons_ne_nil _ _, fun p hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; exact ⟨he₁I, he₂J⟩, by simp⟩
    rw [hmul_bot] at hmem
    exact Hyperideal.mem_bot.mp hmem
  have he₁_idem : e₁ * e₁ = e₁ := by
    have hmem : e₁ * 1 ∈ (e₁ * ·) '' HyperAdd.hadd e₁ e₂ := ⟨1, h1_e₁e₂, rfl⟩
    rw [mul_one, NonUnitalKrasnerHyperring.mul_hadd, he₁e₂_zero,
      Polygroup.hadd_zero, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have he₁_ne_zero : e₁ ≠ 0 := by
    intro h0
    rw [h0, Polygroup.zero_hadd, Set.mem_singleton_iff] at h1_e₁e₂
    exact hJ_top (Hyperideal.eq_top_iff_one_mem.mpr (h1_e₁e₂ ▸ he₂J))
  have he₁_ne_one : e₁ ≠ 1 := fun h1 ↦
    hI_top (Hyperideal.eq_top_iff_one_mem.mpr (h1 ▸ he₁I))
  exact ⟨e₁, he₁_idem, he₁_ne_zero, he₁_ne_one⟩

/-- Corollary of Lemma `\ref{iii-15}` and Corollary `\ref{iii-14}`: lifting a nontrivial
idempotent from `R ⧸ nil(R)` yields comaximal proper hyperideals `I, J` with `I * J = ⊥` and a
topological decomposition `Spec(R ⧸ I) ⊕ Spec(R ⧸ J) ≃ₜ Spec(R)`. -/
theorem lem3_15_lift_idempotent_nilradical_decomp
    (h : ∃ q : R ⧸ Hyperideal.nilradical R, IsNontrivialIdempotent q) :
    ∃ I J : Hyperideal R, AreComaximal I J ∧ I * J = ⊥ ∧ I ≠ ⊤ ∧ J ≠ ⊤ ∧
      Nonempty (Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ₜ Spec R) :=
  (cor3_14_idempotent_product_and_spectrum_splitting).2 (lem3_15_lift_idempotent_nilradical h)

/-- Theorem `\ref{iii-16}`: If `Spec(R)` is disconnected (for a nontrivial commutative Krasner
hyperring `R`), then `Spec(R)` splits as a disjoint union `Spec(R ⧸ I) ⊕ Spec(R ⧸ J) ≃ₜ Spec(R)`
along comaximal proper hyperideals `I, J` with `I * J ≤ nil(R)`, and when `R = DiscreteHyper A`
is a classical ring, `A` decomposes as a nontrivial direct product `A ⧸ I₀ × A ⧸ J₀`. -/
theorem thm3_16_disconnected_decomp [Nontrivial R] (hdisc : ¬ ConnectedSpace (Spec R)) :
    ∃ I J : Hyperideal R, AreComaximal I J ∧ I * J ≤ Hyperideal.nilradical R ∧
      I ≠ ⊤ ∧ J ≠ ⊤ ∧ Nonempty (Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ₜ Spec R) := by
  have hne_spec : Nonempty (Spec R) := by
    obtain ⟨M, hM, _⟩ := Hyperideal.exists_le_isMaximal (I := ⊥)
      (fun htop ↦ zero_ne_one (Hyperideal.mem_bot.mp
        (htop ▸ trivial : (1 : R) ∈ (⊥ : Hyperideal R))).symm)
    exact ⟨⟨M, hM.isPrime⟩⟩
  obtain ⟨C, D, hCc, hDc, hCne, hDne, hdisj, huniv⟩ :=
    ((def2_12_topological_notions (Spec R)).1).mp ⟨hdisc, hne_spec⟩
  rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal C).mp hCc with ⟨I, rfl⟩
  rcases (KrasnerSpectrum.isClosed_iff_zeroLocus_hyperideal D).mp hDc with ⟨J, rfl⟩
  have hco : AreComaximal I J := by
    by_contra hnot
    obtain ⟨M, hM, hIM⟩ := Hyperideal.exists_le_isMaximal hnot
    let x : Spec R := ⟨M, hM.isPrime⟩
    exact Set.disjoint_left.mp hdisj
      (le_trans le_sup_left hIM : I ≤ x.asHyperideal)
      (le_trans le_sup_right hIM : J ≤ x.asHyperideal)
  have hmul_nil : I * J ≤ Hyperideal.nilradical R := by
    rw [Hyperideal.nilradical_eq_sInf]
    refine le_sInf fun P hP ↦ ?_
    have hmem : (⟨P, hP⟩ : Spec R) ∈
        KrasnerSpectrum.zeroLocus (I : Set R) ∪ KrasnerSpectrum.zeroLocus (J : Set R) := by
      rw [huniv]; trivial
    rw [← KrasnerSpectrum.zeroLocus_mul] at hmem
    exact hmem
  have hI_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨x, hx⟩ := hCne
    rw [htop, KrasnerSpectrum.zeroLocus_top] at hx
    exact hx
  have hJ_top : J ≠ ⊤ := fun htop ↦ by
    obtain ⟨y, hy⟩ := hDne
    rw [htop, KrasnerSpectrum.zeroLocus_top] at hy
    exact hy
  exact ⟨I, J, hco, hmul_nil, hI_top, hJ_top, ⟨homeomorphSumOfZeroLocusDecomp hdisj huniv⟩⟩

/-- Theorem `\ref{iii-16}` (classical commutative ring case): When `R = DiscreteHyper A` is a
classical commutative ring and `Spec(DiscreteHyper A)` is disconnected, `A` decomposes as a
nontrivial direct product `A ≃+* (A ⧸ I₀) × (A ⧸ J₀)` of proper quotient rings. -/
theorem thm3_16_classical_ring_product_decomp {A : Type u} [CommRing A] [Nontrivial A]
    (hdisc : ¬ ConnectedSpace (Spec (DiscreteHyper A))) :
    ∃ I₀ J₀ : Ideal A, I₀ ≠ ⊤ ∧ J₀ ≠ ⊤ ∧
      Nonempty (A ≃+* (A ⧸ I₀) × (A ⧸ J₀)) := by
  obtain ⟨I, J, hco, hmul_nil, hI_top, hJ_top, _⟩ := thm3_16_disconnected_decomp hdisc
  let iso := (DiscreteHyper.hyperidealOrderIso (R := A)).symm
  have h1_mem : (1 : A) ∈ iso I ⊔ iso J := by
    rw [← map_sup, hco, map_top]
    trivial
  rcases Submodule.mem_sup.mp h1_mem with ⟨a, haI, b, hbJ, hab⟩
  have ha_mem : (⟨a⟩ : DiscreteHyper A) ∈ I := by
    have ha' : (⟨a⟩ : DiscreteHyper A) ∈ (DiscreteHyper.hyperidealOrderIso (R := A)) (iso I) :=
      (DiscreteHyper.mem_hyperidealOrderIso (iso I) ⟨a⟩).mpr haI
    rwa [OrderIso.apply_symm_apply] at ha'
  have hb_mem : (⟨b⟩ : DiscreteHyper A) ∈ J := by
    have hb' : (⟨b⟩ : DiscreteHyper A) ∈ (DiscreteHyper.hyperidealOrderIso (R := A)) (iso J) :=
      (DiscreteHyper.mem_hyperidealOrderIso (iso J) ⟨b⟩).mpr hbJ
    rwa [OrderIso.apply_symm_apply] at hb'
  have hab_mul : (⟨a⟩ : DiscreteHyper A) * ⟨b⟩ ∈ I * J :=
    Hyperideal.mem_mul_iff.mpr ⟨[(⟨a⟩, ⟨b⟩)], List.cons_ne_nil _ _, fun p hp ↦ by
      rw [List.mem_singleton] at hp; subst hp; exact ⟨ha_mem, hb_mem⟩, by simp⟩
  rcases Hyperideal.mem_nilradical_iff.mp (hmul_nil hab_mul) with ⟨n, hpow0⟩
  have hab_pow : (a * b) ^ n = 0 := by
    have h0 : (⟨(a * b) ^ n⟩ : DiscreteHyper A) = ⟨0⟩ := hpow0
    exact DiscreteHyper.ext_iff.mp h0
  let I₀ : Ideal A := Ideal.span ({a ^ n} : Set A)
  let J₀ : Ideal A := Ideal.span ({b ^ n} : Set A)
  have hcoprime_ab : IsCoprime a b := ⟨1, 1, by rw [one_mul, one_mul]; exact hab⟩
  have hcoprime_pow : IsCoprime (a ^ n) (b ^ n) := hcoprime_ab.pow
  have hcoprime : IsCoprime I₀ J₀ := by
    rw [Ideal.isCoprime_iff_sup_eq]
    rcases hcoprime_pow with ⟨u, v, huv⟩
    refine (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ?_)
    exact ⟨u * a ^ n, I₀.mul_mem_left u (Ideal.subset_span rfl),
      v * b ^ n, J₀.mul_mem_left v (Ideal.subset_span rfl), huv⟩
  have hI₀_top : I₀ ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (htop ▸ trivial : (1 : A) ∈ I₀)
    have hbn0 : b ^ n = 0 := calc
      b ^ n = 1 * b ^ n := (one_mul _).symm
      _ = (r * a ^ n) * b ^ n := by rw [hr]
      _ = r * (a * b) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 0 := by rw [hab_pow, mul_zero]
    have h1_mem' : (1 : A) ∈ iso I := by
      have h1a : IsCoprime a (b ^ n) := hcoprime_ab.pow_right
      rcases h1a with ⟨u, v, huv⟩
      rw [hbn0, mul_zero, add_zero] at huv
      have hmem_span : u * a ∈ iso I := (iso I).mul_mem_left u haI
      rwa [huv] at hmem_span
    have hI_eq : I = ⊤ :=
      iso.injective (by rw [map_top]; exact (Ideal.eq_top_iff_one _).mpr h1_mem')
    exact hI_top hI_eq
  have hJ₀_top : J₀ ≠ ⊤ := fun htop ↦ by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (htop ▸ trivial : (1 : A) ∈ J₀)
    have han0 : a ^ n = 0 := calc
      a ^ n = a ^ n * 1 := (mul_one _).symm
      _ = a ^ n * (s * b ^ n) := by rw [hs]
      _ = s * (a * b) ^ n := by
        rw [← mul_assoc, mul_comm (a ^ n) s, mul_assoc, ← mul_pow]
      _ = 0 := by rw [hab_pow, mul_zero]
    have h1_mem' : (1 : A) ∈ iso J := by
      have h1b : IsCoprime (a ^ n) b := hcoprime_ab.pow_left
      rcases h1b with ⟨u, v, huv⟩
      rw [han0, mul_zero, zero_add] at huv
      have hmem_span : v * b ∈ iso J := (iso J).mul_mem_left v hbJ
      rwa [huv] at hmem_span
    have hJ_eq : J = ⊤ :=
      iso.injective (by rw [map_top]; exact (Ideal.eq_top_iff_one _).mpr h1_mem')
    exact hJ_top hJ_eq
  have hinf_bot : I₀ ⊓ J₀ = ⊥ := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hcoprime, Ideal.span_singleton_mul_span_singleton,
      ← mul_pow, hab_pow, Ideal.span_singleton_eq_bot.mpr rfl]
  let eqv : A ≃+* (A ⧸ I₀) × (A ⧸ J₀) :=
    (RingEquiv.quotientBot A).symm.trans
      ((Ideal.quotEquivOfEq hinf_bot.symm).trans
        (Ideal.quotientInfEquivQuotientProd I₀ J₀ hcoprime))
  exact ⟨I₀, J₀, hI₀_top, hJ₀_top, ⟨eqv⟩⟩

end ChineseRemainderAndConnectedness

section BasisIrreducibilityAndT0
variable {R : Type u} [CommKrasnerHyperring R]

/-- Basic open subset `W(f) = {P ∈ Spec(R) | f ∉ P}` (Remark `\ref{iii-17}`). -/
def def3_17_W (f : R) : Set (Spec R) := KrasnerSpectrum.basicOpen f

/-- Remark `\ref{iii-17}`: Basic properties of the principal open basis `{W(f) | f ∈ R}`:
`W(0) = ∅`, `W(1) = Spec(R)`, `V(E)ᶜ = ⋃ f ∈ E, W(f)`, `W(f) ∩ W(g) = W(f * g)`,
`W(f) = W(g) ↔ √(f) = √(g)`, `W(f) = ∅ ↔ f ∈ nil(R)`, and `W(f) = Spec(R) ↔ IsUnit f`. -/
theorem rem3_17_basis_properties (f g : R) (E : Set R) :
    (def3_17_W (0 : R) = ∅) ∧
      (def3_17_W (1 : R) = Set.univ) ∧
      ((def3_3_V E)ᶜ = ⋃ f ∈ E, def3_17_W f) ∧
      TopologicalSpace.IsTopologicalBasis (Set.range (def3_17_W (R := R))) ∧
      (def3_17_W f ∩ def3_17_W g = def3_17_W (f * g)) ∧
      (def3_17_W f = def3_17_W g ↔
        (Hyperideal.span ({f} : Set R)).radical = (Hyperideal.span ({g} : Set R)).radical) ∧
      (def3_17_W f = ∅ ↔ f ∈ Hyperideal.nilradical R) ∧
      (def3_17_W f = Set.univ ↔ IsUnit f) :=
  ⟨KrasnerSpectrum.basicOpen_zero,
   KrasnerSpectrum.basicOpen_one,
   KrasnerSpectrum.compl_zeroLocus_eq_iUnion_basicOpen E,
   KrasnerSpectrum.isTopologicalBasis_basicOpen,
   (KrasnerSpectrum.basicOpen_mul f g).symm,
   KrasnerSpectrum.basicOpen_eq_basicOpen_iff f g,
   KrasnerSpectrum.basicOpen_eq_empty_iff f,
   KrasnerSpectrum.basicOpen_eq_univ_iff f⟩

/-- Theorem `\ref{iii-18}`: `Spec(R)` is irreducible if and only if `nil(R)` is a prime
hyperideal; in particular, if `R` is an integral Krasner hyperdomain, then `Spec(R)` is
irreducible. -/
theorem thm3_18_irreducible_iff_nilradical_prime :
    (IrreducibleSpace (Spec R) ↔ (Hyperideal.nilradical R).IsPrime) ∧
      (IsKrasnerDomain R → IrreducibleSpace (Spec R)) :=
  ⟨KrasnerSpectrum.irreducibleSpace_iff_nilradical_isPrime,
   fun hdom ↦ @KrasnerSpectrum.irreducibleSpace_of_isKrasnerDomain R _ hdom⟩

/-- Corollary `\ref{iii-19}`: For a hyperideal `I` of `R`, `V(I)` is an irreducible closed
subset of `Spec(R)` (equivalently `Spec(R ⧸ I)` is irreducible) if and only if `√I` is prime. -/
theorem cor3_19_V_irreducible_iff_radical_prime (I : Hyperideal R) :
    IsIrreducible (def3_3_V (I : Set R)) ↔ I.radical.IsPrime :=
  KrasnerSpectrum.isIrreducible_zeroLocus_iff I

/-- Remark `\ref{iii-20}`: A singleton `{x}` in `Spec(R)` is closed if and only if `x` is a
maximal hyperideal, `closure {x} = V(x)`, `y ∈ closure {x} ↔ x ≤ y`, and `Spec(R)` is `T₀`. -/
theorem rem3_20_closed_points_T0 (x y : Spec R) :
    (IsClosed ({x} : Set (Spec R)) ↔ x.asHyperideal.IsMaximal) ∧
      (closure ({x} : Set (Spec R)) = def3_3_V (x.asHyperideal : Set R)) ∧
      (y ∈ closure ({x} : Set (Spec R)) ↔ x ≤ y) ∧
      T0Space (Spec R) :=
  ⟨KrasnerSpectrum.isClosed_singleton_iff_isMaximal x,
   KrasnerSpectrum.closure_singleton x,
   KrasnerSpectrum.mem_closure_singleton_iff,
   KrasnerSpectrum.instT0Space⟩

end BasisIrreducibilityAndT0

end Papers.arxiv_2502_15748

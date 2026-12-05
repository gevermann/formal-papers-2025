module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Adarbeh, Mohammad Saleh,
   "Uniformly S-pseudo-injective modules", arXiv:2509.05843, https://arxiv.org/abs/2509.05843v3.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_05843/README.md.
-/

public import Papers.arxiv_2509_05843.Defs

/-!
# Uniformly `S`-Pseudo-Injective Modules (`arXiv:2509.05843`, Section 2)

Formalization of the main structural results of Section 2 (*$u$-$S$-pseudo-injective modules*) of
Mohammad Adarbeh and Mohammad Saleh, *Uniformly-$S$-pseudo-injective modules*, `arXiv:2509.05843`
(`2026-02-04`, `v3`; `uSpseudoInj__2_.tex`, lines 129--247).

Over a commutative ring $R$ in universe `u` with a multiplicative submonoid $S \subseteq R$, this
module establishes:
1. The characterization of `IsUSPseudoInjective R S E` via arbitrary $u$-$S$-monomorphisms, the
   unit-submonoid collapse to classical pseudo-injectivity `Module.IsPseudoInjective R E`, and the
   implication hierarchy from $u$-$S$-injective, $u$-$S$-semisimple, $u$-$S$-quasi-injective, and
   uniformly $S$-torsion modules.
2. Permanence under $u$-$S$-retracts, $u$-$S$-split short $u$-$S$-exact sequences, binary direct
   products, $u$-$S$-isomorphisms, and linear equivalences, together with $u$-$S$-splitting of
   $u$-$S$-monomorphic endomorphisms.
3. The uniformly $S$-Jain--Singh theorem (`M` is $u$-$S$-quasi-injective iff `M × M` — or
   `Fin n → M` for $n \geq 2$ — is $u$-$S$-pseudo-injective), the concrete separating witness on
   $\mathbb{Z} \times \mathbb{Z}$ with $S = \mathbb{Z} \setminus \{0\}$, mutual relative
   $u$-$S$-injectivity of summands of a $u$-$S$-pseudo-injective binary product, and the
   characterization of $u$-$S$-semisimple rings via universal $u$-$S$-pseudo-injectivity.

## Main declarations

- `Papers.arxiv_2509_05843.isUSPseudoInjective_iff_forall_isUSMono`,
  `Papers.arxiv_2509_05843.instIsUSPseudoInjectiveOfSubsingleton`,
  `Papers.arxiv_2509_05843.IsUSPseudoInjective.of_isUSTorsion`: characterizations and basic
  instances of uniformly $S$-pseudo-injective modules.
- `Papers.arxiv_2509_05843.isUSPseudoInjective_iff_isPseudoInjective_of_isUnit`,
  `Papers.arxiv_2509_05843.instIsUSPseudoInjectiveOfIsUSQuasiInjective`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_of_isUSInjective`,
  `Papers.arxiv_2509_05843.instIsUSPseudoInjectiveOfIsUSSemisimpleModule`: unit-submonoid
  collapse and implication hierarchy (Remark 2.4).
- `Papers.arxiv_2509_05843.IsUSPseudoInjective.of_comp_eq_smul_id`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_of_isUSShortExact_of_isUSSplit`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_left_of_isUSShortExact_of_isUSSplit`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_right_of_isUSShortExact_of_isUSSplit`,
  `Papers.arxiv_2509_05843.IsUSPseudoInjective.of_prod`,
  `Papers.arxiv_2509_05843.IsUSPseudoInjective.of_prod_left`,
  `Papers.arxiv_2509_05843.IsUSPseudoInjective.of_prod_right`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_iff_of_isUSIso`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_iff_of_isUSIsomorphic`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_iff_of_linearEquiv`,
  `Papers.arxiv_2509_05843.IsUSPseudoInjective.isUSSplit_of_isUSMono_self`: permanence
  properties and endomorphism $u$-$S$-splitting (Proposition 2.5).
- `Papers.arxiv_2509_05843.isUSSplit_and_isUSQuasiInjective_of_isUSPseudoInjective_prod`,
  `Papers.arxiv_2509_05843.isUSQuasiInjective_iff_isUSPseudoInjective_prod`,
  `Papers.arxiv_2509_05843.isUSQuasiInjective_iff_isUSPseudoInjective_pi`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_prod_of_isPseudoInjective_prod`: uniformly
  $S$-Jain--Singh theorem, corollaries (Theorem 2.6, Corollaries 2.7 and 2.8), and auxiliary
  square-inheritance corollary (used by `LocalGlobal.lean`, from earlier pre-`v3` revisions).
- `Papers.arxiv_2509_05843.isUSPseudoInjective_int_prod_int_nonZeroDivisors`,
  `Papers.arxiv_2509_05843.isUSPseudoInjective_and_not_isPseudoInjective_int_prod_int`:
  separating witness on $\mathbb{Z} \times \mathbb{Z}$ (Example 2.9).
- `Papers.arxiv_2509_05843.isUSRelInjective_of_isUSPseudoInjective_prod`,
  `Papers.arxiv_2509_05843.isUSSemisimpleRing_iff_forall_isUSPseudoInjective`: mutual relative
  $u$-$S$-injectivity of binary product summands (Proposition 2.13) and $u$-$S$-semisimple ring
  characterization (Theorem 2.14).

## Source correspondence

- `uSpseudoInj__2_.tex`, Section 2 (`\label{d}`, lines 129--247):
  - Definition 2.3 (`\label{def2}`, lines 129--131):
    `isUSPseudoInjective_iff_forall_isUSMono`, `instIsUSPseudoInjectiveOfSubsingleton`,
    `IsUSPseudoInjective.of_isUSTorsion`.
  - Remark 2.4 (`\label{rem1}`, lines 133--142):
    - (1) `isUSPseudoInjective_iff_isPseudoInjective_of_isUnit`.
    - (2) `instIsUSPseudoInjectiveOfIsUSQuasiInjective`, `isUSPseudoInjective_of_isUSInjective`.
    - (3) `instIsUSPseudoInjectiveOfIsUSSemisimpleModule`.
  - Proposition 2.5 (`\label{prop1}`, lines 146--160):
    - (1) `IsUSPseudoInjective.of_comp_eq_smul_id`,
      `isUSPseudoInjective_of_isUSShortExact_of_isUSSplit`,
      `isUSPseudoInjective_left_of_isUSShortExact_of_isUSSplit`,
      `isUSPseudoInjective_right_of_isUSShortExact_of_isUSSplit`.
    - (2) `IsUSPseudoInjective.of_prod`, `IsUSPseudoInjective.of_prod_left`,
      `IsUSPseudoInjective.of_prod_right`.
    - (3) `isUSPseudoInjective_iff_of_isUSIso`, `isUSPseudoInjective_iff_of_isUSIsomorphic`,
      `isUSPseudoInjective_iff_of_linearEquiv`.
    - (4) `IsUSPseudoInjective.isUSSplit_of_isUSMono_self`.
  - Theorem 2.6 (`\label{thm2}`, lines 163--169):
    `isUSSplit_and_isUSQuasiInjective_of_isUSPseudoInjective_prod`.
  - Corollary 2.7 (`\label{cor1}`, lines 171--177):
    `isUSQuasiInjective_iff_isUSPseudoInjective_prod`.
  - Corollary 2.8 (`\label{cor2}`, lines 181--188):
    `isUSQuasiInjective_iff_isUSPseudoInjective_pi`.
  - Auxiliary corollary (used by `LocalGlobal.lean`; originally in earlier pre-`v3` revisions):
    `isUSPseudoInjective_prod_of_isPseudoInjective_prod`.
  - Example 2.9 (`\label{ex2}`, lines 192--194):
    `isUSPseudoInjective_int_prod_int_nonZeroDivisors`,
    `isUSPseudoInjective_and_not_isPseudoInjective_int_prod_int`.
  - Proposition 2.13 (unnumbered Proposition, lines 231--237, preceding `\label{thm4}`):
    `isUSRelInjective_of_isUSPseudoInjective_prod`.
  - Theorem 2.14 (`\label{thm4}`, lines 241--247):
    `isUSSemisimpleRing_iff_forall_isUSPseudoInjective`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2509_05843

/-! ### 1. Basic Hierarchy and Implication Chain -/

section BasicHierarchy

variable {R : Type u} [CommRing R] {S : Submonoid R}
  {E : Type u} [AddCommGroup E] [Module R E]

/-- `IsUSPseudoInjective R S E` holds if and only if for every `R`-module `K` in `Type u`
and every `u`-`S`-monomorphism `u : K →ₗ[R] E`, there exists `s ∈ S` uniformly lifting `s • f`
along `u` for all `u`-`S`-monomorphisms `f : K →ₗ[R] E`. -/
theorem isUSPseudoInjective_iff_forall_isUSMono :
    IsUSPseudoInjective R S E ↔
      ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] {u : K →ₗ[R] E}, u.IsUSMono S →
        ∃ s ∈ S, ∀ f : K →ₗ[R] E, f.IsUSMono S → ∃ g : Module.End R E, g ∘ₗ u = s • f := by
  rw [isUSPseudoInjective_iff]
  refine ⟨fun h K _ _ u hu ↦ ?_, fun h K ↦ h K.isUSMono_subtype⟩
  obtain ⟨t, ht, u', hu', hu'u, _⟩ := hu.isUSIso_rangeRestrict.exists_isUSIso_comp_eq_smul_id
  obtain ⟨s, hs, hext⟩ := h (LinearMap.range u)
  refine ⟨s * t, S.mul_mem hs ht, fun f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := hext (f ∘ₗ u') (hf.comp (LinearMap.isUSIso_iff.mp hu').1)
  refine ⟨g, LinearMap.ext fun k ↦ ?_⟩
  have hk := LinearMap.congr_fun hg (u.rangeRestrict k)
  have hu'k := LinearMap.congr_fun hu'u k
  change g (u k) = s • f (u' (u.rangeRestrict k)) at hk
  change u' (u.rangeRestrict k) = t • k at hu'k
  change g (u k) = (s * t) • f k
  rw [hk, hu'k, map_smul, mul_smul]

/-- Every subsingleton `R`-module is `u`-`S`-pseudo-injective. -/
instance instIsUSPseudoInjectiveOfSubsingleton [Subsingleton E] :
    IsUSPseudoInjective R S E :=
  ⟨fun _ ↦ ⟨1, S.one_mem, fun _ _ ↦ ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- When every element of `S` is a unit of `R`, `IsUSPseudoInjective R S E` coincides with
classical pseudo-injectivity `Module.IsPseudoInjective R E`. -/
theorem isUSPseudoInjective_iff_isPseudoInjective_of_isUnit (hS : ∀ s ∈ S, IsUnit s) :
    IsUSPseudoInjective R S E ↔ Module.IsPseudoInjective R E := by
  rw [isUSPseudoInjective_iff, Module.isPseudoInjective_iff]
  refine ⟨fun h K f hf ↦ ?_, fun h K ↦ ⟨1, S.one_mem, fun f hf ↦ ?_⟩⟩
  · obtain ⟨s, hs, hext⟩ := h K
    obtain ⟨u, rfl⟩ := hS s hs
    obtain ⟨g, hg⟩ := hext f (LinearMap.IsUSMono.of_injective hf)
    refine ⟨(↑u⁻¹ : R) • g, LinearMap.ext fun k ↦ ?_⟩
    have hk := LinearMap.congr_fun hg k
    change g (K.subtype k) = (u : R) • f k at hk
    change (↑u⁻¹ : R) • g (K.subtype k) = f k
    rw [hk, ← mul_smul, Units.inv_mul, one_smul]
  · obtain ⟨g, hg⟩ := h K f ((LinearMap.isUSMono_iff_injective_of_isUnit hS).mp hf)
    exact ⟨g, hg.trans (one_smul R f).symm⟩

/-- Every `u`-`S`-quasi-injective `R`-module is `u`-`S`-pseudo-injective. -/
instance instIsUSPseudoInjectiveOfIsUSQuasiInjective [Module.IsUSQuasiInjective R S E] :
    IsUSPseudoInjective R S E where
  exists_smul_eq_comp_subtype K := by
    obtain ⟨s, hs, hext⟩ := (Module.isUSQuasiInjective_iff_forall_submodule.mp ‹_›) K
    exact ⟨s, hs, fun f _ ↦ hext f⟩

/-- Every `u`-`S`-injective `R`-module is `u`-`S`-pseudo-injective. -/
theorem isUSPseudoInjective_of_isUSInjective [Module.IsUSInjective R S E] :
    IsUSPseudoInjective R S E :=
  inferInstance

/-- Every `u`-`S`-semisimple `R`-module is `u`-`S`-pseudo-injective. -/
instance instIsUSPseudoInjectiveOfIsUSSemisimpleModule [Module.IsUSSemisimpleModule R S E] :
    IsUSPseudoInjective R S E :=
  inferInstance

/-- Every uniformly `S`-torsion `R`-module is `u`-`S`-pseudo-injective. -/
theorem IsUSPseudoInjective.of_isUSTorsion [Module.IsUSTorsion R S E] :
    IsUSPseudoInjective R S E := by
  have : Module.IsUSInjective R S E := Module.IsUSInjective.of_isUSTorsion
  exact inferInstance

end BasicHierarchy

/-! ### 2. Permanence Under `u`-`S`-Split Sequences, Products, and `u`-`S`-Isomorphisms -/

section Permanence

variable {R : Type u} [CommRing R] {S : Submonoid R}

/-- Uniformly `S`-retract inheritance for `IsUSPseudoInjective`: if `B` is
`u`-`S`-pseudo-injective and `r ∘ₗ i = t • LinearMap.id` for some `t ∈ S`, `i : A →ₗ[R] B`, and
`r : B →ₗ[R] A`, then `A` is `u`-`S`-pseudo-injective. -/
theorem IsUSPseudoInjective.of_comp_eq_smul_id
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [IsUSPseudoInjective R S B] {i : A →ₗ[R] B} {r : B →ₗ[R] A} {t : R}
    (ht : t ∈ S) (hri : r ∘ₗ i = t • LinearMap.id) :
    IsUSPseudoInjective R S A := by
  have hri_apply : ∀ a : A, r (i a) = t • a := fun a ↦ LinearMap.congr_fun hri a
  have hi : i.IsUSMono S := LinearMap.isUSMono_iff.mpr ⟨t, ht, fun a ha ↦ by
    rw [← hri_apply a, ha, map_zero]⟩
  refine isUSPseudoInjective_iff.mpr fun K ↦ ?_
  let L : Submodule R B := K.map i
  have hr_mem : ∀ y : L, r y.1 ∈ K := by
    rintro ⟨_, k, hk, rfl⟩
    rw [hri_apply]
    exact K.smul_mem t hk
  let rL : L →ₗ[R] K := (r ∘ₗ L.subtype).codRestrict K hr_mem
  have hrL : rL.IsUSMono S := LinearMap.isUSMono_iff.mpr ⟨t, ht, fun y hy ↦ by
    obtain ⟨_, k, _, rfl⟩ := y
    have hry : r (i k) = 0 := congrArg Subtype.val hy
    ext
    change t • i k = 0
    rw [← map_smul, ← hri_apply k, hry, map_zero]⟩
  obtain ⟨s, hs, hext⟩ := (isUSPseudoInjective_iff.mp ‹_›) L
  refine ⟨s * t ^ 2, S.mul_mem hs (S.pow_mem ht 2), fun h' hh' ↦ ?_⟩
  obtain ⟨gB, hgB⟩ := hext (i ∘ₗ h' ∘ₗ rL) (hi.comp (hh'.comp hrL))
  refine ⟨r ∘ₗ gB ∘ₗ i, LinearMap.ext fun k ↦ ?_⟩
  have hmem : i k.1 ∈ L := ⟨k.1, k.2, rfl⟩
  have hrLk : rL ⟨i k.1, hmem⟩ = t • k := Subtype.ext (hri_apply k.1)
  have hgBk := LinearMap.congr_fun hgB ⟨i k.1, hmem⟩
  change gB (i k.1) = s • i (h' (rL ⟨i k.1, hmem⟩)) at hgBk
  change r (gB (i k.1)) = (s * t ^ 2) • h' k
  rw [hgBk, hrLk, map_smul, map_smul, map_smul, map_smul, hri_apply]
  rw [← mul_smul, ← mul_smul, mul_assoc, ← sq]

/-- In a `u`-`S`-split short `u`-`S`-exact sequence `0 → A →[f] B →[g] C → 0`, if the middle
module `B` is `u`-`S`-pseudo-injective, then both `A` and `C` are `u`-`S`-pseudo-injective. -/
theorem isUSPseudoInjective_of_isUSShortExact_of_isUSSplit
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hse : LinearMap.IsUSShortExact S f g) (hsp : f.IsUSSplit S)
    [IsUSPseudoInjective R S B] :
    IsUSPseudoInjective R S A ∧ IsUSPseudoInjective R S C := by
  obtain ⟨t, ht, f', g', hf'f, hgg', _⟩ := hse.exists_right_split hsp
  exact ⟨IsUSPseudoInjective.of_comp_eq_smul_id ht hf'f,
    IsUSPseudoInjective.of_comp_eq_smul_id ht hgg'⟩

/-- Left-term projection of `isUSPseudoInjective_of_isUSShortExact_of_isUSSplit`. -/
theorem isUSPseudoInjective_left_of_isUSShortExact_of_isUSSplit
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hse : LinearMap.IsUSShortExact S f g) (hsp : f.IsUSSplit S)
    [IsUSPseudoInjective R S B] :
    IsUSPseudoInjective R S A :=
  (isUSPseudoInjective_of_isUSShortExact_of_isUSSplit hse hsp).1

/-- Right-term projection of `isUSPseudoInjective_of_isUSShortExact_of_isUSSplit`. -/
theorem isUSPseudoInjective_right_of_isUSShortExact_of_isUSSplit
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hse : LinearMap.IsUSShortExact S f g) (hsp : f.IsUSSplit S)
    [IsUSPseudoInjective R S B] :
    IsUSPseudoInjective R S C :=
  (isUSPseudoInjective_of_isUSShortExact_of_isUSSplit hse hsp).2

/-- If a binary direct product `A × B` is `u`-`S`-pseudo-injective, then both `A` and `B` are
`u`-`S`-pseudo-injective. -/
theorem IsUSPseudoInjective.of_prod
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (h : IsUSPseudoInjective R S (A × B)) :
    IsUSPseudoInjective R S A ∧ IsUSPseudoInjective R S B := by
  let _ := h
  exact isUSPseudoInjective_of_isUSShortExact_of_isUSSplit
    LinearMap.isUSShortExact_inl_snd LinearMap.isUSSplit_inl

/-- First-factor inheritance of `IsUSPseudoInjective` from `A × B` to `A`. -/
theorem IsUSPseudoInjective.of_prod_left
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (h : IsUSPseudoInjective R S (A × B)) :
    IsUSPseudoInjective R S A :=
  h.of_prod.1

/-- Second-factor inheritance of `IsUSPseudoInjective` from `A × B` to `B`. -/
theorem IsUSPseudoInjective.of_prod_right
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (h : IsUSPseudoInjective R S (A × B)) :
    IsUSPseudoInjective R S B :=
  h.of_prod.2

/-- A `u`-`S`-isomorphism `f : A →ₗ[R] B` preserves and reflects `IsUSPseudoInjective`. -/
theorem isUSPseudoInjective_iff_of_isUSIso
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} (hf : f.IsUSIso S) :
    IsUSPseudoInjective R S A ↔ IsUSPseudoInjective R S B := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · let _ := hA
    exact isUSPseudoInjective_right_of_isUSShortExact_of_isUSSplit
      (hf.isUSShortExact_zero_left PUnit.{u + 1})
      (LinearMap.isUSSplit_zero_of_subsingleton PUnit.{u + 1})
  · let _ := hB
    exact isUSPseudoInjective_left_of_isUSShortExact_of_isUSSplit
      (hf.isUSShortExact_zero_right PUnit.{u + 1}) hf.isUSSplit

/-- `u`-`S`-isomorphic `R`-modules simultaneously satisfy or fail `IsUSPseudoInjective`. -/
theorem isUSPseudoInjective_iff_of_isUSIsomorphic
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (h : Module.IsUSIsomorphic R S A B) :
    IsUSPseudoInjective R S A ↔ IsUSPseudoInjective R S B := by
  obtain ⟨f, hf⟩ := Module.isUSIsomorphic_iff.mp h
  exact isUSPseudoInjective_iff_of_isUSIso hf

/-- An `R`-linear equivalence preserves and reflects `IsUSPseudoInjective`. -/
theorem isUSPseudoInjective_iff_of_linearEquiv
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) :
    IsUSPseudoInjective R S A ↔ IsUSPseudoInjective R S B :=
  isUSPseudoInjective_iff_of_isUSIso e.isUSIso

/-- Every `u`-`S`-monomorphic `R`-linear endomorphism `f : A →ₗ[R] A` of a `u`-`S`-pseudo-injective
module `A` is `u`-`S`-split. -/
theorem IsUSPseudoInjective.isUSSplit_of_isUSMono_self
    {A : Type u} [AddCommGroup A] [Module R A] [IsUSPseudoInjective R S A]
    {f : A →ₗ[R] A} (hf : f.IsUSMono S) : f.IsUSSplit S := by
  obtain ⟨s, hs, hext⟩ :=
    (isUSPseudoInjective_iff_forall_isUSMono.mp ‹_›) hf
  obtain ⟨g, hg⟩ := hext LinearMap.id LinearMap.isUSMono_id
  exact LinearMap.isUSSplit_iff.mpr ⟨s, hs, g, hg⟩

end Permanence

/-! ### 3. Direct-Product Characterizations and the Uniformly `S`-Jain--Singh Theorem -/

section JainSinghUS

variable {R : Type u} [CommRing R] {S : Submonoid R}

/-- Graph-monomorphism descent from a `u`-`S`-pseudo-injective product `A × B` to relative
`u`-`S`-injectivity of `A` with respect to `B`. -/
private theorem isUSRelInjective_left_of_isUSPseudoInjective_prod
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [IsUSPseudoInjective R S (A × B)] :
    IsUSRelInjective R S B A := by
  refine Module.isUSRelInjective_iff_forall_submodule.mpr fun K ↦ ?_
  let K' : Submodule R (A × B) := (⊥ : Submodule R A).prod K
  let π : K' →ₗ[R] K :=
    ((LinearMap.snd R A B) ∘ₗ K'.subtype).codRestrict K fun p ↦ p.2.2
  obtain ⟨s, hs, hext⟩ := (isUSPseudoInjective_iff.mp ‹_›) K'
  refine ⟨s, hs, fun f ↦ ?_⟩
  let h : K' →ₗ[R] A × B := (f ∘ₗ π).prod (K.subtype ∘ₗ π)
  have hh_inj : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp₂ : p.1.2 = 0 := congrArg Prod.snd hp
    have hp₁ : p.1.1 = 0 := p.2.1
    exact Subtype.ext (Prod.ext hp₁ hp₂)
  obtain ⟨g, hg⟩ := hext h (LinearMap.IsUSMono.of_injective hh_inj)
  refine ⟨(LinearMap.fst R A B) ∘ₗ g ∘ₗ (LinearMap.inr R A B), LinearMap.ext fun k ↦ ?_⟩
  let p : K' := ⟨(0, k.1), Submodule.zero_mem ⊥, k.2⟩
  have hπp : π p = k := rfl
  have hk := congrArg Prod.fst (LinearMap.congr_fun hg p)
  simpa [p, h, hπp] using hk

/-- Theorem 2.6: if `A × B` is `u`-`S`-pseudo-injective and `φ : A →ₗ[R] B` is a
`u`-`S`-monomorphism, then `φ` is `u`-`S`-split and `A` is `u`-`S`-quasi-injective. -/
theorem isUSSplit_and_isUSQuasiInjective_of_isUSPseudoInjective_prod
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [IsUSPseudoInjective R S (A × B)] {φ : A →ₗ[R] B} (hφ : φ.IsUSMono S) :
    φ.IsUSSplit S ∧ IsUSQuasiInjective R S A := by
  have hsp : φ.IsUSSplit S := by
    obtain ⟨s, hs, hext⟩ := (isUSPseudoInjective_iff_forall_isUSMono.mp ‹_›)
      ((LinearMap.isUSMono_inr (R := R) (M := A) (N := B)).comp hφ)
    obtain ⟨g, hg⟩ := hext (LinearMap.inl R A B) LinearMap.isUSMono_inl
    refine LinearMap.isUSSplit_iff.mpr
      ⟨s, hs, (LinearMap.fst R A B) ∘ₗ g ∘ₗ (LinearMap.inr R A B), LinearMap.ext fun a ↦ ?_⟩
    simpa using congrArg Prod.fst (LinearMap.congr_fun hg a)
  refine ⟨hsp, ?_⟩
  have hisoB : Module.IsUSIsomorphic R S B (A × (B ⧸ LinearMap.range φ)) :=
    (hφ.isUSShortExact_mkQ).isUSIsomorphic_prod hsp
  have hisoAB : Module.IsUSIsomorphic R S (A × B) ((A × A) × (B ⧸ LinearMap.range φ)) :=
    (Module.IsUSIsomorphic.refl.prodCongr hisoB).trans Module.IsUSIsomorphic.prodAssoc.symm
  have hAA : IsUSPseudoInjective R S (A × A) :=
    (isUSPseudoInjective_iff_of_isUSIsomorphic hisoAB |>.mp ‹_›).of_prod_left
  exact Module.isUSQuasiInjective_iff.mpr
    (@isUSRelInjective_left_of_isUSPseudoInjective_prod R _ S A A _ _ _ _ hAA)

/-- **Uniformly `S`-Jain--Singh theorem** (Corollary 2.7): an `R`-module `M` is
`u`-`S`-quasi-injective if and only if `M × M` is `u`-`S`-pseudo-injective. -/
theorem isUSQuasiInjective_iff_isUSPseudoInjective_prod
    {M : Type u} [AddCommGroup M] [Module R M] :
    IsUSQuasiInjective R S M ↔ IsUSPseudoInjective R S (M × M) :=
  ⟨fun h ↦ let _ : Module.IsUSQuasiInjective R S (M × M) := h.prod_self; inferInstance,
    fun h ↦
      (@isUSSplit_and_isUSQuasiInjective_of_isUSPseudoInjective_prod R _ S M M _ _ _ _ h
        LinearMap.id LinearMap.isUSMono_id).2⟩

private def finSuccLinearEquiv {M : Type u} [AddCommGroup M] [Module R M] (m : ℕ) :
    (Fin (m + 1) → M) ≃ₗ[R] M × (Fin m → M) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Corollary 2.8: for every integer `n ≥ 2`, an `R`-module `M` is
`u`-`S`-quasi-injective if and only if `Fin n → M` is `u`-`S`-pseudo-injective. -/
theorem isUSQuasiInjective_iff_isUSPseudoInjective_pi
    {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ} (hn : 2 ≤ n) :
    IsUSQuasiInjective R S M ↔ IsUSPseudoInjective R S (Fin n → M) := by
  refine ⟨fun h ↦ let _ : Module.IsUSQuasiInjective R S (Fin n → M) := h.pi_fin n; inferInstance,
    fun h ↦ isUSQuasiInjective_iff_isUSPseudoInjective_prod.mpr ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  let e : (Fin (k + 2) → M) ≃ₗ[R] (M × M) × (Fin k → M) :=
    ((finSuccLinearEquiv (R := R) (M := M) (k + 1)).trans
      ((LinearEquiv.refl R M).prodCongr (finSuccLinearEquiv (R := R) (M := M) k))).trans
      (LinearEquiv.prodAssoc R M M (Fin k → M)).symm
  exact (isUSPseudoInjective_iff_of_linearEquiv e |>.mp h).of_prod_left

/-- Auxiliary corollary (used by `LocalGlobal.lean`, originally appearing in earlier pre-`v3`
revisions): if `M × M` is classically pseudo-injective over `R`, then `M × M` is
`u`-`S`-pseudo-injective for every multiplicative submonoid `S ≤ R`. -/
theorem isUSPseudoInjective_prod_of_isPseudoInjective_prod
    {M : Type u} [AddCommGroup M] [Module R M] (h : Module.IsPseudoInjective R (M × M)) :
    IsUSPseudoInjective R S (M × M) := by
  have hqi : Module.IsQuasiInjective R M := Module.isQuasiInjective_iff_isPseudoInjective_prod.mpr h
  have husqi : IsUSQuasiInjective R S M := Module.IsQuasiInjective.isUSQuasiInjective
  exact isUSQuasiInjective_iff_isUSPseudoInjective_prod.mp husqi

/-- Proposition 2.13 (unnumbered Proposition, lines 231--237): if `A × B` is
`u`-`S`-pseudo-injective, then `A` is `u`-`S`-injective relative to `B` and `B` is
`u`-`S`-injective relative to `A`. -/
theorem isUSRelInjective_of_isUSPseudoInjective_prod
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [IsUSPseudoInjective R S (A × B)] :
    IsUSRelInjective R S B A ∧ IsUSRelInjective R S A B := by
  have hBA : IsUSPseudoInjective R S (B × A) :=
    isUSPseudoInjective_iff_of_linearEquiv (LinearEquiv.prodComm R A B) |>.mp ‹_›
  exact ⟨isUSRelInjective_left_of_isUSPseudoInjective_prod,
    @isUSRelInjective_left_of_isUSPseudoInjective_prod R _ S B A _ _ _ _ hBA⟩

end JainSinghUS

/-! ### 4. Separating `ℤ`-Witness and `u`-`S`-Semisimple Ring Characterization -/

/-- Example 2.9: over `ℤ` with `S = nonZeroDivisors ℤ`, the product `ℤ × ℤ` is
`u`-`S`-pseudo-injective. -/
theorem isUSPseudoInjective_int_prod_int_nonZeroDivisors :
    IsUSPseudoInjective ℤ (nonZeroDivisors ℤ) (ℤ × ℤ) :=
  isUSQuasiInjective_iff_isUSPseudoInjective_prod.mp Module.isUSQuasiInjective_int_nonZeroDivisors

/-- Example 2.9: separating witness on `ℤ × ℤ` with respect to
`S = nonZeroDivisors ℤ`: `(0 : ℤ) ∉ S`, `ℤ` is `u`-`S`-quasi-injective but not quasi-injective,
and `ℤ × ℤ` is `u`-`S`-pseudo-injective but not pseudo-injective. -/
theorem isUSPseudoInjective_and_not_isPseudoInjective_int_prod_int :
    (0 : ℤ) ∉ nonZeroDivisors ℤ ∧
      IsUSQuasiInjective ℤ (nonZeroDivisors ℤ) ℤ ∧
      ¬ Module.IsQuasiInjective ℤ ℤ ∧
      IsUSPseudoInjective ℤ (nonZeroDivisors ℤ) (ℤ × ℤ) ∧
      ¬ Module.IsPseudoInjective ℤ (ℤ × ℤ) :=
  ⟨zero_notMem_nonZeroDivisors, Module.isUSQuasiInjective_int_nonZeroDivisors,
    Module.not_isQuasiInjective_int_int, isUSPseudoInjective_int_prod_int_nonZeroDivisors,
    Module.not_isPseudoInjective_int_prod_int⟩

/-- Theorem 2.14: a commutative ring `R` in universe `u` is `u`-`S`-semisimple if
and only if every `R`-module in universe `u` is `u`-`S`-pseudo-injective. -/
theorem isUSSemisimpleRing_iff_forall_isUSPseudoInjective
    {R : Type u} [CommRing R] {S : Submonoid R} :
    Ring.IsUSSemisimpleRing R S ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], IsUSPseudoInjective R S M := by
  rw [Ring.isUSSemisimpleRing_iff_forall_isUSQuasiInjective]
  exact ⟨fun h M _ _ ↦ let _ := h M; inferInstance,
    fun h M _ _ ↦ isUSQuasiInjective_iff_isUSPseudoInjective_prod.mpr (h (M × M))⟩

end Papers.arxiv_2509_05843

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Morita.Context.MoritaOne
public import PaperLib.RingTheory.SimpleRing.Corner
public import PaperLib.RingTheory.NonUnitalSubring.LocalUnits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Morita.Matrix
public import Papers.arxiv_2504_14829.Defs

import Mathlib.Order.Zorn

/-!
# Morita Invariance, Transitivity, Regular Intersection Stability, and M-Complements

Structural results on Morita invariance, transitivity, regular intersections, and `M`-complements
in the second part of Section 5 (*Some Structural Aspects*) of Blecher & Goswami,
*M-ideals: from Banach spaces to rings* (`arXiv:2504.14829v3`,
`paper.tex`, lines 654–781): Morita invariance of essential ideals,
`M`-ideals, and `M`-complements (categorically and via strict Morita contexts), transitivity and
regular/hereditary intersection stability, non-uniqueness and restriction of `M`-complements, and
Zorn existence of `M`-complements.

## Source correspondence

* `Theorem \ref{morita}` (lines 654–671): `moritaEquivalence_isEssential_iff`,
  `moritaEquivalence_isRelativelyIrreducible_iff`, `moritaEquivalence_isMIdeal_iff`,
  `moritaEquivalence_isMComplement_iff`, `exists_twoSidedIdealOrderIso_of_isMoritaEquivalent`,
  `moritaContextIdealMap`, `moritaContextIdealOrderIso`, `moritaContext_isEssential_iff`,
  `moritaContext_isMIdeal_iff`, `moritaPairing_moritaEquivalence_isMIdeal_iff`,
  `matrix_int_morita_isEssential_isMIdeal_witness`.
* `Proposition \ref{krs}` (lines 675–702) & `Remark` (lines 704–707): `IsMIdeal.of_subideal`,
  `isMIdeal_subideal_inf_of_forall_exists_subideal`, `exists_eq_subideal_of_isVonNeumannRegular`,
  `isMIdeal_subideal_inf_of_isVonNeumannRegular`.
* `Remark` (lines 715–717): `isMComplement_zmod12_nonunique`.
* `Proposition` (lines 719–749): `IsArithmeticRing`, `isArithmeticRing_of_isVonNeumannRegular`,
  `IsMComplement.subideal_inf_of_forall_exists_subideal`,
  `IsMComplement.subideal_inf_of_isVonNeumannRegular`,
  `IsMComplement.subideal_inf_of_isArithmeticRing`.
* `Theorem \ref{mct}` (lines 751–760): `exists_le_isMComplement_of_inf_eq_bot`.
* `Corollary \ref{lco}` (lines 764–773) & observation (lines 777–781): `exists_isMComplement`,
  `IsMComplement.isCompl_of_no_nonzero_proper_isMIdeal`,
  `exists_isCompl_of_no_nonzero_proper_isMIdeal` (note:
  `exists_isCompl_of_no_nonzero_proper_isMIdeal` uses Section 2's standing convention at lines
  115–116 excluding `(0)` from proper ideals).
-/

public section

namespace Papers.arxiv_2504_14829

open TwoSidedIdeal MulOpposite

/-! ### 1. Morita invariance of essential ideals, M-ideals, and M-complements -/

section MoritaInvariance

universe u

section CategoricalMorita

variable {k : Type*} [CommSemiring k] {R : Type*} [Ring R] [Algebra k R]
  {S : Type*} [Ring S] [Algebra k S]

/-- A `k`-Morita equivalence `e : MoritaEquivalence k R S` preserves and reflects essential
two-sided ideals along `e.twoSidedIdealOrderIso`. -/
theorem moritaEquivalence_isEssential_iff (e : MoritaEquivalence k R S) (J : TwoSidedIdeal R) :
    IsEssential (e.twoSidedIdealOrderIso J) ↔ IsEssential J :=
  isEssential_map_orderIso_iff e.twoSidedIdealOrderIso J

/-- A `k`-Morita equivalence `e : MoritaEquivalence k R S` preserves and reflects relative
irreducibility of two-sided ideals along `e.twoSidedIdealOrderIso`. -/
theorem moritaEquivalence_isRelativelyIrreducible_iff (e : MoritaEquivalence k R S)
    (J : TwoSidedIdeal R) :
    IsRelativelyIrreducible (e.twoSidedIdealOrderIso J) ↔ IsRelativelyIrreducible J :=
  isRelativelyIrreducible_map_orderIso_iff e.twoSidedIdealOrderIso J

/-- A `k`-Morita equivalence `e : MoritaEquivalence k R S` preserves and reflects ring `M`-ideals
along `e.twoSidedIdealOrderIso`. -/
theorem moritaEquivalence_isMIdeal_iff (e : MoritaEquivalence k R S) (J : TwoSidedIdeal R) :
    IsMIdeal (e.twoSidedIdealOrderIso J) ↔ IsMIdeal J :=
  isMIdeal_map_orderIso_iff e.twoSidedIdealOrderIso J

/-- A `k`-Morita equivalence `e : MoritaEquivalence k R S` preserves and reflects `M`-complements
along `e.twoSidedIdealOrderIso`. -/
theorem moritaEquivalence_isMComplement_iff (e : MoritaEquivalence k R S)
    (N N' : TwoSidedIdeal R) :
    IsMComplement (e.twoSidedIdealOrderIso N) (e.twoSidedIdealOrderIso N') ↔
      IsMComplement N N' :=
  isMComplement_map_orderIso_iff e.twoSidedIdealOrderIso N N'

/-- If unital `k`-algebras `R` and `S` are Morita equivalent (`IsMoritaEquivalent k R S`), there
exists an order isomorphism `TwoSidedIdeal R ≃o TwoSidedIdeal S` preserving and reflecting
essentiality, relative irreducibility, `M`-ideals, and `M`-complements. -/
theorem exists_twoSidedIdealOrderIso_of_isMoritaEquivalent (h : IsMoritaEquivalent k R S) :
    ∃ φ : TwoSidedIdeal R ≃o TwoSidedIdeal S,
      (∀ J, IsEssential (φ J) ↔ IsEssential J) ∧
      (∀ J, IsRelativelyIrreducible (φ J) ↔ IsRelativelyIrreducible J) ∧
      (∀ J, IsMIdeal (φ J) ↔ IsMIdeal J) ∧
      (∀ N N', IsMComplement (φ N) (φ N') ↔ IsMComplement N N') :=
  let ⟨e⟩ := h.cond
  ⟨e.twoSidedIdealOrderIso, moritaEquivalence_isEssential_iff e,
    moritaEquivalence_isRelativelyIrreducible_iff e, moritaEquivalence_isMIdeal_iff e,
    moritaEquivalence_isMComplement_iff e⟩

end CategoricalMorita

section ContextMorita

variable {k R S X Y : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [AddCommGroup X] [Module k X] [Module R X] [Module Sᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y] [Module S Y] [Module Rᵐᵒᵖ Y]

/-- Trace pushforward of a two-sided ideal `J` of `S` to a two-sided ideal of `R` across a Morita
pairing `C : Algebra.MoritaPairing k R S X Y`, generated by `C.fstPairing x (b • y)` for `b ∈ J`. -/
def moritaContextIdealMap (C : Algebra.MoritaPairing k R S X Y) (J : TwoSidedIdeal S) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.span {r : R | ∃ (b : S) (_ : b ∈ J) (x : X) (y : Y), C.fstPairing x (b • y) = r}

/-- Definitional expansion of `moritaContextIdealMap`. -/
theorem moritaContextIdealMap_def (C : Algebra.MoritaPairing k R S X Y) (J : TwoSidedIdeal S) :
    moritaContextIdealMap C J = TwoSidedIdeal.span
      {r : R | ∃ (b : S) (_ : b ∈ J) (x : X) (y : Y), C.fstPairing x (b • y) = r} := by rfl

private theorem moritaContextIdealMap_mono (C : Algebra.MoritaPairing k R S X Y)
    {J₁ J₂ : TwoSidedIdeal S} (h : J₁ ≤ J₂) :
    moritaContextIdealMap C J₁ ≤ moritaContextIdealMap C J₂ :=
  span_mono fun _ ⟨b, hb, x, y, hr⟩ ↦ ⟨b, h hb, x, y, hr⟩

private theorem moritaContextIdealMap_symm_comp_le (C : Algebra.MoritaPairing k R S X Y)
    (J : TwoSidedIdeal S) :
    moritaContextIdealMap C.symm (moritaContextIdealMap C J) ≤ J := by
  let K : TwoSidedIdeal R := mk' {r : R | ∀ (y₀ : Y) (x₀ : X), C.sndPairing y₀ (r • x₀) ∈ J}
    (fun _ _ ↦ by simp [J.zero_mem])
    (fun h₁ h₂ y₀ x₀ ↦ by rw [add_smul, map_add]; exact J.add_mem (h₁ y₀ x₀) (h₂ y₀ x₀))
    (fun hr y₀ x₀ ↦ by rw [neg_smul, map_neg]; exact J.neg_mem (hr y₀ x₀))
    (fun {u r} hr y₀ x₀ ↦ by rw [mul_smul, ← C.sndPairing_balance]; exact hr (op u • y₀) x₀)
    (fun {r v} hr y₀ x₀ ↦ by rw [mul_smul]; exact hr y₀ (v • x₀))
  have hmemK (r : R) : r ∈ K ↔ ∀ (y₀ : Y) (x₀ : X), C.sndPairing y₀ (r • x₀) ∈ J :=
    mem_mk' _ _ _ _ _ _ r
  have hleK : moritaContextIdealMap C J ≤ K := by
    rw [moritaContextIdealMap, span_le]; rintro _ ⟨b, hb, x, y, rfl⟩
    refine (hmemK _).mpr fun y₀ x₀ ↦ ?_
    rw [C.fstPairing_smul_eq_sndPairing, C.sndPairing_smul_right, C.sndPairing_smul_left]
    exact J.mul_mem_left _ _ (J.mul_mem_right _ _ hb)
  refine span_le.mpr ?_
  rintro _ ⟨r, hr, y₀, x₀, rfl⟩
  rw [C.symm_fstPairing]; exact ((hmemK r).mp (hleK hr)) y₀ x₀

private theorem le_moritaContextIdealMap_symm_comp_of_isStrict
    (C : Algebra.MoritaPairing k R S X Y) (h : C.IsStrict) (J : TwoSidedIdeal S) :
    J ≤ moritaContextIdealMap C.symm (moritaContextIdealMap C J) := by
  obtain ⟨m, q, p, hsum⟩ := C.mem_sndTraceIdeal_iff.mp (C.isStrict_iff.mp h).2
  intro b hb
  have hb_eq : b = ∑ i : Fin m, ∑ j : Fin m,
      C.sndPairing (q i) (C.fstPairing (p i) (b • q j) • p j) := by
    have hterm (i j : Fin m) :
        C.sndPairing (q i) (C.fstPairing (p i) (b • q j) • p j) =
          C.sndPairing (q i) (p i) * (b * C.sndPairing (q j) (p j)) := by
      rw [C.fstPairing_smul_eq_sndPairing, C.sndPairing_smul_right, C.sndPairing_smul_left]
    simp_rw [hterm, ← Finset.mul_sum, hsum, mul_one, ← Finset.sum_mul, hsum, one_mul]
  rw [hb_eq]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ subset_span
    ⟨C.fstPairing (p i) (b • q j), subset_span ⟨b, hb, p i, q j, rfl⟩, q i, p j,
      by rw [C.symm_fstPairing]⟩

/-- A strict Morita pairing `C : Algebra.MoritaPairing k R S X Y` induces an explicit order
isomorphism `TwoSidedIdeal S ≃o TwoSidedIdeal R` via `moritaContextIdealMap C`. -/
def moritaContextIdealOrderIso (C : Algebra.MoritaPairing k R S X Y) (h : C.IsStrict) :
    TwoSidedIdeal S ≃o TwoSidedIdeal R where
  toFun := moritaContextIdealMap C
  invFun := moritaContextIdealMap C.symm
  left_inv J := le_antisymm (moritaContextIdealMap_symm_comp_le C J)
    (le_moritaContextIdealMap_symm_comp_of_isStrict C h J)
  right_inv I := by
    have h₁ := moritaContextIdealMap_symm_comp_le C.symm I
    have h₂ := le_moritaContextIdealMap_symm_comp_of_isStrict C.symm h.symm I
    rw [C.symm_symm] at h₁ h₂; exact le_antisymm h₁ h₂
  map_rel_iff' {J₁ J₂} :=
    ⟨fun (hle : moritaContextIdealMap C J₁ ≤ moritaContextIdealMap C J₂) ↦ by
      have h' := moritaContextIdealMap_mono C.symm hle
      rwa [le_antisymm (moritaContextIdealMap_symm_comp_le C J₁)
            (le_moritaContextIdealMap_symm_comp_of_isStrict C h J₁),
          le_antisymm (moritaContextIdealMap_symm_comp_le C J₂)
            (le_moritaContextIdealMap_symm_comp_of_isStrict C h J₂)] at h',
     moritaContextIdealMap_mono C⟩

/-- Applying `moritaContextIdealOrderIso C h` evaluates `moritaContextIdealMap C`. -/
@[simp, grind =]
theorem moritaContextIdealOrderIso_apply (C : Algebra.MoritaPairing k R S X Y) (h : C.IsStrict)
    (J : TwoSidedIdeal S) : moritaContextIdealOrderIso C h J = moritaContextIdealMap C J := by rfl

/-- Applying `(moritaContextIdealOrderIso C h).symm` evaluates `moritaContextIdealMap C.symm`. -/
@[simp, grind =]
theorem moritaContextIdealOrderIso_symm_apply (C : Algebra.MoritaPairing k R S X Y)
    (h : C.IsStrict) (I : TwoSidedIdeal R) :
    (moritaContextIdealOrderIso C h).symm I = moritaContextIdealMap C.symm I := by rfl

/-- Along a strict Morita context `C`, `moritaContextIdealMap C J` is essential in `R` iff `J` is
essential in `S`. -/
theorem moritaContext_isEssential_iff (C : Algebra.MoritaPairing k R S X Y) (h : C.IsStrict)
    (J : TwoSidedIdeal S) : IsEssential (moritaContextIdealMap C J) ↔ IsEssential J :=
  isEssential_map_orderIso_iff (moritaContextIdealOrderIso C h) J

/-- Along a strict Morita context `C`, `moritaContextIdealMap C J` is an `M`-ideal in `R` iff `J`
is an `M`-ideal in `S`. -/
theorem moritaContext_isMIdeal_iff (C : Algebra.MoritaPairing k R S X Y) (h : C.IsStrict)
    (J : TwoSidedIdeal S) : IsMIdeal (moritaContextIdealMap C J) ↔ IsMIdeal J :=
  isMIdeal_map_orderIso_iff (moritaContextIdealOrderIso C h) J

end ContextMorita

/-- Categorical Morita-context bridge: for a strict `k`-linear Morita pairing `C` in a common
universe `u`, `(C.moritaEquivalence h).twoSidedIdealOrderIso` preserves and reflects essential
ideals and `M`-ideals. -/
theorem moritaPairing_moritaEquivalence_isMIdeal_iff {k : Type*} [CommSemiring k]
    {R S X Y : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    [AddCommGroup X] [Module k X] [Module R X] [Module Sᵐᵒᵖ X]
    [IsScalarTower k R X] [IsScalarTower k Sᵐᵒᵖ X] [SMulCommClass R Sᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module S Y] [Module Rᵐᵒᵖ Y] [SMulCommClass S Rᵐᵒᵖ Y]
    (C : Algebra.MoritaPairing k R S X Y) (h : C.IsStrict) (J : TwoSidedIdeal R) :
    (IsEssential ((C.moritaEquivalence h).twoSidedIdealOrderIso J) ↔ IsEssential J) ∧
      (IsMIdeal ((C.moritaEquivalence h).twoSidedIdealOrderIso J) ↔ IsMIdeal J) :=
  ⟨moritaEquivalence_isEssential_iff (C.moritaEquivalence h) J,
   moritaEquivalence_isMIdeal_iff (C.moritaEquivalence h) J⟩

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℤ`: `moritaEquivalenceMatrix ℤ ℤ (0 : Fin 2)`
transports `(2ℤ)` to a proper nonzero essential `M`-ideal of `M₂(ℤ)`. -/
theorem matrix_int_morita_isEssential_isMIdeal_witness :
    let e := moritaEquivalenceMatrix ℤ ℤ (0 : Fin 2)
    let J := e.twoSidedIdealOrderIso (Ideal.span {(2 : ℤ)}).toTwoSided
    J ≠ ⊥ ∧ J ≠ ⊤ ∧ IsEssential J ∧ IsMIdeal J := by
  intro e J
  have h2ess : IsEssential (Ideal.span {(2 : ℤ)}).toTwoSided := isEssential_iff.mpr
    ⟨fun h0 ↦ (by decide : (2 : ℤ) ≠ 0) ((mem_bot ℤ).mp
      (h0 ▸ Ideal.mem_toTwoSided.mpr (Ideal.subset_span (Set.mem_singleton 2)))),
     fun I hI ↦ by
      obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra! hall; exact hI (eq_bot_iff.mpr fun x hx ↦ (mem_bot ℤ).mpr (hall x hx))
      exact fun hinf ↦ mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hx0 ((mem_bot ℤ).mp (hinf ▸
        (mem_inf ℤ).mpr ⟨Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩),
          I.mul_mem_left 2 x hxI⟩))⟩
  have h2top : (Ideal.span {(2 : ℤ)}).toTwoSided ≠ ⊤ := fun htop ↦ by
    have hdvd : (2 : ℤ) ∣ 1 :=
      Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp (htop ▸ mem_top ℤ))
    revert hdvd; decide
  have hessJ : IsEssential J := (moritaEquivalence_isEssential_iff e _).mpr h2ess
  have htopJ : J ≠ ⊤ := by
    rwa [← e.twoSidedIdealOrderIso.map_top, e.twoSidedIdealOrderIso.injective.ne_iff]
  exact ⟨hessJ.ne_bot, htopJ, hessJ, hessJ.isMIdeal⟩

end MoritaInvariance

/-! ### 2. Transitivity and regular / hereditary intersection stability -/

section TransitivityAndIntersections

/-- If `N ≤ N'` are two-sided ideals of `R` such that `N` is an `M`-ideal of `N'`
(`IsMIdeal (subideal N' N)`) and `N'` is an `M`-ideal of `R`, then `N` is an `M`-ideal of `R`. -/
theorem IsMIdeal.of_subideal {R : Type*} [NonUnitalNonAssocRing R] {N N' : TwoSidedIdeal R}
    (hle : N ≤ N') (hNN' : IsMIdeal (subideal N' N)) (hN' : IsMIdeal N') : IsMIdeal N := by
  refine isMIdeal_iff_two'.mpr fun N₁ N₂ h₁₂ hN₁ hN₂ ↦ ?_
  have hN'₁ : N' ⊓ N₁ ≠ ⊥ := fun h0 ↦ hN₁ (le_bot_iff.mp ((inf_le_inf_right N₁ hle).trans_eq h0))
  have hN'₂ : N' ⊓ N₂ ≠ ⊥ := fun h0 ↦ hN₂ (le_bot_iff.mp ((inf_le_inf_right N₂ hle).trans_eq h0))
  have hsub₁₂ : subideal N' N₁ ⊓ subideal N' N₂ ≠ ⊥ := by
    rw [← subideal_inf, Ne, subideal_eq_bot_iff, inf_comm]; exact hN'.inf_ne_bot h₁₂ hN'₁ hN'₂
  have hm := hNN'.inf_ne_bot hsub₁₂
    (by rwa [← subideal_inf, Ne, subideal_eq_bot_iff, inf_eq_left.mpr (inf_le_left.trans hle)])
    (by rwa [← subideal_inf, Ne, subideal_eq_bot_iff, inf_eq_left.mpr (inf_le_left.trans hle)])
  rwa [← subideal_inf, ← subideal_inf, Ne, subideal_eq_bot_iff,
    inf_eq_left.mpr (inf_le_left.trans hle)] at hm

/-- If every two-sided ideal of `(B₁ ⊓ B₂).toNonUnitalSubring` extends to a two-sided ideal of `R`
contained in `B₁ ⊓ B₂`, and `A₁`, `A₂` induce `M`-ideals in `B₁`, `B₂` respectively, then `A₁ ⊓ A₂`
induces an `M`-ideal in `B₁ ⊓ B₂`. -/
theorem isMIdeal_subideal_inf_of_forall_exists_subideal {R : Type*} [NonUnitalNonAssocRing R]
    {A₁ A₂ B₁ B₂ : TwoSidedIdeal R}
    (hext : ∀ L : TwoSidedIdeal (B₁ ⊓ B₂).toNonUnitalSubring,
      ∃ K : TwoSidedIdeal R, K ≤ B₁ ⊓ B₂ ∧ subideal (B₁ ⊓ B₂) K = L)
    (h₁ : IsMIdeal (subideal B₁ A₁)) (h₂ : IsMIdeal (subideal B₂ A₂)) :
    IsMIdeal (subideal (B₁ ⊓ B₂) (A₁ ⊓ A₂)) := by
  have hsne {B X Y : TwoSidedIdeal R} (hY : Y ≤ B) :
      subideal B X ⊓ subideal B Y ≠ ⊥ ↔ X ⊓ Y ≠ ⊥ := by
    rw [← subideal_inf, Ne, subideal_eq_bot_iff, inf_eq_left.mpr (inf_le_right.trans hY)]
  refine isMIdeal_iff_two'.mpr fun L₁ L₂ hL₁₂ hAL₁ hAL₂ ↦ ?_
  obtain ⟨N₁, hN₁le, rfl⟩ := hext L₁
  obtain ⟨N₂, hN₂le, rfl⟩ := hext L₂
  rw [hsne hN₂le] at hL₁₂ hAL₂
  rw [hsne hN₁le] at hAL₁
  have hA₂N₁₂ : (A₂ ⊓ N₁) ⊓ N₂ ≠ ⊥ := by
    have hm₂ := h₂.inf_ne_bot ((hsne (hN₂le.trans inf_le_right)).mpr hL₁₂)
      ((hsne (hN₁le.trans inf_le_right)).mpr fun h0 ↦
        hAL₁ (le_bot_iff.mp ((inf_le_inf_right N₁ inf_le_right).trans_eq h0)))
      ((hsne (hN₂le.trans inf_le_right)).mpr fun h0 ↦
        hAL₂ (le_bot_iff.mp ((inf_le_inf_right N₂ inf_le_right).trans_eq h0)))
    rwa [← subideal_inf, hsne (inf_le_right.trans (hN₂le.trans inf_le_right)), ← inf_assoc] at hm₂
  have hm₁ := h₁.inf_ne_bot ((hsne (hN₂le.trans inf_le_left)).mpr hA₂N₁₂)
    ((hsne (inf_le_right.trans (hN₁le.trans inf_le_left))).mpr (by rwa [← inf_assoc]))
    ((hsne (hN₂le.trans inf_le_left)).mpr fun h0 ↦
      hAL₂ (le_bot_iff.mp ((inf_le_inf_right N₂ inf_le_left).trans_eq h0)))
  rw [← subideal_inf, hsne (inf_le_right.trans (hN₂le.trans inf_le_left))] at hm₁
  rw [← subideal_inf, hsne (inf_le_right.trans hN₂le)]
  rwa [show (A₁ ⊓ A₂) ⊓ (N₁ ⊓ N₂) = A₁ ⊓ ((A₂ ⊓ N₁) ⊓ N₂) by ext x; simp only [mem_inf]; tauto]

/-- In a von Neumann regular associative ring `R`, every two-sided ideal `L` of
`J.toNonUnitalSubring` extends to a two-sided ideal of `R` contained in `J`. -/
theorem exists_eq_subideal_of_isVonNeumannRegular {R : Type*} [NonUnitalRing R]
    (hreg : Ring.IsNonUnitalVonNeumannRegular R) (J : TwoSidedIdeal R)
    (L : TwoSidedIdeal J.toNonUnitalSubring) :
    ∃ I : TwoSidedIdeal R, I ≤ J ∧ subideal J I = L := by
  let I : TwoSidedIdeal R := mk'
    {x : R | ∃ hx : x ∈ J.toNonUnitalSubring, (⟨x, hx⟩ : J.toNonUnitalSubring) ∈ L}
    ⟨J.toNonUnitalSubring.zero_mem, L.zero_mem⟩
    (fun ⟨hxJ, hxL⟩ ⟨hyJ, hyL⟩ ↦ ⟨J.toNonUnitalSubring.add_mem hxJ hyJ, L.add_mem hxL hyL⟩)
    (fun ⟨hxJ, hxL⟩ ↦ ⟨J.toNonUnitalSubring.neg_mem hxJ, L.neg_mem hxL⟩)
    (fun {r x} ⟨hxJ, hxL⟩ ↦ by
      obtain ⟨s, hs⟩ := hreg x
      have hxJ' := mem_toNonUnitalSubring.mp hxJ
      have hrx := mem_toNonUnitalSubring.mpr (J.mul_mem_left r x hxJ')
      have hrxs := mem_toNonUnitalSubring.mpr (J.mul_mem_right (r * x) s (J.mul_mem_left r x hxJ'))
      have heq : (⟨r * x, hrx⟩ : J.toNonUnitalSubring) = ⟨r * x * s, hrxs⟩ * ⟨x, hxJ⟩ :=
        Subtype.ext (by
          change r * x = (r * x * s) * x
          calc r * x = r * (x * s * x) := by rw [isInnerInverse_iff.mp hs]
            _ = (r * x * s) * x := by simp only [_root_.mul_assoc])
      exact ⟨hrx, heq ▸ L.mul_mem_left _ _ hxL⟩)
    (fun {x r} ⟨hxJ, hxL⟩ ↦ by
      obtain ⟨s, hs⟩ := hreg x
      have hxJ' := mem_toNonUnitalSubring.mp hxJ
      have hxr := mem_toNonUnitalSubring.mpr (J.mul_mem_right x r hxJ')
      have hsxr := mem_toNonUnitalSubring.mpr (J.mul_mem_left s (x * r) (J.mul_mem_right x r hxJ'))
      have heq : (⟨x * r, hxr⟩ : J.toNonUnitalSubring) = ⟨x, hxJ⟩ * ⟨s * (x * r), hsxr⟩ :=
        Subtype.ext (by
          change x * r = x * (s * (x * r))
          calc x * r = (x * s * x) * r := by rw [isInnerInverse_iff.mp hs]
            _ = x * (s * (x * r)) := by simp only [_root_.mul_assoc])
      exact ⟨hxr, heq ▸ L.mul_mem_right _ _ hxL⟩)
  have hmemI (x : R) : x ∈ I ↔
      ∃ hx : x ∈ J.toNonUnitalSubring, (⟨x, hx⟩ : J.toNonUnitalSubring) ∈ L :=
    mem_mk' _ _ _ _ _ _ x
  refine ⟨I, fun x hx ↦ mem_toNonUnitalSubring.mp ((hmemI x).mp hx).1, ?_⟩
  ext y; rw [mem_subideal, hmemI]; exact ⟨fun ⟨_, hyL⟩ ↦ hyL, fun hyL ↦ ⟨y.2, hyL⟩⟩

/-- In a von Neumann regular ring `R`, if `A₁` induces an `M`-ideal in `B₁` and `A₂` induces an
`M`-ideal in `B₂`, then `A₁ ⊓ A₂` induces an `M`-ideal in `B₁ ⊓ B₂`. -/
theorem isMIdeal_subideal_inf_of_isVonNeumannRegular {R : Type*} [NonUnitalRing R]
    (hreg : Ring.IsNonUnitalVonNeumannRegular R) {A₁ A₂ B₁ B₂ : TwoSidedIdeal R}
    (h₁ : IsMIdeal (subideal B₁ A₁)) (h₂ : IsMIdeal (subideal B₂ A₂)) :
    IsMIdeal (subideal (B₁ ⊓ B₂) (A₁ ⊓ A₂)) :=
  isMIdeal_subideal_inf_of_forall_exists_subideal
    (exists_eq_subideal_of_isVonNeumannRegular hreg (B₁ ⊓ B₂)) h₁ h₂

end TransitivityAndIntersections

/-! ### 3. Non-uniqueness and restriction of M-complements in regular arithmetic rings -/

section RestrictionOfMComplements

private theorem mem_span_singleton_zmod12 {g x : ZMod 12} :
    x ∈ TwoSidedIdeal.span ({g} : Set (ZMod 12)) ↔ ∃ k : ZMod 12, g * k = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸
    (TwoSidedIdeal.span ({g} : Set (ZMod 12))).mul_mem_right g k
      (subset_span (Set.mem_singleton g))⟩
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy => exact ⟨1, by rw [Set.mem_singleton_iff.mp hy, mul_one]⟩
  | zero => exact ⟨0, mul_zero g⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨a, rfl⟩ := ihx; obtain ⟨b, rfl⟩ := ihy; exact ⟨a + b, mul_add g a b⟩
  | neg _ _ ihx => obtain ⟨a, rfl⟩ := ihx; exact ⟨-a, mul_neg g a⟩
  | left_absorb c _ _ ihy => obtain ⟨a, rfl⟩ := ihy; exact ⟨c * a, by ring⟩
  | right_absorb c _ _ ihy => obtain ⟨a, rfl⟩ := ihy; exact ⟨a * c, by ring⟩

/-- Non-uniqueness of `M`-complements in `ZMod 12`: the principal ideals `(3)` and `(6)` are
distinct `M`-complements of `(4)` in `ZMod 12`. -/
theorem isMComplement_zmod12_nonunique :
    let I₄ : TwoSidedIdeal (ZMod 12) := TwoSidedIdeal.span {(4 : ZMod 12)}
    let I₃ : TwoSidedIdeal (ZMod 12) := TwoSidedIdeal.span {(3 : ZMod 12)}
    let I₆ : TwoSidedIdeal (ZMod 12) := TwoSidedIdeal.span {(6 : ZMod 12)}
    I₃ ≠ I₆ ∧ IsMComplement I₄ I₃ ∧ IsMComplement I₄ I₆ := by
  intro I₄ I₃ I₆
  have hne : I₃ ≠ I₆ := fun heq ↦ by
    have h3 : (3 : ZMod 12) ∈ I₃ := subset_span (Set.mem_singleton (3 : ZMod 12))
    rw [heq] at h3; obtain ⟨k, hk⟩ := mem_span_singleton_zmod12.mp h3
    revert hk; fin_cases k <;> decide
  have hinf_zero {a b : ZMod 12}
      (hz : ∀ z : ZMod 12, (∃ u, a * u = z) → (∃ v, b * v = z) → z = 0) :
      TwoSidedIdeal.span {a} ⊓ TwoSidedIdeal.span {b} = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ (mem_bot (ZMod 12)).mpr <|
      hz x (mem_span_singleton_zmod12.mp ((mem_inf _).mp hx).1)
        (mem_span_singleton_zmod12.mp ((mem_inf _).mp hx).2)
  have h43_sup : I₄ ⊔ I₃ = ⊤ := eq_top _ <| (show (4 : ZMod 12) + 9 = 1 by decide) ▸
    (I₄ ⊔ I₃).add_mem (mem_sup_left (subset_span (Set.mem_singleton 4)))
      (mem_sup_right (mem_span_singleton_zmod12.mpr ⟨3, by decide⟩))
  let I₂ : TwoSidedIdeal (ZMod 12) := TwoSidedIdeal.span {(2 : ZMod 12)}
  have h46_sup : I₄ ⊔ I₆ = I₂ := le_antisymm
    (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr
        (mem_span_singleton_zmod12.mpr ⟨2, by decide⟩)))
      (span_le.mpr (Set.singleton_subset_iff.mpr (mem_span_singleton_zmod12.mpr ⟨3, by decide⟩))))
    (span_le.mpr (Set.singleton_subset_iff.mpr <| (show (8 : ZMod 12) + 6 = 2 by decide) ▸
      (I₄ ⊔ I₆).add_mem (mem_sup_left (mem_span_singleton_zmod12.mpr ⟨2, by decide⟩))
        (mem_sup_right (subset_span (Set.mem_singleton 6)))))
  have hess₂ : IsEssential I₂ := isEssential_iff.mpr
    ⟨fun h0 ↦ (by decide : (2 : ZMod 12) ≠ 0)
      ((mem_bot _).mp (h0 ▸ subset_span (Set.mem_singleton 2))), fun K hK ↦ by
      obtain ⟨x, hxK, hx0⟩ : ∃ x ∈ K, x ≠ 0 := by
        by_contra! hall; exact hK (eq_bot_iff.mpr fun y hy ↦ (mem_bot _).mpr (hall y hy))
      have hex : ∀ y : ZMod 12, y ≠ 0 →
          ∃ c : ZMod 12, c * y ≠ 0 ∧ ∃ k : ZMod 12, 2 * k = c * y := by decide
      obtain ⟨c, hcx0, k, hcx2⟩ := hex x hx0
      exact fun hinf ↦ hcx0 ((mem_bot _).mp (hinf ▸ (mem_inf _).mpr
        ⟨mem_span_singleton_zmod12.mpr ⟨k, hcx2⟩, K.mul_mem_left c x hxK⟩))⟩
  exact ⟨hne, isMComplement_iff.mpr ⟨hinf_zero (by decide), h43_sup ▸ isMIdeal_top⟩,
    isMComplement_iff.mpr ⟨hinf_zero (by decide), h46_sup ▸ hess₂.isMIdeal⟩⟩

/-- A ring `R` is *arithmetic* if its lattice of two-sided ideals is distributive:
`I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)` for all two-sided ideals `I, J, K` of `R`. -/
def IsArithmeticRing (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  ∀ I J K : TwoSidedIdeal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)

/-- Definitional expansion of `IsArithmeticRing`. -/
theorem isArithmeticRing_def {R : Type*} [NonUnitalNonAssocRing R] :
    IsArithmeticRing R ↔ ∀ I J K : TwoSidedIdeal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := Iff.rfl

/-- Every von Neumann regular associative ring is arithmetic (its lattice of two-sided ideals is
distributive). -/
theorem isArithmeticRing_of_isVonNeumannRegular {R : Type*} [NonUnitalRing R]
    (hreg : Ring.IsNonUnitalVonNeumannRegular R) : IsArithmeticRing R :=
  fun I J K ↦ le_antisymm (fun x hx ↦ by
    rcases (mem_inf R).mp hx with ⟨hxI, hxJK⟩
    rcases mem_sup.mp hxJK with ⟨j, hjJ, k, hkK, rfl⟩
    obtain ⟨s, hs⟩ := hreg (j + k)
    have hxs : (j + k) * s ∈ I := I.mul_mem_right (j + k) s hxI
    have hsum : (j + k) * s * j + (j + k) * s * k = j + k := by
      rw [← mul_add, isInnerInverse_iff.mp hs]
    exact hsum ▸ ((I ⊓ J) ⊔ (I ⊓ K)).add_mem
      (mem_sup_left ((mem_inf R).mpr ⟨I.mul_mem_right _ j hxs, J.mul_mem_left _ j hjJ⟩))
      (mem_sup_right ((mem_inf R).mpr ⟨I.mul_mem_right _ k hxs, K.mul_mem_left _ k hkK⟩)))
    (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))

/-- Generalized modularity restriction of `M`-complements: if `A ≤ N` and every two-sided ideal of
`N.toNonUnitalSubring` extends to `R`, any `M`-complement `B` of `A` in `R` restricts to an
`M`-complement `B ⊓ N` of `A` in `N`. -/
theorem IsMComplement.subideal_inf_of_forall_exists_subideal {R : Type*} [NonUnitalNonAssocRing R]
    {A B N : TwoSidedIdeal R}
    (hext : ∀ L : TwoSidedIdeal N.toNonUnitalSubring,
      ∃ K : TwoSidedIdeal R, K ≤ N ∧ subideal N K = L)
    (hAN : A ≤ N) (hAB : IsMComplement A B) :
    IsMComplement (subideal N A) (subideal N (B ⊓ N)) := by
  rcases isMComplement_iff.mp hAB with ⟨hAB_inf, hAB_m⟩
  refine isMComplement_iff.mpr ⟨?_, ?_⟩
  · rw [← subideal_inf, subideal_eq_bot_iff]
    exact le_bot_iff.mp ((inf_le_left.trans (inf_le_inf_left A inf_le_left)).trans_eq hAB_inf)
  · rw [← subideal_sup_of_le hAN inf_le_right]
    refine isMIdeal_iff_two'.mpr fun L₁ L₂ hL₁₂ h₁ h₂ ↦ ?_
    obtain ⟨K₁, hK₁, rfl⟩ := hext L₁
    obtain ⟨K₂, hK₂, rfl⟩ := hext L₂
    have hmod {K : TwoSidedIdeal R} (hK : K ≤ N) :
        subideal N (A ⊔ (B ⊓ N)) ⊓ subideal N K ≠ ⊥ ↔ (A ⊔ B) ⊓ K ≠ ⊥ := by
      rw [← subideal_inf, Ne, subideal_eq_bot_iff, ← TwoSidedIdeal.sup_inf_assoc_of_le B hAN,
        show ((A ⊔ B) ⊓ N) ⊓ K ⊓ N = (A ⊔ B) ⊓ K by
          ext x; simp only [mem_inf]; exact ⟨fun h ↦ ⟨h.1.1.1, h.1.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, hK h2⟩, h2⟩, hK h2⟩⟩]
    rw [← subideal_inf, Ne, subideal_eq_bot_iff, inf_eq_left.mpr (inf_le_right.trans hK₂)] at hL₁₂
    rw [hmod hK₁] at h₁; rw [hmod hK₂] at h₂; rw [← subideal_inf, hmod (inf_le_right.trans hK₂)]
    exact hAB_m.inf_ne_bot hL₁₂ h₁ h₂

/-- If `A ≤ N` are two-sided ideals of a von Neumann regular ring `R` and `B` is an `M`-complement
of `A` in `R`, then `B ⊓ N` is an `M`-complement of `A` in `N`. -/
theorem IsMComplement.subideal_inf_of_isVonNeumannRegular {R : Type*} [NonUnitalRing R]
    (hreg : Ring.IsNonUnitalVonNeumannRegular R) {A B N : TwoSidedIdeal R} (hAN : A ≤ N)
    (hAB : IsMComplement A B) :
    IsMComplement (subideal N A) (subideal N (B ⊓ N)) :=
  hAB.subideal_inf_of_forall_exists_subideal (exists_eq_subideal_of_isVonNeumannRegular hreg N) hAN

/-- Restriction of `M`-complements in regular arithmetic rings via explicit ideal distributivity
`A ⊔ (B ⊓ N) = (A ⊔ B) ⊓ N`. -/
theorem IsMComplement.subideal_inf_of_isArithmeticRing {R : Type*} [NonUnitalRing R]
    (hreg : Ring.IsNonUnitalVonNeumannRegular R) (harith : IsArithmeticRing R)
    {A B N : TwoSidedIdeal R} (hAN : A ≤ N) (hAB : IsMComplement A B) :
    IsMComplement (subideal N A) (subideal N (B ⊓ N)) := by
  rcases isMComplement_iff.mp hAB with ⟨hAB_inf, hAB_m⟩
  refine isMComplement_iff.mpr ⟨?_, ?_⟩
  · rw [← subideal_inf, subideal_eq_bot_iff]
    exact le_bot_iff.mp ((inf_le_left.trans (inf_le_inf_left A inf_le_left)).trans_eq hAB_inf)
  · have hdist : A ⊔ (B ⊓ N) = (A ⊔ B) ⊓ N := by
      calc A ⊔ (B ⊓ N) = (A ⊓ N) ⊔ (B ⊓ N) := by rw [inf_eq_left.mpr hAN]
        _ = N ⊓ (A ⊔ B) := by simp only [inf_comm _ N]; exact (harith N A B).symm
        _ = (A ⊔ B) ⊓ N := inf_comm _ _
    rw [← subideal_sup_of_le hAN inf_le_right, hdist]
    have hNtop : subideal N N = ⊤ :=
      eq_top_iff.mpr fun y _ ↦ mem_subideal.mpr (mem_toNonUnitalSubring.mp y.2)
    have hm := isMIdeal_subideal_inf_of_isVonNeumannRegular hreg
      (A₁ := A ⊔ B) (B₁ := ⊤) (A₂ := N) (B₂ := N)
      (isMIdeal_subideal_top_iff.mpr hAB_m) (hNtop ▸ isMIdeal_top)
    rwa [top_inf_eq] at hm

end RestrictionOfMComplements

/-! ### 4. Universal existence of M-complements -/

section ExistenceOfMComplements

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- If `N` and `Q` are two-sided ideals of a ring `R` with `N ⊓ Q = ⊥`, then `N` admits an
`M`-complement `N'` containing `Q`. -/
theorem exists_le_isMComplement_of_inf_eq_bot {N Q : TwoSidedIdeal R} (hNQ : N ⊓ Q = ⊥) :
    ∃ N' : TwoSidedIdeal R, Q ≤ N' ∧ IsMComplement N N' := by
  let 𝒮 : Set (TwoSidedIdeal R) := {N' | N ⊓ N' = ⊥ ∧ Q ≤ N'}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒮, ∀ z ∈ c, z ≤ ub := by
    intro c hcsub hch
    by_cases hcne : c.Nonempty
    · obtain ⟨K₀, hK₀⟩ := hcne
      let U : TwoSidedIdeal R := mk' {x : R | ∃ K ∈ c, x ∈ K} ⟨K₀, hK₀, K₀.zero_mem⟩
        (fun ⟨K₁, hK₁, hx₁⟩ ⟨K₂, hK₂, hy₂⟩ ↦
          let ⟨K₃, hK₃, h13, h23⟩ := hch.directedOn K₁ hK₁ K₂ hK₂
          ⟨K₃, hK₃, K₃.add_mem (h13 hx₁) (h23 hy₂)⟩)
        (fun ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.neg_mem hx⟩)
        (fun {r x} ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.mul_mem_left r x hx⟩)
        (fun {x r} ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.mul_mem_right x r hx⟩)
      have hmemU (x : R) : x ∈ U ↔ ∃ K ∈ c, x ∈ K := mem_mk' _ _ _ _ _ _ x
      have hzU : ∀ z ∈ c, z ≤ U := fun z hz x hx ↦ (hmemU x).mpr ⟨z, hz, hx⟩
      refine ⟨U, ⟨eq_bot_iff.mpr fun x hx ↦ ?_, (hcsub hK₀).2.trans (hzU K₀ hK₀)⟩, hzU⟩
      rcases (mem_inf R).mp hx with ⟨hxN, hxU⟩
      obtain ⟨K, hKc, hxK⟩ := (hmemU x).mp hxU
      exact (hcsub hKc).1 ▸ (mem_inf R).mpr ⟨hxN, hxK⟩
    · exact ⟨Q, ⟨hNQ, le_rfl⟩, fun z hz ↦ False.elim (hcne ⟨z, hz⟩)⟩
  obtain ⟨N', hN'⟩ := zorn_le₀ 𝒮 hchain
  rcases hN'.1 with ⟨hNN', hQN'⟩
  refine ⟨N', hQN',
    isMComplement_iff.mpr ⟨hNN', isMIdeal_iff_two'.mpr fun N₁ N₂ h₁₂ _ _ hNN'L ↦ ?_⟩⟩
  set L := N₁ ⊓ N₂
  have hmemS : N' ⊔ L ∈ 𝒮 := by
    refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, hQN'.trans le_sup_left⟩
    rcases (mem_inf R).mp hx with ⟨hxN, hxN'L⟩
    rcases mem_sup.mp hxN'L with ⟨n', hn', l, hl, rfl⟩
    have hl0 : l = 0 := (mem_bot R).mp <| hNN'L ▸ (mem_inf R).mpr
      ⟨add_sub_cancel_left n' l ▸ (N ⊔ N').sub_mem (mem_sup_left hxN) (mem_sup_right hn'), hl⟩
    rw [hl0, add_zero] at hxN ⊢
    exact hNN' ▸ (mem_inf R).mpr ⟨hxN, hn'⟩
  exact h₁₂ (le_bot_iff.mp
    ((le_inf ((le_sup_right.trans (hN'.2 hmemS le_sup_left)).trans le_sup_right) le_rfl).trans_eq
      hNN'L))

/-- Every two-sided ideal `N` of any ring `R` possesses an `M`-complement. -/
theorem exists_isMComplement (N : TwoSidedIdeal R) :
    ∃ N' : TwoSidedIdeal R, IsMComplement N N' :=
  let ⟨N', _, hN'⟩ := exists_le_isMComplement_of_inf_eq_bot (N := N) (Q := ⊥) (inf_bot_eq N)
  ⟨N', hN'⟩

/-- In a ring without nonzero proper `M`-ideals, every `M`-complement `N'` of a nonzero two-sided
ideal `N ≠ ⊥` is a lattice complement (`IsCompl N N'`). -/
theorem IsMComplement.isCompl_of_no_nonzero_proper_isMIdeal {N N' : TwoSidedIdeal R}
    (h : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → ¬ IsMIdeal I) (hN : N ≠ ⊥)
    (hNN' : IsMComplement N N') : IsCompl N N' := by
  rcases isMComplement_iff.mp hNN' with ⟨hinf, hm⟩
  have hne_bot : N ⊔ N' ≠ ⊥ := fun h0 ↦ hN (le_bot_iff.mp (le_sup_left.trans_eq h0))
  have htop : N ⊔ N' = ⊤ := by_contra fun hne_top ↦ h (N ⊔ N') hne_bot hne_top hm
  exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr htop⟩

/-- In any ring without nonzero proper `M`-ideals, every two-sided ideal `N` has a lattice
complement (`∃ N', IsCompl N N'`). -/
theorem exists_isCompl_of_no_nonzero_proper_isMIdeal
    (h : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → I ≠ ⊤ → ¬ IsMIdeal I) (N : TwoSidedIdeal R) :
    ∃ N' : TwoSidedIdeal R, IsCompl N N' := by
  by_cases hN : N = ⊥
  · subst hN; exact ⟨⊤, isCompl_bot_top⟩
  · obtain ⟨N', hNN'⟩ := exists_isMComplement N
    exact ⟨N', hNN'.isCompl_of_no_nonzero_proper_isMIdeal h hN⟩

end ExistenceOfMComplements

end Papers.arxiv_2504_14829

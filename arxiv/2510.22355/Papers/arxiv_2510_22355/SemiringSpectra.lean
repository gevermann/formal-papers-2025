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

public import PaperLib.RingTheory.Spectrum.Semilocal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Papers.arxiv_2510_22355.DiscreteXTop

import PaperLib.RingTheory.Spectrum.Maximal
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Topology.NoetherianSpace

/-!
# Extremal Commutative (Semi)rings, Discrete Spectra, and Artinian Equivalences

This module formalizes the commutative (semi)ring spectrum, extremality, Noetherian minimal-prime,
and Artinian characterization theorems of Section 2 of J. Abuhlail and A. Alfaraj, *"Lower
Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`, under standard Lean axioms:

1. **Prime extremal sets, `MinimalSpectrum`, and `MaximalSpectrum` homeomorphisms**:
   identifications of `maxElems (Ideal.primeSet R)` with maximal ideals (`maxElems_primeSet`) and
   `minElems (Ideal.primeSet R)` with `minimalPrimes R` (`minElems_primeSet`), coatomicity and
   atomicity of `Ideal.primeSet R`, `MinimalSpectrum R` and `MinimalSpectrum.homeomorphXTop`, and
   `maximalSpectrumHomeomorphXTop`.
2. **Extremal commutative (semi)ring classes and discrete spectra**:
   `IsFMaxSemiring`, `IsBMaxSemiring`, `IsPBMaxSemiring`, `IsAMinSemiring`, `IsFMinSemiring`, and
   `IsPAMinSemiring`; the four-way `BMax`/`FMax` characterization; the six-way semilocal `BMax`
   equivalence for commutative rings; `ZMod n` discreteness; the three-way `AMin`
   characterization; the eleven-way characterization of commutative semirings with discrete
   `PrimeSpectrum R`; and its four-way $\pi$-regular corollary for commutative rings.
3. **Noetherian minimal primes and commutative Artinian rings**:
   `noetherianSpace_primeSpectrum_iff_wellFoundedGT_isRadical`, finiteness of minimal primes over
   Noetherian commutative semirings, and the ten-way characterization of commutative Artinian
   rings among Noetherian rings.

## Main declarations

- `Papers.arxiv_2510_22355.maxElems_primeSet`,
  `Papers.arxiv_2510_22355.minElems_primeSet`,
  `Papers.arxiv_2510_22355.MinimalSpectrum`,
  `Papers.arxiv_2510_22355.MinimalSpectrum.homeomorphXTop`,
  `Papers.arxiv_2510_22355.maximalSpectrumHomeomorphXTop`.
- `Papers.arxiv_2510_22355.IsFMaxSemiring`, `Papers.arxiv_2510_22355.IsBMaxSemiring`,
  `Papers.arxiv_2510_22355.IsPBMaxSemiring`, `Papers.arxiv_2510_22355.IsAMinSemiring`,
  `Papers.arxiv_2510_22355.IsFMinSemiring`, `Papers.arxiv_2510_22355.IsPAMinSemiring`.
- `Papers.arxiv_2510_22355.isPAMinSemiring_tfae`,
  `Papers.arxiv_2510_22355.isBMaxSemiring_tfae`,
  `Papers.arxiv_2510_22355.semilocal_bMax_tfae`,
  `Papers.arxiv_2510_22355.zmod_isBMaxSemiring_and_discreteTopology`,
  `Papers.arxiv_2510_22355.isAMinSemiring_tfae`,
  `Papers.arxiv_2510_22355.discreteTopology_primeSpectrum_tfae`,
  `Papers.arxiv_2510_22355.discreteTopology_primeSpectrum_piRegular_tfae`.
- `Papers.arxiv_2510_22355.noetherianSpace_primeSpectrum_iff_wellFoundedGT_isRadical`,
  `Papers.arxiv_2510_22355.finite_minimalPrimes_of_noetherianSpace`,
  `Papers.arxiv_2510_22355.isFMinSemiring_of_isNoetherianRing`,
  `Papers.arxiv_2510_22355.isArtinianRing_xTop_tfae`,
  `Papers.arxiv_2510_22355.isArtinianRing_xTop_nontrivial_tfae`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 2,
  lines 1188--1381, 1455--1538):
  - Definition 2.19 and Remark 2.20 (lines 1188--1209): `IsFMaxSemiring`, `IsBMaxSemiring`,
    `IsPBMaxSemiring`, `IsAMinSemiring`, `IsFMinSemiring`, `IsPAMinSemiring`,
    `isPAMinSemiring_tfae`, `isPAMinSemiring_nontrivial_tfae`.
  - Corollary 2.21 (`\label{semilocal-discrete}`) and Remark 2.23 (lines 1219--1252):
    `isXCoatomic_primeSet`, `isBMaxSemiring_tfae`, `hasMaxProperty_ideal`,
    `hasCompleteMaxProperty_ideal_iff_isBMaxSemiring`, `semilocal_bMax_tfae`.
  - Example 2.24 (`\label{Zn}`, lines 1254--1262): `zmod_isBMaxSemiring_and_discreteTopology`.
  - Corollary 2.25 (`\label{Min-discrete}`, lines 1268--1279): `isXAtomic_primeSet`,
    `isAMinSemiring_tfae`.
  - Theorem 2.27 (`\label{PAM}`, lines 1299--1327): `separation_primeSpectrum_krullDimLE_zero_tfae`,
    `discreteTopology_primeSpectrum_tfae`, `discreteTopology_primeSpectrum_nontrivial_tfae`.
  - Corollary 2.28 (`\label{Spec(R)-discrete}`, lines 1329--1342):
    `discreteTopology_primeSpectrum_piRegular_tfae`.
  - Corollary 2.32 (`\label{R-Noeth-Min}`, lines 1458--1469):
    `noetherianSpace_primeSpectrum_iff_wellFoundedGT_isRadical`,
    `finite_minimalPrimes_of_noetherianSpace`, `isFMinSemiring_of_isNoetherianRing`.
  - Theorem 2.33 (`\label{Artinian}`, lines 1471--1538): `isArtinianRing_xTop_tfae`,
    `isArtinianRing_xTop_nontrivial_tfae`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order Order.XTop Set Topology TopologicalSpace

/-! ### 1. Prime Extremals, `MinimalSpectrum`, and `MaximalSpectrum` Bridges -/

section PrimeExtremals

variable (R : Type*) [CommSemiring R]

/-- Over a commutative semiring `R`, the maximal elements of `Ideal.primeSet R` are precisely the
maximal ideals of `R`. -/
theorem maxElems_primeSet :
    maxElems (Ideal.primeSet R) = {M : Ideal R | M.IsMaximal} := by
  ext M
  simp only [mem_maxElems_iff, Ideal.mem_primeSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hP, hmax⟩ ↦ ?_,
    fun hM ↦ ⟨hM.isPrime, fun Q hQ hMQ ↦ (hM.eq_of_le hQ.ne_top hMQ).symm⟩⟩
  obtain ⟨N, hN, hMN⟩ := M.exists_le_maximal hP.ne_top
  exact (hmax N hN.isPrime hMN) ▸ hN

/-- Over a commutative semiring `R`, the minimal elements of `Ideal.primeSet R` are precisely
`minimalPrimes R`. -/
theorem minElems_primeSet :
    minElems (Ideal.primeSet R) = minimalPrimes R := by
  rw [minElems_eq_setOf_minimal, minimalPrimes_eq_minimals]; rfl

/-- Over a commutative semiring `R`, the maximal elements of `Set.univ \ {⊤}` in `Ideal R` are
precisely the maximal ideals of `R`. -/
theorem maxElems_ideal_univ_sdiff_top :
    maxElems ((Set.univ : Set (Ideal R)) \ {⊤}) = {M : Ideal R | M.IsMaximal} := by
  ext M
  simp only [mem_maxElems_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨⟨hne, fun J hMJ ↦ ?_⟩⟩,
    fun hM ↦ ⟨hM.ne_top, fun J hJne hMJ ↦ (hM.eq_of_le hJne hMJ).symm⟩⟩
  by_contra hJne
  exact hMJ.ne (hmax J hJne hMJ.le).symm

/-- Over any commutative semiring `R`, `Set.univ \ {⊤}` in `Ideal R` is `Ideal.primeSet R`-coatomic:
every proper ideal is contained in a maximal (hence prime) ideal. -/
theorem isXCoatomic_primeSet :
    IsXCoatomic (Ideal.primeSet R) ((Set.univ : Set (Ideal R)) \ {⊤}) := by
  intro I ⟨_, hIne⟩
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hIne
  exact ⟨M, (maxElems_primeSet R).symm ▸ hM, hIM⟩

/-- Over any commutative semiring `R`, `Ideal.primeSet R` is atomic: every prime ideal contains a
minimal prime ideal. -/
theorem isXAtomic_primeSet :
    IsXAtomic (Ideal.primeSet R) (Ideal.primeSet R) := by
  intro P hP
  have : P.IsPrime := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P)
  exact ⟨Q, (minElems_primeSet R).symm ▸ hQ, hQP⟩

/-- For every commutative semiring `R`, the lattice `Ideal R` satisfies `Order.HasMaxProperty`. -/
theorem hasMaxProperty_ideal : HasMaxProperty (Ideal R) := by
  rw [hasMaxProperty_def, hasMaxPropertyOn_def, maxElems_ideal_univ_sdiff_top, ← maxElems_primeSet]
  have h := IsXTop.hasMaxPropertyOn_radicalElems (Ideal.primeSet R)
  rwa [hasMaxPropertyOn_def, ← maxElems_eq_maxElems_radicalElems (Ideal.primeSet R)] at h

end PrimeExtremals

/-- The minimal prime spectrum $\mathrm{Min}(R)$ of a commutative semiring `R`, realized as the
subspace `{p : PrimeSpectrum R // p.asIdeal ∈ minimalPrimes R}` of `PrimeSpectrum R`. -/
abbrev MinimalSpectrum (R : Type*) [CommSemiring R] :=
  {p : PrimeSpectrum R // p.asIdeal ∈ minimalPrimes R}

namespace MinimalSpectrum

/-- Canonical homeomorphism between `MinimalSpectrum R` and
`Order.XTop (Order.minElems (Ideal.primeSet R))`. -/
def homeomorphXTop (R : Type*) [CommSemiring R] :
    MinimalSpectrum R ≃ₜ XTop (minElems (Ideal.primeSet R)) := by
  let e : MinimalSpectrum R ≃ XTop (minElems (Ideal.primeSet R)) :=
    { toFun := fun x ↦ ⟨x.1.asIdeal, by rw [minElems_primeSet R]; exact x.2⟩
      invFun := fun y ↦ ⟨⟨y.val, (mem_minElems_iff.mp y.mem).1⟩, by
        rw [← minElems_primeSet R]; exact y.mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine e.toHomeomorphOfIsInducing ?_
  have hind_inc : IsInducing
      ((PrimeSpectrum.homeomorphXTop R).symm ∘
        XTop.inclusion (minElems_subset (Ideal.primeSet R))) :=
    (PrimeSpectrum.homeomorphXTop R).symm.isInducing.comp
      (XTop.isEmbedding_inclusion (minElems_subset (Ideal.primeSet R))).isInducing
  have hcomp : ((PrimeSpectrum.homeomorphXTop R).symm ∘
      XTop.inclusion (minElems_subset (Ideal.primeSet R))) ∘ e = Subtype.val := rfl
  exact hind_inc.of_comp_iff.mp (hcomp ▸ IsEmbedding.subtypeVal.isInducing)

/-- Every `MinimalSpectrum R` is a $T_1$-space. -/
theorem t1Space (R : Type*) [CommSemiring R] : T1Space (MinimalSpectrum R) :=
  (homeomorphXTop R).symm.t1Space

/-- `MinimalSpectrum R` is finite if and only if `(minimalPrimes R).Finite`. -/
theorem finite_iff (R : Type*) [CommSemiring R] :
    Finite (MinimalSpectrum R) ↔ (minimalPrimes R).Finite := by
  have heq : MinimalSpectrum R ≃ minimalPrimes R :=
    { toFun := fun x ↦ ⟨x.1.asIdeal, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.isPrime⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact heq.finite_iff.trans Set.finite_coe_iff.symm

end MinimalSpectrum

/-- Over any commutative ring `R`, `MaximalSpectrum R` with its Zariski topology is canonically
homeomorphic to `Order.XTop (Order.maxElems (Ideal.primeSet R))`. -/
def maximalSpectrumHomeomorphXTop (R : Type*) [CommRing R] :
    MaximalSpectrum R ≃ₜ XTop (maxElems (Ideal.primeSet R)) := by
  let e : MaximalSpectrum R ≃ XTop (maxElems (Ideal.primeSet R)) :=
    { toFun := fun m ↦ ⟨m.asIdeal, (Set.ext_iff.mp (maxElems_primeSet R) m.asIdeal).mpr
        m.isMaximal⟩
      invFun := fun y ↦ ⟨y.val, (Set.ext_iff.mp (maxElems_primeSet R) y.val).mp y.mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine e.toHomeomorphOfIsInducing ?_
  have hind_inc : IsInducing
      ((PrimeSpectrum.homeomorphXTop R).symm ∘
        XTop.inclusion (maxElems_subset (Ideal.primeSet R))) :=
    (PrimeSpectrum.homeomorphXTop R).symm.isInducing.comp
      (XTop.isEmbedding_inclusion (maxElems_subset (Ideal.primeSet R))).isInducing
  have hcomp : ((PrimeSpectrum.homeomorphXTop R).symm ∘
      XTop.inclusion (maxElems_subset (Ideal.primeSet R))) ∘ e =
      MaximalSpectrum.toPrimeSpectrum := rfl
  have hind_max : IsInducing (MaximalSpectrum.toPrimeSpectrum (R := R)) := ⟨rfl⟩
  exact hind_inc.of_comp_iff.mp (hcomp ▸ hind_max)

/-! ### 2. Extremality Classes and Discrete Spectra of Commutative (Semi)rings -/

section ExtremalityClasses

variable (R : Type*) [CommSemiring R]

/-- A commutative semiring `R` is an *`FMax`-semiring* if it has finitely many maximal ideals. -/
def IsFMaxSemiring : Prop := Finite (MaximalSpectrum R)

/-- A commutative semiring `R` is a *`BMax`-semiring* if every maximal ideal of `R` is barely
maximal in `Ideal.primeSet R`. -/
def IsBMaxSemiring : Prop := IsBMax (Ideal.primeSet R)

/-- A commutative semiring `R` is a *`PBMax`-semiring* if every prime ideal of `R` is barely
maximal in `Ideal.primeSet R`. -/
def IsPBMaxSemiring : Prop := IsPBMax (Ideal.primeSet R)

/-- A commutative semiring `R` is an *`AMin`-semiring* if every minimal prime ideal of `R` is
absolutely minimal in `Ideal.primeSet R`. -/
def IsAMinSemiring : Prop := IsAMin (Ideal.primeSet R)

/-- A commutative semiring `R` is an *`FMin`-semiring* if it has finitely many minimal prime
ideals. -/
def IsFMinSemiring : Prop := (minimalPrimes R).Finite

/-- A commutative semiring `R` is a *`PAMin`-semiring* if every prime ideal of `R` is absolutely
minimal in `Ideal.primeSet R`. -/
def IsPAMinSemiring : Prop := IsPAMin (Ideal.primeSet R)

theorem isFMaxSemiring_def : IsFMaxSemiring R = Finite (MaximalSpectrum R) := by rfl
theorem isBMaxSemiring_def : IsBMaxSemiring R = IsBMax (Ideal.primeSet R) := by rfl
theorem isPBMaxSemiring_def : IsPBMaxSemiring R = IsPBMax (Ideal.primeSet R) := by rfl
theorem isAMinSemiring_def : IsAMinSemiring R = IsAMin (Ideal.primeSet R) := by rfl
theorem isFMinSemiring_def : IsFMinSemiring R = (minimalPrimes R).Finite := by rfl
theorem isPAMinSemiring_def : IsPAMinSemiring R = IsPAMin (Ideal.primeSet R) := by rfl

@[simp] theorem isFMaxSemiring_iff : IsFMaxSemiring R ↔ Finite (MaximalSpectrum R) := by rfl
@[simp] theorem isBMaxSemiring_iff : IsBMaxSemiring R ↔ IsBMax (Ideal.primeSet R) := by rfl
@[simp] theorem isPBMaxSemiring_iff : IsPBMaxSemiring R ↔ IsPBMax (Ideal.primeSet R) := by rfl
@[simp] theorem isAMinSemiring_iff : IsAMinSemiring R ↔ IsAMin (Ideal.primeSet R) := by rfl
@[simp] theorem isFMinSemiring_iff : IsFMinSemiring R ↔ (minimalPrimes R).Finite := by rfl
@[simp] theorem isPAMinSemiring_iff : IsPAMinSemiring R ↔ IsPAMin (Ideal.primeSet R) := by rfl

/-- `IsFMaxSemiring R` is equivalent to `(Order.maxElems (Ideal.primeSet R)).Finite`. -/
theorem isFMaxSemiring_iff_finite_maxElems :
    IsFMaxSemiring R ↔ (maxElems (Ideal.primeSet R)).Finite := by
  rw [isFMaxSemiring_def, maxElems_primeSet, MaximalSpectrum.setOf_isMaximal_finite_iff]

/-- `IsFMinSemiring R` is equivalent to `(Order.minElems (Ideal.primeSet R)).Finite`. -/
theorem isFMinSemiring_iff_finite_minElems :
    IsFMinSemiring R ↔ (minElems (Ideal.primeSet R)).Finite := by
  rw [isFMinSemiring_def, minElems_primeSet]

end ExtremalityClasses

/-- Every `FMin`-semiring is an `AMin`-semiring. -/
theorem IsFMinSemiring.isAMinSemiring {R : Type*} [CommSemiring R] (h : IsFMinSemiring R) :
    IsAMinSemiring R :=
  IsXTop.isAMin_of_finite_minElems ((isFMinSemiring_iff_finite_minElems R).mp h)

/-- Over any commutative semiring `R`, the ideal lattice `Ideal R` satisfies
`Order.HasCompleteMaxProperty` if and only if `R` is a `BMax`-semiring. -/
theorem hasCompleteMaxProperty_ideal_iff_isBMaxSemiring (R : Type*) [CommSemiring R] :
    HasCompleteMaxProperty (Ideal R) ↔ IsBMaxSemiring R := by
  rw [hasCompleteMaxProperty_def, hasCompleteMaxPropertyOn_iff_isBMax, isBMaxSemiring_def,
    isBMax_iff_isIrredundantInf_maxElems, isBMax_iff_isIrredundantInf_maxElems,
    maxElems_ideal_univ_sdiff_top, maxElems_primeSet]

/-- `PrimeSpectrum R` is a $T_1$-space if and only if `Ring.KrullDimLE 0 R`. -/
theorem t1Space_primeSpectrum_iff_krullDimLE_zero (R : Type*) [CommSemiring R] :
    T1Space (PrimeSpectrum R) ↔ Ring.KrullDimLE 0 R := by
  let e := PrimeSpectrum.homeomorphXTop R
  have h1 : T1Space (PrimeSpectrum R) ↔ T1Space (XTop (Ideal.primeSet R)) :=
    ⟨fun _ ↦ e.t1Space, fun _ ↦ e.symm.t1Space⟩
  rw [h1, t1Space_iff_krullDim_nonpos, ← ringKrullDim_eq_krullDim_xTop R,
    Ring.krullDimLE_iff, Nat.cast_zero]

/-- Five-way equivalence between $T_1$, $R_0$, $R_1$, $T_2$ separation on `PrimeSpectrum R` and
`Ring.KrullDimLE 0 R` for any commutative semiring `R`. -/
theorem separation_primeSpectrum_krullDimLE_zero_tfae (R : Type*) [CommSemiring R] :
    List.TFAE [T1Space (PrimeSpectrum R), R0Space (PrimeSpectrum R),
      R1Space (PrimeSpectrum R), T2Space (PrimeSpectrum R), Ring.KrullDimLE 0 R] := by
  tfae_have 1 ↔ 5 := t1Space_primeSpectrum_iff_krullDimLE_zero R
  tfae_have 1 ↔ 2 := by
    rw [t1Space_iff_t0Space_and_r0Space]
    exact and_iff_right inferInstance
  tfae_have 4 ↔ 3 := ⟨fun h ↦ @T2Space.r1Space _ _ h, fun _ ↦ inferInstance⟩
  tfae_have 1 ↔ 4 := ⟨fun _ ↦ SpectralSpace.t2Space_of_t1Space, fun h ↦ @T2Space.t1Space _ _ h⟩
  tfae_finish

section SemiringTheorems

variable (R : Type*) [CommSemiring R]

/-- Four-way characterization of pointwise extremal semirings: `IsPAMinSemiring R`,
`Ring.KrullDimLE 0 R ∧ IsAMinSemiring R`, `Ring.KrullDimLE 0 R ∧ IsBMaxSemiring R`, and
`IsPBMaxSemiring R` are all equivalent. -/
theorem isPAMinSemiring_tfae :
    List.TFAE [IsPAMinSemiring R,
      Ring.KrullDimLE 0 R ∧ IsAMinSemiring R,
      Ring.KrullDimLE 0 R ∧ IsBMaxSemiring R,
      IsPBMaxSemiring R] := by
  have hd := discreteTopology_tfae (Ideal.primeSet R)
  have ht1 : T1Space (XTop (Ideal.primeSet R)) ↔ Ring.KrullDimLE 0 R := by
    rw [t1Space_iff_krullDim_nonpos, ← ringKrullDim_eq_krullDim_xTop R,
      Ring.krullDimLE_iff, Nat.cast_zero]
  tfae_have 1 ↔ 4 := by
    rw [isPAMinSemiring_def, isPBMaxSemiring_def]
    exact hd.out 3 5
  tfae_have 4 ↔ 3 := by
    rw [isPBMaxSemiring_def, isBMaxSemiring_def]
    exact (hd.out 5 6).trans (and_congr_left' ht1)
  tfae_have 1 → 2 := fun h ↦ by
    rw [isPAMinSemiring_def] at h
    exact ⟨ht1.mp (((hd.out 3 6 rfl rfl).mp h).1), fun q hq ↦
      h q (mem_minElems_iff.mp hq).1⟩
  tfae_have 2 → 1 := fun ⟨hdim, hamin⟩ ↦ by
    rw [isPAMinSemiring_def, isPAMin_def]
    intro q hq
    have : Ring.KrullDimLE 0 R := hdim
    have hmin : q ∈ minElems (Ideal.primeSet R) := by
      rw [minElems_primeSet, Ring.KrullDimLE.minimalPrimes_eq_setOfPred_isPrime]
      exact hq
    exact hamin q hmin
  tfae_finish

/-- Over a `[Nontrivial R]` commutative semiring, `IsPAMinSemiring R`,
`ringKrullDim R = 0 ∧ IsAMinSemiring R`, `ringKrullDim R = 0 ∧ IsBMaxSemiring R`, and
`IsPBMaxSemiring R` are equivalent. -/
theorem isPAMinSemiring_nontrivial_tfae [Nontrivial R] :
    List.TFAE [IsPAMinSemiring R,
      ringKrullDim R = 0 ∧ IsAMinSemiring R,
      ringKrullDim R = 0 ∧ IsBMaxSemiring R,
      IsPBMaxSemiring R] := by
  have h := isPAMinSemiring_tfae R
  tfae_have 1 ↔ 2 := (h.out 1 2).trans (and_congr_left' ringKrullDimZero_iff_ringKrullDim_eq_zero)
  tfae_have 2 ↔ 3 :=
    (and_congr_left' ringKrullDimZero_iff_ringKrullDim_eq_zero.symm).trans
      ((h.out 2 3).trans (and_congr_left' ringKrullDimZero_iff_ringKrullDim_eq_zero))
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_finish

/-- **Four-way characterization of `BMax` / `FMax` commutative semirings**: `IsBMaxSemiring R`,
irredundancy of `Ideal.semiringJacobson R` as the intersection of `{M : Ideal R | M.IsMaximal}`,
discreteness of `Order.XTop (Order.maxElems (Ideal.primeSet R))`, and `IsFMaxSemiring R` are all
equivalent. -/
theorem isBMaxSemiring_tfae :
    List.TFAE [IsBMaxSemiring R,
      IsIrredundantInf {M : Ideal R | M.IsMaximal},
      DiscreteTopology (XTop (maxElems (Ideal.primeSet R))),
      IsFMaxSemiring R] := by
  have h := isBMax_tfae_of_isXCoatomic (isXCoatomic_primeSet R) (Ideal.isFinitelyJoinableTop R)
  tfae_have 1 ↔ 2 := by
    rw [isBMaxSemiring_def, ← maxElems_primeSet R]
    exact h.out 1 2
  tfae_have 1 ↔ 3 := by
    rw [isBMaxSemiring_def]
    exact h.out 1 3
  tfae_have 3 ↔ 4 := (h.out 3 4).trans (isFMaxSemiring_iff_finite_maxElems R).symm
  tfae_finish

/-- **Three-way characterization of `AMin` commutative semirings**: `IsAMinSemiring R`,
discreteness of `MinimalSpectrum R`, and `Ring.primeRadical R = sInf (minimalPrimes R)` being an
irredundant intersection of minimal primes are equivalent. -/
theorem isAMinSemiring_tfae :
    List.TFAE [IsAMinSemiring R,
      DiscreteTopology (MinimalSpectrum R),
      Ring.primeRadical R = sInf (minimalPrimes R) ∧ IsIrredundantInf (minimalPrimes R)] := by
  have h := isAMin_tfae_of_isXAtomic (isXAtomic_primeSet R)
  tfae_have 1 ↔ 2 := by
    rw [isAMinSemiring_def]
    exact (h.out 1 2).trans
      ⟨fun hd ↦ by
        have : DiscreteTopology (XTop (minElems (Ideal.primeSet R))) := hd
        exact (MinimalSpectrum.homeomorphXTop R).symm.discreteTopology,
       fun hd ↦ by
        have : DiscreteTopology (MinimalSpectrum R) := hd
        exact (MinimalSpectrum.homeomorphXTop R).discreteTopology⟩
  tfae_have 1 ↔ 3 := by
    rw [isAMinSemiring_def]
    have h14 : IsAMin (Ideal.primeSet R) ↔
        sInf (Ideal.primeSet R) = sInf (minElems (Ideal.primeSet R)) ∧
          IsIrredundantInf (minElems (Ideal.primeSet R)) := h.out 1 4
    rwa [minElems_primeSet R, Ideal.primeSet_def, ← Ring.primeRadical_eq_sInf_isPrime R] at h14
  tfae_finish

/-- **Eleven-way characterization of commutative semirings with discrete prime spectrum**:
`IsPAMinSemiring R`, `IsPBMaxSemiring R`, `DiscreteTopology (PrimeSpectrum R)`, finiteness and
separation of `PrimeSpectrum R`, `IsFMaxSemiring R` / `IsFMinSemiring R` with `T1Space`, and
discreteness or extremality of `Max(R)` / `Min(R)` together with `Ring.KrullDimLE 0 R` are all
equivalent. -/
theorem discreteTopology_primeSpectrum_tfae :
    List.TFAE [IsPAMinSemiring R, IsPBMaxSemiring R, DiscreteTopology (PrimeSpectrum R),
      DiscreteTopology (PrimeSpectrum R) ∧ Finite (PrimeSpectrum R),
      Finite (PrimeSpectrum R) ∧ T1Space (PrimeSpectrum R),
      IsFMaxSemiring R ∧ T1Space (PrimeSpectrum R),
      DiscreteTopology (XTop (maxElems (Ideal.primeSet R))) ∧ Ring.KrullDimLE 0 R,
      IsBMaxSemiring R ∧ Ring.KrullDimLE 0 R, IsFMinSemiring R ∧ T1Space (PrimeSpectrum R),
      DiscreteTopology (MinimalSpectrum R) ∧ Ring.KrullDimLE 0 R,
      IsAMinSemiring R ∧ Ring.KrullDimLE 0 R] := by
  let e := PrimeSpectrum.homeomorphXTop R
  have hd := discreteTopology_tfae (Ideal.primeSet R)
  have hsp := spectralSpace_and_discreteTopology_tfae (Ideal.primeSet R)
  have ht1 := t1Space_primeSpectrum_iff_krullDimLE_zero R
  have hdisc : DiscreteTopology (PrimeSpectrum R) ↔ DiscreteTopology (XTop (Ideal.primeSet R)) :=
    ⟨fun _ ↦ e.discreteTopology, fun _ ↦ e.symm.discreteTopology⟩
  have hfin : Finite (PrimeSpectrum R) ↔ Finite (XTop (Ideal.primeSet R)) := e.toEquiv.finite_iff
  have ht1X : T1Space (PrimeSpectrum R) ↔ T1Space (XTop (Ideal.primeSet R)) :=
    ⟨fun _ ↦ e.t1Space, fun _ ↦ e.symm.t1Space⟩
  tfae_have 1 ↔ 2 := (isPAMinSemiring_tfae R).out 1 4
  tfae_have 3 ↔ 1 := by
    rw [isPAMinSemiring_def]
    exact hdisc.trans (hd.out 1 3)
  tfae_have 3 ↔ 4 := by
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    have hspX : SpectralSpace (XTop (Ideal.primeSet R)) :=
      have : CompactSpace (XTop (Ideal.primeSet R)) := e.compactSpace
      e.symm.isOpenEmbedding.spectralSpace
    exact hfin.mpr (((hsp.out 1 3 rfl rfl).mp ⟨hspX, hdisc.mp h⟩).1)
  tfae_have 4 ↔ 5 := by
    refine and_comm.trans ?_
    rw [hfin, hdisc, ht1X]; exact hsp.out 3 4
  tfae_have 5 ↔ 6 := by
    rw [hfin, ht1X, isFMaxSemiring_iff_finite_maxElems R]; exact hsp.out 4 5
  tfae_have 7 ↔ 8 := and_congr_left' ((isBMaxSemiring_tfae R).out 3 1)
  tfae_have 8 ↔ 2 := and_comm.trans ((isPAMinSemiring_tfae R).out 3 4)
  tfae_have 5 ↔ 9 := by
    rw [hfin, ht1X, isFMinSemiring_iff_finite_minElems R]; exact hsp.out 4 7
  tfae_have 10 ↔ 11 := and_congr_left' ((isAMinSemiring_tfae R).out 2 1)
  tfae_have 11 ↔ 1 := and_comm.trans ((isPAMinSemiring_tfae R).out 2 1)
  tfae_have 6 ↔ 8 := by rw [ht1]; exact and_congr_left' ((isBMaxSemiring_tfae R).out 4 1)
  tfae_finish

/-- Over a `[Nontrivial R]` commutative semiring, specialization of
`discreteTopology_primeSpectrum_tfae` with `ringKrullDim R = 0`. -/
theorem discreteTopology_primeSpectrum_nontrivial_tfae [Nontrivial R] :
    List.TFAE [IsPAMinSemiring R, IsPBMaxSemiring R, DiscreteTopology (PrimeSpectrum R),
      DiscreteTopology (PrimeSpectrum R) ∧ Finite (PrimeSpectrum R),
      Finite (PrimeSpectrum R) ∧ T1Space (PrimeSpectrum R),
      IsFMaxSemiring R ∧ T1Space (PrimeSpectrum R),
      DiscreteTopology (XTop (maxElems (Ideal.primeSet R))) ∧ ringKrullDim R = 0,
      IsBMaxSemiring R ∧ ringKrullDim R = 0, IsFMinSemiring R ∧ T1Space (PrimeSpectrum R),
      DiscreteTopology (MinimalSpectrum R) ∧ ringKrullDim R = 0,
      IsAMinSemiring R ∧ ringKrullDim R = 0] := by
  have h := discreteTopology_primeSpectrum_tfae R
  have hk := ringKrullDimZero_iff_ringKrullDim_eq_zero (R := R)
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 4 ↔ 5 := h.out 4 5
  tfae_have 5 ↔ 6 := h.out 5 6
  tfae_have 6 ↔ 8 := (h.out 6 8).trans (and_congr_right' hk)
  tfae_have 7 ↔ 8 := (and_congr_right' hk.symm).trans ((h.out 7 8).trans (and_congr_right' hk))
  tfae_have 5 ↔ 9 := h.out 5 9
  tfae_have 1 ↔ 11 := (h.out 1 11).trans (and_congr_right' hk)
  tfae_have 10 ↔ 11 := (and_congr_right' hk.symm).trans ((h.out 10 11).trans (and_congr_right' hk))
  tfae_finish

end SemiringTheorems

/-- Six-way characterization of semilocal commutative rings combining `BMax`, irredundant Jacobson
intersection, discrete `MaximalSpectrum R`, `FMax`, `IsSemisimpleRing (R ⧸ Ring.jacobson R)`, and
`Order.HasCompleteMaxProperty (Ideal R)`. -/
theorem semilocal_bMax_tfae (R : Type*) [CommRing R] :
    List.TFAE [IsBMaxSemiring R,
      IsIrredundantInf {M : Ideal R | M.IsMaximal},
      DiscreteTopology (MaximalSpectrum R),
      IsFMaxSemiring R,
      IsSemisimpleRing (R ⧸ Ring.jacobson R),
      HasCompleteMaxProperty (Ideal R)] := by
  have h := isBMaxSemiring_tfae R
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := (h.out 1 3).trans
    ⟨fun hd ↦ by
      have : DiscreteTopology (XTop (maxElems (Ideal.primeSet R))) := hd
      exact (maximalSpectrumHomeomorphXTop R).symm.discreteTopology,
     fun hd ↦ by
      have : DiscreteTopology (MaximalSpectrum R) := hd
      exact (maximalSpectrumHomeomorphXTop R).discreteTopology⟩
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 4 ↔ 5 := by
    rw [isFMaxSemiring_def]
    exact ⟨fun hf ↦ by
        have : Finite (MaximalSpectrum R) := hf
        exact Ring.isSemisimpleRing_quotient_jacobson_of_finite_maximalSpectrum,
      fun hss ↦ by
        have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hss
        exact MaximalSpectrum.finite_iff_isArtinianRing_quotient_jacobson.mpr inferInstance⟩
  tfae_have 6 ↔ 1 := hasCompleteMaxProperty_ideal_iff_isBMaxSemiring R
  tfae_finish

/-- **Four-way characterization of commutative rings with discrete prime spectrum via
$\pi$-regularity**: for any commutative ring `R`, `DiscreteTopology (PrimeSpectrum R)`,
`DiscreteTopology (PrimeSpectrum R) ∧ Finite (PrimeSpectrum R)`,
`IsFMaxSemiring R ∧ Semiring.IsPiRegular R`, and `IsFMinSemiring R ∧ Semiring.IsPiRegular R` are
equivalent. -/
theorem discreteTopology_primeSpectrum_piRegular_tfae (R : Type*) [CommRing R] :
    List.TFAE [DiscreteTopology (PrimeSpectrum R),
      DiscreteTopology (PrimeSpectrum R) ∧ Finite (PrimeSpectrum R),
      IsFMaxSemiring R ∧ Semiring.IsPiRegular R,
      IsFMinSemiring R ∧ Semiring.IsPiRegular R] := by
  have h := discreteTopology_primeSpectrum_tfae R
  have hpi : T1Space (PrimeSpectrum R) ↔ Semiring.IsPiRegular R :=
    (t1Space_primeSpectrum_iff_krullDimLE_zero R).trans (CommRing.krullDimLE_zero_iff_isPiRegular R)
  tfae_have 1 ↔ 2 := h.out 3 4
  tfae_have 1 ↔ 3 := (h.out 3 6).trans (and_congr_right' hpi)
  tfae_have 1 ↔ 4 := (h.out 3 9).trans (and_congr_right' hpi)
  tfae_finish

/-- For `2 ≤ n`, `ZMod n` is a nontrivial `FMax`-ring and `BMax`-ring with Krull dimension `0` and
discrete `PrimeSpectrum (ZMod n)`. -/
theorem zmod_isBMaxSemiring_and_discreteTopology {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (ZMod n) ∧
      IsFMaxSemiring (ZMod n) ∧
      IsBMaxSemiring (ZMod n) ∧
      ringKrullDim (ZMod n) = 0 ∧
      DiscreteTopology (PrimeSpectrum (ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hnt : Nontrivial (ZMod n) := inferInstance
  have : Finite (Ideal (ZMod n)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have hfmax : IsFMaxSemiring (ZMod n) :=
    Finite.of_injective MaximalSpectrum.asIdeal fun _ _ h ↦ MaximalSpectrum.ext h
  have hdim : Ring.KrullDimLE 0 (ZMod n) := isArtinianRing_iff_krullDimLE_zero.mp inferInstance
  have hbmax : IsBMaxSemiring (ZMod n) :=
    ((isBMaxSemiring_tfae (ZMod n)).out 4 1 rfl rfl).mp hfmax
  have hdisc : DiscreteTopology (PrimeSpectrum (ZMod n)) :=
    ((discreteTopology_primeSpectrum_tfae (ZMod n)).out 8 3 rfl rfl).mp ⟨hbmax, hdim⟩
  exact ⟨hnt, hfmax, hbmax, ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hdim, hdisc⟩

/-! ### 3. Noetherian Minimal Primes and Commutative Artinian Rings -/

section NoetherianMinimalPrimes

variable (R : Type*) [CommSemiring R]

/-- Over any commutative semiring `R`, `PrimeSpectrum R` is a Noetherian topological space if and
only if the radical ideals `{I : Ideal R // I.IsRadical}` satisfy the ascending chain condition
(`WellFoundedGT`). -/
theorem noetherianSpace_primeSpectrum_iff_wellFoundedGT_isRadical :
    NoetherianSpace (PrimeSpectrum R) ↔ WellFoundedGT {I : Ideal R // I.IsRadical} := by
  rw [noetherianSpace_iff_of_homeomorph (PrimeSpectrum.homeomorphXTop R),
    noetherianSpace_iff_wellFoundedGT_radicalElems]
  let e : {I : Ideal R // I.IsRadical} ≃o radicalElems (Ideal.primeSet R) :=
    { toFun := fun I ↦ ⟨I.1, Ideal.mem_radicalElems_primeSet_iff.mpr I.2⟩
      invFun := fun J ↦ ⟨J.1, Ideal.mem_radicalElems_primeSet_iff.mp J.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨fun _ ↦ e.toOrderEmbedding.wellFoundedGT, fun _ ↦ e.symm.toOrderEmbedding.wellFoundedGT⟩

/-- Over any commutative semiring `R`, if `PrimeSpectrum R` is a Noetherian space, then
`minimalPrimes R` is finite. -/
theorem finite_minimalPrimes_of_noetherianSpace [NoetherianSpace (PrimeSpectrum R)] :
    (minimalPrimes R).Finite := by
  let e := PrimeSpectrum.homeomorphXTop R
  have : NoetherianSpace (XTop (Ideal.primeSet R)) :=
    (noetherianSpace_iff_of_homeomorph e).mp inferInstance
  have : CompactSpace (XTop (Ideal.primeSet R)) := e.compactSpace
  have : SpectralSpace (XTop (Ideal.primeSet R)) := e.symm.isOpenEmbedding.spectralSpace
  rw [← minElems_primeSet R]
  exact finite_minElems_of_spectralSpace_of_noetherianSpace (Ideal.primeSet R)

end NoetherianMinimalPrimes

/-- Every Noetherian commutative semiring is an `FMin`-semiring (has finitely many minimal prime
ideals). -/
theorem isFMinSemiring_of_isNoetherianRing (R : Type*) [CommSemiring R] [IsNoetherianRing R] :
    IsFMinSemiring R := by
  have hwf : WellFoundedGT {I : Ideal R // I.IsRadical} := inferInstance
  have : NoetherianSpace (PrimeSpectrum R) :=
    (noetherianSpace_primeSpectrum_iff_wellFoundedGT_isRadical R).mpr hwf
  exact finite_minimalPrimes_of_noetherianSpace R

/-- **Ten-way characterization of Artinian rings among commutative Noetherian rings**: for any
`[CommRing R] [IsNoetherianRing R]`, Artinianness, semilocal + nilpotent Jacobson radical, `FMax` +
nilpotent or nil Jacobson radical, `Ring.KrullDimLE 0 R`, finite + $T_1$ `PrimeSpectrum R`,
discrete `PrimeSpectrum R`, `IsPAMinSemiring R`, `IsPBMaxSemiring R`, and $\pi$-regularity are all
equivalent. -/
theorem isArtinianRing_xTop_tfae (R : Type*) [CommRing R] [IsNoetherianRing R] :
    List.TFAE [IsArtinianRing R,
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R),
      IsFMaxSemiring R ∧ IsNilpotent (Ring.jacobson R),
      IsFMaxSemiring R ∧ Ring.jacobson R ≤ nilradical R, Ring.KrullDimLE 0 R,
      Finite (PrimeSpectrum R) ∧ T1Space (PrimeSpectrum R), DiscreteTopology (PrimeSpectrum R),
      IsPAMinSemiring R, IsPBMaxSemiring R, Semiring.IsPiRegular R] := by
  have hart := CommRing.isArtinianRing_of_isNoetherianRing_tfae R
  have hpam := discreteTopology_primeSpectrum_tfae R
  have hfmin : IsFMinSemiring R := isFMinSemiring_of_isNoetherianRing R
  tfae_have 1 ↔ 2 := hart.out 1 2
  tfae_have 2 ↔ 3 := by rw [isFMaxSemiring_def]; exact hart.out 2 3
  tfae_have 3 ↔ 4 := by rw [isFMaxSemiring_def]; exact hart.out 3 4
  tfae_have 4 ↔ 5 := by rw [isFMaxSemiring_def]; exact hart.out 4 5
  tfae_have 5 ↔ 10 := hart.out 5 6
  tfae_have 6 ↔ 7 := hpam.out 5 3
  tfae_have 7 ↔ 8 := hpam.out 3 1
  tfae_have 8 ↔ 9 := hpam.out 1 2
  tfae_have 5 ↔ 6 := by
    refine (t1Space_primeSpectrum_iff_krullDimLE_zero R).symm.trans ?_
    exact (and_iff_right hfmin).symm.trans (hpam.out 9 5)
  tfae_finish

/-- Over a `[Nontrivial R]` commutative Noetherian ring, specialization of
`isArtinianRing_xTop_tfae` with `ringKrullDim R = 0`. -/
theorem isArtinianRing_xTop_nontrivial_tfae (R : Type*) [CommRing R] [IsNoetherianRing R]
    [Nontrivial R] :
    List.TFAE [IsArtinianRing R,
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R),
      IsFMaxSemiring R ∧ IsNilpotent (Ring.jacobson R),
      IsFMaxSemiring R ∧ Ring.jacobson R ≤ nilradical R, ringKrullDim R = 0,
      Finite (PrimeSpectrum R) ∧ T1Space (PrimeSpectrum R), DiscreteTopology (PrimeSpectrum R),
      IsPAMinSemiring R, IsPBMaxSemiring R, Semiring.IsPiRegular R] := by
  have h := isArtinianRing_xTop_tfae R
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_have 3 ↔ 4 := h.out 3 4
  tfae_have 4 ↔ 5 := (h.out 4 5).trans ringKrullDimZero_iff_ringKrullDim_eq_zero
  tfae_have 1 ↔ 6 := h.out 1 6
  tfae_have 6 ↔ 7 := h.out 6 7
  tfae_have 7 ↔ 8 := h.out 7 8
  tfae_have 8 ↔ 9 := h.out 8 9
  tfae_have 1 ↔ 10 := h.out 1 10
  tfae_finish

end Papers.arxiv_2510_22355

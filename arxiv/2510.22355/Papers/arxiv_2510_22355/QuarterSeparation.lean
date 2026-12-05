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

public import Mathlib.RingTheory.Ideal.NatInt
public import Papers.arxiv_2510_22355.SemiringSpectra

import PaperLib.RingTheory.Spectrum.Maximal
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

/-!
# $T_{\frac{1}{4}}$ and $T_{\frac{1}{2}}$ Separation Axioms and $ES$-Semirings

This module formalizes the $T_{\frac{1}{4}}$, $T_F$, $ES$, and $T_{\frac{1}{2}}$ characterizations
and $\mathbb{Z}$ / $\mathbb{N}$ ($\mathbb{W}$) examples in Section 3 of J. Abuhlail and A. Alfaraj,
*"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`, under standard Lean axioms:

1. **$T_{\frac{1}{4}}$ and $T_F$ characterizations and $\mathbb{Z}$ / $\mathbb{N}$ examples**:
   `tQuarterSpace_xTop_tfae`, `tQuarterSpace_primeSpectrum_tfae`, `PrimeSpectrum ℤ` being
   $T_{\frac{1}{4}}$ and not $T_1$, `MaximalSpectrum ℤ` being $T_1$, hyperconnected, anti-$T_2$,
   not $T_2$, and not spectral, general non-$T_{\frac{1}{4}}$ theorem when `Order.krullDim > 1`,
   and `PrimeSpectrum ℕ` (`\mathbb{W}`) and its punctured subspaces `Y` and `Z`.
2. **$ES$-lattices, $ES$-semirings, and $T_{\frac{1}{2}}$ characterizations**:
   `IsES`, `IsESSemiring`, the four-way `tHalfSpace_xTop_tfae` and set-equality
   characterizations `tHalfSpace_xTop_iff_univ_eq` and `tHalfSpace_xTop_iff_eq_union`, finiteness
   implying `IsES`, `tHalfSpace_xTop_tfae_of_isES`, `tHalfSpace_primeSpectrum_iff`, and negative
   witnesses on `ℤ` and `Ideal.primeSet ℕ \ {𝔪}`.

## Main declarations

- `Papers.arxiv_2510_22355.tQuarterSpace_xTop_tfae`,
  `Papers.arxiv_2510_22355.t0Space_and_not_tQuarterSpace_of_one_lt_krullDim`,
  `Papers.arxiv_2510_22355.tQuarterSpace_primeSpectrum_tfae`,
  `Papers.arxiv_2510_22355.tQuarterSpace_primeSpectrum_iff_ringKrullDim_le_one`.
- `Papers.arxiv_2510_22355.tQuarterSpace_and_not_t1Space_primeSpectrum_int`,
  `Papers.arxiv_2510_22355.t1Space_maximalSpectrum_int`,
  `Papers.arxiv_2510_22355.irreducibleSpace_maximalSpectrum_int`,
  `Papers.arxiv_2510_22355.antiT2Space_maximalSpectrum_int`,
  `Papers.arxiv_2510_22355.not_spectralSpace_maximalSpectrum_int`,
  `Papers.arxiv_2510_22355.t0Space_and_not_tQuarterSpace_primeSpectrum_nat`,
  `Papers.arxiv_2510_22355.tQuarter_not_t1_xTop_primeSet_nat_sdiff_maximalIdeal`,
  `Papers.arxiv_2510_22355.t1Space_xTop_primeSet_nat_sdiff_maximalIdeal_bot`.
- `Papers.arxiv_2510_22355.IsES`, `Papers.arxiv_2510_22355.IsESSemiring`,
  `Papers.arxiv_2510_22355.tHalfSpace_xTop_tfae`,
  `Papers.arxiv_2510_22355.tHalfSpace_xTop_iff_univ_eq`,
  `Papers.arxiv_2510_22355.tHalfSpace_xTop_iff_eq_union`,
  `Papers.arxiv_2510_22355.isES_of_finite`,
  `Papers.arxiv_2510_22355.tHalfSpace_xTop_tfae_of_isES`,
  `Papers.arxiv_2510_22355.tHalfSpace_xTop_tfae_of_finite`,
  `Papers.arxiv_2510_22355.tHalfSpace_primeSpectrum_iff`,
  `Papers.arxiv_2510_22355.not_isESSemiring_int`,
  `Papers.arxiv_2510_22355.not_tHalfSpace_primeSpectrum_int`,
  `Papers.arxiv_2510_22355.not_tHalfSpace_xTop_primeSet_nat_sdiff_maximalIdeal`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 1675--1957):
  - Theorem 3.4 (`\label{t1/4t}`) and Corollary 3.5 (`\label{semi-TF}`, lines 1714--1779):
    `tQuarterSpace_xTop_tfae`, `tQuarterSpace_primeSpectrum_tfae`,
    `tQuarterSpace_primeSpectrum_iff_ringKrullDim_le_one`.
  - Example 3.6 (`\label{Z-anti}`, lines 1784--1810):
    `tQuarterSpace_and_not_t1Space_primeSpectrum_int`,
    `t1Space_maximalSpectrum_int`, `irreducibleSpace_maximalSpectrum_int`,
    `antiT2Space_maximalSpectrum_int`, `not_t2Space_maximalSpectrum_int`,
    `not_spectralSpace_maximalSpectrum_int`.
  - Example 3.7 (`\label{W-anti}`) and Figure `\label{spec-w}` (lines 1812--1848):
    `t0Space_and_not_tQuarterSpace_of_one_lt_krullDim`,
    `t0Space_and_not_tQuarterSpace_primeSpectrum_nat`,
    `krullDim_xTop_primeSet_nat_sdiff_maximalIdeal`,
    `tQuarter_not_t1_xTop_primeSet_nat_sdiff_maximalIdeal`,
    `krullDim_xTop_primeSet_nat_sdiff_maximalIdeal_bot`,
    `t1Space_xTop_primeSet_nat_sdiff_maximalIdeal_bot`.
  - Definition 3.8, Theorem 3.9 (`\label{T1/2}`), Example 3.10 (`\label{rai}`),
    Corollary 3.11 (`\label{T1/4-T1/2}`), Corollary 3.12 (`\label{ES-semiring}`), and Example 3.13
    (lines 1850--1957): `IsES`, `IsESSemiring`, `tHalfSpace_xTop_tfae`,
    `tHalfSpace_xTop_iff_univ_eq`, `tHalfSpace_xTop_iff_eq_union`, `isES_of_finite`,
    `tHalfSpace_xTop_tfae_of_isES`, `tHalfSpace_xTop_tfae_of_finite`,
    `tHalfSpace_primeSpectrum_iff`, `not_isESSemiring_int`, `not_tHalfSpace_primeSpectrum_int`,
    `not_isES_primeSet_nat_sdiff_maximalIdeal`,
    `not_tHalfSpace_xTop_primeSet_nat_sdiff_maximalIdeal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Order.XTop Set Topology TopologicalSpace

/-! ### 1. $T_{\frac{1}{4}}$ and $T_F$ Separation and Examples on $\mathbb{Z}$ and $\mathbb{N}$ -/

/-- Three-way characterization of $T_{\frac{1}{4}}$ separation on `Order.XTop X`. -/
theorem tQuarterSpace_xTop_tfae {L : Type*} [CompleteLattice L] (X : Set L) [IsXTop L X] :
    List.TFAE [TQuarterSpace (XTop X), Order.krullDim (XTop X) ≤ 1, TFSpace (XTop X)] := by
  tfae_have 1 ↔ 2 := by
    rw [TopologicalSpace.tQuarterSpace_iff, Order.krullDim_le_one_iff]
    refine forall_congr' fun x ↦ ?_
    rw [isClosed_singleton_iff_isMax, isKerneledPoint_iff_isMin, or_comm]
  tfae_have 1 ↔ 3 := tQuarterSpace_iff_tFSpace
  tfae_finish

/-- Any `X`-top lattice with `1 < Order.krullDim (Order.XTop X)` is $T_0$ and not
$T_{\frac{1}{4}}$. -/
theorem t0Space_and_not_tQuarterSpace_of_one_lt_krullDim {L : Type*} [CompleteLattice L]
    (X : Set L) [IsXTop L X] (hgt : 1 < Order.krullDim (XTop X)) :
    T0Space (XTop X) ∧ ¬ TQuarterSpace (XTop X) :=
  ⟨inferInstance, fun hq ↦ hgt.not_ge (((tQuarterSpace_xTop_tfae X).out 1 2 rfl rfl).mp hq)⟩

/-- For any commutative semiring `R`, `PrimeSpectrum R` is $T_{\frac{1}{4}}$ iff
`Ring.KrullDimLE 1 R`, iff `PrimeSpectrum R` is a $T_F$-space. -/
theorem tQuarterSpace_primeSpectrum_tfae (R : Type*) [CommSemiring R] :
    List.TFAE
      [TQuarterSpace (PrimeSpectrum R), Ring.KrullDimLE 1 R, TFSpace (PrimeSpectrum R)] := by
  let e := PrimeSpectrum.homeomorphXTop R
  have hX := tQuarterSpace_xTop_tfae (Ideal.primeSet R)
  tfae_have 1 ↔ 2 := by
    rw [e.tQuarterSpace_iff, hX.out 1 2 rfl rfl, ← ringKrullDim_eq_krullDim_xTop R,
      ← Nat.cast_one (R := WithBot ℕ∞), ← Ring.krullDimLE_iff]
  tfae_have 1 ↔ 3 := tQuarterSpace_iff_tFSpace
  tfae_finish

/-- For any commutative semiring `R`, `PrimeSpectrum R` is $T_{\frac{1}{4}}$ iff
`ringKrullDim R ≤ 1`. -/
theorem tQuarterSpace_primeSpectrum_iff_ringKrullDim_le_one (R : Type*) [CommSemiring R] :
    TQuarterSpace (PrimeSpectrum R) ↔ ringKrullDim R ≤ 1 := by
  simpa only [Nat.cast_one, Ring.krullDimLE_iff] using
    (tQuarterSpace_primeSpectrum_tfae R).out 1 2 rfl rfl

/-- `PrimeSpectrum ℤ` is $T_{\frac{1}{4}}$ and not $T_1$. -/
theorem tQuarterSpace_and_not_t1Space_primeSpectrum_int :
    TQuarterSpace (PrimeSpectrum ℤ) ∧ ¬ T1Space (PrimeSpectrum ℤ) := by
  refine ⟨((tQuarterSpace_primeSpectrum_tfae ℤ).out 2 1 rfl rfl).mp
    (IsPrincipalIdealRing.krullDimLE_one ℤ), fun ht1 ↦ ?_⟩
  have h0 : ringKrullDim ℤ ≤ 0 := by
    simpa only [Nat.cast_zero] using
      Ring.krullDimLE_iff.mp ((t1Space_primeSpectrum_iff_krullDimLE_zero ℤ).mp ht1)
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField] at h0
  exact absurd h0 (by decide)

/-- `MaximalSpectrum ℤ` is a $T_1$-space. -/
theorem t1Space_maximalSpectrum_int : T1Space (MaximalSpectrum ℤ) := inferInstance

/-- `MaximalSpectrum ℤ` is irreducible (hyperconnected). -/
theorem irreducibleSpace_maximalSpectrum_int : IrreducibleSpace (MaximalSpectrum ℤ) := by
  refine { toPreirreducibleSpace := PreirreducibleSpace.of_forall_nonempty_inter fun U V hUo hVo
      hUne hVne ↦ ?_, toNonempty := inferInstance }
  obtain ⟨U', hU'o, rfl⟩ :=
    MaximalSpectrum.isEmbedding_toPrimeSpectrum.isInducing.isOpen_iff.mp hUo
  obtain ⟨V', hV'o, rfl⟩ :=
    MaximalSpectrum.isEmbedding_toPrimeSpectrum.isInducing.isOpen_iff.mp hVo
  have hinter : (U' ∩ V').Nonempty := nonempty_preirreducible_inter hU'o hV'o
    ((hUne.image MaximalSpectrum.toPrimeSpectrum).mono (Set.image_preimage_subset _ _))
    ((hVne.image MaximalSpectrum.toPrimeSpectrum).mono (Set.image_preimage_subset _ _))
  obtain ⟨m, hm⟩ :=
    MaximalSpectrum.denseRange_toPrimeSpectrum.inter_open_nonempty
      (U' ∩ V') (hU'o.inter hV'o) hinter
  obtain ⟨y, rfl⟩ := hm.2
  exact ⟨y, hm.1⟩

/-- `MaximalSpectrum ℤ` is anti-$T_2$. -/
theorem antiT2Space_maximalSpectrum_int : AntiT2Space (MaximalSpectrum ℤ) :=
  have : IrreducibleSpace (MaximalSpectrum ℤ) := irreducibleSpace_maximalSpectrum_int
  antiT2Space_iff_nontrivial_and_irreducibleSpace.mpr ⟨inferInstance, inferInstance⟩

/-- `MaximalSpectrum ℤ` is not Hausdorff (`T2Space`). -/
theorem not_t2Space_maximalSpectrum_int : ¬ T2Space (MaximalSpectrum ℤ) :=
  antiT2Space_maximalSpectrum_int.not_t2Space

/-- `MaximalSpectrum ℤ` is not a spectral space. -/
theorem not_spectralSpace_maximalSpectrum_int : ¬ SpectralSpace (MaximalSpectrum ℤ) :=
  fun _ ↦ not_t2Space_maximalSpectrum_int SpectralSpace.t2Space_of_t1Space

/-- `PrimeSpectrum ℕ` is $T_0$ and not $T_{\frac{1}{4}}$ (since `ringKrullDim ℕ = 2`). -/
theorem t0Space_and_not_tQuarterSpace_primeSpectrum_nat :
    T0Space (PrimeSpectrum ℕ) ∧ ¬ TQuarterSpace (PrimeSpectrum ℕ) := by
  refine ⟨inferInstance, fun hq ↦ ?_⟩
  have hle := (tQuarterSpace_primeSpectrum_iff_ringKrullDim_le_one ℕ).mp hq
  rw [ringKrullDim_nat] at hle
  exact absurd hle (by decide)

/-- `Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}` is `X`-top in `Ideal ℕ`. -/
scoped instance isXTop_primeSet_nat_sdiff_maximalIdeal :
    IsXTop (Ideal ℕ) (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}) :=
  IsXTop.of_subset Set.sdiff_subset

/-- `Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥}` is `X`-top in `Ideal ℕ`. -/
scoped instance isXTop_primeSet_nat_sdiff_maximalIdeal_bot :
    IsXTop (Ideal ℕ) (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥}) :=
  IsXTop.of_subset Set.sdiff_subset

/-- For any prime `p : ℕ`, `(p) ≠ IsLocalRing.maximalIdeal ℕ`. -/
theorem span_prime_ne_maximalIdeal_nat {p : ℕ} (hp : p.Prime) :
    Ideal.span ({p} : Set ℕ) ≠ IsLocalRing.maximalIdeal ℕ := by
  intro heq
  have hmem : p + 1 ∈ IsLocalRing.maximalIdeal ℕ :=
    Nat.mem_maximalIdeal_iff.mpr (by have := hp.two_le; omega)
  rw [← heq, Ideal.mem_span_singleton] at hmem
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hmem)

private lemma span_prime_mem_sdiff_maximalIdeal_nat {p : ℕ} (hp : p.Prime) :
    Ideal.span ({p} : Set ℕ) ∈ Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ} :=
  ⟨(Ideal.span_singleton_prime hp.ne_zero).mpr (Nat.prime_iff.mp hp),
    span_prime_ne_maximalIdeal_nat hp⟩

private lemma bot_mem_sdiff_maximalIdeal_nat :
    (⊥ : Ideal ℕ) ∈ Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ} :=
  ⟨Ideal.isPrime_bot, fun h ↦ by
    have h2 : (2 : ℕ) ∈ (⊥ : Ideal ℕ) := h ▸ Nat.mem_maximalIdeal_iff.mpr (by decide)
    rw [Submodule.mem_bot] at h2; omega⟩

/-- `Order.XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})` has Krull dimension `1`. -/
theorem krullDim_xTop_primeSet_nat_sdiff_maximalIdeal :
    Order.krullDim (XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})) = 1 := by
  let Y : Set (Ideal ℕ) := Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}
  have hle : Order.krullDim (XTop Y) ≤ 1 := by
    rw [Order.krullDim_le_one_iff]
    intro x
    rcases Ideal.isPrime_nat_iff.mp x.mem.1 with hbot | hmax | ⟨p, hp, hspan⟩
    · left; intro y _; rw [XTop.le_iff, hbot]; exact bot_le
    · exact absurd hmax x.mem.2
    · right; intro y hxy
      rw [XTop.le_iff] at hxy ⊢
      rcases Ideal.isPrime_nat_iff.mp y.mem.1 with hybot | hymax | ⟨q, hq, hqspan⟩
      · have hp0 : p ∈ (⊥ : Ideal ℕ) := hybot ▸ hxy (hspan ▸ Ideal.subset_span rfl)
        rw [Submodule.mem_bot] at hp0; exact absurd hp0 hp.ne_zero
      · exact absurd hymax y.mem.2
      · rw [hspan, hqspan, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hxy
        rw [hspan, hqspan, (Nat.prime_dvd_prime_iff_eq hq hp).mp hxy]
  have hge : (1 : WithBot ℕ∞) ≤ Order.krullDim (XTop Y) := by
    rw [Order.one_le_krullDim_iff]
    refine ⟨⟨⊥, bot_mem_sdiff_maximalIdeal_nat⟩,
      ⟨Ideal.span {2}, span_prime_mem_sdiff_maximalIdeal_nat Nat.prime_two⟩, ?_⟩
    rw [XTop.lt_iff, bot_lt_iff_ne_bot]
    exact mt Ideal.span_singleton_eq_bot.mp two_ne_zero
  exact le_antisymm hle hge

/-- `Order.XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})` is $T_{\frac{1}{4}}$ and not
$T_1$. -/
theorem tQuarter_not_t1_xTop_primeSet_nat_sdiff_maximalIdeal :
    TQuarterSpace (XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})) ∧
      ¬ T1Space (XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})) := by
  let Y : Set (Ideal ℕ) := Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}
  refine ⟨((tQuarterSpace_xTop_tfae Y).out 2 1 rfl rfl).mp
    krullDim_xTop_primeSet_nat_sdiff_maximalIdeal.le, fun ht1 ↦ ?_⟩
  have h0 := (t1Space_iff_krullDim_nonpos Y).mp ht1
  rw [krullDim_xTop_primeSet_nat_sdiff_maximalIdeal] at h0
  exact absurd h0 (by decide)

/-- `Order.XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥})` has Krull dimension `0`. -/
theorem krullDim_xTop_primeSet_nat_sdiff_maximalIdeal_bot :
    Order.krullDim (XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥})) = 0 := by
  let Z : Set (Ideal ℕ) := Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥}
  have h2 : Ideal.span ({2} : Set ℕ) ∈ Z := by
    refine ⟨(Ideal.span_singleton_prime two_ne_zero).mpr (Nat.prime_iff.mp Nat.prime_two), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨span_prime_ne_maximalIdeal_nat Nat.prime_two,
      mt Ideal.span_singleton_eq_bot.mp two_ne_zero⟩
  have : Nonempty (XTop Z) := ⟨⟨Ideal.span {2}, h2⟩⟩
  refine le_antisymm ?_ Order.krullDim_nonneg
  rw [Order.krullDim_nonpos_iff_forall_isMax]
  intro x y hxy
  have hxne : x.val ≠ IsLocalRing.maximalIdeal ℕ ∧ x.val ≠ ⊥ := by simpa [Z] using x.mem.2
  have hyne : y.val ≠ IsLocalRing.maximalIdeal ℕ ∧ y.val ≠ ⊥ := by simpa [Z] using y.mem.2
  rcases Ideal.isPrime_nat_iff.mp x.mem.1 with h | h | ⟨p, hp, hspan⟩
  · exact absurd h hxne.2
  · exact absurd h hxne.1
  · rcases Ideal.isPrime_nat_iff.mp y.mem.1 with hy | hy | ⟨q, hq, hqspan⟩
    · exact absurd hy hyne.2
    · exact absurd hy hyne.1
    · rw [XTop.le_iff] at hxy ⊢
      rw [hspan, hqspan, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hxy
      rw [hspan, hqspan, (Nat.prime_dvd_prime_iff_eq hq hp).mp hxy]

/-- `Order.XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥})` is a $T_1$-space. -/
theorem t1Space_xTop_primeSet_nat_sdiff_maximalIdeal_bot :
    T1Space (XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ, ⊥})) :=
  (t1Space_iff_krullDim_nonpos _).mpr krullDim_xTop_primeSet_nat_sdiff_maximalIdeal_bot.le

/-! ### 2. $ES$-Lattices, $ES$-Semirings, and $T_{\frac{1}{2}}$ Separation -/

section ESProperty

variable {L : Type*} [CompleteLattice L]

/-- A subset `X : Set L` is an *$ES$-set* if every minimal non-maximal element of `X` is
completely strongly `X`-irreducible. -/
def IsES (X : Set L) : Prop :=
  ∀ m ∈ minElems X \ maxElems X, IsCompletelyStronglyIrredIn X m

theorem isES_def (X : Set L) :
    IsES X = ∀ m ∈ minElems X \ maxElems X, IsCompletelyStronglyIrredIn X m := by rfl

@[simp, grind =] theorem isES_iff {X : Set L} :
    IsES X ↔ ∀ m ∈ minElems X \ maxElems X, IsCompletelyStronglyIrredIn X m := by rfl

/-- For `m ∈ Order.minElems X`, `m` is completely strongly `X`-irreducible iff
`¬ sInf (X \ {m}) ≤ m`. -/
theorem isCompletelyStronglyIrredIn_iff_not_sInf_sdiff_le {X : Set L} {m : L}
    (hm : m ∈ minElems X) :
    IsCompletelyStronglyIrredIn X m ↔ ¬ sInf (X \ {m}) ≤ m := by
  refine ⟨fun hcsi hle ↦ ?_, fun hnot A hAX hle ↦ ?_⟩
  · obtain ⟨a, ha, ham⟩ := hcsi (X \ {m}) Set.sdiff_subset hle
    exact ha.2 ((mem_minElems_iff.mp hm).2 a ha.1 ham)
  · by_cases hmA : m ∈ A
    · exact ⟨m, hmA, le_rfl⟩
    · have hsub : A ⊆ X \ {m} := fun a ha ↦ ⟨hAX ha, fun h ↦ hmA (h ▸ ha)⟩
      exact False.elim (hnot ((sInf_le_sInf hsub).trans hle))

/-- `IsES X` holds iff no `m ∈ Order.minElems X \ Order.maxElems X` lies above `sInf (X \ {m})`. -/
theorem isES_iff_forall_not_sInf_sdiff_le {X : Set L} :
    IsES X ↔ ∀ m ∈ minElems X \ maxElems X, ¬ sInf (X \ {m}) ≤ m :=
  (isES_iff).trans (forall₂_congr fun _ hm ↦ isCompletelyStronglyIrredIn_iff_not_sInf_sdiff_le hm.1)

/-- Every finite `X`-top subset satisfies `IsES`. -/
theorem isES_of_finite {X : Set L} [IsXTop L X] (hfin : X.Finite) : IsES X :=
  isES_iff.mpr fun _ hm ↦
    IsXTop.isCompletelyStronglyIrredIn_self_of_finite hfin (mem_minElems_iff.mp hm.1).1

end ESProperty

/-- A commutative semiring `R` is an *$ES$-semiring* if `Ideal.primeSet R` satisfies `IsES`. -/
def IsESSemiring (R : Type*) [CommSemiring R] : Prop := IsES (Ideal.primeSet R)

theorem isESSemiring_def (R : Type*) [CommSemiring R] :
    IsESSemiring R = IsES (Ideal.primeSet R) := by rfl

@[simp, grind =] theorem isESSemiring_iff {R : Type*} [CommSemiring R] :
    IsESSemiring R ↔ IsES (Ideal.primeSet R) := by rfl

/-- `IsESSemiring R` holds iff no non-maximal minimal prime ideal `P` contains
`sInf (Ideal.primeSet R \ {P})`. -/
theorem isESSemiring_iff_forall_not_sInf_sdiff_le {R : Type*} [CommSemiring R] :
    IsESSemiring R ↔
      ∀ P ∈ minimalPrimes R \ {M : Ideal R | M.IsMaximal}, ¬ sInf (Ideal.primeSet R \ {P}) ≤ P := by
  rw [isESSemiring_iff, isES_iff_forall_not_sInf_sdiff_le, minElems_primeSet, maxElems_primeSet]

section THalfTheorems

variable {L : Type*} [CompleteLattice L]

/-- **Four-way characterization of $T_{\frac{1}{2}}$ separation on $X$-top lattices**. -/
theorem tHalfSpace_xTop_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [THalfSpace (XTop X),
      ∀ x ∈ X, x ∈ maxElems X ∨ (x ∈ minElems X ∧ IsCompletelyStronglyIrredIn X x),
      Order.krullDim (XTop X) ≤ 1 ∧ IsES X,
      TQuarterSpace (XTop X) ∧ IsES X] := by
  tfae_have 1 ↔ 2 := by
    rw [TopologicalSpace.tHalfSpace_iff]
    refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
    · rcases h ⟨x, hx⟩ with hcl | hiso
      · exact Or.inl (isClosed_singleton_iff_mem_maxElems.mp hcl)
      · exact Or.inr (isIsolatedPoint_iff.mp hiso)
    · rcases h x.val x.mem with hmax | hmin
      · exact Or.inl (isClosed_singleton_iff_mem_maxElems.mpr hmax)
      · exact Or.inr (isIsolatedPoint_iff.mpr hmin)
  tfae_have 2 ↔ 3 := by
    rw [Order.krullDim_le_one_iff, isES_iff]
    refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun m hm ↦ ?_⟩, fun ⟨hk, hes⟩ x hx ↦ ?_⟩
    · rcases h x.val x.mem with hmax | hmin
      · exact Or.inr (isMax_iff_val_mem_maxElems.mpr hmax)
      · exact Or.inl (isMin_iff_val_mem_minElems.mpr hmin.1)
    · exact ((h m (mem_minElems_iff.mp hm.1).1).resolve_left hm.2).2
    · rcases hk ⟨x, hx⟩ with hmin | hmax
      · by_cases hxMax : x ∈ maxElems X
        · exact Or.inl hxMax
        · exact Or.inr ⟨isMin_iff_val_mem_minElems.mp hmin,
            hes x ⟨isMin_iff_val_mem_minElems.mp hmin, hxMax⟩⟩
      · exact Or.inl (isMax_iff_val_mem_maxElems.mp hmax)
  tfae_have 3 ↔ 4 := and_congr_left' ((tQuarterSpace_xTop_tfae X).out 2 1 rfl rfl)
  tfae_finish

/-- Set-equality characterization of `THalfSpace (Order.XTop X)` on `Set.univ`. -/
theorem tHalfSpace_xTop_iff_univ_eq (X : Set L) [IsXTop L X] :
    THalfSpace (XTop X) ↔
      (Set.univ : Set (XTop X)) = {x : XTop X | x.val ∈ maxElems X} ∪
        {x : XTop X | x.val ∈ minElems X ∧ IsCompletelyStronglyIrredIn X x.val} := by
  rw [TopologicalSpace.tHalfSpace_iff_univ_eq, closedPoints_eq_maxElems, isolatedPoints_eq]

/-- Set-equality characterization of `THalfSpace (Order.XTop X)` directly on `X : Set L`. -/
theorem tHalfSpace_xTop_iff_eq_union (X : Set L) [IsXTop L X] :
    THalfSpace (XTop X) ↔
      X = maxElems X ∪ (minElems X ∩ {x : L | IsCompletelyStronglyIrredIn X x}) := by
  rw [(tHalfSpace_xTop_tfae X).out 1 2 rfl rfl, Set.ext_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ h x hx, ?_⟩, fun h x hx ↦ (h x).mp hx⟩
  rintro (hmax | ⟨hmin, _⟩)
  · exact Order.maxElems_subset X hmax
  · exact Order.minElems_subset X hmin

/-- Under `IsES X`, `THalfSpace (Order.XTop X)`, `Order.krullDim (Order.XTop X) ≤ 1`,
`TQuarterSpace (Order.XTop X)`, and `TFSpace (Order.XTop X)` are equivalent. -/
theorem tHalfSpace_xTop_tfae_of_isES (X : Set L) [IsXTop L X] (hes : IsES X) :
    List.TFAE [THalfSpace (XTop X), Order.krullDim (XTop X) ≤ 1,
      TQuarterSpace (XTop X), TFSpace (XTop X)] := by
  have hhalf := tHalfSpace_xTop_tfae X
  have hq := tQuarterSpace_xTop_tfae X
  tfae_have 1 ↔ 2 := (hhalf.out 1 3 rfl rfl).trans (and_iff_left hes)
  tfae_have 2 ↔ 3 := hq.out 2 1 rfl rfl
  tfae_have 3 ↔ 4 := hq.out 1 3 rfl rfl
  tfae_finish

/-- When `X` is finite, `THalfSpace (Order.XTop X)`, `Order.krullDim (Order.XTop X) ≤ 1`,
`TQuarterSpace (Order.XTop X)`, and `TFSpace (Order.XTop X)` are equivalent. -/
theorem tHalfSpace_xTop_tfae_of_finite (X : Set L) [IsXTop L X] (hfin : X.Finite) :
    List.TFAE [THalfSpace (XTop X), Order.krullDim (XTop X) ≤ 1,
      TQuarterSpace (XTop X), TFSpace (XTop X)] :=
  tHalfSpace_xTop_tfae_of_isES X (isES_of_finite hfin)

end THalfTheorems

/-- A commutative semiring `R` has a $T_{\frac{1}{2}}$ prime spectrum iff `R` is an
$ES$-semiring and `Ring.KrullDimLE 1 R`. -/
theorem tHalfSpace_primeSpectrum_iff (R : Type*) [CommSemiring R] :
    THalfSpace (PrimeSpectrum R) ↔ IsESSemiring R ∧ Ring.KrullDimLE 1 R := by
  let e := PrimeSpectrum.homeomorphXTop R
  rw [e.tHalfSpace_iff, (tHalfSpace_xTop_tfae (Ideal.primeSet R)).out 1 3 rfl rfl, and_comm,
    isESSemiring_iff, ← ringKrullDim_eq_krullDim_xTop R,
    ← Nat.cast_one (R := WithBot ℕ∞), ← Ring.krullDimLE_iff]

/-- `ℤ` is not an $ES$-semiring (`⊥` equals the intersection of all nonzero prime ideals). -/
theorem not_isESSemiring_int : ¬ IsESSemiring ℤ := by
  rw [isESSemiring_iff_forall_not_sInf_sdiff_le]
  intro h
  have hbot : (⊥ : Ideal ℤ) ∈ minimalPrimes ℤ :=
    IsDomain.minimalPrimes_eq_singleton_bot ℤ ▸ Set.mem_singleton ⊥
  have hnotmax : ¬ (⊥ : Ideal ℤ).IsMaximal := fun hmax ↦ by
    have h2prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    have h2ne : Ideal.span {(2 : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by decide)
    exact h2ne (hmax.eq_of_le h2prime.ne_top bot_le).symm
  refine h ⊥ ⟨hbot, hnotmax⟩ (fun n hn ↦ ?_)
  rw [Submodule.mem_bot]
  by_contra hn0
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hp_ne : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hp.ne_zero)
  have hmem : n ∈ Ideal.span {(p : ℤ)} := (Ideal.mem_sInf.mp hn) ⟨hp_prime, hp_ne⟩
  rw [Ideal.mem_span_singleton, Int.ofNat_dvd_left] at hmem
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hmem) (by omega)

/-- `PrimeSpectrum ℤ` is not a $T_{\frac{1}{2}}$-space. -/
theorem not_tHalfSpace_primeSpectrum_int : ¬ THalfSpace (PrimeSpectrum ℤ) :=
  fun h ↦ not_isESSemiring_int ((tHalfSpace_primeSpectrum_iff ℤ).mp h).1

/-- `Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}` does not satisfy `IsES`. -/
theorem not_isES_primeSet_nat_sdiff_maximalIdeal :
    ¬ IsES (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}) := by
  let Y : Set (Ideal ℕ) := Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ}
  rw [isES_iff_forall_not_sInf_sdiff_le]
  intro h
  have hbot_min : (⊥ : Ideal ℕ) ∈ minElems Y :=
    mem_minElems_iff.mpr ⟨bot_mem_sdiff_maximalIdeal_nat, fun _ _ hx ↦ bot_unique hx⟩
  have hbot_not_max : (⊥ : Ideal ℕ) ∉ maxElems Y := fun hmax ↦
    mt Ideal.span_singleton_eq_bot.mp two_ne_zero
      ((mem_maxElems_iff.mp hmax).2 _ (span_prime_mem_sdiff_maximalIdeal_nat Nat.prime_two) bot_le)
  refine h ⊥ ⟨hbot_min, hbot_not_max⟩ (fun n hn ↦ ?_)
  rw [Submodule.mem_bot]
  by_contra hn0
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have hpY := span_prime_mem_sdiff_maximalIdeal_nat hp
  have hp_ne : Ideal.span ({p} : Set ℕ) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp.ne_zero
  have hmem : n ∈ Ideal.span ({p} : Set ℕ) := (Ideal.mem_sInf.mp hn) ⟨hpY, hp_ne⟩
  rw [Ideal.mem_span_singleton] at hmem
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hmem) (by omega)

/-- `Order.XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})` is not a
$T_{\frac{1}{2}}$-space. -/
theorem not_tHalfSpace_xTop_primeSet_nat_sdiff_maximalIdeal :
    ¬ THalfSpace (XTop (Ideal.primeSet ℕ \ {IsLocalRing.maximalIdeal ℕ})) :=
  fun h ↦ not_isES_primeSet_nat_sdiff_maximalIdeal
    (((tHalfSpace_xTop_tfae _).out 1 3 rfl rfl).mp h).2

end Papers.arxiv_2510_22355

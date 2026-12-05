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

public import Mathlib.Data.Finsupp.Lex
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2510_22355.QuarterApplications
public import TauCeti.RingTheory.HahnSeries.Valuation

/-!
# Valuation Rings, Discrete Valuation Rings, and $ES$ Independence

This module formalizes the valuation-ring and discrete-valuation-ring examples establishing the
independence of the $ES$ condition and $\mathrm{ringKrullDim}(R) \le 1$ in Section 3 of
J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`,
under standard Lean axioms:

1. **General `ValuationRing` theory & sharp `IsESSemiring` equivalence**: total order on ideals and
   primes, `minimalPrimes D = {⊥}`, `isESSemiring_of_isDomain_iff`, `valuationRing_isPrime_sInf`,
   `valuationRing_isESSemiring_iff`, `valuationRing_finite_primeSpectrum_iff_ringKrullDim_ne_top`,
   `IsESSemiring D` when `ringKrullDim D ≠ ⊤`, and $T_{\frac{1}{2}}$ vs. Krull dimension.
2. **Concrete Hahn-series valuation rings**: `RankTwoValuationRing` (`ringKrullDim = 2`,
   `IsESSemiring`, not $T_{\frac{1}{2}}$) and `InfRankNonESValuationRing` (`ringKrullDim = ⊤`,
   `sInf (Ideal.primeSet \ {⊥}) = ⊥`, `¬ IsESSemiring`).
3. **Discrete valuation rings & `PowerSeries F` (`F⟦X⟧`)**: `ValuationRing D`, `¬ IsField D`,
   `IsESSemiring D`, two-point spectrum, exact Zariski open sets, and $T_{\frac{1}{2}}$ without
   $T_{\frac{3}{4}}$, instantiated on `PowerSeries F` over any field `F`.

## Main declarations

- `Papers.«arxiv-2510.22355».valuationRing_isESSemiring_iff`,
  `Papers.«arxiv-2510.22355».valuationRing_isESSemiring_of_ringKrullDim_ne_top`,
  `Papers.«arxiv-2510.22355».valuationRing_tHalfSpace_primeSpectrum_iff_of_ringKrullDim_ne_top`.
- `Papers.«arxiv-2510.22355».RankTwoValuationRing`,
  `Papers.«arxiv-2510.22355».rankTwoValuationRing_valuationRing_dim_two_isES_not_tHalf`,
  `Papers.«arxiv-2510.22355».InfRankNonESValuationRing`,
  `Papers.«arxiv-2510.22355».infRankNonESValuationRing_counterexample`.
- `Papers.«arxiv-2510.22355».dvr_isOpen_primeSpectrum_iff`,
  `Papers.«arxiv-2510.22355».powerSeries_tHalfSpace_and_not_tThreeQuarterSpace`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3):
  - Example 3.13 (`\label{valuation}`, lines 1922--1931): `valuationRing_ideal_total`,
    `valuationRing_primeSpectrum_isTotal`, `isESSemiring_of_isDomain_iff`,
    `valuationRing_isPrime_sInf`, `valuationRing_isESSemiring_iff`,
    `valuationRing_finite_primeSpectrum_iff_ringKrullDim_ne_top`,
    `isESSemiring_of_finite_primeSpectrum`, `valuationRing_isESSemiring_of_ringKrullDim_ne_top`,
    `tHalfSpace_primeSpectrum_iff_of_isESSemiring`,
    `valuationRing_tHalfSpace_primeSpectrum_iff_of_ringKrullDim_ne_top`,
    `not_tHalfSpace_primeSpectrum_of_two_le_ringKrullDim`,
    `valuationRing_isESSemiring_and_not_tHalfSpace_of_two_le_ne_top`, `RankTwoValuationRing`,
    `rankTwoValuationRing_valuationRing_dim_two_isES_not_tHalf`, `InfRankNonESValuationRing`,
    `infRankNonESValuationRing_counterexample`.
  - Example 3.14 (`\label{DVR-valuation}`, lines 1933--1946): `dvr_valuationRing`,
    `dvr_not_isField`,
    `dvr_isESSemiring`, `dvr_primeSpectrum_eq_pair`, `dvr_card_primeSpectrum`,
    `dvr_isClosed_closedPoint_and_isolated_bot`, `dvr_isOpen_primeSpectrum_iff`,
    `dvr_tHalfSpace_and_not_tThreeQuarterSpace`, `powerSeries_isDiscreteValuationRing`,
    `powerSeries_isESSemiring`, `powerSeries_primeSpectrum_eq_pair`,
    `powerSeries_card_primeSpectrum`, `powerSeries_isOpen_primeSpectrum_iff`,
    `powerSeries_tHalfSpace_and_not_tThreeQuarterSpace`.
## Formalization notes
- In `arXiv:2510.22355v1` (Section 3, Example 3.13 `\label{valuation}`, lines 1927--1928), for an
  arbitrary valuation ring $D$ the text states $\mathrm{Min}(D) = \{0\}$ and
  $\bigcap_{P \in \mathrm{Spec}(D) \setminus \{0\}} P \nsubseteqq 0$, concluding every valuation
  ring is $ES$. In fact `IsESSemiring D` holds iff `IsField D` or `D` has a smallest nonzero prime
  (`valuationRing_isESSemiring_iff`), which holds when `ringKrullDim D ≠ ⊤`
  (`valuationRing_isESSemiring_of_ringKrullDim_ne_top`, including `RankTwoValuationRing`), whereas
  `¬ IsESSemiring InfRankNonESValuationRing` (`infRankNonESValuationRing_counterexample`).
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Order.XTop Set Topology TopologicalSpace

/-! ### 1. General `ValuationRing` Theory and Sharp `IsESSemiring` Characterization -/

/-- The ideals of any valuation ring `D` are totally ordered under inclusion. -/
theorem valuationRing_ideal_total (D : Type*) [CommRing D] [IsDomain D] [ValuationRing D]
    (I J : Ideal D) : I ≤ J ∨ J ≤ I :=
  (ValuationRing.iff_ideal_total.mp ‹ValuationRing D›).total I J

/-- The prime spectrum of any valuation ring `D` is totally ordered under inclusion. -/
theorem valuationRing_primeSpectrum_isTotal (D : Type*) [CommRing D] [IsDomain D]
    [ValuationRing D] : Std.Total (α := PrimeSpectrum D) (· ≤ ·) :=
  ⟨fun P Q ↦ valuationRing_ideal_total D P.asIdeal Q.asIdeal⟩

/-- An integral domain `D` is an $ES$-semiring iff `sInf (Ideal.primeSet D \ {⊥}) ≠ ⊥`. -/
theorem isESSemiring_of_isDomain_iff (D : Type*) [CommRing D] [IsDomain D] :
    IsESSemiring D ↔ sInf (Ideal.primeSet D \ {⊥}) ≠ ⊥ := by
  rw [isESSemiring_iff_forall_not_sInf_sdiff_le, IsDomain.minimalPrimes_eq_singleton_bot D]
  refine ⟨fun h ↦ ?_, fun hne P hP hle ↦ ?_⟩
  · by_cases hmax : (⊥ : Ideal D).IsMaximal
    · have hemp : Ideal.primeSet D \ {⊥} = ∅ := Set.ext fun Q ↦ by
        simp only [Set.mem_sdiff, Ideal.mem_primeSet_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hQ ↦ (hmax.eq_of_le hQ.ne_top bot_le).symm
      rw [hemp, sInf_empty]; exact top_ne_bot
    · exact fun hbot ↦ h ⊥ ⟨Set.mem_singleton ⊥, hmax⟩ (le_of_eq hbot)
  · rw [Set.mem_singleton_iff.mp hP.1] at hle; exact hne (le_bot_iff.mp hle)

/-- In a valuation ring `D`, the infimum of any nonempty family of prime ideals is prime. -/
theorem valuationRing_isPrime_sInf {D : Type*} [CommRing D] [IsDomain D] [ValuationRing D]
    {𝒮 : Set (Ideal D)} (hne : 𝒮.Nonempty) (hprime : 𝒮 ⊆ Ideal.primeSet D) :
    (sInf 𝒮).IsPrime := by
  refine ⟨fun htop ↦ let ⟨P, hP⟩ := hne; (hprime hP).ne_top (top_le_iff.mp (htop ▸ sInf_le hP)),
    fun {a b} hab ↦ ?_⟩
  by_contra! hnot
  obtain ⟨P₁, hP₁, ha⟩ : ∃ P₁ ∈ 𝒮, a ∉ P₁ := by simpa [Ideal.mem_sInf] using hnot.1
  obtain ⟨P₂, hP₂, hb⟩ : ∃ P₂ ∈ 𝒮, b ∉ P₂ := by simpa [Ideal.mem_sInf] using hnot.2
  rcases valuationRing_ideal_total D P₁ P₂ with h12 | h21
  · exact ((hprime hP₁).mem_or_mem (Ideal.mem_sInf.mp hab hP₁)).elim ha fun h ↦ hb (h12 h)
  · exact ((hprime hP₂).mem_or_mem (Ideal.mem_sInf.mp hab hP₂)).elim (fun h ↦ ha (h21 h)) hb

/-- **Sharp $ES$ characterization for valuation rings**: `IsESSemiring D` holds iff either
`IsField D` or `D` has a smallest nonzero prime ideal. -/
theorem valuationRing_isESSemiring_iff (D : Type*) [CommRing D] [IsDomain D] [ValuationRing D] :
    IsESSemiring D ↔ IsField D ∨
      ∃ P : Ideal D, P.IsPrime ∧ P ≠ ⊥ ∧ ∀ Q : Ideal D, Q.IsPrime → Q ≠ ⊥ → P ≤ Q := by
  rw [isESSemiring_of_isDomain_iff]; refine ⟨fun hne ↦ ?_, ?_⟩
  · by_cases hemp : (Ideal.primeSet D \ {⊥}).Nonempty
    · exact Or.inr ⟨sInf (Ideal.primeSet D \ {⊥}),
        valuationRing_isPrime_sInf hemp Set.sdiff_subset, hne, fun Q hQ hQne ↦ sInf_le ⟨hQ, hQne⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine Or.inl (IsLocalRing.isField_iff_maximalIdeal_eq.mpr (by_contra fun hmne ↦ ?_))
      have hmem : IsLocalRing.maximalIdeal D ∈ Ideal.primeSet D \ {⊥} :=
        ⟨(IsLocalRing.maximalIdeal.isMaximal D).isPrime, hmne⟩
      rw [hemp] at hmem; exact hmem
  · rintro (hf | ⟨P, _, hPne, hPle⟩)
    · have hmax_bot := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
      have hemp : Ideal.primeSet D \ {⊥} = ∅ := Set.ext fun Q ↦ by
        simp only [Set.mem_sdiff, Ideal.mem_primeSet_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hQ ↦ le_bot_iff.mp (hmax_bot ▸ IsLocalRing.le_maximalIdeal hQ.ne_top)
      rw [hemp, sInf_empty]; exact top_ne_bot
    · exact fun hbot ↦ hPne (le_bot_iff.mp (hbot ▸ le_sInf fun Q hQ ↦ hPle Q hQ.1 hQ.2))

/-- For a valuation ring `D`, `PrimeSpectrum D` is finite if and only if `ringKrullDim D ≠ ⊤`. -/
theorem valuationRing_finite_primeSpectrum_iff_ringKrullDim_ne_top (D : Type*) [CommRing D]
    [IsDomain D] [ValuationRing D] : Finite (PrimeSpectrum D) ↔ ringKrullDim D ≠ ⊤ := by
  refine ⟨fun hfin ↦ ?_, fun hne ↦ ?_⟩
  · have := Fintype.ofFinite (PrimeSpectrum D)
    have hle : ringKrullDim D ≤ ((Fintype.card (PrimeSpectrum D) : ℕ∞) : WithBot ℕ∞) := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun s ↦ ?_)
      have hcard := Fintype.card_le_of_injective s.toFun s.strictMono.injective
      rw [Fintype.card_fin] at hcard; exact ENat.natCast_le_natCast.mpr (by omega)
    exact fun htop ↦ ENat.natCast_ne_top _ (WithBot.coe_eq_top.mp (top_le_iff.mp (htop ▸ hle)))
  · by_contra hinf; rw [not_finite_iff_infinite] at hinf
    have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim D := Order.krullDim_nonneg
    cases hp : ringKrullDim D using WithBot.recBotCoe with
    | bot => exact WithBot.coe_ne_bot (le_bot_iff.mp (hp ▸ hnonneg))
    | coe d =>
      rcases d with _ | n
      · exact hne hp
      · classical
        let lin : LinearOrder (PrimeSpectrum D) :=
          { (inferInstance : PartialOrder (PrimeSpectrum D)) with
            le_total := (valuationRing_primeSpectrum_isTotal D).total
            toDecidableLE := Classical.decRel _ }
        obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (PrimeSpectrum D) (n + 2)
        let emb : Fin (n + 2) ↪o PrimeSpectrum D := @Finset.orderEmbOfFin _ lin S (n + 2) hS
        let ser : LTSeries (PrimeSpectrum D) :=
          ⟨n + 1, emb, fun _ ↦ emb.strictMono Fin.castSucc_lt_succ⟩
        have hlen : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim D := by
          simpa [ringKrullDim, ser] using Order.LTSeries.length_le_krullDim ser
        have := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp (hp ▸ hlen)); omega

/-- Every commutative semiring `R` with finite prime spectrum is an $ES$-semiring. -/
theorem isESSemiring_of_finite_primeSpectrum (R : Type*) [CommSemiring R]
    [Finite (PrimeSpectrum R)] : IsESSemiring R :=
  have hfinXTop : Finite (XTop (Ideal.primeSet R)) :=
    (PrimeSpectrum.orderIsoXTop R).toEquiv.finite_iff.mp inferInstance
  isESSemiring_iff.mpr (isES_of_finite
    (Set.finite_coe_iff.mp ((orderIsoSubtype _).toEquiv.finite_iff.mp hfinXTop)))

/-- Every valuation ring `D` of finite Krull dimension (`ringKrullDim D ≠ ⊤`) is $ES$. -/
theorem valuationRing_isESSemiring_of_ringKrullDim_ne_top (D : Type*) [CommRing D] [IsDomain D]
    [ValuationRing D] (hdim : ringKrullDim D ≠ ⊤) : IsESSemiring D :=
  have := (valuationRing_finite_primeSpectrum_iff_ringKrullDim_ne_top D).mpr hdim
  isESSemiring_of_finite_primeSpectrum D

/-- For any $ES$-semiring `R`, `THalfSpace (PrimeSpectrum R) ↔ Ring.KrullDimLE 1 R`. -/
theorem tHalfSpace_primeSpectrum_iff_of_isESSemiring (R : Type*) [CommSemiring R]
    (hes : IsESSemiring R) : THalfSpace (PrimeSpectrum R) ↔ Ring.KrullDimLE 1 R := by
  rw [tHalfSpace_primeSpectrum_iff, and_iff_right hes]

/-- For a valuation ring `D` of finite Krull dimension (`ringKrullDim D ≠ ⊤`),
`THalfSpace (PrimeSpectrum D) ↔ Ring.KrullDimLE 1 D`. -/
theorem valuationRing_tHalfSpace_primeSpectrum_iff_of_ringKrullDim_ne_top (D : Type*) [CommRing D]
    [IsDomain D] [ValuationRing D] (hdim : ringKrullDim D ≠ ⊤) :
    THalfSpace (PrimeSpectrum D) ↔ Ring.KrullDimLE 1 D :=
  tHalfSpace_primeSpectrum_iff_of_isESSemiring D
    (valuationRing_isESSemiring_of_ringKrullDim_ne_top D hdim)

/-- No commutative semiring `R` with `2 ≤ ringKrullDim R` has a $T_{\frac{1}{2}}$ prime spectrum. -/
theorem not_tHalfSpace_primeSpectrum_of_two_le_ringKrullDim (R : Type*) [CommSemiring R]
    (hdim : 2 ≤ ringKrullDim R) : ¬ THalfSpace (PrimeSpectrum R) := fun hhalf ↦
  have hle1 : ringKrullDim R ≤ 1 := by
    simpa [Ring.krullDimLE_iff] using ((tHalfSpace_primeSpectrum_iff R).mp hhalf).2
  absurd (hdim.trans hle1) (by decide)

/-- Every valuation ring `D` with `2 ≤ ringKrullDim D` and `ringKrullDim D ≠ ⊤` is $ES$ and not
$T_{\frac{1}{2}}$ on `PrimeSpectrum D`. -/
theorem valuationRing_isESSemiring_and_not_tHalfSpace_of_two_le_ne_top (D : Type*) [CommRing D]
    [IsDomain D] [ValuationRing D] (hdim : 2 ≤ ringKrullDim D) (hne : ringKrullDim D ≠ ⊤) :
    IsESSemiring D ∧ ¬ THalfSpace (PrimeSpectrum D) :=
  ⟨valuationRing_isESSemiring_of_ringKrullDim_ne_top D hne,
    not_tHalfSpace_primeSpectrum_of_two_le_ringKrullDim D hdim⟩

/-! ### 2. Hahn-Series Valuation Rings: Convex-Support Prime Ideals and Concrete Witnesses -/

section HahnValuationHelpers

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

omit [IsOrderedAddMonoid Γ] in
private lemma order_mem_support_of_ne_zero {x : HahnSeries Γ K} (hx : x ≠ 0) :
    x.order ∈ x.support :=
  (HahnSeries.mem_support x x.order).mpr (mt HahnSeries.coeff_order_eq_zero.mp hx)

private lemma mem_hahnInteger_iff_orderTop {x : HahnSeries Γ K} :
    x ∈ (HahnSeries.valuation Γ K).integer ↔ 0 ≤ x.orderTop := by
  rw [Valuation.mem_integer_iff, show (1 : WithZero (Multiplicative Γ)) = WithZero.exp (-(0 : Γ))
    by simp, HahnSeries.valuation_le_exp_neg_iff, WithTop.coe_zero]

private lemma mem_hahnInteger_iff_support {x : HahnSeries Γ K} :
    x ∈ (HahnSeries.valuation Γ K).integer ↔ ∀ g ∈ x.support, 0 ≤ g := by
  rw [mem_hahnInteger_iff_orderTop]
  refine ⟨fun hx g hg ↦ WithTop.coe_le_coe.mp (hx.trans
    (HahnSeries.orderTop_le_of_coeff_ne_zero ((HahnSeries.mem_support x g).mp hg))), fun hall ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · exact HahnSeries.zero_le_orderTop_iff.mpr (hall x.order (order_mem_support_of_ne_zero hx0))

private noncomputable def monomialNonneg {g : Γ} (hg : 0 ≤ g) :
    (HahnSeries.valuation Γ K).integer :=
  ⟨HahnSeries.single g 1, mem_hahnInteger_iff_orderTop.mpr
    ((WithTop.coe_le_coe.mpr hg).trans HahnSeries.orderTop_single_le)⟩
private lemma coe_monomialNonneg {g : Γ} (hg : 0 ≤ g) :
    ((monomialNonneg (K := K) hg : (HahnSeries.valuation Γ K).integer) : HahnSeries Γ K) =
      HahnSeries.single g (1 : K) := rfl
private lemma monomialNonneg_ne_zero {g : Γ} (hg : 0 ≤ g) :
    monomialNonneg (K := K) hg ≠ 0 := fun h ↦ by
  have hval : ((monomialNonneg (K := K) hg : (HahnSeries.valuation Γ K).integer) :
      HahnSeries Γ K) = 0 := congrArg Subtype.val h
  exact HahnSeries.single_ne_zero (a := g) (one_ne_zero : (1 : K) ≠ 0)
    (coe_monomialNonneg (K := K) hg ▸ hval)
private lemma monomialNonneg_mul {g₁ g₂ : Γ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    monomialNonneg (K := K) hg₁ * monomialNonneg (K := K) hg₂ =
      monomialNonneg (add_nonneg hg₁ hg₂) := Subtype.ext (by simp [monomialNonneg])
private lemma monomialNonneg_pow {g : Γ} (hg : 0 ≤ g) (n : ℕ) :
    monomialNonneg (K := K) hg ^ n = monomialNonneg (nsmul_nonneg hg n) := by
  induction n with
  | zero => exact Subtype.ext (by simp [monomialNonneg, HahnSeries.single_zero_one])
  | succ k ih =>
    rw [pow_succ, ih, monomialNonneg_mul]
    exact Subtype.ext (by simp [monomialNonneg, succ_nsmul])
private lemma monomialNonneg_dvd_of_le {g₁ g₂ : Γ} (hg₁ : 0 ≤ g₁) (hle : g₁ ≤ g₂) :
    monomialNonneg (K := K) hg₁ ∣ monomialNonneg (K := K) (hg₁.trans hle) :=
  ⟨monomialNonneg (sub_nonneg.mpr hle),
    by rw [monomialNonneg_mul]; exact Subtype.ext (by simp [monomialNonneg])⟩
private lemma monomialNonneg_notMem_prime_of_eq_zero
    {P : Ideal (HahnSeries.valuation Γ K).integer} (hP : P.IsPrime) {g : Γ} (hg : 0 ≤ g)
    (h0 : g = 0) : monomialNonneg (K := K) hg ∉ P := by
  have hm1 : monomialNonneg (K := K) hg = 1 :=
    Subtype.ext (by simp [monomialNonneg, h0, HahnSeries.single_zero_one])
  exact fun hmP ↦ hP.ne_top ((Ideal.eq_top_iff_one P).mpr (hm1 ▸ hmP))
private lemma order_nonneg_of_ne_zero {x : (HahnSeries.valuation Γ K).integer} (hx : x ≠ 0) :
    0 ≤ (x : HahnSeries Γ K).order :=
  (mem_hahnInteger_iff_support.mp x.2) _ (order_mem_support_of_ne_zero fun h ↦ hx (Subtype.ext h))

private lemma mem_ideal_iff_monomialNonneg_order_mem
    (I : Ideal (HahnSeries.valuation Γ K).integer)
    {x : (HahnSeries.valuation Γ K).integer} (hx : x ≠ 0) :
    x ∈ I ↔ monomialNonneg (K := K) (order_nonneg_of_ne_zero hx) ∈ I := by
  have hx' : (x : HahnSeries Γ K) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  let g : Γ := (x : HahnSeries Γ K).order
  have hu : HahnSeries.single (-g) 1 * (x : HahnSeries Γ K) ∈
      (HahnSeries.valuation Γ K).integer := by
    rw [Valuation.mem_integer_iff, map_mul, HahnSeries.valuation_single (-g) one_ne_zero,
      HahnSeries.valuation_eq_exp_neg_order hx', neg_neg, ← WithZero.exp_add, add_neg_cancel,
      WithZero.exp_zero]
  have hv : HahnSeries.single g 1 * (x : HahnSeries Γ K)⁻¹ ∈
      (HahnSeries.valuation Γ K).integer := by
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀, HahnSeries.valuation_single g one_ne_zero,
      HahnSeries.valuation_eq_exp_neg_order hx', mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hmul1 : monomialNonneg (K := K) (order_nonneg_of_ne_zero hx) * ⟨_, hu⟩ = x := Subtype.ext
    (by rw [MulMemClass.coe_mul, coe_monomialNonneg, ← mul_assoc, HahnSeries.single_mul_single,
      add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul])
  have hmul2 : x * ⟨_, hv⟩ = monomialNonneg (K := K) (order_nonneg_of_ne_zero hx) := Subtype.ext
    (by rw [MulMemClass.coe_mul, coe_monomialNonneg, mul_left_comm, mul_inv_cancel₀ hx', mul_one])
  exact ⟨fun hxI ↦ hmul2 ▸ I.mul_mem_right _ hxI, fun hmI ↦ hmul1 ▸ I.mul_mem_right _ hmI⟩
private lemma order_pos_of_mem_maximalIdeal {x : (HahnSeries.valuation Γ K).integer}
    (hx : x ∈ IsLocalRing.maximalIdeal (HahnSeries.valuation Γ K).integer) (hx0 : x ≠ 0) :
    0 < (x : HahnSeries Γ K).order := by
  have hx' : (x : HahnSeries Γ K) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  refine lt_of_le_of_ne (order_nonneg_of_ne_zero hx0) fun heq ↦ ?_
  have hinv : (x : HahnSeries Γ K)⁻¹ ∈ (HahnSeries.valuation Γ K).integer := by
    rw [Valuation.mem_integer_iff, map_inv₀, HahnSeries.valuation_eq_exp_neg_order hx', ← heq,
      neg_zero, WithZero.exp_zero, inv_one]
  exact (IsLocalRing.mem_maximalIdeal _).mp hx
    (IsUnit.of_mul_eq_one ⟨(x : HahnSeries Γ K)⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx')))
private lemma monomialNonneg_mem_maximalIdeal_of_pos {g : Γ} (hg : 0 < g) :
    monomialNonneg (K := K) hg.le ∈
      IsLocalRing.maximalIdeal (HahnSeries.valuation Γ K).integer := by
  rw [IsLocalRing.mem_maximalIdeal]; intro hunit
  obtain ⟨y, huy⟩ := hunit.exists_right_inv
  have hvy := (Valuation.mem_integer_iff _ _).mp y.2
  have hcongr := congrArg (fun z : (HahnSeries.valuation Γ K).integer ↦
    HahnSeries.valuation Γ K (z : HahnSeries Γ K)) huy
  rw [MulMemClass.coe_mul, coe_monomialNonneg, OneMemClass.coe_one,
    (HahnSeries.valuation Γ K).map_one, map_mul,
    HahnSeries.valuation_single g (one_ne_zero : (1 : K) ≠ 0)] at hcongr
  have hlt : WithZero.exp (-g) < (1 : WithZero (Multiplicative Γ)) := by
    rw [show (1 : WithZero (Multiplicative Γ)) = WithZero.exp (0 : Γ) by simp, WithZero.exp_lt_exp]
    exact neg_lt_zero.mpr hg
  exact (lt_of_le_of_lt (mul_le_of_le_one_right' hvy) hlt).ne hcongr

private noncomputable def convexSupportIdeal (H : Set Γ)
    (hconv : ∀ ⦃a b : Γ⦄, 0 ≤ a → a ≤ b → b ∈ H → a ∈ H) :
    Ideal (HahnSeries.valuation Γ K).integer where
  carrier := {x | ∀ g ∈ (x : HahnSeries Γ K).support, g ∉ H}
  zero_mem' := by simp
  add_mem' {x y} hx hy g hg :=
    (HahnSeries.support_add_subset (x : HahnSeries Γ K) (y : HahnSeries Γ K) hg).elim (hx g) (hy g)
  smul_mem' r {x} hx g hg := by
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hg)
    exact hab ▸ fun habH ↦ hx b hb (hconv ((mem_hahnInteger_iff_support.mp x.2) b hb)
      (le_add_of_nonneg_left ((mem_hahnInteger_iff_support.mp r.2) a ha)) habH)
private lemma mem_convexSupportIdeal_iff {H : Set Γ}
    {hconv : ∀ ⦃a b : Γ⦄, 0 ≤ a → a ≤ b → b ∈ H → a ∈ H}
    {x : (HahnSeries.valuation Γ K).integer} :
    x ∈ convexSupportIdeal (K := K) H hconv ↔ ∀ g ∈ (x : HahnSeries Γ K).support, g ∉ H := Iff.rfl
private lemma monomialNonneg_mem_convexSupportIdeal_iff {H : Set Γ}
    {hconv : ∀ ⦃a b : Γ⦄, 0 ≤ a → a ≤ b → b ∈ H → a ∈ H} {g : Γ} (hg : 0 ≤ g) :
    monomialNonneg (K := K) hg ∈ convexSupportIdeal (K := K) H hconv ↔ g ∉ H := by
  rw [mem_convexSupportIdeal_iff, coe_monomialNonneg, HahnSeries.support_single_of_ne one_ne_zero]
  simp
private lemma convexSupportIdeal_isPrime {H : Set Γ} (h0 : (0 : Γ) ∈ H)
    (hadd : ∀ ⦃a b : Γ⦄, a ∈ H → b ∈ H → a + b ∈ H)
    (hconv : ∀ ⦃a b : Γ⦄, 0 ≤ a → a ≤ b → b ∈ H → a ∈ H) :
    (convexSupportIdeal (K := K) H hconv).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : (HahnSeries.valuation Γ K).integer) ∈ convexSupportIdeal (K := K) H hconv :=
      htop ▸ Submodule.mem_top
    rw [mem_convexSupportIdeal_iff, OneMemClass.coe_one] at h1
    exact h1 0 (by simp [HahnSeries.support_one]) h0
  · by_contra! hnot
    obtain ⟨gx, hgx, hgxH⟩ : ∃ gx ∈ (x : HahnSeries Γ K).support, gx ∈ H := by
      simpa [mem_convexSupportIdeal_iff] using hnot.1
    obtain ⟨gy, hgy, hgyH⟩ : ∃ gy ∈ (y : HahnSeries Γ K).support, gy ∈ H := by
      simpa [mem_convexSupportIdeal_iff] using hnot.2
    have hx0 : (x : HahnSeries Γ K) ≠ 0 := HahnSeries.support_nonempty_iff.mp ⟨gx, hgx⟩
    have hy0 : (y : HahnSeries Γ K) ≠ 0 := HahnSeries.support_nonempty_iff.mp ⟨gy, hgy⟩
    have hoxH := hconv ((mem_hahnInteger_iff_support.mp x.2) _ (order_mem_support_of_ne_zero hx0))
      (HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp hgx)) hgxH
    have hoyH := hconv ((mem_hahnInteger_iff_support.mp y.2) _ (order_mem_support_of_ne_zero hy0))
      (HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp hgy)) hgyH
    have hxy0 : ((x * y : (HahnSeries.valuation Γ K).integer) : HahnSeries Γ K) ≠ 0 :=
      mul_ne_zero hx0 hy0
    have hord_eq : ((x * y : (HahnSeries.valuation Γ K).integer) : HahnSeries Γ K).order =
        (x : HahnSeries Γ K).order + (y : HahnSeries Γ K).order := HahnSeries.order_mul hx0 hy0
    exact (mem_convexSupportIdeal_iff.mp hxy) _ (order_mem_support_of_ne_zero hxy0)
      (hord_eq ▸ hadd hoxH hoyH)

private lemma colex_trunc_convex {α : Type*} [LinearOrder α] (n : α) ⦃a b : Colex (α →₀ ℤ)⦄
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : ∀ m ≥ n, (ofColex b) m = 0) :
    ∀ m ≥ n, (ofColex a) m = 0 := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · exact fun _ _ ↦ rfl
  · obtain ⟨i, hi_top, hi_pos⟩ := Finsupp.Colex.lt_iff.mp hapos
    by_cases hin : i < n
    · exact fun m hmn ↦ (hi_top m (lt_of_lt_of_le hin hmn)).symm
    · refine False.elim (not_lt_of_ge hab (Finsupp.Colex.lt_iff.mpr ⟨i, fun j hij ↦ ?_, ?_⟩))
      · change (ofColex b) j = (ofColex a) j
        rw [hb j (le_trans (not_lt.mp hin) hij.le), ← hi_top j hij]; rfl
      · change (ofColex b) i < (ofColex a) i; rw [hb i (not_lt.mp hin)]; exact hi_pos
private noncomputable def colexTruncPrime {α : Type*} [LinearOrder α] (n : α) :
    Ideal (HahnSeries.valuation (Colex (α →₀ ℤ)) K).integer :=
  convexSupportIdeal {g | ∀ m ≥ n, (ofColex g) m = 0} (colex_trunc_convex n)
private lemma colexTruncPrime_isPrime {α : Type*} [LinearOrder α] (n : α) :
    (colexTruncPrime (K := K) n).IsPrime :=
  convexSupportIdeal_isPrime (fun _ _ ↦ rfl)
    (fun a b ha hb m hm ↦ by change (ofColex a + ofColex b) m = 0; simp [ha m hm, hb m hm])
    (colex_trunc_convex n)

end HahnValuationHelpers

/-- Concrete rank-2 valuation ring realized as the valuation subring of Hahn series with
non-negative colexicographic exponent in `Colex (Fin 2 →₀ ℤ)` and rational coefficients. -/
abbrev RankTwoValuationRing : Type := (HahnSeries.valuation (Colex (Fin 2 →₀ ℤ)) ℚ).integer

private lemma colex_fin2_lt_iff {a b : Colex (Fin 2 →₀ ℤ)} :
    a < b ↔ (ofColex a) 1 < (ofColex b) 1 ∨
      ((ofColex a) 1 = (ofColex b) 1 ∧ (ofColex a) 0 < (ofColex b) 0) := by
  rw [Finsupp.Colex.lt_iff]; refine ⟨fun ⟨i, htop, hlt⟩ ↦ ?_, ?_⟩
  · fin_cases i; exacts [Or.inr ⟨htop 1 (by decide), hlt⟩, Or.inl hlt]
  · rintro (h1 | ⟨h1, h0⟩)
    · exact ⟨1, fun j hj ↦ by fin_cases j <;> exfalso <;> revert hj <;> decide, h1⟩
    · exact ⟨0, fun j hj ↦ by fin_cases j; exacts [absurd hj (lt_irrefl 0), h1], h0⟩
private lemma colex_fin2_single_pos (i : Fin 2) :
    (0 : Colex (Fin 2 →₀ ℤ)) < toColex (Finsupp.single i 1) := by
  fin_cases i <;> simp [colex_fin2_lt_iff]
private lemma monomialNonneg_eq_pow_e0 {g : Colex (Fin 2 →₀ ℤ)} (hg : 0 ≤ g)
    (h1 : (ofColex g) 1 = 0) (h0 : 0 < (ofColex g) 0) :
    ∃ k : ℕ, 1 ≤ k ∧
      monomialNonneg (K := ℚ) (colex_fin2_single_pos 0).le ^ k = monomialNonneg (K := ℚ) hg := by
  refine ⟨((ofColex g) 0).toNat, by omega, ?_⟩
  rw [monomialNonneg_pow]
  have heq : ((ofColex g) 0).toNat • toColex (Finsupp.single (0 : Fin 2) (1 : ℤ)) = g := by
    apply ofColex.injective; ext idx; fin_cases idx <;> simp [h1]; omega
  exact Subtype.ext (by simp [coe_monomialNonneg, heq])

private lemma rankTwo_prime_trichotomy (P : Ideal RankTwoValuationRing) (hP : P.IsPrime) :
    P = ⊥ ∨ P = colexTruncPrime (K := ℚ) (1 : Fin 2) ∨
      P = IsLocalRing.maximalIdeal RankTwoValuationRing := by
  let e0 : RankTwoValuationRing := monomialNonneg (colex_fin2_single_pos 0).le
  let e1 : RankTwoValuationRing := monomialNonneg (colex_fin2_single_pos 1).le
  by_cases h0 : e0 ∈ P
  · right; right; refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · exact hx0 ▸ P.zero_mem
    · rw [mem_ideal_iff_monomialNonneg_order_mem P hx0]
      let g := (x : HahnSeries (Colex (Fin 2 →₀ ℤ)) ℚ).order
      rcases colex_fin2_lt_iff.mp (order_pos_of_mem_maximalIdeal hx hx0) with hg1 | ⟨hg1, hg0⟩
      · have hle : toColex (Finsupp.single (0 : Fin 2) 1) ≤ g :=
          (colex_fin2_lt_iff.mpr (Or.inl (by simpa using hg1))).le
        obtain ⟨c, hc⟩ := monomialNonneg_dvd_of_le (K := ℚ) (colex_fin2_single_pos 0).le hle
        exact hc ▸ P.mul_mem_right c h0
      · obtain ⟨k, _, hpow⟩ := monomialNonneg_eq_pow_e0 (order_nonneg_of_ne_zero hx0) hg1.symm
          (by simpa using hg0)
        exact hpow ▸ Ideal.pow_mem_of_mem P h0 k (by omega)
  · by_cases h1 : e1 ∈ P
    · right; left; ext x
      by_cases hx0 : x = 0
      · simp [hx0]
      · rw [mem_ideal_iff_monomialNonneg_order_mem P hx0,
          mem_ideal_iff_monomialNonneg_order_mem (colexTruncPrime (1 : Fin 2)) hx0,
          colexTruncPrime, monomialNonneg_mem_convexSupportIdeal_iff]
        let g := (x : HahnSeries (Colex (Fin 2 →₀ ℤ)) ℚ).order
        have hnonneg : 0 ≤ g := order_nonneg_of_ne_zero hx0
        have hmemH : g ∈ {a : Colex (Fin 2 →₀ ℤ) | ∀ m ≥ (1 : Fin 2), (ofColex a) m = 0} ↔
            (ofColex g) 1 = 0 := ⟨fun h ↦ h 1 le_rfl, fun h m _ ↦ (show m = 1 by omega) ▸ h⟩
        rw [hmemH]
        by_cases ha : (ofColex g) 1 = 0
        · simp only [ha, not_true_eq_false, iff_false]
          rcases eq_or_lt_of_le hnonneg with heq | hpos
          · exact monomialNonneg_notMem_prime_of_eq_zero hP hnonneg heq.symm
          · have hb : 0 < (ofColex g) 0 := (colex_fin2_lt_iff.mp hpos).elim
              (fun h ↦ by simp [ha] at h) fun h ↦ by simpa using h.2
            obtain ⟨k, _, hpow⟩ := monomialNonneg_eq_pow_e0 hnonneg ha hb
            exact fun hmP ↦ h0 (hP.mem_of_pow_mem k (hpow ▸ hmP))
        · simp only [ha, not_false_eq_true, iff_true]
          have ha_pos : 0 < (ofColex g) 1 := by
            rcases eq_or_lt_of_le hnonneg with heq | hpos
            · exact absurd (show (ofColex g) 1 = 0 by simp [← heq]) ha
            · exact (colex_fin2_lt_iff.mp hpos).elim (fun h ↦ by simpa using h)
                fun h ↦ absurd h.1.symm ha
          have hle2 : toColex (Finsupp.single (1 : Fin 2) 1) ≤ (2 : ℕ) • g :=
            (colex_fin2_lt_iff.mpr (Or.inl (by simp; omega))).le
          obtain ⟨c, hc⟩ := monomialNonneg_dvd_of_le (K := ℚ) (colex_fin2_single_pos 1).le hle2
          exact hP.mem_of_pow_mem 2 (by rw [monomialNonneg_pow]; exact hc ▸ P.mul_mem_right c h1)
    · left; refine le_bot_iff.mp fun x hxP ↦ ?_
      rw [Submodule.mem_bot]; by_contra hx0
      have hmP := (mem_ideal_iff_monomialNonneg_order_mem P hx0).mp hxP
      let g := (x : HahnSeries (Colex (Fin 2 →₀ ℤ)) ℚ).order
      have hnonneg : 0 ≤ g := order_nonneg_of_ne_zero hx0
      rcases eq_or_lt_of_le hnonneg with heq | hpos
      · exact monomialNonneg_notMem_prime_of_eq_zero hP hnonneg heq.symm hmP
      · rcases colex_fin2_lt_iff.mp hpos with hg1 | ⟨hg1, hg0⟩
        · have ha_pos : 0 < (ofColex g) 1 := by simpa using hg1
          let k : ℕ := ((ofColex g) 1).toNat + 1
          have hlek : g ≤ k • toColex (Finsupp.single (1 : Fin 2) 1) :=
            (colex_fin2_lt_iff.mpr (Or.inl (by simp [k]; omega))).le
          obtain ⟨c, hc⟩ := monomialNonneg_dvd_of_le (K := ℚ) hnonneg hlek
          have hpowk : e1 ^ k ∈ P := by
            change monomialNonneg (colex_fin2_single_pos 1).le ^ k ∈ P
            rw [monomialNonneg_pow]; exact hc ▸ P.mul_mem_right c hmP
          exact h1 (hP.mem_of_pow_mem k hpowk)
        · obtain ⟨k, _, hpow⟩ := monomialNonneg_eq_pow_e0 hnonneg hg1.symm (by simpa using hg0)
          exact h0 (hP.mem_of_pow_mem k (hpow ▸ hmP))

/-- `RankTwoValuationRing` has Krull dimension `2`. -/
theorem rankTwoValuationRing_ringKrullDim_eq_two : ringKrullDim RankTwoValuationRing = 2 := by
  let p₀ : PrimeSpectrum RankTwoValuationRing := ⟨⊥, Ideal.isPrime_bot⟩
  let p₁ : PrimeSpectrum RankTwoValuationRing :=
    ⟨colexTruncPrime (1 : Fin 2), colexTruncPrime_isPrime (1 : Fin 2)⟩
  let p₂ : PrimeSpectrum RankTwoValuationRing := IsLocalRing.closedPoint RankTwoValuationRing
  have hp₀₁ : p₀ < p₁ := by
    change (⊥ : Ideal RankTwoValuationRing) < colexTruncPrime (1 : Fin 2)
    rw [bot_lt_iff_ne_bot]; intro hbot
    have hm : monomialNonneg (K := ℚ) (colex_fin2_single_pos 1).le ∈
        colexTruncPrime (1 : Fin 2) := by
      rw [colexTruncPrime, monomialNonneg_mem_convexSupportIdeal_iff]
      exact fun hall ↦ by have := hall 1 le_rfl; simp at this
    exact monomialNonneg_ne_zero (colex_fin2_single_pos 1).le (Ideal.mem_bot.mp (hbot ▸ hm))
  have hp₁₂ : p₁ < p₂ := by
    change colexTruncPrime (1 : Fin 2) < IsLocalRing.maximalIdeal RankTwoValuationRing
    refine lt_of_le_of_ne
      (IsLocalRing.le_maximalIdeal (colexTruncPrime_isPrime (1 : Fin 2)).ne_top) fun h ↦ ?_
    have hm_max := monomialNonneg_mem_maximalIdeal_of_pos (K := ℚ) (colex_fin2_single_pos 0)
    have hm_not :
        monomialNonneg (K := ℚ) (colex_fin2_single_pos 0).le ∉ colexTruncPrime (1 : Fin 2) := by
      rw [colexTruncPrime, monomialNonneg_mem_convexSupportIdeal_iff]; push Not
      intro m _; obtain rfl : m = 1 := by omega
      simp
    exact hm_not (h ▸ hm_max)
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim RankTwoValuationRing :=
    Order.LTSeries.length_le_krullDim ⟨2, ![p₀, p₁, p₂], fun i ↦ by fin_cases i <;> assumption⟩
  have hle : ringKrullDim RankTwoValuationRing ≤ 2 := by
    rw [ringKrullDim, Order.krullDim_eq_iSup_length,
      show (2 : WithBot ℕ∞) = (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl]
    refine WithBot.coe_le_coe.mpr (iSup_le fun s ↦ ?_); classical
    let S : Finset (PrimeSpectrum RankTwoValuationRing) := {p₀, p₁, p₂}
    have hmemS (Q : PrimeSpectrum RankTwoValuationRing) : Q ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases rankTwo_prime_trichotomy Q.asIdeal Q.isPrime with h0 | h1 | h2
      exacts [Or.inl (PrimeSpectrum.ext h0), Or.inr (Or.inl (PrimeSpectrum.ext h1)),
        Or.inr (Or.inr (PrimeSpectrum.ext h2))]
    have hcard_le := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) s.toFun
      (fun i _ ↦ hmemS (s.toFun i)) fun _ _ _ _ h ↦ s.strictMono.injective h
    have hS3 : S.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))
    rw [Finset.card_fin] at hcard_le; exact ENat.natCast_le_natCast.mpr (by omega)
  exact le_antisymm hle hge

/-- `RankTwoValuationRing` is an $ES$-semiring. -/
theorem rankTwoValuationRing_isESSemiring : IsESSemiring RankTwoValuationRing :=
  valuationRing_isESSemiring_of_ringKrullDim_ne_top RankTwoValuationRing
    (by rw [rankTwoValuationRing_ringKrullDim_eq_two]; decide)

/-- **Concrete rank-2 valuation ring independence witness**: `RankTwoValuationRing` is a valuation
ring of Krull dimension `2` that satisfies `IsESSemiring` and is not $T_{\frac{1}{2}}$. -/
theorem rankTwoValuationRing_valuationRing_dim_two_isES_not_tHalf :
    ValuationRing RankTwoValuationRing ∧ ringKrullDim RankTwoValuationRing = 2 ∧
      IsESSemiring RankTwoValuationRing ∧ ¬ THalfSpace (PrimeSpectrum RankTwoValuationRing) :=
  ⟨inferInstance, rankTwoValuationRing_ringKrullDim_eq_two, rankTwoValuationRing_isESSemiring,
    not_tHalfSpace_primeSpectrum_of_two_le_ringKrullDim RankTwoValuationRing
      rankTwoValuationRing_ringKrullDim_eq_two.ge⟩

/-- Concrete infinite-rank valuation ring realized as the valuation subring of Hahn series with
non-negative colexicographic exponent in `Colex (ℕ →₀ ℤ)` and rational coefficients. -/
abbrev InfRankNonESValuationRing : Type := (HahnSeries.valuation (Colex (ℕ →₀ ℤ)) ℚ).integer

private lemma colex_single_pos (n : ℕ) : (0 : Colex (ℕ →₀ ℤ)) < toColex (Finsupp.single n 1) :=
  Finsupp.Colex.lt_iff.mpr ⟨n, fun j hj ↦ by
    change (0 : ℤ) = (Finsupp.single n 1) j; simp [hj.ne], by simp⟩
private lemma colexTruncPrime_nat_strictAnti :
    StrictAnti (fun n : ℕ ↦ colexTruncPrime (K := ℚ) n) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ lt_of_le_of_ne
    (fun x hx ↦ mem_convexSupportIdeal_iff.mpr fun g hg hg_n ↦
      (mem_convexSupportIdeal_iff.mp hx) g hg fun m hm ↦ hg_n m (by omega)) fun heq ↦ ?_
  let u : InfRankNonESValuationRing := monomialNonneg (colex_single_pos n).le
  have hu_in : u ∈ colexTruncPrime (K := ℚ) n := by
    rw [colexTruncPrime, monomialNonneg_mem_convexSupportIdeal_iff]
    exact fun hall ↦ by have := hall n le_rfl; simp at this
  have hu_out : u ∉ colexTruncPrime (K := ℚ) (n + 1) := by
    rw [colexTruncPrime, monomialNonneg_mem_convexSupportIdeal_iff]; push Not
    intro m hm; change (Finsupp.single n (1 : ℤ)) m = 0; simp [show n ≠ m by omega]
  exact hu_out (heq ▸ hu_in)
private lemma colexTruncPrime_nat_ne_bot (n : ℕ) : colexTruncPrime (K := ℚ) n ≠ ⊥ :=
  bot_lt_iff_ne_bot.mp (lt_of_le_of_lt bot_le (colexTruncPrime_nat_strictAnti (Nat.lt_succ_self n)))

/-- `InfRankNonESValuationRing` has infinite Krull dimension (`ringKrullDim = ⊤`). -/
theorem infRankNonESValuationRing_ringKrullDim_eq_top :
    ringKrullDim InfRankNonESValuationRing = ⊤ := by
  by_contra hne
  have := (valuationRing_finite_primeSpectrum_iff_ringKrullDim_ne_top
    InfRankNonESValuationRing).mpr hne
  have : Infinite (PrimeSpectrum InfRankNonESValuationRing) := Infinite.of_injective
    (fun n : ℕ ↦ (⟨colexTruncPrime n, colexTruncPrime_isPrime n⟩ :
      PrimeSpectrum InfRankNonESValuationRing))
    fun a b hab ↦ colexTruncPrime_nat_strictAnti.injective (congrArg PrimeSpectrum.asIdeal hab)
  exact not_finite (PrimeSpectrum InfRankNonESValuationRing)

/-- In `InfRankNonESValuationRing`, the intersection of all nonzero prime ideals equals `⊥`. -/
theorem infRankNonESValuationRing_sInf_nonzero_primes_eq_bot :
    sInf (Ideal.primeSet InfRankNonESValuationRing \ {⊥}) = ⊥ := by
  refine le_bot_iff.mp fun x hx ↦ ?_
  rw [Submodule.mem_bot]; by_contra hx0
  have hx' : (x : HahnSeries (Colex (ℕ →₀ ℤ)) ℚ) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  let g : Colex (ℕ →₀ ℤ) := (x : HahnSeries (Colex (ℕ →₀ ℤ)) ℚ).order
  let N : ℕ := (ofColex g).support.sup id + 1
  have hgH : ∀ m ≥ N, (ofColex g) m = 0 := fun m hm ↦ by
    by_contra hm0
    have : m ≤ (ofColex g).support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hm0)
    omega
  exact (mem_convexSupportIdeal_iff.mp
    ((Ideal.mem_sInf.mp hx) ⟨colexTruncPrime_isPrime N, colexTruncPrime_nat_ne_bot N⟩))
    g (order_mem_support_of_ne_zero hx') hgH

/-- `InfRankNonESValuationRing` is not an $ES$-semiring. -/
theorem infRankNonESValuationRing_not_isESSemiring :
    ¬ IsESSemiring InfRankNonESValuationRing := by
  rw [isESSemiring_of_isDomain_iff, infRankNonESValuationRing_sInf_nonzero_primes_eq_bot]
  exact not_not.mpr rfl

/-- **Genuine counterexample for infinite-rank valuation rings**: `InfRankNonESValuationRing` is a
valuation ring of infinite Krull dimension with `minimalPrimes = {⊥}` and
`sInf (Ideal.primeSet \ {⊥}) = ⊥`, hence neither $ES$ nor $T_{\frac{1}{2}}$ on `PrimeSpectrum`. -/
theorem infRankNonESValuationRing_counterexample :
    ValuationRing InfRankNonESValuationRing ∧ ringKrullDim InfRankNonESValuationRing = ⊤ ∧
      minimalPrimes InfRankNonESValuationRing = {⊥} ∧
      sInf (Ideal.primeSet InfRankNonESValuationRing \ {⊥}) = ⊥ ∧
      ¬ IsESSemiring InfRankNonESValuationRing ∧
      ¬ THalfSpace (PrimeSpectrum InfRankNonESValuationRing) :=
  ⟨inferInstance, infRankNonESValuationRing_ringKrullDim_eq_top,
    IsDomain.minimalPrimes_eq_singleton_bot InfRankNonESValuationRing,
    infRankNonESValuationRing_sInf_nonzero_primes_eq_bot,
    infRankNonESValuationRing_not_isESSemiring,
    fun h ↦ infRankNonESValuationRing_not_isESSemiring
      ((tHalfSpace_primeSpectrum_iff InfRankNonESValuationRing).mp h).1⟩

/-! ### 3. Discrete Valuation Rings and `PowerSeries F` (`F⟦X⟧`) -/

/-- Every discrete valuation ring `D` is a valuation ring. -/
theorem dvr_valuationRing (D : Type*) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] :
    ValuationRing D := inferInstance

/-- No discrete valuation ring `D` is a field. -/
theorem dvr_not_isField (D : Type*) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] :
    ¬ IsField D := IsDiscreteValuationRing.not_isField D

/-- Every discrete valuation ring `D` is an $ES$-semiring. -/
theorem dvr_isESSemiring (D : Type*) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] :
    IsESSemiring D :=
  valuationRing_isESSemiring_of_ringKrullDim_ne_top D
    (by rw [IsDiscreteValuationRing.ringKrullDim_eq_one]; decide)

private lemma dvr_eq_bot_or_closedPoint {D : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] (Q : PrimeSpectrum D) :
    Q = ⟨⊥, Ideal.isPrime_bot⟩ ∨ Q = IsLocalRing.closedPoint D := by
  obtain ⟨_, P, _, hPuniq⟩ := (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime D).mp ‹_›
  have hmax_eq : IsLocalRing.maximalIdeal D = P := hPuniq (IsLocalRing.maximalIdeal D)
    ⟨IsDiscreteValuationRing.not_a_field D, (IsLocalRing.maximalIdeal.isMaximal D).isPrime⟩
  by_cases hbot : Q.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext hbot)
  · exact Or.inr (PrimeSpectrum.ext ((hPuniq Q.asIdeal ⟨hbot, Q.isPrime⟩).trans hmax_eq.symm))

/-- The prime spectrum of a DVR `D` consists of `⟨⊥, Ideal.isPrime_bot⟩` and `closedPoint D`. -/
theorem dvr_primeSpectrum_eq_pair (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ≠ IsLocalRing.closedPoint D ∧
      (Set.univ : Set (PrimeSpectrum D)) = {⟨⊥, Ideal.isPrime_bot⟩, IsLocalRing.closedPoint D} :=
  ⟨fun h ↦ IsDiscreteValuationRing.not_a_field D (congrArg PrimeSpectrum.asIdeal h).symm,
    (Set.eq_univ_of_forall fun Q ↦
      (dvr_eq_bot_or_closedPoint Q).imp id Set.mem_singleton_iff.mpr).symm⟩

/-- The prime spectrum of any discrete valuation ring `D` has cardinality `2`. -/
theorem dvr_card_primeSpectrum (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] : Nat.card (PrimeSpectrum D) = 2 :=
  (tHalfSpace_not_tThreeQuarter_primeSpectrum_dvr D).1

/-- In any DVR `D`, `{closedPoint D}` is closed and `⟨⊥, Ideal.isPrime_bot⟩` is isolated. -/
theorem dvr_isClosed_closedPoint_and_isolated_bot (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] :
    IsClosed ({IsLocalRing.closedPoint D} : Set (PrimeSpectrum D)) ∧
      IsOpen ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D)} : Set (PrimeSpectrum D)) ∧
      IsIsolatedPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) := by
  have hne := (dvr_primeSpectrum_eq_pair D).1
  have hcl := IsLocalRing.isClosed_singleton_closedPoint D
  have hcompl : ({IsLocalRing.closedPoint D} : Set (PrimeSpectrum D))ᶜ =
      {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D)} := Set.ext fun Q ↦ by
    rcases dvr_eq_bot_or_closedPoint Q with rfl | rfl <;> simp [hne, hne.symm]
  have hop := hcompl ▸ hcl.isOpen_compl; exact ⟨hcl, hop, hop⟩

/-- **Exact Zariski topology of a DVR**: `IsOpen U ↔ U = ∅ ∨ U = Set.univ ∨ U = {⊥}`. -/
theorem dvr_isOpen_primeSpectrum_iff (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] (U : Set (PrimeSpectrum D)) :
    IsOpen U ↔ U = ∅ ∨ U = Set.univ ∨ U = {⟨⊥, Ideal.isPrime_bot⟩} := by
  let b : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  let m : PrimeSpectrum D := IsLocalRing.closedPoint D
  have hne : b ≠ m := (dvr_primeSpectrum_eq_pair D).1
  obtain ⟨_, hop_b, _⟩ := dvr_isClosed_closedPoint_and_isolated_bot D
  refine ⟨fun hU ↦ ?_,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [isOpen_empty, isOpen_univ, hop_b]⟩
  by_cases hb : b ∈ U <;> by_cases hm : m ∈ U
  · exact Or.inr (Or.inl (Set.eq_univ_of_forall fun Q ↦
      (dvr_eq_bot_or_closedPoint Q).elim (fun h ↦ h ▸ hb) fun h ↦ h ▸ hm))
  · refine Or.inr (Or.inr (Set.ext fun Q ↦ ?_))
    rcases dvr_eq_bot_or_closedPoint Q with h | h <;> subst h
    exacts [⟨fun _ ↦ rfl, fun _ ↦ hb⟩, ⟨fun h ↦ absurd h hm, fun h ↦ absurd h.symm hne⟩]
  · exfalso
    have hcompl : Uᶜ = {b} := Set.ext fun Q ↦ by
      rcases dvr_eq_bot_or_closedPoint Q with h | h <;> subst h
      exacts [⟨fun _ ↦ rfl, fun _ ↦ hb⟩, ⟨fun h ↦ absurd hm h, fun h ↦ absurd h.symm hne⟩]
    have hcl_b : IsClosed ({b} : Set (PrimeSpectrum D)) := hcompl ▸ hU.isClosed_compl
    have hm_mem : m ∈ closure ({b} : Set (PrimeSpectrum D)) := by
      rw [PrimeSpectrum.closure_singleton]; exact show (⊥ : Ideal D) ≤ m.asIdeal from bot_le
    exact hne (Set.mem_singleton_iff.mp (hcl_b.closure_eq ▸ hm_mem)).symm
  · refine Or.inl (Set.eq_empty_of_forall_notMem fun Q ↦ ?_)
    rcases dvr_eq_bot_or_closedPoint Q with rfl | rfl <;> assumption

/-- For any DVR `D`, `PrimeSpectrum D` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem dvr_tHalfSpace_and_not_tThreeQuarterSpace (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] :
    THalfSpace (PrimeSpectrum D) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum D) :=
  (tHalfSpace_not_tThreeQuarter_primeSpectrum_dvr D).2

/-- For any field `F`, `PowerSeries F` (`F⟦X⟧`) is a discrete valuation ring. -/
theorem powerSeries_isDiscreteValuationRing (F : Type*) [Field F] :
    IsDiscreteValuationRing (PowerSeries F) := inferInstance

/-- For any field `F`, `PowerSeries F` is an $ES$-semiring. -/
theorem powerSeries_isESSemiring (F : Type*) [Field F] : IsESSemiring (PowerSeries F) :=
  dvr_isESSemiring (PowerSeries F)

/-- For any field `F`, `PrimeSpectrum (PowerSeries F)` is `{⊥, closedPoint (PowerSeries F)}`. -/
theorem powerSeries_primeSpectrum_eq_pair (F : Type*) [Field F] :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (PowerSeries F)) ≠
        IsLocalRing.closedPoint (PowerSeries F) ∧
      (Set.univ : Set (PrimeSpectrum (PowerSeries F))) =
        {⟨⊥, Ideal.isPrime_bot⟩, IsLocalRing.closedPoint (PowerSeries F)} :=
  dvr_primeSpectrum_eq_pair (PowerSeries F)

/-- For any field `F`, `Nat.card (PrimeSpectrum (PowerSeries F)) = 2`. -/
theorem powerSeries_card_primeSpectrum (F : Type*) [Field F] :
    Nat.card (PrimeSpectrum (PowerSeries F)) = 2 := dvr_card_primeSpectrum (PowerSeries F)

/-- Exact Zariski open-set classification on `PrimeSpectrum (PowerSeries F)` over a field `F`. -/
theorem powerSeries_isOpen_primeSpectrum_iff (F : Type*) [Field F]
    (U : Set (PrimeSpectrum (PowerSeries F))) :
    IsOpen U ↔ U = ∅ ∨ U = Set.univ ∨ U = {⟨⊥, Ideal.isPrime_bot⟩} :=
  dvr_isOpen_primeSpectrum_iff (PowerSeries F) U

/-- For any field `F`, `PrimeSpectrum (PowerSeries F)` is $T_{\frac{1}{2}}$ and not
$T_{\frac{3}{4}}$. -/
theorem powerSeries_tHalfSpace_and_not_tThreeQuarterSpace (F : Type*) [Field F] :
    THalfSpace (PrimeSpectrum (PowerSeries F)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (PowerSeries F)) :=
  dvr_tHalfSpace_and_not_tThreeQuarterSpace (PowerSeries F)

end Papers.arxiv_2510_22355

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

public import PaperLib.RingTheory.Artinian.PiRegular
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Tropical Min--Max and Max--Min Semiring Counterexamples

This module formalizes the two infinite tropical semiring counterexamples from Section 2 of
J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`,
under standard Lean axioms:

1. **Well-ordered min--max semiring (`MinMaxSemiring`)**:
   $S = \mathbb{W} \cup \{-\infty, \infty\}$ (`WithBot (WithTop ℕ)`) under
   $(a \oplus b, 0_S, a \otimes b, 1_S) = (\min(a, b), \infty, \max(a, b), -\infty)$, a
   commutative proper semidomain that is left subtractive, local, idempotent (hence von Neumann
   regular and $\pi$-regular), and Noetherian (`Ideal(S)` consists of principal upper-ray ideals
   `upperRayIdeal s`), yet neither Artinian nor Krull zero-dimensional (`ringKrullDim = ⊤`).
2. **Reverse-ordered max--min semiring (`MaxMinSemiring`)**:
   $S = \mathbb{W} \cup \{\infty\}$ (`WithTop ℕ`) under
   $(a \oplus b, 0_S, a \otimes b, 1_S) = (\max(a, b), 0, \min(a, b), \infty)$, a commutative
   proper semidomain that is left subtractive, local, idempotent (hence von Neumann regular and
   $\pi$-regular), and Artinian (`Ideal(S)` consists of lower-ray ideals `lowerRayIdeal n`,
   `finiteIdeal`, and `⊤`), yet neither Noetherian nor Krull zero-dimensional
   (`ringKrullDim = ⊤`).

## Main declarations

- `Papers.«arxiv-2510.22355».MinMaxSemiring`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.upperRayIdeal`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.exists_eq_upperRayIdeal`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.instIsNoetherianRing`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.instIsLeftSubtractive`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.instIsIdempotent`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.instIsLocalRing`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.isPrime_iff`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.isMaximal_iff`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.minimalPrimes_eq`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.not_isArtinianRing`,
  `Papers.«arxiv-2510.22355».MinMaxSemiring.ringKrullDim_eq_top`.
- `Papers.«arxiv-2510.22355».MaxMinSemiring`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.lowerRayIdeal`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.finiteIdeal`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.ideal_classification`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.instIsLeftSubtractive`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.instIsIdempotent`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.instIsLocalRing`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.isPrime_iff`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.isMaximal_iff`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.minimalPrimes_eq`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.instIsArtinianRing`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.not_isNoetherianRing`,
  `Papers.«arxiv-2510.22355».MaxMinSemiring.ringKrullDim_eq_top`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 2,
  lines 1583--1657):
  - Example 2.36 (`\label{Noeth-not-Art-dim0}`, lines 1589--1619): `MinMaxSemiring` and its
    upper-ray
    ideal classification, subtractivity, locality, idempotence, Noetherianity, non-Artinianity,
    and infinite Krull dimension.
  - Example 2.37 (`\label{Art-not-Noeth}`, lines 1627--1657): `MaxMinSemiring` and its lower-ray
    ideal
    classification, subtractivity, locality, idempotence, Artinianity, non-Noetherianity, and
    infinite Krull dimension.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal

/-! ### 1. Well-Ordered Min–Max Semiring: Noetherian, Not Artinian, Infinite Krull Dimension -/

/-- The commutative proper semidomain `ℕ ∪ {-∞, ∞}` (`WithBot (WithTop ℕ)`) with addition `min`
(zero element `∞ = ⊤`) and multiplication `max` (unit element `-∞ = ⊥`). -/
@[ext]
structure MinMaxSemiring : Type where
  /-- Underlying value in `WithBot (WithTop ℕ)`. -/
  toVal : WithBot (WithTop ℕ)
  deriving DecidableEq

namespace MinMaxSemiring

private instance instWellFoundedLTWithBotWithTopNat : WellFoundedLT (WithBot (WithTop ℕ)) :=
  let _ : WellFoundedLT (WithTop ℕ) := inferInstanceAs (WellFoundedLT ℕ∞)
  inferInstance

instance instZero : Zero MinMaxSemiring := ⟨⟨⊤⟩⟩
instance instOne : One MinMaxSemiring := ⟨⟨⊥⟩⟩
instance instAdd : Add MinMaxSemiring := ⟨fun a b ↦ ⟨min a.toVal b.toVal⟩⟩
instance instMul : Mul MinMaxSemiring := ⟨fun a b ↦ ⟨max a.toVal b.toVal⟩⟩

/-- Underlying value of `0` in `MinMaxSemiring`. -/
@[simp] theorem zero_toVal : (0 : MinMaxSemiring).toVal = ⊤ := by rfl

/-- Underlying value of `1` in `MinMaxSemiring`. -/
@[simp] theorem one_toVal : (1 : MinMaxSemiring).toVal = ⊥ := by rfl

/-- Underlying value of `a + b` in `MinMaxSemiring`. -/
@[simp] theorem add_toVal (a b : MinMaxSemiring) : (a + b).toVal = min a.toVal b.toVal := by rfl

/-- Underlying value of `a * b` in `MinMaxSemiring`. -/
@[simp] theorem mul_toVal (a b : MinMaxSemiring) : (a * b).toVal = max a.toVal b.toVal := by rfl

instance instCommSemiring : CommSemiring MinMaxSemiring where
  add a b := ⟨min a.toVal b.toVal⟩
  add_assoc a b c := by ext; exact min_assoc a.toVal b.toVal c.toVal
  zero := ⟨⊤⟩
  zero_add a := by ext; exact min_eq_right le_top
  add_zero a := by ext; exact min_eq_left le_top
  nsmul := nsmulRec
  add_comm a b := by ext; exact min_comm a.toVal b.toVal
  mul a b := ⟨max a.toVal b.toVal⟩
  left_distrib a b c := by ext; exact max_min_distrib_left a.toVal b.toVal c.toVal
  right_distrib a b c := by ext; exact max_min_distrib_right a.toVal b.toVal c.toVal
  zero_mul a := by ext; exact max_eq_left le_top
  mul_zero a := by ext; exact max_eq_right le_top
  mul_assoc a b c := by ext; exact max_assoc a.toVal b.toVal c.toVal
  one := ⟨⊥⟩
  one_mul a := by ext; exact max_eq_right bot_le
  mul_one a := by ext; exact max_eq_left bot_le
  npow := npowRec
  mul_comm a b := by ext; exact max_comm a.toVal b.toVal

instance instNontrivial : Nontrivial MinMaxSemiring :=
  ⟨⟨0, 1, fun h ↦ absurd (congrArg toVal h) (by simp)⟩⟩

instance instNoZeroDivisors : NoZeroDivisors MinMaxSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h : max a.toVal b.toVal = ⊤ := by
      simpa only [mul_toVal, zero_toVal] using congrArg toVal hab
    exact (max_eq_top.mp h).imp (fun ha ↦ MinMaxSemiring.ext ha) (fun hb ↦ MinMaxSemiring.ext hb)

instance instIsReduced : IsReduced MinMaxSemiring where
  eq_zero x := fun ⟨n, hn⟩ ↦ by
    induction n with
    | zero => rw [pow_zero] at hn; exact False.elim (one_ne_zero hn)
    | succ n ih =>
      rw [pow_succ] at hn
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hn with h | h
      · exact ih h
      · exact h

/-- `MinMaxSemiring` is a proper semiring (`1` has no additive inverse). -/
theorem not_exists_one_add_eq_zero : ¬ ∃ x : MinMaxSemiring, (1 : MinMaxSemiring) + x = 0 := by
  rintro ⟨x, hx⟩
  have h : min (⊥ : WithBot (WithTop ℕ)) x.toVal = ⊤ := by
    simpa only [add_toVal, one_toVal, zero_toVal] using congrArg toVal hx
  rw [min_eq_left bot_le] at h
  exact absurd h bot_ne_top

/-- Every element of `MinMaxSemiring` is additively idempotent (`x + x = x`). -/
theorem add_self (x : MinMaxSemiring) : x + x = x := by
  ext; rw [add_toVal, min_self]

/-- Every element of `MinMaxSemiring` is multiplicatively idempotent (`x * x = x`). -/
theorem mul_self (x : MinMaxSemiring) : x * x = x := by
  ext; rw [mul_toVal, max_self]

/-- `MinMaxSemiring` is idempotent (`x + x = x` and `x * x = x`). -/
instance instIsIdempotent : Semiring.IsIdempotent MinMaxSemiring where
  add_idem := add_self
  mul_idem := mul_self

/-- `MinMaxSemiring` is von Neumann regular. -/
theorem isVonNeumannRegular : Semiring.IsVonNeumannRegular MinMaxSemiring := inferInstance

/-- `MinMaxSemiring` is $\pi$-regular. -/
theorem isPiRegular : Semiring.IsPiRegular MinMaxSemiring := inferInstance

/-- The upper-ray ideal `G_s = {x : MinMaxSemiring | s ≤ x.toVal}` for `s : WithBot (WithTop ℕ)`. -/
def upperRayIdeal (s : WithBot (WithTop ℕ)) : Ideal MinMaxSemiring where
  carrier := {x : MinMaxSemiring | s ≤ x.toVal}
  zero_mem' := by change s ≤ (0 : MinMaxSemiring).toVal; rw [zero_toVal]; exact le_top
  add_mem' {a b} ha hb := by change s ≤ (a + b).toVal; rw [add_toVal]; exact le_min ha hb
  smul_mem' c x hx := by
    change s ≤ (c * x).toVal
    rw [mul_toVal]
    exact le_max_of_le_right hx

/-- Membership characterization for `MinMaxSemiring.upperRayIdeal`. -/
@[simp] theorem mem_upperRayIdeal_iff {s : WithBot (WithTop ℕ)} {x : MinMaxSemiring} :
    x ∈ upperRayIdeal s ↔ s ≤ x.toVal := by rfl

/-- `upperRayIdeal ⊥` is the whole semiring `⊤` (`G_{-∞} = S`). -/
@[simp] theorem upperRayIdeal_bot : upperRayIdeal ⊥ = ⊤ :=
  top_unique fun _ _ ↦ mem_upperRayIdeal_iff.mpr bot_le

/-- `upperRayIdeal ⊤` is the zero ideal `⊥` (`G_∞ = {0_S}`). -/
@[simp] theorem upperRayIdeal_top : upperRayIdeal ⊤ = ⊥ := by
  ext x
  rw [mem_upperRayIdeal_iff, Submodule.mem_bot, top_le_iff, MinMaxSemiring.ext_iff, zero_toVal]

/-- Every `upperRayIdeal s` is principal, generated by `⟨s⟩`. -/
theorem upperRayIdeal_eq_span (s : WithBot (WithTop ℕ)) :
    upperRayIdeal s = Ideal.span ({⟨s⟩} : Set MinMaxSemiring) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_span_singleton]
    refine ⟨x, ?_⟩
    ext; rw [mul_toVal, max_comm]; exact (max_eq_left (mem_upperRayIdeal_iff.mp hx)).symm
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_upperRayIdeal_iff]

/-- Every ideal of `MinMaxSemiring` is `upperRayIdeal s` for some `s : WithBot (WithTop ℕ)`. -/
theorem exists_eq_upperRayIdeal (I : Ideal MinMaxSemiring) :
    ∃ s : WithBot (WithTop ℕ), I = upperRayIdeal s := by
  let S : Set (WithBot (WithTop ℕ)) := {v | ⟨v⟩ ∈ I}
  have hSne : S.Nonempty := ⟨⊤, show (⟨⊤⟩ : MinMaxSemiring) ∈ I from zero_toVal ▸ I.zero_mem⟩
  let s : WithBot (WithTop ℕ) := wellFounded_lt.min S hSne
  have hs_mem : ⟨s⟩ ∈ I := wellFounded_lt.min_mem S hSne
  have hs_le : ∀ v ∈ S, s ≤ v := fun _ hv ↦ WellFoundedLT.min_le hv
  refine ⟨s, ?_⟩
  ext x; rw [mem_upperRayIdeal_iff]
  refine ⟨fun hx ↦ hs_le x.toVal hx, fun hx ↦ ?_⟩
  have hmul : x = x * ⟨s⟩ := by ext; rw [mul_toVal]; exact (max_eq_left hx).symm
  exact hmul ▸ I.mul_mem_left x hs_mem

/-- `MinMaxSemiring` is Noetherian (every ideal is principal). -/
instance instIsNoetherianRing : IsNoetherianRing MinMaxSemiring := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨s, rfl⟩ := exists_eq_upperRayIdeal I
  rw [upperRayIdeal_eq_span]
  exact ⟨{⟨s⟩}, by simp⟩

/-- Every ideal of `MinMaxSemiring` is subtractive (`Ideal.IsSubtractive`). -/
instance ideal_isSubtractive (I : Ideal MinMaxSemiring) : I.IsSubtractive := by
  obtain ⟨s, rfl⟩ := exists_eq_upperRayIdeal I
  refine ⟨fun {x y} hxy _ ↦ ?_⟩
  rw [mem_upperRayIdeal_iff]
  exact (mem_upperRayIdeal_iff.mp hxy).trans (add_toVal x y ▸ min_le_left x.toVal y.toVal)

/-- `MinMaxSemiring` is a left subtractive semiring (`Semiring.IsLeftSubtractive`). -/
instance instIsLeftSubtractive : Semiring.IsLeftSubtractive MinMaxSemiring :=
  ⟨fun I ↦ ideal_isSubtractive I⟩

private lemma upperRayIdeal_le_iff {s t : WithBot (WithTop ℕ)} :
    upperRayIdeal s ≤ upperRayIdeal t ↔ t ≤ s :=
  ⟨fun h ↦ mem_upperRayIdeal_iff.mp (h (mem_upperRayIdeal_iff.mpr le_rfl)),
    fun h _ hx ↦ mem_upperRayIdeal_iff.mpr (h.trans (mem_upperRayIdeal_iff.mp hx))⟩

private lemma upperRayIdeal_lt_iff {s t : WithBot (WithTop ℕ)} :
    upperRayIdeal s < upperRayIdeal t ↔ t < s :=
  lt_iff_lt_of_le_iff_le' upperRayIdeal_le_iff upperRayIdeal_le_iff

private lemma eq_bot_of_lt_coe_zero {s : WithBot (WithTop ℕ)}
    (hlt : s < ((0 : ℕ) : WithTop ℕ)) : s = ⊥ := by
  cases s with
  | bot => rfl
  | coe _ => exfalso; exact not_le_of_gt (WithBot.coe_lt_coe.mp hlt) bot_le

/-- Prime ideals of `MinMaxSemiring` are precisely `upperRayIdeal s` for `↑(0 : ℕ) ≤ s`. -/
theorem isPrime_iff (P : Ideal MinMaxSemiring) :
    P.IsPrime ↔ ∃ s : WithBot (WithTop ℕ), ((0 : ℕ) : WithTop ℕ) ≤ s ∧ P = upperRayIdeal s := by
  constructor
  · intro hP
    obtain ⟨s, rfl⟩ := exists_eq_upperRayIdeal P
    refine ⟨s, ?_, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    apply hP.ne_top
    rw [eq_bot_of_lt_coe_zero hlt, upperRayIdeal_bot]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · have h1 : (1 : MinMaxSemiring) ∈ upperRayIdeal s := htop ▸ Submodule.mem_top
      rw [mem_upperRayIdeal_iff, one_toVal, le_bot_iff] at h1
      rw [h1] at hs
      exact absurd hs (not_le_of_gt (WithBot.bot_lt_coe _))
    · rw [mem_upperRayIdeal_iff, mul_toVal] at hab
      rcases le_total a.toVal b.toVal with h | h
      · right; rw [mem_upperRayIdeal_iff]; rwa [max_eq_right h] at hab
      · left; rw [mem_upperRayIdeal_iff]; rwa [max_eq_left h] at hab

/-- The unique maximal ideal of `MinMaxSemiring` is `upperRayIdeal ↑(0 : ℕ)`. -/
theorem isMaximal_iff (M : Ideal MinMaxSemiring) :
    M.IsMaximal ↔ M = upperRayIdeal (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  let m0 : Ideal MinMaxSemiring := upperRayIdeal (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
  have hm0_prime : m0.IsPrime := (isPrime_iff m0).mpr ⟨_, le_rfl, rfl⟩
  have hm0_max : m0.IsMaximal := by
    refine ⟨⟨hm0_prime.ne_top, fun K hK ↦ ?_⟩⟩
    obtain ⟨s, rfl⟩ := exists_eq_upperRayIdeal K
    rw [upperRayIdeal_lt_iff] at hK
    rw [eq_bot_of_lt_coe_zero hK, upperRayIdeal_bot]
  constructor
  · intro hM
    rcases (isPrime_iff M).mp hM.isPrime with ⟨s, hs, rfl⟩
    exact hM.eq_of_le hm0_prime.ne_top (upperRayIdeal_le_iff.mpr hs)
  · rintro rfl; exact hm0_max

/-- `MinMaxSemiring` is a local semiring. -/
instance instIsLocalRing : IsLocalRing MinMaxSemiring :=
  IsLocalRing.of_unique_max_ideal
    ⟨upperRayIdeal (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)),
      (isMaximal_iff _).mpr rfl, fun M hM ↦ (isMaximal_iff M).mp hM⟩

/-- The unique minimal prime ideal of `MinMaxSemiring` is `⊥ = upperRayIdeal ⊤`. -/
theorem minimalPrimes_eq : minimalPrimes MinMaxSemiring = {⊥} := by
  have hbot : (⊥ : Ideal MinMaxSemiring).IsPrime := Ideal.isPrime_bot
  ext P
  constructor
  · intro hP; exact le_antisymm (hP.2 ⟨hbot, bot_le⟩ bot_le) bot_le
  · rintro rfl; exact ⟨⟨hbot, bot_le⟩, fun _ _ _ ↦ bot_le⟩

/-- The sequence `n ↦ upperRayIdeal ↑n` is strictly decreasing. -/
theorem strictAnti_upperRayIdeal_nat :
    StrictAnti (fun n : ℕ ↦ upperRayIdeal (((n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))) :=
  fun _ _ hmn ↦ upperRayIdeal_lt_iff.mpr (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hmn))

/-- `MinMaxSemiring` is not Artinian (the chain `G₀ > G₁ > G₂ > ...` is strictly descending). -/
theorem not_isArtinianRing : ¬ IsArtinianRing MinMaxSemiring := by
  intro hart
  have : IsArtinianRing MinMaxSemiring := hart
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n : ℕ ↦ OrderDual.toDual
      (upperRayIdeal (((n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))),
      fun _ _ hmn ↦ strictAnti_upperRayIdeal_nat.antitone hmn⟩ :
      ℕ →o (Ideal MinMaxSemiring)ᵒᵈ)
  have heq : upperRayIdeal (((n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) =
      upperRayIdeal ((((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))) :=
    hn (n + 1) (Nat.le_succ n)
  exact absurd heq (strictAnti_upperRayIdeal_nat (Nat.lt_succ_self n)).ne'

/-- `MinMaxSemiring` has infinite Krull dimension (`ringKrullDim = ⊤`). -/
theorem ringKrullDim_eq_top : ringKrullDim MinMaxSemiring = ⊤ := by
  rw [ringKrullDim, Order.krullDim_eq_top_iff]
  refine ⟨fun n ↦ ⟨⟨n, fun i ↦ ⟨upperRayIdeal (((n - i.1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)),
    (isPrime_iff _).mpr ⟨_, WithBot.coe_le_coe.mpr bot_le, rfl⟩⟩, fun i ↦ ?_⟩, rfl⟩⟩
  change upperRayIdeal (((n - i.castSucc.1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) <
    upperRayIdeal (((n - i.succ.1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
  rw [upperRayIdeal_lt_iff]
  have hlt : n - i.succ.1 < n - i.castSucc.1 := by
    change n - (i.1 + 1) < n - i.1
    omega
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hlt)

/-- `MinMaxSemiring` is not Krull `0`-dimensional. -/
theorem not_krullDimLE_zero : ¬ Ring.KrullDimLE 0 MinMaxSemiring := by
  intro h
  have h0 : ringKrullDim MinMaxSemiring ≤ 0 := by
    simpa only [Nat.cast_zero] using Ring.krullDimLE_iff.mp h
  rw [ringKrullDim_eq_top] at h0
  exact absurd h0 (by decide)

end MinMaxSemiring

/-! ### 2. Reverse-Ordered Max–Min Semiring: Artinian, Not Noetherian, Infinite Krull Dimension -/

/-- The commutative proper semidomain `ℕ ∪ {∞}` (`WithTop ℕ`) with addition `max` (zero element
`0`) and multiplication `min` (unit element `∞ = ⊤`). -/
@[ext]
structure MaxMinSemiring : Type where
  /-- Underlying value in `WithTop ℕ`. -/
  toVal : WithTop ℕ
  deriving DecidableEq

namespace MaxMinSemiring

instance instZero : Zero MaxMinSemiring := ⟨⟨0⟩⟩
instance instOne : One MaxMinSemiring := ⟨⟨⊤⟩⟩
instance instAdd : Add MaxMinSemiring := ⟨fun a b ↦ ⟨max a.toVal b.toVal⟩⟩
instance instMul : Mul MaxMinSemiring := ⟨fun a b ↦ ⟨min a.toVal b.toVal⟩⟩

/-- Underlying value of `0` in `MaxMinSemiring`. -/
@[simp] theorem zero_toVal : (0 : MaxMinSemiring).toVal = 0 := by rfl

/-- Underlying value of `1` in `MaxMinSemiring`. -/
@[simp] theorem one_toVal : (1 : MaxMinSemiring).toVal = ⊤ := by rfl

/-- Underlying value of `a + b` in `MaxMinSemiring`. -/
@[simp] theorem add_toVal (a b : MaxMinSemiring) : (a + b).toVal = max a.toVal b.toVal := by rfl

/-- Underlying value of `a * b` in `MaxMinSemiring`. -/
@[simp] theorem mul_toVal (a b : MaxMinSemiring) : (a * b).toVal = min a.toVal b.toVal := by rfl

instance instCommSemiring : CommSemiring MaxMinSemiring where
  add a b := ⟨max a.toVal b.toVal⟩
  add_assoc a b c := by ext; exact max_assoc a.toVal b.toVal c.toVal
  zero := ⟨0⟩
  zero_add a := by ext; exact max_eq_right bot_le
  add_zero a := by ext; exact max_eq_left bot_le
  nsmul := nsmulRec
  add_comm a b := by ext; exact max_comm a.toVal b.toVal
  mul a b := ⟨min a.toVal b.toVal⟩
  left_distrib a b c := by ext; exact min_max_distrib_left a.toVal b.toVal c.toVal
  right_distrib a b c := by ext; exact min_max_distrib_right a.toVal b.toVal c.toVal
  zero_mul a := by ext; exact min_eq_left bot_le
  mul_zero a := by ext; exact min_eq_right bot_le
  mul_assoc a b c := by ext; exact min_assoc a.toVal b.toVal c.toVal
  one := ⟨⊤⟩
  one_mul a := by ext; exact min_eq_right le_top
  mul_one a := by ext; exact min_eq_left le_top
  npow := npowRec
  mul_comm a b := by ext; exact min_comm a.toVal b.toVal

instance instNontrivial : Nontrivial MaxMinSemiring :=
  ⟨⟨0, 1, fun h ↦ absurd (congrArg toVal h) (by simp)⟩⟩

instance instNoZeroDivisors : NoZeroDivisors MaxMinSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h : min a.toVal b.toVal = ⊥ := by
      simpa only [mul_toVal, zero_toVal, ← bot_eq_zero] using congrArg toVal hab
    exact (min_eq_bot.mp h).imp (fun ha ↦ MaxMinSemiring.ext ha) (fun hb ↦ MaxMinSemiring.ext hb)

instance instIsReduced : IsReduced MaxMinSemiring where
  eq_zero x := fun ⟨n, hn⟩ ↦ by
    induction n with
    | zero => rw [pow_zero] at hn; exact False.elim (one_ne_zero hn)
    | succ n ih =>
      rw [pow_succ] at hn
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hn with h | h
      · exact ih h
      · exact h

/-- `MaxMinSemiring` is a proper semiring (`1` has no additive inverse). -/
theorem not_exists_one_add_eq_zero : ¬ ∃ x : MaxMinSemiring, (1 : MaxMinSemiring) + x = 0 := by
  rintro ⟨x, hx⟩
  have h : max (⊤ : WithTop ℕ) x.toVal = 0 := by
    simpa only [add_toVal, one_toVal, zero_toVal] using congrArg toVal hx
  rw [max_eq_left le_top] at h
  exact absurd h WithTop.top_ne_zero

/-- Every element of `MaxMinSemiring` is additively idempotent (`x + x = x`). -/
theorem add_self (x : MaxMinSemiring) : x + x = x := by
  ext; rw [add_toVal, max_self]

/-- Every element of `MaxMinSemiring` is multiplicatively idempotent (`x * x = x`). -/
theorem mul_self (x : MaxMinSemiring) : x * x = x := by
  ext; rw [mul_toVal, min_self]

/-- `MaxMinSemiring` is idempotent (`x + x = x` and `x * x = x`). -/
instance instIsIdempotent : Semiring.IsIdempotent MaxMinSemiring where
  add_idem := add_self
  mul_idem := mul_self

/-- `MaxMinSemiring` is von Neumann regular. -/
theorem isVonNeumannRegular : Semiring.IsVonNeumannRegular MaxMinSemiring := inferInstance

/-- `MaxMinSemiring` is $\pi$-regular. -/
theorem isPiRegular : Semiring.IsPiRegular MaxMinSemiring := inferInstance

/-- The lower-ray ideal `J_n = {x : MaxMinSemiring | x.toVal ≤ n}` for `n : ℕ`. -/
def lowerRayIdeal (n : ℕ) : Ideal MaxMinSemiring where
  carrier := {x : MaxMinSemiring | x.toVal ≤ (n : WithTop ℕ)}
  zero_mem' := by change (0 : MaxMinSemiring).toVal ≤ (n : WithTop ℕ); rw [zero_toVal]; exact bot_le
  add_mem' {a b} ha hb := by
    change (a + b).toVal ≤ (n : WithTop ℕ)
    rw [add_toVal]
    exact max_le ha hb
  smul_mem' c x hx := by
    change (c * x).toVal ≤ (n : WithTop ℕ)
    rw [mul_toVal]
    exact (min_le_right _ _).trans hx

/-- Membership characterization for `MaxMinSemiring.lowerRayIdeal`. -/
@[simp] theorem mem_lowerRayIdeal_iff {n : ℕ} {x : MaxMinSemiring} :
    x ∈ lowerRayIdeal n ↔ x.toVal ≤ (n : WithTop ℕ) := by rfl

/-- `lowerRayIdeal 0` is the zero ideal `⊥` (`J_0 = {0}`). -/
@[simp] theorem lowerRayIdeal_zero : lowerRayIdeal 0 = ⊥ := by
  ext x
  rw [mem_lowerRayIdeal_iff, Submodule.mem_bot, Nat.cast_zero, ← bot_eq_zero, le_bot_iff,
    bot_eq_zero, MaxMinSemiring.ext_iff, zero_toVal]

/-- The unique maximal ideal `ℕ = {x : MaxMinSemiring | x.toVal < ⊤}` of finite elements. -/
def finiteIdeal : Ideal MaxMinSemiring where
  carrier := {x : MaxMinSemiring | x.toVal < ⊤}
  zero_mem' := by
    change (0 : MaxMinSemiring).toVal < ⊤
    rw [zero_toVal]
    exact WithTop.coe_lt_top 0
  add_mem' {a b} ha hb := by
    change (a + b).toVal < ⊤
    rw [add_toVal]
    exact max_lt ha hb
  smul_mem' c x hx := by
    change (c * x).toVal < ⊤
    rw [mul_toVal]
    exact (min_le_right _ _).trans_lt hx

/-- Membership characterization for `MaxMinSemiring.finiteIdeal`. -/
@[simp] theorem mem_finiteIdeal_iff {x : MaxMinSemiring} : x ∈ finiteIdeal ↔ x.toVal < ⊤ := by rfl

/-- The supremum of the lower-ray ideals `lowerRayIdeal n` (`n : ℕ`) equals `finiteIdeal`. -/
theorem iSup_lowerRayIdeal_eq_finiteIdeal : (⨆ n : ℕ, lowerRayIdeal n) = finiteIdeal := by
  refine le_antisymm (iSup_le fun n _ hx ↦
    mem_finiteIdeal_iff.mpr ((mem_lowerRayIdeal_iff.mp hx).trans_lt (WithTop.coe_lt_top n))) ?_
  intro x hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (mem_finiteIdeal_iff.mp hx).ne
  exact Submodule.mem_iSup_of_mem n (mem_lowerRayIdeal_iff.mpr (hn ▸ le_rfl))

/-- Every ideal of `MaxMinSemiring` is `lowerRayIdeal n` for some `n : ℕ`, `finiteIdeal`, or `⊤`.
-/
theorem ideal_classification (I : Ideal MaxMinSemiring) :
    (∃ n : ℕ, I = lowerRayIdeal n) ∨ I = finiteIdeal ∨ I = ⊤ := by
  classical
  by_cases h1 : (1 : MaxMinSemiring) ∈ I
  · exact Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr h1))
  · by_cases hbdd : ∃ N : ℕ, ∀ x ∈ I, x.toVal ≤ (N : WithTop ℕ)
    · obtain ⟨N, hN⟩ := hbdd
      let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ (⟨k⟩ : MaxMinSemiring) ∈ I)
      have h0mem : (⟨(0 : ℕ)⟩ : MaxMinSemiring) ∈ I :=
        show (⟨((0 : ℕ) : WithTop ℕ)⟩ : MaxMinSemiring) ∈ I from
          (show (0 : MaxMinSemiring) = ⟨((0 : ℕ) : WithTop ℕ)⟩ from rfl) ▸ I.zero_mem
      have h0S : 0 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), h0mem⟩
      let m := S.max' ⟨0, h0S⟩
      have hm_mem : (⟨m⟩ : MaxMinSemiring) ∈ I :=
        (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
      refine Or.inl ⟨m, ?_⟩
      ext x; rw [mem_lowerRayIdeal_iff]
      constructor
      · intro hx
        have hx_ne : x.toVal ≠ ⊤ := fun htop ↦
          h1 ((show (1 : MaxMinSemiring) = x from MaxMinSemiring.ext htop.symm) ▸ hx)
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hx_ne
        have hk_le_N : k ≤ N := WithTop.coe_le_coe.mp (hk ▸ hN x hx)
        have hxk : (⟨k⟩ : MaxMinSemiring) = x := MaxMinSemiring.ext hk
        have hk_mem : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_N), hxk.symm ▸ hx⟩
        exact hk ▸ WithTop.coe_le_coe.mpr (Finset.le_max' S k hk_mem)
      · intro hx
        have hmul : x = x * ⟨m⟩ := by ext; rw [mul_toVal]; exact (min_eq_left hx).symm
        exact hmul ▸ I.mul_mem_left x hm_mem
    · refine Or.inr (Or.inl ?_)
      push Not at hbdd
      ext x; rw [mem_finiteIdeal_iff]
      constructor
      · intro hx
        exact lt_top_iff_ne_top.mpr fun htop ↦
          h1 ((show (1 : MaxMinSemiring) = x from MaxMinSemiring.ext htop.symm) ▸ hx)
      · intro hx
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hx.ne
        obtain ⟨y, hyI, hky⟩ := hbdd k
        have hmul : x = x * y := by ext; rw [mul_toVal]; exact (min_eq_left (hk ▸ hky.le)).symm
        exact hmul ▸ I.mul_mem_left x hyI

/-- Every ideal of `MaxMinSemiring` is subtractive (`Ideal.IsSubtractive`). -/
instance ideal_isSubtractive (I : Ideal MaxMinSemiring) : I.IsSubtractive := by
  rcases ideal_classification I with ⟨n, rfl⟩ | rfl | rfl
  · refine ⟨fun {x y} hxy _ ↦ ?_⟩
    rw [mem_lowerRayIdeal_iff]
    exact (add_toVal x y ▸ le_max_left x.toVal y.toVal).trans (mem_lowerRayIdeal_iff.mp hxy)
  · refine ⟨fun {x y} hxy _ ↦ ?_⟩
    rw [mem_finiteIdeal_iff]
    exact lt_of_le_of_lt (add_toVal x y ▸ le_max_left x.toVal y.toVal) (mem_finiteIdeal_iff.mp hxy)
  · infer_instance

/-- `MaxMinSemiring` is a left subtractive semiring (`Semiring.IsLeftSubtractive`). -/
instance instIsLeftSubtractive : Semiring.IsLeftSubtractive MaxMinSemiring :=
  ⟨fun I ↦ ideal_isSubtractive I⟩

/-- `lowerRayIdeal` is strictly monotone in `n : ℕ`. -/
theorem strictMono_lowerRayIdeal : StrictMono lowerRayIdeal := by
  intro m n hmn
  refine lt_of_le_not_ge (fun _ hx ↦
    mem_lowerRayIdeal_iff.mpr ((mem_lowerRayIdeal_iff.mp hx).trans (WithTop.coe_le_coe.mpr hmn.le)))
    fun hge ↦ ?_
  have hmem : (⟨n⟩ : MaxMinSemiring) ∈ lowerRayIdeal m := hge (mem_lowerRayIdeal_iff.mpr le_rfl)
  exact hmn.not_ge (WithTop.coe_le_coe.mp (mem_lowerRayIdeal_iff.mp hmem))

private lemma lowerRayIdeal_lt_finiteIdeal (n : ℕ) : lowerRayIdeal n < finiteIdeal :=
  lt_of_le_not_ge (fun _ hx ↦
    mem_finiteIdeal_iff.mpr ((mem_lowerRayIdeal_iff.mp hx).trans_lt (WithTop.coe_lt_top n)))
    fun hge ↦ by
      have hmem : (⟨((n + 1 : ℕ) : WithTop ℕ)⟩ : MaxMinSemiring) ∈ lowerRayIdeal n :=
        hge (mem_finiteIdeal_iff.mpr (WithTop.coe_lt_top (n + 1)))
      have hnat : n + 1 ≤ n := WithTop.coe_le_coe.mp (mem_lowerRayIdeal_iff.mp hmem)
      omega

private lemma finiteIdeal_lt_top : finiteIdeal < (⊤ : Ideal MaxMinSemiring) :=
  lt_of_le_not_ge le_top fun hge ↦
    (lt_irrefl _) (mem_finiteIdeal_iff.mp (hge Submodule.mem_top))

/-- Prime ideals of `MaxMinSemiring` are precisely `finiteIdeal` and `lowerRayIdeal n` (`n : ℕ`).
-/
theorem isPrime_iff (P : Ideal MaxMinSemiring) :
    P.IsPrime ↔ P = finiteIdeal ∨ ∃ n : ℕ, P = lowerRayIdeal n := by
  constructor
  · intro hP
    rcases ideal_classification P with ⟨n, rfl⟩ | rfl | rfl
    · exact Or.inr ⟨n, rfl⟩
    · exact Or.inl rfl
    · exact False.elim (hP.ne_top rfl)
  · rintro (rfl | ⟨n, rfl⟩)
    · refine ⟨finiteIdeal_lt_top.ne, fun {a b} hab ↦ ?_⟩
      rw [mem_finiteIdeal_iff, mul_toVal, min_lt_iff] at hab
      exact hab.imp (fun ha ↦ mem_finiteIdeal_iff.mpr ha) (fun hb ↦ mem_finiteIdeal_iff.mpr hb)
    · refine ⟨(lowerRayIdeal_lt_finiteIdeal n).ne_top, fun {a b} hab ↦ ?_⟩
      rw [mem_lowerRayIdeal_iff, mul_toVal] at hab
      rcases le_total a.toVal b.toVal with h | h
      · left; rw [mem_lowerRayIdeal_iff]; rwa [min_eq_left h] at hab
      · right; rw [mem_lowerRayIdeal_iff]; rwa [min_eq_right h] at hab

/-- The unique maximal ideal of `MaxMinSemiring` is `finiteIdeal`. -/
theorem isMaximal_iff (M : Ideal MaxMinSemiring) :
    M.IsMaximal ↔ M = finiteIdeal := by
  have hfin_max : finiteIdeal.IsMaximal := by
    refine ⟨⟨finiteIdeal_lt_top.ne, fun K hK ↦ ?_⟩⟩
    rcases ideal_classification K with ⟨n, rfl⟩ | rfl | rfl
    · exact False.elim ((lowerRayIdeal_lt_finiteIdeal n).not_gt hK)
    · exact False.elim (hK.ne rfl)
    · rfl
  constructor
  · intro hM
    rcases (isPrime_iff M).mp hM.isPrime with rfl | ⟨n, rfl⟩
    · rfl
    · exact False.elim ((lowerRayIdeal_lt_finiteIdeal n).ne
        (hM.eq_of_le finiteIdeal_lt_top.ne (lowerRayIdeal_lt_finiteIdeal n).le))
  · rintro rfl; exact hfin_max

/-- `MaxMinSemiring` is a local semiring. -/
instance instIsLocalRing : IsLocalRing MaxMinSemiring :=
  IsLocalRing.of_unique_max_ideal
    ⟨finiteIdeal, (isMaximal_iff _).mpr rfl, fun M hM ↦ (isMaximal_iff M).mp hM⟩

/-- The unique minimal prime ideal of `MaxMinSemiring` is `⊥ = lowerRayIdeal 0`. -/
theorem minimalPrimes_eq : minimalPrimes MaxMinSemiring = {⊥} := by
  have hbot : (⊥ : Ideal MaxMinSemiring).IsPrime := Ideal.isPrime_bot
  ext P
  constructor
  · intro hP; exact le_antisymm (hP.2 ⟨hbot, bot_le⟩ bot_le) bot_le
  · rintro rfl; exact ⟨⟨hbot, bot_le⟩, fun _ _ _ ↦ bot_le⟩

private lemma acc_lowerRayIdeal (k : ℕ) :
    Acc (· < · : Ideal MaxMinSemiring → Ideal MaxMinSemiring → Prop) (lowerRayIdeal k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine Acc.intro _ fun L hLk ↦ ?_
    rcases ideal_classification L with ⟨r, rfl⟩ | rfl | rfl
    · exact ih r (strictMono_lowerRayIdeal.lt_iff_lt.mp hLk)
    · exact False.elim ((lowerRayIdeal_lt_finiteIdeal k).not_gt hLk)
    · exact False.elim (not_top_lt (hLk.trans (lowerRayIdeal_lt_finiteIdeal k)))

/-- `MaxMinSemiring` is Artinian (every descending chain of ideals stabilizes). -/
instance instIsArtinianRing : IsArtinianRing MaxMinSemiring := by
  rw [isArtinianRing_iff, IsArtinian, WellFoundedLT]
  constructor
  intro I
  rcases ideal_classification I with ⟨n, rfl⟩ | rfl | rfl
  · exact acc_lowerRayIdeal n
  · refine Acc.intro _ fun J hJ ↦ ?_
    rcases ideal_classification J with ⟨n, rfl⟩ | rfl | rfl
    · exact acc_lowerRayIdeal n
    · exact False.elim (hJ.ne rfl)
    · exact False.elim (finiteIdeal_lt_top.not_gt hJ)
  · refine Acc.intro _ fun J hJ ↦ ?_
    rcases ideal_classification J with ⟨n, rfl⟩ | rfl | rfl
    · exact acc_lowerRayIdeal n
    · refine Acc.intro _ fun K hK ↦ ?_
      rcases ideal_classification K with ⟨n, rfl⟩ | rfl | rfl
      · exact acc_lowerRayIdeal n
      · exact False.elim (hK.ne rfl)
      · exact False.elim (finiteIdeal_lt_top.not_gt hK)
    · exact False.elim (hJ.ne rfl)

/-- `MaxMinSemiring` is not Noetherian (the chain `J₀ < J₁ < J₂ < ...` is strictly ascending). -/
theorem not_isNoetherianRing : ¬ IsNoetherianRing MaxMinSemiring := by
  intro hnoeth
  have : IsNoetherianRing MaxMinSemiring := hnoeth
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    ⟨lowerRayIdeal, strictMono_lowerRayIdeal.monotone⟩
  have heq := hn (n + 1) (Nat.le_succ n)
  exact (strictMono_lowerRayIdeal (Nat.lt_succ_self n)).ne heq

/-- `MaxMinSemiring` has infinite Krull dimension (`ringKrullDim = ⊤`). -/
theorem ringKrullDim_eq_top : ringKrullDim MaxMinSemiring = ⊤ := by
  rw [ringKrullDim, Order.krullDim_eq_top_iff]
  refine ⟨fun n ↦ ⟨⟨n, fun i ↦ ⟨lowerRayIdeal i.1, (isPrime_iff _).mpr (Or.inr ⟨i.1, rfl⟩)⟩,
    fun i ↦ ?_⟩, rfl⟩⟩
  change lowerRayIdeal i.castSucc.1 < lowerRayIdeal i.succ.1
  exact strictMono_lowerRayIdeal (Nat.lt_succ_self i.1)

/-- `MaxMinSemiring` is not Krull `0`-dimensional. -/
theorem not_krullDimLE_zero : ¬ Ring.KrullDimLE 0 MaxMinSemiring := by
  intro h
  have h0 : ringKrullDim MaxMinSemiring ≤ 0 := by
    simpa only [Nat.cast_zero] using Ring.krullDimLE_iff.mp h
  rw [ringKrullDim_eq_top] at h0
  exact absurd h0 (by decide)

end MaxMinSemiring

end Papers.arxiv_2510_22355

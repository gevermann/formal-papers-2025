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

public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2510_22355.SemiringSpectra

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# The Three-Element Chain Semiring Counterexample

This module formalizes the three-element commutative proper semidomain $S = \{0, a, 1\}$ with
addition $\max$ and multiplication $\min$ ($0 < a < 1$) from Section 2 (and its quarter-separation
application in Section 3) of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top
Lattices"*, `arXiv:2510.22355v1`, under standard Lean axioms:

1. **Algebraic structure**: `ThreeChainSemiring` is a three-element commutative proper semidomain
   (`CommSemiring`, `NoZeroDivisors`, `IsReduced`, `not_exists_one_add_eq_zero`, `not_isUnit_mid`)
   that is left subtractive (`Semiring.IsLeftSubtractive`), local (`IsLocalRing` with unique
   maximal ideal `midIdeal = {0, a}`), idempotent (`Semiring.IsIdempotent`, hence von Neumann
   regular and $\pi$-regular), finite, Artinian, and Noetherian, with non-nil Jacobson radical
   `Ideal.semiringJacobson ThreeChainSemiring = midIdeal`.
2. **Extremality and spectral topology**: `ThreeChainSemiring` is simultaneously `FMin`, `AMin`,
   `FMax`, and `BMax`, with discrete `MinimalSpectrum` and `MaximalSpectrum`, yet its two-point
   Zariski spectrum `PrimeSpectrum ThreeChainSemiring = {botPoint, midPoint}` has open sets
   `{∅, Set.univ, {botPoint}}`, Krull dimension `1`, and is $T_{\frac{1}{2}}$ (hence $T_0$) while
   failing $T_{\frac{3}{4}}$, $T_1$, and discreteness.

## Main declarations

- `Papers.«arxiv-2510.22355».ThreeChainSemiring`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.midIdeal`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.instIsIdempotent`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.instIsLeftSubtractive`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.instIsLocalRing`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.instIsArtinianRing`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.instIsNoetherianRing`.
- `Papers.«arxiv-2510.22355».ThreeChainSemiring.isFMinSemiring`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.isAMinSemiring`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.isFMaxSemiring`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.isBMaxSemiring`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.semiringJacobson_eq_midIdeal`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.not_forall_mem_semiringJacobson_isNilpotent`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.not_isNilpotent_semiringJacobson`.
- `Papers.«arxiv-2510.22355».ThreeChainSemiring.discreteTopology_minimalSpectrum`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.discreteTopology_maximalSpectrum_induced`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.isOpen_primeSpectrum_iff`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.not_discreteTopology_primeSpectrum`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.not_t1Space_primeSpectrum`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.ringKrullDim_eq_one`,
  `Papers.«arxiv-2510.22355».ThreeChainSemiring.not_krullDimLE_zero`,
`Papers.«arxiv-2510.22355».ThreeChainSemiring.tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 2,
  lines 1344--1403, and Section 3, lines 2267--2276):
  - Example 2.29 (`\label{S3}`, items 1--10): `ThreeChainSemiring` and all algebraic, radical,
    extremality, Krull-dimension, and Zariski-topology properties.
  - Example 3.23 (`\label{DVR}`, Case I concrete semiring witness):
    `tHalfSpace_primeSpectrum`, `not_tThreeQuarterSpace_primeSpectrum`,
    `tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal

/-- The three-element commutative proper semidomain `{0, a, 1}` with addition `max` and
multiplication `min` under `0 < a < 1`. -/
inductive ThreeChainSemiring : Type
  | zero | mid | one
  deriving DecidableEq, Repr

namespace ThreeChainSemiring

/-- Addition operation (`max` under `zero < mid < one`) on `ThreeChainSemiring`. -/
def addOp : ThreeChainSemiring → ThreeChainSemiring → ThreeChainSemiring
  | zero, x => x
  | x, zero => x
  | mid, mid => mid
  | mid, one => one
  | one, mid => one
  | one, one => one

/-- Multiplication operation (`min` under `zero < mid < one`) on `ThreeChainSemiring`. -/
def mulOp : ThreeChainSemiring → ThreeChainSemiring → ThreeChainSemiring
  | zero, _ => zero
  | _, zero => zero
  | mid, mid => mid
  | mid, one => mid
  | one, mid => mid
  | one, one => one

instance instZero : Zero ThreeChainSemiring := ⟨zero⟩
instance instOne : One ThreeChainSemiring := ⟨one⟩
instance instAdd : Add ThreeChainSemiring := ⟨addOp⟩
instance instMul : Mul ThreeChainSemiring := ⟨mulOp⟩

instance instCommSemiring : CommSemiring ThreeChainSemiring where
  add := addOp
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := zero
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := mulOp
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  npow := npowRec
  mul_comm a b := by cases a <;> cases b <;> rfl

private lemma zero_eq : (0 : ThreeChainSemiring) = zero := by rfl
private lemma one_eq : (1 : ThreeChainSemiring) = one := by rfl
private lemma add_eq (a b : ThreeChainSemiring) : a + b = addOp a b := by rfl
private lemma mul_eq (a b : ThreeChainSemiring) : a * b = mulOp a b := by rfl

instance instFintype : Fintype ThreeChainSemiring :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun | 0 => zero | 1 => mid | 2 => one,
     fun | zero => 0 | mid => 1 | one => 2,
     fun i ↦ by fin_cases i <;> rfl,
     fun x ↦ by cases x <;> rfl⟩

/-- `ThreeChainSemiring` has cardinality `3`. -/
theorem card_eq_three : Fintype.card ThreeChainSemiring = 3 := by
  have : Fintype.card ThreeChainSemiring = Fintype.card (Fin 3) :=
    Fintype.card_congr
      ⟨fun | zero => 0 | mid => 1 | one => 2,
       fun | 0 => zero | 1 => mid | 2 => one,
       fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  simpa using this

instance instNontrivial : Nontrivial ThreeChainSemiring := ⟨⟨zero, one, by decide⟩⟩

instance instNoZeroDivisors : NoZeroDivisors ThreeChainSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    rw [zero_eq, mul_eq] at hab
    cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hab

/-- `ThreeChainSemiring` is a proper semiring (`1` has no additive inverse). -/
theorem not_exists_one_add_eq_zero : ¬ ∃ x : ThreeChainSemiring, (1 : ThreeChainSemiring) + x = 0 :=
  fun ⟨x, hx⟩ ↦ by rw [one_eq, zero_eq, add_eq] at hx; cases x <;> cases hx

/-- The nonzero non-unit element `mid` has no additive inverse in `ThreeChainSemiring`. -/
theorem not_exists_mid_add_eq_zero : ¬ ∃ x : ThreeChainSemiring, mid + x = 0 :=
  fun ⟨x, hx⟩ ↦ by rw [zero_eq, add_eq] at hx; cases x <;> cases hx

/-- `mid` is not a multiplicative unit in `ThreeChainSemiring`. -/
theorem not_isUnit_mid : ¬ IsUnit mid := by
  rintro ⟨⟨val, inv, hvi, _⟩, hval⟩
  change val = mid at hval
  subst hval
  rw [one_eq, mul_eq] at hvi
  cases inv <;> cases hvi

/-- Every element of `ThreeChainSemiring` is additively idempotent (`x + x = x`). -/
theorem add_self (x : ThreeChainSemiring) : x + x = x := by
  rw [add_eq]; cases x <;> rfl

/-- Every element of `ThreeChainSemiring` is multiplicatively idempotent (`x * x = x`). -/
theorem mul_self (x : ThreeChainSemiring) : x * x = x := by
  rw [mul_eq]; cases x <;> rfl

/-- `ThreeChainSemiring` is idempotent (`x + x = x` and `x * x = x`). -/
instance instIsIdempotent : Semiring.IsIdempotent ThreeChainSemiring where
  add_idem := add_self
  mul_idem := mul_self

/-- `ThreeChainSemiring` is von Neumann regular. -/
theorem isVonNeumannRegular : Semiring.IsVonNeumannRegular ThreeChainSemiring := inferInstance

/-- `ThreeChainSemiring` is $\pi$-regular. -/
theorem isPiRegular : Semiring.IsPiRegular ThreeChainSemiring := inferInstance

private lemma mid_pow_eq (n : ℕ) (hn : 1 ≤ n) : mid ^ n = mid := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ, ih (Nat.succ_pos _), mul_eq]; rfl

instance instIsReduced : IsReduced ThreeChainSemiring where
  eq_zero x := fun ⟨n, hn⟩ ↦ by
    cases x with
    | zero => rfl
    | mid =>
      rcases n with _ | n
      · rw [pow_zero] at hn; cases hn
      · rw [mid_pow_eq (n + 1) (Nat.succ_pos _), zero_eq] at hn; cases hn
    | one => rw [← one_eq, one_pow, zero_eq] at hn; cases hn

/-- The unique nonzero proper ideal `{0, a}` of `ThreeChainSemiring`. -/
def midIdeal : Ideal ThreeChainSemiring where
  carrier := {zero, mid}
  zero_mem' := Or.inl rfl
  add_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp [add_eq, addOp]
  smul_mem' := by rintro c x (rfl | rfl) <;> cases c <;> simp [smul_eq_mul, mul_eq, mulOp]

/-- Membership characterization for `ThreeChainSemiring.midIdeal`. -/
@[simp] theorem mem_midIdeal_iff (x : ThreeChainSemiring) : x ∈ midIdeal ↔ x = zero ∨ x = mid := by
  rfl

/-- `ThreeChainSemiring.mid` belongs to `ThreeChainSemiring.midIdeal`. -/
theorem mid_mem_midIdeal : mid ∈ midIdeal := Or.inr rfl

private lemma one_notMem_midIdeal : one ∉ midIdeal := by simp [mem_midIdeal_iff]

/-- Every ideal of `ThreeChainSemiring` is `⊥`, `midIdeal`, or `⊤`. -/
theorem ideal_eq_bot_or_midIdeal_or_top (I : Ideal ThreeChainSemiring) :
    I = ⊥ ∨ I = midIdeal ∨ I = ⊤ := by
  by_cases h1 : one ∈ I
  · exact Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr h1))
  · by_cases hmid : mid ∈ I
    · refine Or.inr (Or.inl ?_)
      ext x; rw [mem_midIdeal_iff]
      cases x with
      | zero => exact iff_of_true I.zero_mem (Or.inl rfl)
      | mid => exact iff_of_true hmid (Or.inr rfl)
      | one => exact iff_of_false h1 (by simp)
    · refine Or.inl ?_
      ext x; rw [Submodule.mem_bot, zero_eq]
      cases x with
      | zero => exact iff_of_true I.zero_mem rfl
      | mid => exact iff_of_false hmid (by decide)
      | one => exact iff_of_false h1 (by decide)

private lemma bot_lt_midIdeal : (⊥ : Ideal ThreeChainSemiring) < midIdeal :=
  lt_of_le_not_ge bot_le fun h ↦ by
    have hmem : mid ∈ (⊥ : Ideal ThreeChainSemiring) := h mid_mem_midIdeal
    rw [Submodule.mem_bot, zero_eq] at hmem; cases hmem

/-- `midIdeal` is a prime ideal of `ThreeChainSemiring`. -/
theorem midIdeal_isPrime : midIdeal.IsPrime :=
  ⟨fun h ↦ one_notMem_midIdeal (h ▸ Submodule.mem_top), fun {x y} hxy ↦ by
    change x * y ∈ midIdeal at hxy
    rw [mem_midIdeal_iff, mul_eq] at hxy
    cases x <;> cases y <;> simp_all [mem_midIdeal_iff, mulOp]⟩

/-- `midIdeal` is a maximal ideal of `ThreeChainSemiring`. -/
theorem midIdeal_isMaximal : midIdeal.IsMaximal := by
  refine ⟨⟨fun h ↦ one_notMem_midIdeal (h ▸ Submodule.mem_top), fun J hJ ↦ ?_⟩⟩
  rcases ideal_eq_bot_or_midIdeal_or_top J with rfl | rfl | rfl
  · exact False.elim (bot_lt_midIdeal.not_gt hJ)
  · exact False.elim (hJ.ne rfl)
  · rfl

/-- Prime ideals of `ThreeChainSemiring` are precisely `⊥` and `midIdeal`. -/
theorem isPrime_iff (P : Ideal ThreeChainSemiring) : P.IsPrime ↔ P = ⊥ ∨ P = midIdeal := by
  constructor
  · intro hP
    rcases ideal_eq_bot_or_midIdeal_or_top P with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hP.ne_top rfl)
  · rintro (rfl | rfl)
    · exact Ideal.isPrime_bot
    · exact midIdeal_isPrime

/-- Maximal ideals of `ThreeChainSemiring` are precisely `{midIdeal}`. -/
theorem isMaximal_iff (M : Ideal ThreeChainSemiring) : M.IsMaximal ↔ M = midIdeal := by
  constructor
  · intro hM
    rcases ideal_eq_bot_or_midIdeal_or_top M with rfl | rfl | rfl
    · exact False.elim (bot_lt_midIdeal.ne (hM.eq_of_le midIdeal_isMaximal.ne_top bot_le))
    · rfl
    · exact False.elim (hM.ne_top rfl)
  · rintro rfl; exact midIdeal_isMaximal

/-- Every ideal of `ThreeChainSemiring` is subtractive (`Ideal.IsSubtractive`). -/
instance ideal_isSubtractive (I : Ideal ThreeChainSemiring) : I.IsSubtractive := by
  rcases ideal_eq_bot_or_midIdeal_or_top I with rfl | rfl | rfl
  · infer_instance
  · refine ⟨fun {x y} hxy _ ↦ ?_⟩
    change x + y ∈ midIdeal at hxy
    rw [mem_midIdeal_iff, add_eq] at hxy
    cases x <;> cases y <;> simp_all [mem_midIdeal_iff, addOp]
  · infer_instance

/-- `ThreeChainSemiring` is a left subtractive semiring (`Semiring.IsLeftSubtractive`). -/
instance instIsLeftSubtractive : Semiring.IsLeftSubtractive ThreeChainSemiring :=
  ⟨fun I ↦ ideal_isSubtractive I⟩

/-- `ThreeChainSemiring` is a local semiring with unique maximal ideal `midIdeal`. -/
instance instIsLocalRing : IsLocalRing ThreeChainSemiring :=
  IsLocalRing.of_unique_max_ideal ⟨midIdeal, midIdeal_isMaximal, fun M hM ↦ (isMaximal_iff M).mp hM⟩

/-- The unique maximal ideal of `ThreeChainSemiring` is `midIdeal`. -/
theorem maximalIdeal_eq_midIdeal : IsLocalRing.maximalIdeal ThreeChainSemiring = midIdeal :=
  (IsLocalRing.eq_maximalIdeal midIdeal_isMaximal).symm

/-- `ThreeChainSemiring` is Artinian (it has only three ideals). -/
instance instIsArtinianRing : IsArtinianRing ThreeChainSemiring := by
  rw [isArtinianRing_iff, IsArtinian]
  have : Finite (Ideal ThreeChainSemiring) :=
    Finite.of_injective (fun I : Ideal ThreeChainSemiring ↦ (I : Set ThreeChainSemiring))
      SetLike.coe_injective
  exact inferInstance

/-- `ThreeChainSemiring` is Noetherian. -/
instance instIsNoetherianRing : IsNoetherianRing ThreeChainSemiring := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  rcases ideal_eq_bot_or_midIdeal_or_top I with rfl | rfl | rfl
  · exact Submodule.fg_bot
  · refine ⟨{mid}, ?_⟩
    rw [Finset.coe_singleton]
    refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mid_mem_midIdeal)) ?_
    rintro x (rfl | rfl)
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span rfl
  · exact ⟨{one}, by rw [Finset.coe_singleton, ← one_eq, Ideal.span_singleton_one]⟩

/-- `mid` is not nilpotent, so the maximal ideal `midIdeal` is not a nil ideal. -/
theorem not_isNilpotent_mid : ¬ IsNilpotent mid := by
  rintro ⟨n, hn⟩
  rcases n with _ | n
  · rw [pow_zero] at hn; cases hn
  · rw [mid_pow_eq (n + 1) (Nat.succ_pos _), zero_eq] at hn; cases hn

/-- The semiring Jacobson radical of `ThreeChainSemiring` equals `midIdeal`. -/
theorem semiringJacobson_eq_midIdeal : Ideal.semiringJacobson ThreeChainSemiring = midIdeal := by
  rw [Ideal.semiringJacobson_def]
  have hset : {M : Ideal ThreeChainSemiring | M.IsMaximal} = {midIdeal} := by
    ext M; exact isMaximal_iff M
  rw [hset, sInf_singleton]

/-- `Ideal.semiringJacobson ThreeChainSemiring` is not a nil ideal (`mid` lies in it and is not
nilpotent). -/
theorem not_forall_mem_semiringJacobson_isNilpotent :
    ¬ ∀ x ∈ Ideal.semiringJacobson ThreeChainSemiring, IsNilpotent x := by
  intro hall
  refine not_isNilpotent_mid (hall mid ?_)
  rw [semiringJacobson_eq_midIdeal]
  exact mid_mem_midIdeal

/-- `Ideal.semiringJacobson ThreeChainSemiring` is not nilpotent. -/
theorem not_isNilpotent_semiringJacobson :
    ¬ IsNilpotent (Ideal.semiringJacobson ThreeChainSemiring) := by
  rw [semiringJacobson_eq_midIdeal]
  rintro ⟨n, hn⟩
  have hpow : mid ^ n ∈ midIdeal ^ n := Submodule.pow_mem_pow midIdeal mid_mem_midIdeal n
  rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hpow
  exact not_isNilpotent_mid ⟨n, hpow⟩

/-- The prime point `⊥` in `PrimeSpectrum ThreeChainSemiring`. -/
def botPoint : PrimeSpectrum ThreeChainSemiring := ⟨⊥, Ideal.isPrime_bot⟩

/-- Explicit unfolding of `ThreeChainSemiring.botPoint`. -/
theorem botPoint_def : botPoint = ⟨⊥, Ideal.isPrime_bot⟩ := by rfl

/-- Underlying ideal of `ThreeChainSemiring.botPoint`. -/
@[simp] theorem botPoint_asIdeal : botPoint.asIdeal = ⊥ := by rfl

/-- The maximal prime point `midIdeal` in `PrimeSpectrum ThreeChainSemiring`. -/
def midPoint : PrimeSpectrum ThreeChainSemiring := ⟨midIdeal, midIdeal_isPrime⟩

/-- Explicit unfolding of `ThreeChainSemiring.midPoint`. -/
theorem midPoint_def : midPoint = ⟨midIdeal, midIdeal_isPrime⟩ := by rfl

/-- Underlying ideal of `ThreeChainSemiring.midPoint`. -/
@[simp] theorem midPoint_asIdeal : midPoint.asIdeal = midIdeal := by rfl

/-- `botPoint` and `midPoint` are distinct points of `PrimeSpectrum ThreeChainSemiring`. -/
theorem botPoint_ne_midPoint : botPoint ≠ midPoint :=
  fun h ↦ bot_lt_midIdeal.ne (by simpa using congrArg PrimeSpectrum.asIdeal h)

/-- Every point of `PrimeSpectrum ThreeChainSemiring` is either `botPoint` or `midPoint`. -/
theorem eq_botPoint_or_midPoint (p : PrimeSpectrum ThreeChainSemiring) :
    p = botPoint ∨ p = midPoint :=
  ((isPrime_iff p.asIdeal).mp p.isPrime).imp
    (fun h ↦ PrimeSpectrum.ext (h.trans botPoint_asIdeal.symm))
    (fun h ↦ PrimeSpectrum.ext (h.trans midPoint_asIdeal.symm))

instance instFinitePrimeSpectrum : Finite (PrimeSpectrum ThreeChainSemiring) := by
  have hrange : Set.range (fun b : Bool ↦ if b then botPoint else midPoint) = Set.univ := by
    ext p; simp only [Set.mem_range, Set.mem_univ, iff_true]
    rcases eq_botPoint_or_midPoint p with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  exact Set.finite_univ_iff.mp (hrange ▸ Set.finite_range _)

/-- `PrimeSpectrum ThreeChainSemiring` has cardinality `2`. -/
theorem natCard_primeSpectrum : Nat.card (PrimeSpectrum ThreeChainSemiring) = 2 := by
  classical
  let e : PrimeSpectrum ThreeChainSemiring ≃ Bool :=
    { toFun := fun p ↦ decide (p = botPoint)
      invFun := fun b ↦ if b then botPoint else midPoint
      left_inv := fun p ↦ by
        rcases eq_botPoint_or_midPoint p with rfl | rfl <;> simp [botPoint_ne_midPoint.symm]
      right_inv := fun b ↦ by cases b <;> simp [botPoint_ne_midPoint.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `MaximalSpectrum ThreeChainSemiring` has a unique element (`midIdeal`). -/
instance instUniqueMaximalSpectrum : Unique (MaximalSpectrum ThreeChainSemiring) := inferInstance

/-- `MaximalSpectrum ThreeChainSemiring` is finite (cardinality `1`). -/
theorem finite_maximalSpectrum : Finite (MaximalSpectrum ThreeChainSemiring) := inferInstance

/-- Minimal prime ideals of `ThreeChainSemiring` are `{⊥}`. -/
theorem minimalPrimes_eq : minimalPrimes ThreeChainSemiring = {⊥} := by
  ext P
  constructor
  · intro hP
    rcases (isPrime_iff P).mp hP.isPrime with rfl | rfl
    · rfl
    · exact False.elim (bot_lt_midIdeal.not_ge (hP.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le))
  · rintro rfl
    exact ⟨⟨Ideal.isPrime_bot, bot_le⟩, fun _ _ _ ↦ bot_le⟩

/-- `ThreeChainSemiring` is an `FMin`-semiring. -/
theorem isFMinSemiring : IsFMinSemiring ThreeChainSemiring := by
  rw [isFMinSemiring_def, minimalPrimes_eq]
  exact Set.finite_singleton _

/-- `ThreeChainSemiring` is an `AMin`-semiring. -/
theorem isAMinSemiring : IsAMinSemiring ThreeChainSemiring :=
  isFMinSemiring.isAMinSemiring

/-- `ThreeChainSemiring` is an `FMax`-semiring. -/
theorem isFMaxSemiring : IsFMaxSemiring ThreeChainSemiring :=
  (isFMaxSemiring_iff ThreeChainSemiring).mpr finite_maximalSpectrum

/-- `ThreeChainSemiring` is a `BMax`-semiring. -/
theorem isBMaxSemiring : IsBMaxSemiring ThreeChainSemiring :=
  ((isBMaxSemiring_tfae ThreeChainSemiring).out 4 1 rfl rfl).mp isFMaxSemiring

/-- `MinimalSpectrum ThreeChainSemiring` carries the discrete topology. -/
theorem discreteTopology_minimalSpectrum :
    DiscreteTopology (MinimalSpectrum ThreeChainSemiring) :=
  ((isAMinSemiring_tfae ThreeChainSemiring).out 1 2 rfl rfl).mp isAMinSemiring

/-- `MaximalSpectrum ThreeChainSemiring` carries the discrete topology under any topology. -/
theorem discreteTopology_maximalSpectrum
    (t : TopologicalSpace (MaximalSpectrum ThreeChainSemiring)) :
    @DiscreteTopology (MaximalSpectrum ThreeChainSemiring) t :=
  @Subsingleton.discreteTopology _ t inferInstance

/-- Endowed with the Zariski subspace topology induced from `PrimeSpectrum ThreeChainSemiring`,
`MaximalSpectrum ThreeChainSemiring` is discrete. -/
theorem discreteTopology_maximalSpectrum_induced :
    @DiscreteTopology (MaximalSpectrum ThreeChainSemiring)
      (PrimeSpectrum.zariskiTopology.induced MaximalSpectrum.toPrimeSpectrum) :=
  discreteTopology_maximalSpectrum _

private lemma zeroLocus_midIdeal_eq :
    PrimeSpectrum.zeroLocus (midIdeal : Set ThreeChainSemiring) = {midPoint} := by
  ext p
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
  rcases eq_botPoint_or_midPoint p with rfl | rfl
  · rw [botPoint_asIdeal]
    exact iff_of_false (fun h ↦ bot_lt_midIdeal.not_ge h) botPoint_ne_midPoint
  · rw [midPoint_asIdeal]
    exact iff_of_true le_rfl rfl

/-- The open subsets of `PrimeSpectrum ThreeChainSemiring` in the Zariski topology are precisely
`∅`, `Set.univ`, and `{botPoint}`. -/
theorem isOpen_primeSpectrum_iff (U : Set (PrimeSpectrum ThreeChainSemiring)) :
    IsOpen U ↔ U = ∅ ∨ U = Set.univ ∨ U = {botPoint} := by
  rw [← isClosed_compl_iff, PrimeSpectrum.isClosed_iff_zeroLocus_ideal]
  constructor
  · rintro ⟨I, hI⟩
    rcases ideal_eq_bot_or_midIdeal_or_top I with rfl | rfl | rfl
    · left
      have hzc : PrimeSpectrum.zeroLocus ((⊥ : Ideal ThreeChainSemiring) : Set ThreeChainSemiring) =
          Set.univ := by ext p; simp
      rw [hzc] at hI; exact Set.compl_univ_iff.mp hI
    · right; right
      rw [zeroLocus_midIdeal_eq] at hI
      ext p
      rcases eq_botPoint_or_midPoint p with rfl | rfl
      · have hnot : botPoint ∉ Uᶜ := fun h ↦ by
          rw [hI, Set.mem_singleton_iff] at h
          exact botPoint_ne_midPoint h
        simpa [Set.mem_compl_iff] using hnot
      · have hmem : midPoint ∈ Uᶜ := hI ▸ Set.mem_singleton midPoint
        simpa [Set.mem_compl_iff, botPoint_ne_midPoint.symm] using hmem
    · right; left
      have hzt : PrimeSpectrum.zeroLocus ((⊤ : Ideal ThreeChainSemiring) : Set ThreeChainSemiring) =
          ∅ := by ext p; simp
      rw [hzt] at hI; exact Set.compl_empty_iff.mp hI
  · rintro (rfl | rfl | rfl)
    · exact ⟨⊥, by ext p; simp⟩
    · exact ⟨⊤, by ext p; simp⟩
    · refine ⟨midIdeal, ?_⟩
      rw [zeroLocus_midIdeal_eq]
      ext p
      rcases eq_botPoint_or_midPoint p with rfl | rfl <;>
        simp [botPoint_ne_midPoint, botPoint_ne_midPoint.symm]

/-- `{botPoint}` is not closed in `PrimeSpectrum ThreeChainSemiring`. -/
theorem not_isClosed_singleton_botPoint :
    ¬ IsClosed ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring)) := by
  rw [← isOpen_compl_iff, isOpen_primeSpectrum_iff]
  have hcomp : ({botPoint}ᶜ : Set (PrimeSpectrum ThreeChainSemiring)) = {midPoint} := by
    ext p; rcases eq_botPoint_or_midPoint p with rfl | rfl <;>
      simp [botPoint_ne_midPoint, botPoint_ne_midPoint.symm]
  rw [hcomp]
  rintro (h | h | h)
  · exact Set.singleton_ne_empty midPoint h
  · exact botPoint_ne_midPoint (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ botPoint))
  · exact botPoint_ne_midPoint (Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton midPoint)).symm

/-- `{midPoint}` is closed in `PrimeSpectrum ThreeChainSemiring`. -/
theorem isClosed_singleton_midPoint :
    IsClosed ({midPoint} : Set (PrimeSpectrum ThreeChainSemiring)) := by
  rw [← isOpen_compl_iff, isOpen_primeSpectrum_iff]
  refine Or.inr (Or.inr ?_)
  ext p
  rcases eq_botPoint_or_midPoint p with rfl | rfl <;>
    simp [botPoint_ne_midPoint, botPoint_ne_midPoint.symm]

/-- `PrimeSpectrum ThreeChainSemiring` is `T₀`. -/
theorem t0Space_primeSpectrum : T0Space (PrimeSpectrum ThreeChainSemiring) := inferInstance

/-- `PrimeSpectrum ThreeChainSemiring` is not `T₁`. -/
theorem not_t1Space_primeSpectrum : ¬ T1Space (PrimeSpectrum ThreeChainSemiring) :=
  fun _ ↦ not_isClosed_singleton_botPoint (T1Space.t1 botPoint)

/-- `PrimeSpectrum ThreeChainSemiring` is not discrete. -/
theorem not_discreteTopology_primeSpectrum :
    ¬ DiscreteTopology (PrimeSpectrum ThreeChainSemiring) :=
  fun _ ↦ not_t1Space_primeSpectrum inferInstance

/-- `PrimeSpectrum ThreeChainSemiring` is a $T_{\frac{1}{2}}$-space (`botPoint` is isolated and
`midPoint` is closed). -/
theorem tHalfSpace_primeSpectrum :
    TopologicalSpace.THalfSpace (PrimeSpectrum ThreeChainSemiring) where
  isClosed_or_isIsolatedPoint p := by
    rcases eq_botPoint_or_midPoint p with rfl | rfl
    · right
      rw [TopologicalSpace.isIsolatedPoint_iff, isOpen_primeSpectrum_iff]
      exact Or.inr (Or.inr rfl)
    · exact Or.inl isClosed_singleton_midPoint

/-- `PrimeSpectrum ThreeChainSemiring` is not a $T_{\frac{3}{4}}$-space (`botPoint` is neither
closed nor regular open, as `closure {botPoint} = Set.univ`). -/
theorem not_tThreeQuarterSpace_primeSpectrum :
    ¬ TopologicalSpace.TThreeQuarterSpace (PrimeSpectrum ThreeChainSemiring) := by
  intro h34
  rcases h34.isClosed_or_isRegularOpenPoint botPoint with hcl | hro
  · exact not_isClosed_singleton_botPoint hcl
  · rw [TopologicalSpace.isRegularOpenPoint_iff] at hro
    have hcl_compl : IsOpen ((closure ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring)))ᶜ) :=
      isClosed_closure.isOpen_compl
    have hbot_mem : botPoint ∈ closure ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring)) :=
      subset_closure (Set.mem_singleton botPoint)
    have hcl_univ :
        closure ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring)) = Set.univ := by
      rcases (isOpen_primeSpectrum_iff _).mp hcl_compl with h | h | h
      · exact Set.compl_empty_iff.mp h
      · exfalso
        have hc : botPoint ∈ (closure ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring)))ᶜ := by
          rw [h]; exact Set.mem_univ botPoint
        exact hc hbot_mem
      · exfalso
        have hc : botPoint ∈ (closure ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring)))ᶜ := by
          rw [h]; exact Set.mem_singleton botPoint
        exact hc hbot_mem
    have hint_eq : interior (closure ({botPoint} : Set (PrimeSpectrum ThreeChainSemiring))) =
        {botPoint} := TopologicalSpace.isRegularOpen_iff.mp hro
    rw [hcl_univ, interior_univ] at hint_eq
    exact botPoint_ne_midPoint (Set.mem_singleton_iff.mp (hint_eq ▸ Set.mem_univ midPoint)).symm

/-- `PrimeSpectrum ThreeChainSemiring` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum :
    TopologicalSpace.THalfSpace (PrimeSpectrum ThreeChainSemiring) ∧
      ¬ TopologicalSpace.TThreeQuarterSpace (PrimeSpectrum ThreeChainSemiring) :=
  ⟨tHalfSpace_primeSpectrum, not_tThreeQuarterSpace_primeSpectrum⟩

/-- `ThreeChainSemiring` has Krull dimension `1`. -/
theorem ringKrullDim_eq_one : ringKrullDim ThreeChainSemiring = 1 := by
  have hle : Ring.KrullDimLE 1 ThreeChainSemiring :=
    Ring.KrullDimLE.mk₁ fun P hP ↦ by
      rcases (isPrime_iff P).mp hP with rfl | rfl
      · left; rw [minimalPrimes_eq]; rfl
      · right; exact midIdeal_isMaximal
  have hle1 : ringKrullDim ThreeChainSemiring ≤ 1 := by
    simpa only [Nat.cast_one] using Ring.krullDimLE_iff.mp hle
  have hge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim ThreeChainSemiring := by
    rw [ringKrullDim, Order.one_le_krullDim_iff]
    refine ⟨botPoint, midPoint, ?_⟩
    change botPoint.asIdeal < midPoint.asIdeal
    rw [botPoint_asIdeal, midPoint_asIdeal]
    exact bot_lt_midIdeal
  exact le_antisymm hle1 hge1

/-- `ThreeChainSemiring` is not Krull `0`-dimensional. -/
theorem not_krullDimLE_zero : ¬ Ring.KrullDimLE 0 ThreeChainSemiring := by
  intro h
  have h0 : ringKrullDim ThreeChainSemiring ≤ 0 := by
    simpa only [Nat.cast_zero] using Ring.krullDimLE_iff.mp h
  rw [ringKrullDim_eq_one] at h0
  exact absurd h0 (by decide)

end ThreeChainSemiring

end Papers.arxiv_2510_22355

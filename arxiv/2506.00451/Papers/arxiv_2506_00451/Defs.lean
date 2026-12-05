module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuhui Zhang, Jian Zhou, "A Formula for
   Connected Bosonic \(n\)-Point Functions for the BKP Hierarchy", arXiv:2506.00451 (v1),
   https://arxiv.org/abs/2506.00451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Core Definitions for BKP Connected Bosonic $n$-Point Functions

This module defines the fermionic Fock space operators, KP and BKP formal tau-functions in
`MvPowerSeries ℕ+ K`, multivariate formal Laurent series in `HahnSeries (Lex (Fin n →₀ ℤ)) K`,
generating series of KP and BKP affine coordinates, full $n$-cycle permutations, and averaging
operators used throughout `Papers/arxiv-2506.00451/`.

## Main declarations

* `Papers.«arxiv-2506.00451».psi`, `Papers.«arxiv-2506.00451».psiStar`,
  `Papers.«arxiv-2506.00451».vacuumPairing`, `Papers.«arxiv-2506.00451».mayaDeg`:
  half-integer free fermions, vacuum expectation, and energy degree on `MayaState`.
* `Papers.«arxiv-2506.00451».phi`, `Papers.«arxiv-2506.00451».phiHat`,
  `Papers.«arxiv-2506.00451».phiPair`, `Papers.«arxiv-2506.00451».phiHatPair`,
  `Papers.«arxiv-2506.00451».hamiltonianB`, `Papers.«arxiv-2506.00451».hamiltonianBHat`:
  neutral free fermions, quadratic pairs, and type-B Hamiltonians.
* `Papers.«arxiv-2506.00451».tauKP`, `Papers.«arxiv-2506.00451».logTauKP`,
  `Papers.«arxiv-2506.00451».tauBKP`, `Papers.«arxiv-2506.00451».logTauBKP`,
  `Papers.«arxiv-2506.00451».tauKPDoubled`, `Papers.«arxiv-2506.00451».affKPOfBKP`,
  `Papers.«arxiv-2506.00451».oddRestrict`: KP and BKP tau-functions and affine-coordinate map.
* `Papers.«arxiv-2506.00451».LSeries`, `Papers.«arxiv-2506.00451».zVar`,
  `Papers.«arxiv-2506.00451».zInv`, `Papers.«arxiv-2506.00451».genSeriesKP`,
  `Papers.«arxiv-2506.00451».genSeriesBKP`, `Papers.«arxiv-2506.00451».hatAKP`,
  `Papers.«arxiv-2506.00451».hatABKP`, `Papers.«arxiv-2506.00451».xiBKP`:
  ordered multivariable Laurent series and generating series.
* `Papers.«arxiv-2506.00451».IsFullCycle`, `Papers.«arxiv-2506.00451».SnPrime`,
  `Papers.«arxiv-2506.00451».cycleOfSnPrimeEquiv`, `Papers.«arxiv-2506.00451».nPointSeries`,
  `Papers.«arxiv-2506.00451».nPointSeriesOdd`, `Papers.«arxiv-2506.00451».avgE`,
  `Papers.«arxiv-2506.00451».avgO`, `Papers.«arxiv-2506.00451».avgOTilde`.

## Source correspondence

* `Zhang_Type_B.tex` (`arXiv:2506.00451v1`), Sections 1--4.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_00451

open LaurentSeries MvPowerSeries HahnSeries Equiv

/-! ### Fermionic Fock Space Dictionary and Neutral Fermions -/

section Fock

/-- Half-integer fermionic creation operator $\psi_{k + 1/2} = \mathrm{fermCreate}\ K\ k$. -/
def psi (K : Type*) [CommRing K] (k : ℤ) : Module.End K (FermionFock K) :=
  fermCreate K k

/-- Definitional unfolding of `psi`. -/
lemma psi_def (K : Type*) [CommRing K] (k : ℤ) : psi K k = fermCreate K k := by rfl

/-- Half-integer fermionic annihilation operator
$\psi_{k + 1/2}^* = \mathrm{fermAnnih}\ K\ (-k - 1)$. -/
def psiStar (K : Type*) [CommRing K] (k : ℤ) : Module.End K (FermionFock K) :=
  fermAnnih K (-k - 1)

/-- Definitional unfolding of `psiStar`. -/
lemma psiStar_def (K : Type*) [CommRing K] (k : ℤ) :
    psiStar K k = fermAnnih K (-k - 1) := by rfl

/-- Vacuum expectation value $\langle 0 \mid v \rangle$ on `FermionFock K`. -/
def vacuumPairing (K : Type*) [CommRing K] : FermionFock K →ₗ[K] K where
  toFun v := v MayaState.vacuum
  map_add' u v := Finsupp.add_apply u v MayaState.vacuum
  map_smul' c v := Finsupp.smul_apply c v MayaState.vacuum

/-- Definitional unfolding of `vacuumPairing`. -/
lemma vacuumPairing_def (K : Type*) [CommRing K] (v : FermionFock K) :
    vacuumPairing K v = v MayaState.vacuum := by rfl

@[simp, grind =]
lemma vacuumPairing_single (K : Type*) [CommRing K] (S : MayaState) (c : K) :
    vacuumPairing K (Finsupp.single S c) = if S = MayaState.vacuum then c else 0 := by
  classical
  rw [vacuumPairing_def, Finsupp.single_apply, eq_comm]

@[simp, grind =]
lemma vacuumPairing_vacuum (K : Type*) [CommRing K] :
    vacuumPairing K (fermVacuum K) = 1 := by
  rw [fermVacuum_def, vacuumPairing_single, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Integer grading degree of a Maya state:
$\sum_{x \in S.\mathrm{neg}} (-x - 1) + \sum_{x \in S.\mathrm{holes}} (x + 1)$. -/
def mayaDeg (S : MayaState) : ℕ :=
  (∑ x ∈ S.neg, (-x - 1).toNat) + (∑ x ∈ S.holes, (x + 1).toNat)

/-- Definitional unfolding of `mayaDeg`. -/
lemma mayaDeg_def (S : MayaState) :
    mayaDeg S = (∑ x ∈ S.neg, (-x - 1).toNat) + (∑ x ∈ S.holes, (x + 1).toNat) := by rfl

@[simp, grind =]
lemma mayaDeg_vacuum : mayaDeg MayaState.vacuum = 0 := by
  simp [mayaDeg_def]

/-- A Maya state of zero charge and zero `mayaDeg` must equal `MayaState.vacuum`. -/
lemma eq_vacuum_of_mayaDeg_eq_zero_of_charge_eq_zero {S : MayaState} (hdeg : mayaDeg S = 0)
    (hch : S.charge = 0) : S = MayaState.vacuum := by
  rw [mayaDeg_def] at hdeg
  have hneg_zero : ∀ x ∈ S.neg, (-x - 1).toNat = 0 := by
    intro x hx
    have hle1 : (-x - 1).toNat ≤ ∑ y ∈ S.neg, (-y - 1).toNat :=
      Finset.single_le_sum (f := fun y : ℤ ↦ (-y - 1).toNat) (fun _ _ ↦ Nat.zero_le _) hx
    omega
  have hholes_empty : S.holes = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hge1 : 1 ≤ (x + 1).toNat := by have := S.holes_nonneg x hx; omega
    have hle := Finset.single_le_sum (f := fun y : ℤ ↦ (y + 1).toNat)
      (fun _ _ ↦ Nat.zero_le _) hx
    omega
  have hneg_sub : S.neg ⊆ {-1} := by
    intro x hx
    rw [Finset.mem_singleton]
    have hlt := S.neg_lt x hx
    have h0 := hneg_zero x hx
    omega
  have hcard_le : S.neg.card ≤ 1 := by simpa using Finset.card_le_card hneg_sub
  rw [MayaState.charge_def, hholes_empty, Finset.card_empty] at hch
  have hneg_empty : S.neg = ∅ := Finset.card_eq_zero.mp (by omega)
  exact MayaState.ext hneg_empty hholes_empty

/-- Neutral free fermion $\phi_m$ over any commutative ring `K` equipped with `sInv : K`
(standing for $1/\sqrt{2}$). -/
def phi (K : Type*) [CommRing K] (sInv : K) (m : ℤ) : Module.End K (FermionFock K) :=
  sInv • (fermCreate K (-m - 1) + (m.negOnePow : K) • fermAnnih K (m - 1))

/-- Definitional unfolding of `phi`. -/
lemma phi_def (K : Type*) [CommRing K] (sInv : K) (m : ℤ) :
    phi K sInv m = sInv • (fermCreate K (-m - 1) + (m.negOnePow : K) • fermAnnih K (m - 1)) := by
  rfl

/-- Companion neutral free fermion $\hat{\phi}_m$ over any commutative ring `K` equipped with
`i, sInv : K` ($i^2 = -1$, $sInv = 1/\sqrt{2}$). -/
def phiHat (K : Type*) [CommRing K] (i sInv : K) (m : ℤ) : Module.End K (FermionFock K) :=
  (i * sInv) • (fermCreate K (-m - 1) - (m.negOnePow : K) • fermAnnih K (m - 1))

/-- Definitional unfolding of `phiHat`. -/
lemma phiHat_def (K : Type*) [CommRing K] (i sInv : K) (m : ℤ) :
    phiHat K i sInv m =
      (i * sInv) • (fermCreate K (-m - 1) - (m.negOnePow : K) • fermAnnih K (m - 1)) := by
  rfl

/-- Quadratic neutral fermion pair $\phi_m \phi_n$ over any field `K`. -/
def phiPair (K : Type*) [Field K] (m n : ℤ) : Module.End K (FermionFock K) :=
  (2⁻¹ : K) •
    ((fermCreate K (-m - 1) + (m.negOnePow : K) • fermAnnih K (m - 1)) *
      (fermCreate K (-n - 1) + (n.negOnePow : K) • fermAnnih K (n - 1)))

/-- Definitional unfolding of `phiPair`. -/
lemma phiPair_def (K : Type*) [Field K] (m n : ℤ) :
    phiPair K m n = (2⁻¹ : K) •
      ((fermCreate K (-m - 1) + (m.negOnePow : K) • fermAnnih K (m - 1)) *
        (fermCreate K (-n - 1) + (n.negOnePow : K) • fermAnnih K (n - 1))) := by
  rfl

/-- Companion quadratic neutral fermion pair $\hat{\phi}_m \hat{\phi}_n$ over any field `K`. -/
def phiHatPair (K : Type*) [Field K] (m n : ℤ) : Module.End K (FermionFock K) :=
  (-(2⁻¹ : K)) •
    ((fermCreate K (-m - 1) - (m.negOnePow : K) • fermAnnih K (m - 1)) *
      (fermCreate K (-n - 1) - (n.negOnePow : K) • fermAnnih K (n - 1)))

/-- Definitional unfolding of `phiHatPair`. -/
lemma phiHatPair_def (K : Type*) [Field K] (m n : ℤ) :
    phiHatPair K m n = (-(2⁻¹ : K)) •
      ((fermCreate K (-m - 1) - (m.negOnePow : K) • fermAnnih K (m - 1)) *
        (fermCreate K (-n - 1) - (n.negOnePow : K) • fermAnnih K (n - 1))) := by
  rfl

/-- Type-B Hamiltonian $H_n^B = \frac{1}{2} \sum_{j \in \mathbb{Z}} (-1)^{j-1} \phi_j \phi_{-j-n}$
for $n \neq 0$, evaluated with a finite cutoff window covering every Maya state `S`. -/
def hamiltonianB (K : Type*) [Field K] (n : ℤ) : Module.End K (FermionFock K) :=
  Finsupp.linearCombination K fun S : MayaState ↦
    (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
        ((mayaBound S + n.natAbs + 2 : ℕ) : ℤ),
      ((j - 1).negOnePow : K) • phiPair K j (-j - n) (Finsupp.single S 1)

/-- Definitional unfolding of `hamiltonianB`. -/
lemma hamiltonianB_def (K : Type*) [Field K] (n : ℤ) :
    hamiltonianB K n = Finsupp.linearCombination K fun S : MayaState ↦
      (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
          ((mayaBound S + n.natAbs + 2 : ℕ) : ℤ),
        ((j - 1).negOnePow : K) • phiPair K j (-j - n) (Finsupp.single S 1) := by
  rfl

/-- Companion type-B Hamiltonian $\kappa(H_n^B)$ in the $\hat{\phi}$-modes. -/
def hamiltonianBHat (K : Type*) [Field K] (n : ℤ) :
    Module.End K (FermionFock K) :=
  Finsupp.linearCombination K fun S : MayaState ↦
    (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
        ((mayaBound S + n.natAbs + 2 : ℕ) : ℤ),
      ((j - 1).negOnePow : K) • phiHatPair K j (-j - n) (Finsupp.single S 1)

/-- Definitional unfolding of `hamiltonianBHat`. -/
lemma hamiltonianBHat_def (K : Type*) [Field K] (n : ℤ) :
    hamiltonianBHat K n = Finsupp.linearCombination K fun S : MayaState ↦
      (2⁻¹ : K) • ∑ j ∈ Finset.Ico (-((mayaBound S + n.natAbs + 2 : ℕ) : ℤ))
          ((mayaBound S + n.natAbs + 2 : ℕ) : ℤ),
        ((j - 1).negOnePow : K) • phiHatPair K j (-j - n) (Finsupp.single S 1) := by
  rfl

end Fock

/-! ### Truncated Bogoliubov Operators and Formal Tau-Functions -/

section TauFunctions

/-- Finite polynomial truncation of the exponential operator
$\sum_{r=0}^M \frac{1}{r!} X^r$. -/
def expTrunc (K : Type*) [Field K]
    (X : Module.End K (FermionFock K)) (M : ℕ) : Module.End K (FermionFock K) :=
  ∑ r ∈ Finset.range (M + 1), ((r.factorial : K)⁻¹) • X ^ r

/-- Definitional unfolding of `expTrunc`. -/
lemma expTrunc_def (K : Type*) [Field K]
    (X : Module.End K (FermionFock K)) (M : ℕ) :
    expTrunc K X M = ∑ r ∈ Finset.range (M + 1), ((r.factorial : K)⁻¹) • X ^ r := by rfl

/-- Finite cutoff of $A^{KP} = \sum_{m, n \ge 0} a^{KP}_{n,m} \psi_{-m-1/2}\psi_{-n-1/2}^*$. -/
def akpTrunc (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    aKP n m • (fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ))

/-- Definitional unfolding of `akpTrunc`. -/
lemma akpTrunc_def (K : Type*) [CommRing K] (aKP : ℕ → ℕ → K) (N : ℕ) :
    akpTrunc K aKP N = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      aKP n m • (fermCreate K (-(m : ℤ) - 1) * fermAnnih K (n : ℤ)) := by rfl

/-- Finite cutoff of $A^{BKP} = \sum_{m, n \ge 0} a^{BKP}_{n,m} \phi_m \phi_n$. -/
def abkpTrunc (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, aBKP n m • phiPair K (m : ℤ) (n : ℤ)

/-- Definitional unfolding of `abkpTrunc`. -/
lemma abkpTrunc_def (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    abkpTrunc K aBKP N =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, aBKP n m • phiPair K (m : ℤ) (n : ℤ) := by rfl

/-- Finite cutoff of the doubled Bogoliubov operator $A^{BKP} + \kappa(A^{BKP})$. -/
def akpBkpDoubledTrunc (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    Module.End K (FermionFock K) :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    aBKP n m • (phiPair K (m : ℤ) (n : ℤ) + phiHatPair K (m : ℤ) (n : ℤ))

/-- Definitional unfolding of `akpBkpDoubledTrunc`. -/
lemma akpBkpDoubledTrunc_def (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (N : ℕ) :
    akpBkpDoubledTrunc K aBKP N = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      aBKP n m • (phiPair K (m : ℤ) (n : ℤ) + phiHatPair K (m : ℤ) (n : ℤ)) := by rfl

/-- Total bosonic weight $\sum_{k} k\,\alpha(k)$ of a multi-index $\alpha : \mathbb{N}_+ \to_0
\mathbb{N}$. -/
def bosonWeight (α : ℕ+ →₀ ℕ) : ℕ := Finsupp.weight PNat.val α

/-- Definitional unfolding of `bosonWeight`. -/
lemma bosonWeight_def (α : ℕ+ →₀ ℕ) : bosonWeight α = Finsupp.weight PNat.val α := by rfl

@[simp, grind =]
lemma bosonWeight_zero : bosonWeight (0 : ℕ+ →₀ ℕ) = 0 := by
  simp [bosonWeight_def]

@[simp, grind =]
lemma bosonWeight_add (α β : ℕ+ →₀ ℕ) :
    bosonWeight (α + β) = bosonWeight α + bosonWeight β := by
  simp [bosonWeight_def]

@[simp, grind =]
lemma bosonWeight_single (k : ℕ+) (c : ℕ) :
    bosonWeight (Finsupp.single k c) = c * (k : ℕ) := by
  rw [bosonWeight_def, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

/-- Differential-mode monomial operator extracting $[t^\alpha] e^{H(t)}$ in type A. -/
def bosonMonomialOp (K : Type*) [Field K] (α : ℕ+ →₀ ℕ) :
    Module.End K (FermionFock K) :=
  ((∏ k ∈ α.support, ((α k).factorial : K))⁻¹) •
    ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ α k).prod

/-- Definitional unfolding of `bosonMonomialOp`. -/
lemma bosonMonomialOp_def (K : Type*) [Field K] (α : ℕ+ →₀ ℕ) :
    bosonMonomialOp K α =
      ((∏ k ∈ α.support, ((α k).factorial : K))⁻¹) •
        ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ fermJ K ((k : ℕ) : ℤ) ^ α k).prod := by rfl

@[simp, grind =]
lemma bosonMonomialOp_zero (K : Type*) [Field K] :
    bosonMonomialOp K (0 : ℕ+ →₀ ℕ) = 1 := by
  simp [bosonMonomialOp_def]

/-- Differential-mode monomial operator extracting $[t^\alpha] e^{H_+(t)}$ in type B. -/
def bosonMonomialOpB (K : Type*) [Field K] (α : ℕ+ →₀ ℕ) :
    Module.End K (FermionFock K) :=
  ((∏ k ∈ α.support, ((α k).factorial : K))⁻¹) •
    ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ hamiltonianB K ((k : ℕ) : ℤ) ^ α k).prod

/-- Definitional unfolding of `bosonMonomialOpB`. -/
lemma bosonMonomialOpB_def (K : Type*) [Field K] (α : ℕ+ →₀ ℕ) :
    bosonMonomialOpB K α =
      ((∏ k ∈ α.support, ((α k).factorial : K))⁻¹) •
        ((α.support.sort (· ≤ ·)).map fun k : ℕ+ ↦ hamiltonianB K ((k : ℕ) : ℤ) ^ α k).prod := by
  rfl

@[simp, grind =]
lemma bosonMonomialOpB_zero (K : Type*) [Field K] :
    bosonMonomialOpB K (0 : ℕ+ →₀ ℕ) = 1 := by
  simp [bosonMonomialOpB_def]

/-- KP tau-function $\tau^{KP}(t; e^{A^{KP}})$ in `MvPowerSeries ℕ+ K`. -/
def tauKP (K : Type*) [Field K] (aKP : ℕ → ℕ → K) : MvPowerSeries ℕ+ K :=
  fun α ↦
    vacuumPairing K
      (bosonMonomialOp K α
        (expTrunc K (akpTrunc K aKP (bosonWeight α + 1)) (bosonWeight α) (fermVacuum K)))

/-- Coefficient unfolding of `tauKP`. -/
lemma coeff_tauKP (K : Type*) [Field K] (aKP : ℕ → ℕ → K) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (tauKP K aKP) =
      vacuumPairing K
        (bosonMonomialOp K α
          (expTrunc K (akpTrunc K aKP (bosonWeight α + 1)) (bosonWeight α) (fermVacuum K))) := by
  rfl

@[simp, grind =]
lemma constantCoeff_tauKP (K : Type*) [Field K] (aKP : ℕ → ℕ → K) :
    MvPowerSeries.constantCoeff (tauKP K aKP) = 1 := by
  change MvPowerSeries.coeff 0 (tauKP K aKP) = 1
  rw [coeff_tauKP, bosonWeight_zero, bosonMonomialOp_zero, expTrunc_def]
  simp

/-- Free energy $F^{KP} = \log \tau^{KP}$ in `MvPowerSeries ℕ+ K`. -/
def logTauKP (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K) : MvPowerSeries ℕ+ K :=
  MvPowerSeries.formalLog (tauKP K aKP)

/-- Definitional unfolding of `logTauKP`. -/
lemma logTauKP_def (K : Type*) [Field K] [CharZero K] (aKP : ℕ → ℕ → K) :
    logTauKP K aKP = MvPowerSeries.formalLog (tauKP K aKP) := by rfl

/-- BKP tau-function $\tau^{BKP}(t_1, t_3, \ldots; e^{A^{BKP}})$ in `MvPowerSeries ℕ+ K`
(depending only on odd variables $t_{2m+1}$). -/
def tauBKP (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) : MvPowerSeries ℕ+ K :=
  fun α ↦
    if ∀ k ∈ α.support, Odd (k : ℕ) then
      vacuumPairing K
        (bosonMonomialOpB K α
          (expTrunc K (abkpTrunc K aBKP (bosonWeight α + 2)) (bosonWeight α) (fermVacuum K)))
    else 0

/-- Coefficient unfolding of `tauBKP`. -/
lemma coeff_tauBKP (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (tauBKP K aBKP) =
      if ∀ k ∈ α.support, Odd (k : ℕ) then
        vacuumPairing K
          (bosonMonomialOpB K α
            (expTrunc K (abkpTrunc K aBKP (bosonWeight α + 2)) (bosonWeight α) (fermVacuum K)))
      else 0 := by
  rfl

@[simp, grind =]
lemma constantCoeff_tauBKP (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) :
    MvPowerSeries.constantCoeff (tauBKP K aBKP) = 1 := by
  change MvPowerSeries.coeff 0 (tauBKP K aBKP) = 1
  rw [coeff_tauBKP, ite_eq_left (by simp), bosonWeight_zero, bosonMonomialOpB_zero, expTrunc_def]
  simp

/-- BKP free energy $F^{BKP} = \log \tau^{BKP}$ in `MvPowerSeries ℕ+ K`. -/
def logTauBKP (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) : MvPowerSeries ℕ+ K :=
  MvPowerSeries.formalLog (tauBKP K aBKP)

/-- Definitional unfolding of `logTauBKP`. -/
lemma logTauBKP_def (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) :
    logTauBKP K aBKP = MvPowerSeries.formalLog (tauBKP K aBKP) := by rfl

/-- Doubled KP tau-function $\tau^{KP}(t; e^{A^{BKP} + \kappa(A^{BKP})})$ associated to `aBKP`. -/
def tauKPDoubled (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) :
    MvPowerSeries ℕ+ K :=
  fun α ↦
    vacuumPairing K
      (bosonMonomialOp K α
        (expTrunc K (akpBkpDoubledTrunc K aBKP (bosonWeight α + 2)) (bosonWeight α)
          (fermVacuum K)))

/-- Coefficient unfolding of `tauKPDoubled`. -/
lemma coeff_tauKPDoubled (K : Type*) [Field K] (aBKP : ℕ → ℕ → K)
    (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (tauKPDoubled K aBKP) =
      vacuumPairing K
        (bosonMonomialOp K α
          (expTrunc K (akpBkpDoubledTrunc K aBKP (bosonWeight α + 2)) (bosonWeight α)
            (fermVacuum K))) := by
  rfl

@[simp, grind =]
lemma constantCoeff_tauKPDoubled (K : Type*) [Field K] (aBKP : ℕ → ℕ → K) :
    MvPowerSeries.constantCoeff (tauKPDoubled K aBKP) = 1 := by
  change MvPowerSeries.coeff 0 (tauKPDoubled K aBKP) = 1
  rw [coeff_tauKPDoubled, bosonWeight_zero, bosonMonomialOp_zero, expTrunc_def]
  simp

/-- Free energy of `tauKPDoubled`. -/
def logTauKPDoubled (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) :
    MvPowerSeries ℕ+ K :=
  MvPowerSeries.formalLog (tauKPDoubled K aBKP)

/-- Definitional unfolding of `logTauKPDoubled`. -/
lemma logTauKPDoubled_def (K : Type*) [Field K] [CharZero K] (aBKP : ℕ → ℕ → K) :
    logTauKPDoubled K aBKP = MvPowerSeries.formalLog (tauKPDoubled K aBKP) := by rfl

/-- KP affine coordinates induced by BKP affine coordinates `aBKP` via Glauber reduction. -/
def affKPOfBKP (K : Type*) [CommRing K] (aBKP : ℕ → ℕ → K) : ℕ → ℕ → K
  | m, 0 => 2 * (((m : ℤ) + 1).negOnePow : K) * aBKP (m + 1) 0
  | m, n + 1 =>
    2 * (((m : ℤ) + 1).negOnePow : K) * (aBKP (m + 1) (n + 1) + aBKP (m + 1) 0 * aBKP 0 (n + 1))

/-- Explicit value of `affKPOfBKP` at `n = 0`. -/
@[simp, grind =]
lemma affKPOfBKP_zero (K : Type*) [CommRing K] (aBKP : ℕ → ℕ → K) (m : ℕ) :
    affKPOfBKP K aBKP m 0 = 2 * (((m : ℤ) + 1).negOnePow : K) * aBKP (m + 1) 0 := by rfl

/-- Explicit value of `affKPOfBKP` at `n + 1`. -/
@[simp, grind =]
lemma affKPOfBKP_succ (K : Type*) [CommRing K] (aBKP : ℕ → ℕ → K) (m n : ℕ) :
    affKPOfBKP K aBKP m (n + 1) =
      2 * (((m : ℤ) + 1).negOnePow : K) *
        (aBKP (m + 1) (n + 1) + aBKP (m + 1) 0 * aBKP 0 (n + 1)) := by rfl

private def oddRestrictFun (K : Type*) [CommRing K] (f : MvPowerSeries ℕ+ K) :
    MvPowerSeries ℕ+ K :=
  fun α ↦ if ∀ k ∈ α.support, Odd (k : ℕ) then MvPowerSeries.coeff α f else 0

private lemma coeff_oddRestrictFun {K : Type*} [CommRing K] (f : MvPowerSeries ℕ+ K)
    (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (oddRestrictFun K f) =
      if ∀ k ∈ α.support, Odd (k : ℕ) then MvPowerSeries.coeff α f else 0 := rfl

/-- Restriction $(t_1, 0, t_3, 0, \ldots)$ setting even time variables $t_{2m}$ to zero,
bundled as a ring homomorphism on `MvPowerSeries ℕ+ K`. -/
def oddRestrict (K : Type*) [CommRing K] : MvPowerSeries ℕ+ K →+* MvPowerSeries ℕ+ K where
  toFun := oddRestrictFun K
  map_one' := by
    ext α
    rw [coeff_oddRestrictFun]
    by_cases h0 : α = 0
    · subst h0; simp
    · simp [MvPowerSeries.coeff_one, h0]
  map_mul' f g := by
    classical
    ext α
    rw [coeff_oddRestrictFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    simp_rw [coeff_oddRestrictFun]
    by_cases hodd : ∀ k ∈ α.support, Odd (k : ℕ)
    · rw [ite_eq_left hodd]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hpq' : pq.1 + pq.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have h1 : ∀ k ∈ pq.1.support, Odd (k : ℕ) := fun k hk ↦ hodd k (by
        simp only [Finsupp.mem_support_iff, ← hpq', Finsupp.add_apply] at hk ⊢; omega)
      have h2 : ∀ k ∈ pq.2.support, Odd (k : ℕ) := fun k hk ↦ hodd k (by
        simp only [Finsupp.mem_support_iff, ← hpq', Finsupp.add_apply] at hk ⊢; omega)
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hodd]
      symm
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hpq' : pq.1 + pq.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have hnot : ¬ ((∀ k ∈ pq.1.support, Odd (k : ℕ)) ∧ (∀ k ∈ pq.2.support, Odd (k : ℕ))) := by
        rintro ⟨h1, h2⟩
        apply hodd
        intro k hk
        rw [← hpq'] at hk
        rcases Finset.mem_union.mp (Finsupp.support_add hk) with hk1 | hk2
        · exact h1 k hk1
        · exact h2 k hk2
      by_cases h1 : ∀ k ∈ pq.1.support, Odd (k : ℕ)
      · have h2 : ¬ ∀ k ∈ pq.2.support, Odd (k : ℕ) := fun h2 ↦ hnot ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  map_zero' := by
    ext α
    rw [coeff_oddRestrictFun]
    simp
  map_add' f g := by
    ext α
    rw [map_add, coeff_oddRestrictFun, map_add, coeff_oddRestrictFun, coeff_oddRestrictFun]
    split_ifs <;> simp

@[simp, grind =]
lemma coeff_oddRestrict (K : Type*) [CommRing K] (f : MvPowerSeries ℕ+ K) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (oddRestrict K f) =
      if ∀ k ∈ α.support, Odd (k : ℕ) then MvPowerSeries.coeff α f else 0 := by
  rfl

end TauFunctions

/-! ### Ordered Multivariate Formal Laurent Series and Generating Functions -/

section LaurentSeries

/-- Ambient field of ordered multivariable formal Laurent series
$K(\!(z_1^{-1})\!)\cdots(\!(z_n^{-1})\!)$ realized as Hahn series on `Lex (Fin n →₀ ℤ)`. -/
abbrev LSeries (K : Type*) (n : ℕ) [Zero K] := HahnSeries (Lex (Fin n →₀ ℤ)) K

/-- Coordinate variable $z_k$ (`single (toLex (Finsupp.single k (-1))) 1`) in `LSeries K n`. -/
def zVar (K : Type*) [Zero K] [One K] (n : ℕ) (k : Fin n) : LSeries K n :=
  HahnSeries.single (toLex (Finsupp.single k (-1 : ℤ))) 1

/-- Definitional unfolding of `zVar`. -/
lemma zVar_def (K : Type*) [Zero K] [One K] (n : ℕ) (k : Fin n) :
    zVar K n k = HahnSeries.single (toLex (Finsupp.single k (-1 : ℤ))) 1 := by rfl

/-- Inverse coordinate variable $z_k^{-1}$ (`single (toLex (Finsupp.single k 1)) 1`) in
`LSeries K n`. -/
def zInv (K : Type*) [Zero K] [One K] (n : ℕ) (k : Fin n) : LSeries K n :=
  HahnSeries.single (toLex (Finsupp.single k (1 : ℤ))) 1

/-- Definitional unfolding of `zInv`. -/
lemma zInv_def (K : Type*) [Zero K] [One K] (n : ℕ) (k : Fin n) :
    zInv K n k = HahnSeries.single (toLex (Finsupp.single k (1 : ℤ))) 1 := by rfl

@[simp, grind =]
lemma zVar_mul_zInv (K : Type*) [CommRing K] (n : ℕ) (k : Fin n) :
    zVar K n k * zInv K n k = 1 := by
  rw [zVar_def, zInv_def, HahnSeries.single_mul_single]
  have h0 : toLex (Finsupp.single k (-1 : ℤ)) + toLex (Finsupp.single k (1 : ℤ)) = 0 := by
    apply ofLex.injective
    simp
  rw [h0, mul_one, HahnSeries.single_zero_one]

@[simp, grind =]
lemma zInv_mul_zVar (K : Type*) [CommRing K] (n : ℕ) (k : Fin n) :
    zInv K n k * zVar K n k = 1 := by
  rw [mul_comm, zVar_mul_zInv]

lemma zVar_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) (k : Fin n) :
    zVar K n k ≠ 0 := by
  rw [zVar_def]; exact HahnSeries.single_ne_zero one_ne_zero

lemma zInv_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) (k : Fin n) :
    zInv K n k ≠ 0 := by
  rw [zInv_def]; exact HahnSeries.single_ne_zero one_ne_zero

@[simp, grind =]
lemma zVar_inv (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    (zVar K n k)⁻¹ = zInv K n k := by
  rw [zVar_def, zInv_def, HahnSeries.inv_single, inv_one]
  congr 1; apply ofLex.injective; simp

@[simp, grind =]
lemma zInv_inv (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    (zInv K n k)⁻¹ = zVar K n k := by
  rw [← zVar_inv, inv_inv]

/-- Any set of nonnegative integer exponent vectors in `Lex (Fin n →₀ ℤ)` is partially
well-ordered. -/
lemma isPWO_nonneg_lex {n : ℕ} (S : Set (Lex (Fin n →₀ ℤ)))
    (hS : ∀ g ∈ S, ∀ k : Fin n, 0 ≤ ofLex g k) : S.IsPWO := by
  let emb : (Fin n →₀ ℕ) → Lex (Fin n →₀ ℤ) :=
    fun f ↦ toLex (f.mapRange Int.ofNat rfl)
  have hmono : Monotone emb := fun f g hfg ↦
    Finsupp.toLex_monotone fun k ↦ Int.ofNat_le.mpr (hfg k)
  have himg : S ⊆ emb '' (Set.univ : Set (Fin n →₀ ℕ)) := by
    intro g hg
    refine ⟨Finsupp.onFinset Finset.univ (fun k ↦ (ofLex g k).toNat) (fun _ _ ↦ Finset.mem_univ _),
      Set.mem_univ _, ?_⟩
    apply ofLex.injective
    ext k
    simp only [emb, ofLex_toLex, Finsupp.mapRange_apply, Finsupp.onFinset_apply,
      Int.ofNat_eq_natCast]
    exact Int.toNat_of_nonneg (hS g hg k)
  exact ((Set.isPWO_of_wellQuasiOrderedLE
    (Set.univ : Set (Fin n →₀ ℕ))).image_of_monotone hmono).mono himg

/-- Formal bivariate series $\sum_{m,p \ge 0} c(m,p) u^m v^p z_i^{-m} z_j^{-p}$ in
`LSeries K n`. -/
def bivNonnegSeries (K : Type*) [CommRing K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) : LSeries K n where
  coeff g :=
    if ∀ k, 0 ≤ ofLex g k then
      ∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
        ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
          if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
            c m p * u ^ m * v ^ p
          else 0
    else 0
  isPWO_support' := by
    refine isPWO_nonneg_lex _ fun g hg k ↦ ?_
    by_contra hneg
    have hnot : ¬ ∀ r : Fin n, 0 ≤ ofLex g r := fun h ↦ hneg (h k)
    rw [Function.mem_support] at hg
    rw [ite_eq_right hnot] at hg
    exact hg rfl

@[simp, grind =]
lemma coeff_bivNonnegSeries (K : Type*) [CommRing K] {n : ℕ} (c : ℕ → ℕ → K)
    (i j : Fin n) (u v : K) (g : Lex (Fin n →₀ ℤ)) :
    (bivNonnegSeries K c i j u v).coeff g =
      if ∀ k, 0 ≤ ofLex g k then
        ∑ m ∈ Finset.range ((ofLex g i).toNat + 1),
          ∑ p ∈ Finset.range ((ofLex g j).toNat + 1),
            if toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (p : ℤ)) = g then
              c m p * u ^ m * v ^ p
            else 0
      else 0 := by rfl

/-- Generating series $A^{KP}(u z_i, v z_j) = \sum_{m,p \ge 0} a^{KP}_{m,p}
(u z_i)^{-m-1} (v z_j)^{-p-1}$ in `LSeries K n`. -/
def genSeriesKP (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  ((u⁻¹ : Kˣ) : K) • zInv K n i * (((v⁻¹ : Kˣ) : K) • zInv K n j *
    bivNonnegSeries K aKP i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K))

/-- Definitional unfolding of `genSeriesKP`. -/
lemma genSeriesKP_def (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    genSeriesKP K aKP i j u v =
      ((u⁻¹ : Kˣ) : K) • zInv K n i * (((v⁻¹ : Kˣ) : K) • zInv K n j *
        bivNonnegSeries K aKP i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K)) := by
  rfl

/-- Coefficients of the BKP generating series $A^{BKP}(w, z)$. -/
def coeffBKPSeries (K : Type*) [Field K] (aBKP : ℕ → ℕ → K)
    (p m : ℕ) : K :=
  if p = 0 ∧ m = 0 then 0
  else if p = 0 then (2⁻¹ : K) * (((m : ℤ) + 1).negOnePow : K) * aBKP 0 m
  else if m = 0 then (2⁻¹ : K) * (((p : ℤ) + 1).negOnePow : K) * aBKP p 0
  else (((p + m : ℤ) + 1).negOnePow : K) * aBKP p m

/-- Definitional unfolding of `coeffBKPSeries`. -/
lemma coeffBKPSeries_def (K : Type*) [Field K] (aBKP : ℕ → ℕ → K)
    (p m : ℕ) :
    coeffBKPSeries K aBKP p m =
      if p = 0 ∧ m = 0 then 0
      else if p = 0 then (2⁻¹ : K) * (((m : ℤ) + 1).negOnePow : K) * aBKP 0 m
      else if m = 0 then (2⁻¹ : K) * (((p : ℤ) + 1).negOnePow : K) * aBKP p 0
      else (((p + m : ℤ) + 1).negOnePow : K) * aBKP p m := by
  rfl

/-- Generating series $A^{BKP}(u z_i, v z_j)$ in `LSeries K n`. -/
def genSeriesBKP (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  bivNonnegSeries K (coeffBKPSeries K aBKP) i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K)

/-- Definitional unfolding of `genSeriesBKP`. -/
lemma genSeriesBKP_def (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    genSeriesBKP K aBKP i j u v =
      bivNonnegSeries K (coeffBKPSeries K aBKP) i j ((u⁻¹ : Kˣ) : K) ((v⁻¹ : Kˣ) : K) := by
  rfl

/-- Expansion $i_{z_{\min(i,j)}, z_{\max(i,j)}} \frac{1}{u z_i - v z_j}$ (zero on $i = j$). -/
def invSubExpansion (K : Type*) [Field K] {n : ℕ} (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  if i = j then 0 else ((u : K) • zVar K n i - (v : K) • zVar K n j)⁻¹

/-- Definitional unfolding of `invSubExpansion`. -/
lemma invSubExpansion_def (K : Type*) [Field K] {n : ℕ} (i j : Fin n) (u v : Kˣ) :
    invSubExpansion K i j u v =
      if i = j then 0 else ((u : K) • zVar K n i - (v : K) • zVar K n j)⁻¹ := by
  rfl

/-- Modified KP affine generating series $\hat{A}^{KP}(u z_i, v z_j)$. -/
def hatAKP (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  invSubExpansion K i j u v + genSeriesKP K aKP i j u v

/-- Definitional unfolding of `hatAKP`. -/
lemma hatAKP_def (K : Type*) [Field K] {n : ℕ} (aKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    hatAKP K aKP i j u v = invSubExpansion K i j u v + genSeriesKP K aKP i j u v := by rfl

/-- Alternating geometric tail $\sum_{k=1}^\infty (-1)^k (u z_i)^{-k} (v z_j)^k$ for $i < j$
(zero otherwise). -/
def altTailBKP (K : Type*) [Field K] {n : ℕ} (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  if h : i < j then
    { coeff := fun g ↦ by
        classical
        exact if ∃ k : ℕ, 1 ≤ k ∧
            toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ))) = g then
          let k := (ofLex g i).toNat
          ((k : ℤ).negOnePow : K) * ((u⁻¹ : Kˣ) : K) ^ k * (v : K) ^ k
        else 0
      isPWO_support' := by
        classical
        let f : ℕ → Lex (Fin n →₀ ℤ) :=
          fun k ↦ toLex (Finsupp.single i ((k + 1 : ℕ) : ℤ) +
            Finsupp.single j (-((k + 1 : ℕ) : ℤ)))
        have hf_mono : Monotone f := by
          intro a b hab
          rcases hab.eq_or_lt with rfl | hlt
          · exact le_rfl
          · refine le_of_lt ⟨i, fun r hr ↦ ?_, ?_⟩
            · have hri : r ≠ i := hr.ne
              have hrj : r ≠ j := (hr.trans h).ne
              simp [f, hri, hrj]
            · have hij : i ≠ j := h.ne
              simp [f, hij, hlt]
        refine ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone
          hf_mono).mono ?_
        intro g hg
        rw [Function.mem_support] at hg
        dsimp only at hg
        split_ifs at hg with hex
        · obtain ⟨k, hk1, hkg⟩ := hex
          refine ⟨k - 1, Set.mem_univ _, ?_⟩
          have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          rw [← hkg]
          dsimp only [f]
          rw [hk']
        · exact absurd rfl hg }
  else 0

lemma altTailBKP_eq_zero_of_not_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n}
    (h : ¬ i < j) (u v : Kˣ) : altTailBKP K i j u v = 0 := by
  rw [altTailBKP, dite_eq_right h]

lemma coeff_altTailBKP_of_lt (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j)
    (u v : Kˣ) (g : Lex (Fin n →₀ ℤ)) :
    (altTailBKP K i j u v).coeff g =
      by
        classical
        exact if ∃ k : ℕ, 1 ≤ k ∧
            toLex (Finsupp.single i (k : ℤ) + Finsupp.single j (-(k : ℤ))) = g then
          let k := (ofLex g i).toNat
          ((k : ℤ).negOnePow : K) * ((u⁻¹ : Kˣ) : K) ^ k * (v : K) ^ k
        else 0 := by
  rw [altTailBKP, dite_eq_left h]

@[simp, grind =]
lemma coeff_altTailBKP_monomial (K : Type*) [Field K] {n : ℕ} {i j : Fin n} (h : i < j)
    (u v : Kˣ) {k : ℕ} (hk : 1 ≤ k) :
    (altTailBKP K i j u v).coeff
        (toLex (Finsupp.single i (k : ℤ)) + -toLex (Finsupp.single j (k : ℤ))) =
      ((k : ℤ).negOnePow : K) * ((u⁻¹ : Kˣ) : K) ^ k * (v : K) ^ k := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧
      toLex (Finsupp.single i (m : ℤ) + Finsupp.single j (-(m : ℤ))) =
        toLex (Finsupp.single i (k : ℤ)) + -toLex (Finsupp.single j (k : ℤ)) :=
    ⟨k, hk, by simp⟩
  rw [coeff_altTailBKP_of_lt K h, ite_eq_left hex]
  simp [h.ne]

/-- Modified BKP affine generating series $\hat{A}^{BKP}(u z_i, v z_j)$ for $i < j$. -/
def hatABKP (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  genSeriesBKP K aBKP i j u v - (4⁻¹ : K) • 1 - (2⁻¹ : K) • altTailBKP K i j u v

/-- Definitional unfolding of `hatABKP`. -/
lemma hatABKP_def (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    hatABKP K aBKP i j u v =
      genSeriesBKP K aBKP i j u v - (4⁻¹ : K) • 1 - (2⁻¹ : K) • altTailBKP K i j u v := by rfl

/-- Piecewise Wang--Yang kernel $\xi(u z_i, v z_j)$ across $i < j$, $i = j$, and $i > j$. -/
def xiBKP (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) : LSeries K n :=
  if i < j then hatABKP K aBKP i j u v
  else if i = j then genSeriesBKP K aBKP i j u v
  else -hatABKP K aBKP j i v u

/-- Definitional unfolding of `xiBKP`. -/
lemma xiBKP_def (K : Type*) [Field K] {n : ℕ} (aBKP : ℕ → ℕ → K)
    (i j : Fin n) (u v : Kˣ) :
    xiBKP K aBKP i j u v =
      if i < j then hatABKP K aBKP i j u v
      else if i = j then genSeriesBKP K aBKP i j u v
      else -hatABKP K aBKP j i v u := by rfl

/-- Two-point KP expansion $i_{z_0, z_1} \frac{1}{(z_0 - z_1)^2}$ in `LSeries K 2`. -/
def kpTwoPtCorrection (K : Type*) [Field K] : LSeries K 2 :=
  ((zVar K 2 0 - zVar K 2 1) ^ 2)⁻¹

/-- Definitional unfolding of `kpTwoPtCorrection`. -/
lemma kpTwoPtCorrection_def (K : Type*) [Field K] :
    kpTwoPtCorrection K = ((zVar K 2 0 - zVar K 2 1) ^ 2)⁻¹ := by rfl

/-- Two-point BKP expansion $i_{z_0, z_1} \frac{z_0^2 + z_1^2}{2(z_0^2 - z_1^2)^2}$ in
`LSeries K 2`. -/
def bkpTwoPtCorrection (K : Type*) [Field K] : LSeries K 2 :=
  (zVar K 2 0 ^ 2 + zVar K 2 1 ^ 2) / ((2 : K) • (zVar K 2 0 ^ 2 - zVar K 2 1 ^ 2) ^ 2)

/-- Definitional unfolding of `bkpTwoPtCorrection`. -/
lemma bkpTwoPtCorrection_def (K : Type*) [Field K] :
    bkpTwoPtCorrection K =
      (zVar K 2 0 ^ 2 + zVar K 2 1 ^ 2) / ((2 : K) • (zVar K 2 0 ^ 2 - zVar K 2 1 ^ 2) ^ 2) := by
  rfl

private def nPointCoeff {K : Type*} [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ)
    (g : Lex (Fin n →₀ ℤ)) : K :=
  if h : ∀ k : Fin n, 2 ≤ ofLex g k then
    MvPowerSeries.constantCoeff
      ((List.finRange n).foldr
        (fun k s ↦ MvPowerSeries.pderiv ⟨(ofLex g k - 1).toNat, by
          have hk := h k
          exact Int.lt_toNat.mpr (by omega)⟩ s) F)
  else 0

/-- Generating series of $n$-point correlators $\sum_{i_1,\ldots,i_n \ge 1}
\partial_{t_{i_1}} \cdots \partial_{t_{i_n}} F|_{t=0} \prod_{k=1}^n z_k^{-i_k - 1}$ in
`LSeries K n`. -/
def nPointSeries (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ) : LSeries K n where
  coeff := nPointCoeff F n
  isPWO_support' := by
    refine isPWO_nonneg_lex _ fun g hg k ↦ ?_
    by_contra hneg
    have hnot : ¬ ∀ j : Fin n, 2 ≤ ofLex g j := fun h ↦ by have := h k; omega
    rw [Function.mem_support] at hg
    dsimp only [nPointCoeff] at hg
    rw [dite_eq_right hnot] at hg
    exact hg rfl

@[simp, grind =]
lemma coeff_nPointSeries (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ)
    (g : Lex (Fin n →₀ ℤ)) :
    (nPointSeries K F n).coeff g =
      if h : ∀ k : Fin n, 2 ≤ ofLex g k then
        MvPowerSeries.constantCoeff
          ((List.finRange n).foldr
            (fun k s ↦ MvPowerSeries.pderiv ⟨(ofLex g k - 1).toNat, by
              have hk := h k
              exact Int.lt_toNat.mpr (by omega)⟩ s) F)
      else 0 := by
  rfl

/-- Generating series of odd-mode $n$-point correlators
$\sum_{i_1,\ldots,i_n \ge 1,\ \mathrm{odd}} \partial_{t_{i_1}} \cdots \partial_{t_{i_n}}
F|_{t=0} \prod_{k=1}^n z_k^{-i_k - 1}$ in `LSeries K n`. -/
def nPointSeriesOdd (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ) : LSeries K n where
  coeff g :=
    if ∀ k : Fin n, 2 ≤ ofLex g k ∧ Odd (ofLex g k - 1).toNat then
      (nPointSeries K F n).coeff g
    else 0
  isPWO_support' := by
    refine isPWO_nonneg_lex _ fun g hg k ↦ ?_
    by_contra hneg
    have hnot : ¬ ∀ j : Fin n, 2 ≤ ofLex g j ∧ Odd (ofLex g j - 1).toNat :=
      fun h ↦ by have := (h k).1; omega
    rw [Function.mem_support] at hg
    rw [ite_eq_right hnot] at hg
    exact hg rfl

@[simp, grind =]
lemma coeff_nPointSeriesOdd (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ)
    (g : Lex (Fin n →₀ ℤ)) :
    (nPointSeriesOdd K F n).coeff g =
      if ∀ k : Fin n, 2 ≤ ofLex g k ∧ Odd (ofLex g k - 1).toNat then
        (nPointSeries K F n).coeff g
      else 0 := by
  rfl

/-- Shifted odd-mode $n$-point generating series
$\sum_{i_1,\ldots,i_n \ge 1,\ \mathrm{odd}} \partial_{t_{i_1}} \cdots \partial_{t_{i_n}}
F|_{t=0} \prod_{k=1}^n z_k^{-i_k}$ in `LSeries K n`. -/
def nPointSeriesOddShift (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ) :
    LSeries K n :=
  (∏ k : Fin n, zVar K n k) * nPointSeriesOdd K F n

/-- Definitional unfolding of `nPointSeriesOddShift`. -/
lemma nPointSeriesOddShift_def (K : Type*) [CommRing K] (F : MvPowerSeries ℕ+ K) (n : ℕ) :
    nPointSeriesOddShift K F n = (∏ k : Fin n, zVar K n k) * nPointSeriesOdd K F n := by rfl

end LaurentSeries

/-! ### Full Cycles, $S_n'$, and Averaging Operators -/

section CyclesAndAveraging

/-- Predicate stating that `τ : Equiv.Perm (Fin n)` is a single full $n$-cycle (handles
`n = 1` uniformly via transitivity of `SameCycle`). -/
def IsFullCycle {n : ℕ} (τ : Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, τ.SameCycle x y

/-- Definitional unfolding of `IsFullCycle`. -/
lemma isFullCycle_def {n : ℕ} (τ : Perm (Fin n)) :
    IsFullCycle τ = ∀ x y : Fin n, τ.SameCycle x y := by rfl

private lemma perm_zpow_apply_of_fixed {α : Type*} {τ : Perm α} {x : α} (hx : τ x = x)
    (m : ℤ) : (τ ^ m) x = x := by
  have hnat : ∀ k : ℕ, (τ ^ k) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hx]
  have hinv : τ⁻¹ x = x := (Perm.inv_eq_iff_eq).mpr hx.symm
  have hneg : ∀ k : ℕ, (τ⁻¹ ^ k) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hinv]
  cases m with
  | ofNat k => exact hnat k
  | negSucc k => rw [zpow_negSucc, ← inv_pow]; exact hneg (k + 1)

/-- Characterization of `IsFullCycle` for `2 ≤ n` in terms of `Equiv.Perm.IsCycle` and full
support. -/
lemma isFullCycle_iff_isCycle_support {n : ℕ} (hn : 2 ≤ n) (τ : Perm (Fin n)) :
    IsFullCycle τ ↔ τ.IsCycle ∧ τ.support = Finset.univ := by
  constructor
  · intro h
    have hne : ∀ x : Fin n, τ x ≠ x := by
      intro x hx
      let y : Fin n := ⟨(x.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hxy : x ≠ y := fun hEq ↦ by
        have hv := congrArg Fin.val hEq
        simp only [y] at hv
        rcases eq_or_ne (x.1 + 1) n with heq | hne'
        · rw [heq, Nat.mod_self] at hv; omega
        · have hlt : x.1 + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt] at hv; omega
      obtain ⟨m, hm⟩ := h x y
      exact hxy ((perm_zpow_apply_of_fixed hx m).symm.trans hm)
    have ⟨x0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨⟨x0, hne x0, fun y _ ↦ h x0 y⟩,
      Finset.eq_univ_of_forall fun x ↦ Perm.mem_support.mpr (hne x)⟩
  · rintro ⟨hc, hsupp⟩ x y
    have hx : τ x ≠ x := Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ x)
    have hy : τ y ≠ y := Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ y)
    exact hc.sameCycle hx hy

/-- Subgroup $S_n' = \{\sigma \in S_n \mid \sigma(0) = 0\}$ for $n \ge 1$. -/
def SnPrime (n : ℕ) [NeZero n] : Subgroup (Perm (Fin n)) where
  carrier := {σ | σ 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b 0) = 0
    have hb0 : b 0 = 0 := hb
    have ha0 : a 0 = 0 := ha
    rw [hb0, ha0]
  inv_mem' {a} ha := by
    change a⁻¹ 0 = 0
    have ha0 : a 0 = 0 := ha
    exact (Perm.inv_eq_iff_eq).mpr ha0.symm

@[simp, grind =]
lemma mem_SnPrime_iff {n : ℕ} [NeZero n] {σ : Perm (Fin n)} :
    σ ∈ SnPrime n ↔ σ 0 = 0 := Iff.rfl

instance instDecidableMemSnPrime (n : ℕ) [NeZero n] (σ : Perm (Fin n)) :
    Decidable (σ ∈ SnPrime n) :=
  decidable_of_iff (σ 0 = 0) mem_SnPrime_iff.symm

private lemma finRotate_pow_zero {n : ℕ} [NeZero n] (k : ℕ) :
    (finRotate n ^ k) 0 = Fin.ofNat n k := by
  induction k with
  | zero =>
    apply Fin.ext
    simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, finRotate_apply]
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_add_mod]

private lemma isFullCycle_pow_eq_one {n : ℕ} [NeZero n] {τ : Perm (Fin n)} (hτ : IsFullCycle τ) :
    τ ^ n = 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact absurd (Nat.eq_zero_of_le_zero (by omega)) (NeZero.ne n)
  · exact Subsingleton.elim _ _
  · obtain ⟨hc, hsupp⟩ := (isFullCycle_iff_isCycle_support hn2 τ).mp hτ
    have hord : orderOf τ = n := by rw [hc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
    have hpow : τ ^ orderOf τ = 1 := pow_orderOf_eq_one τ
    rwa [hord] at hpow

private lemma isFullCycle_orbit_bijective {n : ℕ} [NeZero n] {τ : Perm (Fin n)}
    (hτ : IsFullCycle τ) : Function.Bijective (fun k : Fin n ↦ (τ ^ k.1) 0) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun y ↦ ?_, rfl⟩
  obtain ⟨m, hm⟩ := hτ 0 y
  have hord : τ ^ n = 1 := isFullCycle_pow_eq_one hτ
  have hmod : (τ ^ (m % n).natAbs) 0 = (τ ^ m) 0 := by
    have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    have hm_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn0.ne'
    have hdiv : m - (n : ℤ) * (m / n) = m + (n : ℤ) * (-(m / n)) := by ring
    calc (τ ^ (m % n).natAbs) 0
        = (τ ^ ((m % (n : ℤ)) : ℤ)) 0 := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg hm_nonneg]
      _ = (τ ^ (m - (n : ℤ) * (m / n))) 0 := by rw [Int.emod_def]
      _ = (τ ^ m * (τ ^ (n : ℤ)) ^ (-(m / n))) 0 := by
          rw [hdiv, zpow_add, zpow_mul]
      _ = (τ ^ m) 0 := by rw [zpow_natCast, hord, one_zpow, mul_one]
  refine ⟨⟨(m % n).natAbs, ?_⟩, hmod.trans hm⟩
  have hn0 : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  rw [← Int.ofNat_lt, Int.natAbs_of_nonneg (Int.emod_nonneg m hn0.ne')]
  exact Int.emod_lt_of_pos m hn0

private def orbitPerm {n : ℕ} [NeZero n] (τ : {τ : Perm (Fin n) // IsFullCycle τ}) :
    Perm (Fin n) :=
  Equiv.ofBijective (fun k : Fin n ↦ (τ.1 ^ k.1) 0) (isFullCycle_orbit_bijective τ.2)

/-- Canonical bijection between $S_n' = \{\sigma \in S_n \mid \sigma(0) = 0\}$ and the set of
full $n$-cycles via conjugation of `finRotate n`. -/
def cycleOfSnPrimeEquiv (n : ℕ) [NeZero n] :
    SnPrime n ≃ {τ : Perm (Fin n) // IsFullCycle τ} where
  toFun σ :=
    ⟨σ.1 * finRotate n * σ.1⁻¹, fun x y ↦ by
      have hrot : ∀ a b : Fin n, (finRotate n).SameCycle a b := fun a b ↦ by
        refine ⟨(b.1 : ℤ) - (a.1 : ℤ), ?_⟩
        have ha : (finRotate n ^ a.1) 0 = a := by
          rw [finRotate_pow_zero]
          exact Fin.ext (by simp)
        have hb : (finRotate n ^ b.1) 0 = b := by
          rw [finRotate_pow_zero]
          exact Fin.ext (by simp)
        calc ((finRotate n) ^ ((b.1 : ℤ) - (a.1 : ℤ))) a
            = ((finRotate n) ^ ((b.1 : ℤ) - (a.1 : ℤ))) ((finRotate n ^ a.1) 0) := by rw [ha]
          _ = ((finRotate n) ^ ((b.1 : ℤ) - (a.1 : ℤ) + (a.1 : ℤ))) 0 := by
              rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add]
          _ = (finRotate n ^ b.1) 0 := by
              rw [sub_add_cancel, zpow_natCast]
          _ = b := hb
      rw [Perm.sameCycle_conj]
      exact hrot _ _⟩
  invFun τ := ⟨orbitPerm τ, by change (orbitPerm τ) 0 = 0; simp [orbitPerm]⟩
  left_inv σ := by
    ext k
    dsimp only [orbitPerm]
    rw [Equiv.ofBijective_apply]
    have hconj : ∀ m : ℕ, (σ.1 * finRotate n * σ.1⁻¹) ^ m = σ.1 * finRotate n ^ m * σ.1⁻¹ :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          group
    rw [hconj k.1, Perm.mul_apply, Perm.mul_apply,
      show σ.1⁻¹ 0 = 0 from mem_SnPrime_iff.mp ((SnPrime n).inv_mem σ.2),
      finRotate_pow_zero, show Fin.ofNat n k.1 = k from Fin.ext (by simp)]
  right_inv τ := by
    ext1; ext x
    obtain ⟨k, rfl⟩ := (orbitPerm τ).surjective x
    dsimp only [Perm.mul_apply]
    rw [show ((orbitPerm τ)⁻¹ ((orbitPerm τ) k)) = k from (orbitPerm τ).symm_apply_apply k]
    have hσ : ∀ i : Fin n, orbitPerm τ i = (τ.1 ^ i.1) 0 := fun _ ↦ rfl
    rw [hσ (finRotate n k), hσ k, finRotate_apply]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hlast | hlt
    · have hk1 : k + 1 = 0 := Fin.ext (by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, show k.1 + 1 = n from hlast, Nat.mod_self,
          Fin.val_zero])
      rw [hk1, Fin.val_zero, pow_zero, ← Perm.mul_apply, ← pow_succ',
        show k.1 + 1 = n from hlast, isFullCycle_pow_eq_one τ.2, Perm.one_apply]
    · have hk1 : (k + 1).1 = k.1 + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
      rw [hk1, pow_succ', Perm.mul_apply]

@[simp, grind =]
lemma cycleOfSnPrimeEquiv_apply {n : ℕ} [NeZero n] (σ : SnPrime n) :
    (cycleOfSnPrimeEquiv n σ).1 = σ.1 * finRotate n * σ.1⁻¹ := by rfl

@[simp, grind =]
lemma cycleOfSnPrimeEquiv_symm_apply {n : ℕ} [NeZero n]
    (τ : {τ : Perm (Fin n) // IsFullCycle τ}) (k : Fin n) :
    ((cycleOfSnPrimeEquiv n).symm τ).1 k = (τ.1 ^ k.1) 0 := by rfl

/-- Averaging operator $\mathcal{E}(f)$ over signs $\epsilon \in \{\pm 1\}^n$ retaining
monomials whose exponents are all even. -/
def avgE (K : Type*) [CommRing K] (n : ℕ) : LSeries K n →ₗ[K] LSeries K n where
  toFun f :=
    { coeff := fun g ↦ if ∀ k : Fin n, Even (ofLex g k) then (2 ^ n : K) * f.coeff g else 0
      isPWO_support' := f.isPWO_support.mono fun g hg ↦ by
        rw [Function.mem_support] at hg
        rw [HahnSeries.mem_support]
        split_ifs at hg with hev
        · exact right_ne_zero_of_mul hg
        · exact absurd rfl hg }
  map_add' f₁ f₂ := by
    ext g
    by_cases h : ∀ k : Fin n, Even (ofLex g k) <;> simp [h, mul_add]
  map_smul' c f := by
    ext g
    by_cases h : ∀ k : Fin n, Even (ofLex g k) <;> simp [h]; ring

@[simp, grind =]
lemma coeff_avgE (K : Type*) [CommRing K] {n : ℕ} (f : LSeries K n)
    (g : Lex (Fin n →₀ ℤ)) :
    (avgE K n f).coeff g =
      if ∀ k : Fin n, Even (ofLex g k) then (2 ^ n : K) * f.coeff g else 0 := by
  rfl

/-- Averaging operator $\mathcal{O}(f)$ retaining monomials whose exponents are all odd. -/
def avgO (K : Type*) [CommRing K] (n : ℕ) : LSeries K n →ₗ[K] LSeries K n where
  toFun f :=
    { coeff := fun g ↦ if ∀ k : Fin n, Odd (ofLex g k) then (2 ^ n : K) * f.coeff g else 0
      isPWO_support' := f.isPWO_support.mono fun g hg ↦ by
        rw [Function.mem_support] at hg
        rw [HahnSeries.mem_support]
        split_ifs at hg with hodd
        · exact right_ne_zero_of_mul hg
        · exact absurd rfl hg }
  map_add' f₁ f₂ := by
    ext g
    by_cases h : ∀ k : Fin n, Odd (ofLex g k) <;> simp [h, mul_add]
  map_smul' c f := by
    ext g
    by_cases h : ∀ k : Fin n, Odd (ofLex g k) <;> simp [h]; ring

@[simp, grind =]
lemma coeff_avgO (K : Type*) [CommRing K] {n : ℕ} (f : LSeries K n) (g : Lex (Fin n →₀ ℤ)) :
    (avgO K n f).coeff g = if ∀ k : Fin n, Odd (ofLex g k) then (2 ^ n : K) * f.coeff g else 0 := by
  rfl

/-- Partial averaging operator $\tilde{\mathcal{O}}(f)$ retaining monomials whose exponents
in coordinates $k \ge 1$ are odd. -/
def avgOTilde (K : Type*) [CommRing K] (n : ℕ) : LSeries K n →ₗ[K] LSeries K n where
  toFun f :=
    { coeff := fun g ↦
        if ∀ k : Fin n, k.1 ≠ 0 → Odd (ofLex g k) then (2 ^ (n - 1) : K) * f.coeff g else 0
      isPWO_support' := f.isPWO_support.mono fun g hg ↦ by
        rw [Function.mem_support] at hg
        rw [HahnSeries.mem_support]
        split_ifs at hg with hodd
        · exact right_ne_zero_of_mul hg
        · exact absurd rfl hg }
  map_add' f₁ f₂ := by
    ext g
    dsimp
    split_ifs <;> simp [mul_add]
  map_smul' c f := by
    ext g
    dsimp
    split_ifs <;> simp [mul_left_comm]

@[simp, grind =]
lemma coeff_avgOTilde (K : Type*) [CommRing K] {n : ℕ} (f : LSeries K n)
    (g : Lex (Fin n →₀ ℤ)) :
    (avgOTilde K n f).coeff g =
      if ∀ k : Fin n, k.1 ≠ 0 → Odd (ofLex g k) then (2 ^ (n - 1) : K) * f.coeff g else 0 := by
  rfl

/-- Formal quotient expansion $\frac{b}{a + b}$ (zero when $a + b = 0$). -/
def invAddQuot (K : Type*) [Field K] {n : ℕ} (x y : LSeries K n) : LSeries K n :=
  by classical exact if x + y = 0 then 0 else y / (x + y)

/-- Definitional unfolding of `invAddQuot`. -/
lemma invAddQuot_def (K : Type*) [Field K] {n : ℕ} (x y : LSeries K n) :
    invAddQuot K x y = by classical exact if x + y = 0 then 0 else y / (x + y) := by
  rfl

lemma invAddQuot_add_invAddQuot_eq_one (K : Type*) [Field K] {n : ℕ} {x y : LSeries K n}
    (h : x + y ≠ 0) :
    invAddQuot K x y + invAddQuot K y x = 1 := by
  classical
  have hyx : y + x ≠ 0 := by rwa [add_comm]
  rw [invAddQuot_def, invAddQuot_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hyx), add_comm y x, ← add_div, add_comm y x,
    div_self h]

@[simp, grind =]
lemma invAddQuot_neg_self (K : Type*) [Field K] {n : ℕ} (x : LSeries K n) :
    invAddQuot K x (-x) = 0 := by
  classical
  rw [invAddQuot_def, add_neg_cancel, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

end CyclesAndAveraging

end Papers.arxiv_2506_00451

end

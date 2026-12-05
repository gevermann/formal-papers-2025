module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.CoordAuto
public import PaperLib.RingTheory.MvPowerSeries.Derivation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Order.PiLex

/-!
# Core Definitions for Multi-Dimensional Ecalle Tree Linearization

This module defines the fundamental index set $\mathcal{N} \subset \mathbb{Z}^\nu$, Bruno
small-divisor conditions, formal power series spaces, formal diffeomorphisms and vector fields,
and operator homogeneity notions from Fauvet–Menous–Sauzin (`arXiv:2507.13216`).

## Main declarations

- `natToIntVec`, `basisVec`, `vecSum`, `IsNonlinIndex`, `NIndex`: the homogeneity set
  $\mathcal{N} \subset \mathbb{Z}^\nu$ and its arithmetic operations.
- `IsNonResonantDiff`, `omegaDiff`, `brunoSeriesDiff`, `IsBrunoDiff`: non-resonance and the
  Bruno condition for diffeomorphism multipliers $q \in (\mathbb{C}^*)^\nu$.
- `IsNonResonantVF`, `omegaVF`, `brunoSeriesVF`, `IsBrunoVF`, `brunoGamma`: non-resonance and
  the Bruno condition for vector field spectra $\lambda \in \mathbb{C}^\nu$, and the numerical
  constant $\gamma$.
- `FormalSeries`, `FormalOp`, `NonlinPart`, `diagLinearFamily`, `diagCoordAuto`, `compAlgHom`,
  `diagCompOp`, `derivOp`, `linearDiagDeriv`: formal operator representations.
- `IsTangentToIdOp`, `IsOrderNondecreasing`, `IsMultiHomogeneous`: order and homogeneity classes.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §2.1: `IsNonResonantDiff`, `omegaDiff`,
  `brunoSeriesDiff`, `IsBrunoDiff`.
- §2.2: `IsNonResonantVF`, `omegaVF`,
  `brunoSeriesVF`, `IsBrunoVF`.
- §3.1: `IsTangentToIdOp`, `IsOrderNondecreasing`, `compAlgHom`, `derivOp`, `linearDiagDeriv`,
  `IsMultiHomogeneous`.
- §3.2: `NIndex`, `NonlinPart`,
  `NonlinPart.aCoeff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

@[expose] public section

/-- Algebra of formal power series in `ν` complex variables `ℂ[[z_1, …, z_ν]]`. -/
abbrev FormalSeries (ν : ℕ) := MvPowerSeries (Fin ν) ℂ

/-- Space of formal `ℂ`-linear operators on `ℂ[[z_1, …, z_ν]]`. -/
abbrev FormalOp (ν : ℕ) := FormalSeries ν →ₗ[ℂ] FormalSeries ν

/-- Embed a multi-index in `ℕ^ν` into `ℤ^ν`. -/
def natToIntVec {ν : ℕ} (m : Fin ν →₀ ℕ) : Fin ν → ℤ := fun j ↦ (m j : ℤ)

/-- Standard `i`-th basis vector `e_i` in `ℤ^ν`. -/
def basisVec (ν : ℕ) (i : Fin ν) : Fin ν → ℤ := Pi.single i 1

/-- Total sum `|v| = ∑_i v_i` of a vector in `ℤ^ν`. -/
def vecSum {ν : ℕ} (v : Fin ν → ℤ) : ℤ := ∑ i : Fin ν, v i

/-- Predicate defining the set `𝒩 ⊂ ℤ^ν` of multi-integers `m - e_i` with `|m| ≥ 2`. -/
def IsNonlinIndex (ν : ℕ) (n : Fin ν → ℤ) : Prop :=
  ∃ (m : Fin ν →₀ ℕ) (i : Fin ν), 2 ≤ m.degree ∧ n = natToIntVec m - basisVec ν i

/-- The set `𝒩 ⊂ ℤ^ν` of multi-integer homogeneity shifts `m - e_i` with `|m| ≥ 2`. -/
@[ext]
structure NIndex (ν : ℕ) : Type where
  /-- Underlying integer tuple in `ℤ^ν`. -/
  toFun : Fin ν → ℤ
  /-- Proof that `toFun` lies in `𝒩`. -/
  prop : IsNonlinIndex ν toFun
  deriving DecidableEq

/-- Coercion from `NIndex ν` to `Fin ν → ℤ`. -/
instance NIndex.instCoeFun (ν : ℕ) : CoeFun (NIndex ν) (fun _ ↦ Fin ν → ℤ) where
  coe := NIndex.toFun

/-- Nonlinear part `a ∈ \tilde{\mathscr{P}}_ν = (ℂ[[z]]_{\ge 2})^\nu`. -/
@[ext]
structure NonlinPart (ν : ℕ) : Type where
  /-- Component power series `a_i`. -/
  toFun : Fin ν → FormalSeries ν
  /-- Every component has total order at least `2`. -/
  order_ge_two : ∀ i, (2 : ℕ∞) ≤ (toFun i).order

/-- Coercion from `NonlinPart ν` to `Fin ν → FormalSeries ν`. -/
instance NonlinPart.instCoeFun (ν : ℕ) : CoeFun (NonlinPart ν) (fun _ ↦ Fin ν → FormalSeries ν)
    where
  coe := NonlinPart.toFun

end

public section

/-! ### Multi-integer indices and the nonlinearity set `𝒩` -/

@[simp]
theorem natToIntVec_apply {ν : ℕ} (m : Fin ν →₀ ℕ) (j : Fin ν) :
    natToIntVec m j = (m j : ℤ) := by rfl

@[simp]
theorem basisVec_apply {ν : ℕ} (i j : Fin ν) :
    basisVec ν i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

theorem vecSum_def {ν : ℕ} (v : Fin ν → ℤ) : vecSum v = ∑ i : Fin ν, v i := by rfl

@[simp]
theorem vecSum_zero {ν : ℕ} : vecSum (0 : Fin ν → ℤ) = 0 := by
  simp [vecSum]

@[simp]
theorem vecSum_add {ν : ℕ} (u v : Fin ν → ℤ) : vecSum (u + v) = vecSum u + vecSum v := by
  simp [vecSum, Finset.sum_add_distrib]

@[simp]
theorem vecSum_sub {ν : ℕ} (u v : Fin ν → ℤ) : vecSum (u - v) = vecSum u - vecSum v := by
  simp [vecSum, Finset.sum_sub_distrib]

@[simp]
theorem vecSum_natToIntVec {ν : ℕ} (m : Fin ν →₀ ℕ) :
    vecSum (natToIntVec m) = (m.degree : ℤ) := by
  simp [vecSum, natToIntVec, Finsupp.degree_eq_sum]

@[simp]
theorem vecSum_basisVec {ν : ℕ} (i : Fin ν) : vecSum (basisVec ν i) = 1 := by
  simp [vecSum, basisVec]

/-- Characterization of `IsNonlinIndex ν n` by coordinate lower bounds and sum `|n| ≥ 1`. -/
theorem isNonlinIndex_iff {ν : ℕ} {n : Fin ν → ℤ} :
    IsNonlinIndex ν n ↔
      0 < ν ∧ 1 ≤ vecSum n ∧ (∀ j, -1 ≤ n j) ∧
        (Finset.univ.filter fun j ↦ n j < 0).card ≤ 1 := by
  classical
  constructor
  · rintro ⟨m, i, hm, rfl⟩
    refine ⟨i.pos, ?_, ?_, ?_⟩
    · simp only [vecSum_sub, vecSum_natToIntVec, vecSum_basisVec]
      omega
    · intro j
      simp only [Pi.sub_apply, natToIntVec_apply, basisVec_apply]
      split_ifs <;> omega
    · refine Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, natToIntVec_apply,
        basisVec_apply] at ha hb
      by_contra hab
      split_ifs at ha hb with hai hbi <;> omega
  · rintro ⟨hν, hsum, hge, hcard⟩
    let negSet := Finset.univ.filter fun j ↦ n j < 0
    have hi : ∃ i : Fin ν, ∀ j : Fin ν, j ≠ i → 0 ≤ n j := by
      by_cases hne : negSet.Nonempty
      · rcases hne with ⟨i, hi⟩
        refine ⟨i, fun j hji ↦ ?_⟩
        by_contra hneg
        push Not at hneg
        have hj : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
        exact hji (Finset.card_le_one_iff.mp hcard hi hj).symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨⟨0, hν⟩, fun j _ ↦ ?_⟩
        by_contra hneg
        push Not at hneg
        have hj : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
        rw [hne] at hj
        exact Finset.notMem_empty j hj
    rcases hi with ⟨i, hi⟩
    let mFun : Fin ν → ℕ := fun j ↦ (n j + if j = i then 1 else 0).toNat
    let m : Fin ν →₀ ℕ := Finsupp.equivFunOnFinite.symm mFun
    refine ⟨m, i, ?_, ?_⟩
    · have hm : ∀ j, (m j : ℤ) = n j + if j = i then 1 else 0 := by
        intro j
        have hnonneg : 0 ≤ n j + if j = i then 1 else 0 := by
          split_ifs with hji
          · have := hge j; omega
          · simpa using hi j hji
        simpa [m, mFun] using Int.toNat_of_nonneg hnonneg
      have hdeg : (m.degree : ℤ) = vecSum n + 1 := by
        rw [← vecSum_natToIntVec]
        simp only [vecSum, natToIntVec_apply, hm, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      omega
    · ext j
      have hnonneg : 0 ≤ n j + if j = i then 1 else 0 := by
        split_ifs with hji
        · have := hge j; omega
        · simpa using hi j hji
      have hm : (m j : ℤ) = n j + if j = i then 1 else 0 := by
        simpa [m, mFun] using Int.toNat_of_nonneg hnonneg
      simp only [Pi.sub_apply, natToIntVec_apply, basisVec_apply, hm]
      omega

/-- Decidable membership in `𝒩`. -/
instance instDecidablePredIsNonlinIndex (ν : ℕ) : DecidablePred (IsNonlinIndex ν) :=
  fun _ ↦ decidable_of_iff' _ isNonlinIndex_iff

namespace NIndex

@[simp]
theorem coe_mk {ν : ℕ} (f : Fin ν → ℤ) (hf : IsNonlinIndex ν f) (j : Fin ν) :
    (⟨f, hf⟩ : NIndex ν) j = f j := by rfl

/-- Total degree `|n| = ∑_i n_i ≥ 1` of an element `n ∈ 𝒩` as a natural number. -/
def absWeight {ν : ℕ} (n : NIndex ν) : ℕ := (vecSum n).toNat

theorem absWeight_def {ν : ℕ} (n : NIndex ν) : n.absWeight = (vecSum n).toNat := by rfl

theorem one_le_vecSum {ν : ℕ} (n : NIndex ν) : 1 ≤ vecSum n :=
  (isNonlinIndex_iff.mp n.prop).2.1

theorem neg_one_le {ν : ℕ} (n : NIndex ν) (j : Fin ν) : -1 ≤ n j :=
  (isNonlinIndex_iff.mp n.prop).2.2.1 j

theorem one_le_absWeight {ν : ℕ} (n : NIndex ν) : 1 ≤ n.absWeight := by
  have h := n.one_le_vecSum
  rw [absWeight_def]
  omega

@[simp]
theorem natCast_absWeight {ν : ℕ} (n : NIndex ν) : (n.absWeight : ℤ) = vecSum n := by
  have h := n.one_le_vecSum
  rw [absWeight_def]
  omega

/-- Predicate asserting `n + e_i ∈ ℕ^ν`. -/
def isShiftNonneg {ν : ℕ} (n : NIndex ν) (i : Fin ν) : Prop :=
  ∀ j : Fin ν, 0 ≤ n j + basisVec ν i j

/-- Decidability of `n + e_i ∈ ℕ^ν`. -/
instance instDecidableIsShiftNonneg {ν : ℕ} (n : NIndex ν) (i : Fin ν) :
    Decidable (n.isShiftNonneg i) :=
  inferInstanceAs (Decidable (∀ j : Fin ν, 0 ≤ n j + basisVec ν i j))

/-- Natural-number vector `n + e_i` when `n + e_i ∈ ℕ^ν` (and `0` otherwise). -/
noncomputable def shiftNat {ν : ℕ} (n : NIndex ν) (i : Fin ν) : Fin ν →₀ ℕ :=
  if _ : n.isShiftNonneg i then
    Finsupp.equivFunOnFinite.symm fun j ↦ (n j + basisVec ν i j).toNat
  else 0

theorem shiftNat_def {ν : ℕ} (n : NIndex ν) (i : Fin ν) :
    n.shiftNat i =
      if _ : n.isShiftNonneg i then
        Finsupp.equivFunOnFinite.symm fun j ↦ (n j + basisVec ν i j).toNat
      else 0 := by rfl

@[simp]
theorem shiftNat_apply_of_nonneg {ν : ℕ} {n : NIndex ν} {i : Fin ν} (h : n.isShiftNonneg i)
    (j : Fin ν) : (n.shiftNat i j : ℤ) = n j + basisVec ν i j := by
  rw [shiftNat_def, dite_eq_left h]
  rw [Finsupp.coe_equivFunOnFinite_symm]
  exact Int.toNat_of_nonneg (h j)

theorem two_le_degree_shiftNat {ν : ℕ} {n : NIndex ν} {i : Fin ν} (h : n.isShiftNonneg i) :
    2 ≤ (n.shiftNat i).degree := by
  have hsum : ((n.shiftNat i).degree : ℤ) = vecSum n + 1 := by
    rw [← vecSum_natToIntVec]
    simp only [vecSum, natToIntVec_apply, shiftNat_apply_of_nonneg h, Finset.sum_add_distrib]
    have hb : ∑ x : Fin ν, basisVec ν i x = 1 := vecSum_basisVec i
    rw [hb]
  have h1 := n.one_le_vecSum
  omega

/-- Construct an `NIndex ν` from `(m, i)` with `2 ≤ m.degree`. -/
def ofNatSub {ν : ℕ} (m : Fin ν →₀ ℕ) (i : Fin ν) (hm : 2 ≤ m.degree) : NIndex ν :=
  ⟨natToIntVec m - basisVec ν i, ⟨m, i, hm, rfl⟩⟩

@[simp]
theorem ofNatSub_apply {ν : ℕ} (m : Fin ν →₀ ℕ) (i : Fin ν) (hm : 2 ≤ m.degree) (j : Fin ν) :
    ofNatSub m i hm j = (m j : ℤ) - basisVec ν i j := by rfl

theorem isShiftNonneg_ofNatSub {ν : ℕ} (m : Fin ν →₀ ℕ) (i : Fin ν) (hm : 2 ≤ m.degree) :
    (ofNatSub m i hm).isShiftNonneg i := by
  intro j
  simp only [ofNatSub_apply, sub_add_cancel, Nat.cast_nonneg]

@[simp]
theorem shiftNat_ofNatSub {ν : ℕ} (m : Fin ν →₀ ℕ) (i : Fin ν) (hm : 2 ≤ m.degree) :
    (ofNatSub m i hm).shiftNat i = m := by
  ext j
  have h := isShiftNonneg_ofNatSub m i hm
  have h0 := shiftNat_apply_of_nonneg h j
  simp only [ofNatSub_apply, sub_add_cancel] at h0
  exact Int.ofNat.inj h0

@[simp]
theorem ofNatSub_shiftNat {ν : ℕ} {n : NIndex ν} {i : Fin ν} (h : n.isShiftNonneg i) :
    ofNatSub (n.shiftNat i) i (two_le_degree_shiftNat h) = n := by
  ext j
  simp [shiftNat_apply_of_nonneg h j]

/-- Total lexicographic linear order on `NIndex ν`. -/
noncomputable instance instLinearOrder (ν : ℕ) : LinearOrder (NIndex ν) :=
  LinearOrder.lift' (fun n : NIndex ν ↦ toLex (n : Fin ν → ℤ))
    (fun _ _ h ↦ by ext j; exact congr_fun (ofLex_inj.mp h) j)

end NIndex

/-! ### Non-resonance and Bruno small-divisor conditions -/

/-- The finite set of pairs `(j, m)` with `2 ≤ |m| ≤ k + 1` used in small-divisor minima. -/
noncomputable def smallDivisorFinset (ν k : ℕ) : Finset (Fin ν × (Fin ν →₀ ℕ)) :=
  Finset.univ ×ˢ
    (((Fintype.piFinset fun _ : Fin ν ↦ Finset.range (k + 2)).image
      Finsupp.equivFunOnFinite.symm).filter fun m ↦ 2 ≤ m.degree ∧ m.degree ≤ k + 1)

theorem mem_smallDivisorFinset_iff {ν k : ℕ} {p : Fin ν × (Fin ν →₀ ℕ)} :
    p ∈ smallDivisorFinset ν k ↔ 2 ≤ p.2.degree ∧ p.2.degree ≤ k + 1 := by
  rw [smallDivisorFinset, Finset.mem_product]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h2, hk⟩
    refine ⟨⟨fun i ↦ p.2 i, ?_, ?_⟩, h2, hk⟩
    · intro i
      have hi : p.2 i ≤ ∑ j : Fin ν, p.2 j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (p.2 j)) (Finset.mem_univ i)
      rw [← Finsupp.degree_eq_sum] at hi
      dsimp only
      omega
    · ext i; simp

/-- Non-resonance of a multiplier tuple `q ∈ (ℂ^*)^ν` (`q_i ≠ q^m` for `|m| ≥ 2`). -/
def IsNonResonantDiff {ν : ℕ} (q : Fin ν → ℂ) : Prop :=
  (∀ i, q i ≠ 0) ∧ ∀ (i : Fin ν) (m : Fin ν →₀ ℕ), 2 ≤ m.degree → q i ≠ ∏ j : Fin ν, q j ^ m j

theorem isNonResonantDiff_def {ν : ℕ} (q : Fin ν → ℂ) :
    IsNonResonantDiff q =
      ((∀ i, q i ≠ 0) ∧
        ∀ (i : Fin ν) (m : Fin ν →₀ ℕ), 2 ≤ m.degree → q i ≠ ∏ j : Fin ν, q j ^ m j) := by rfl

theorem isNonResonantDiff_iff {ν : ℕ} {q : Fin ν → ℂ} :
    IsNonResonantDiff q ↔
      (∀ i, q i ≠ 0) ∧
        ∀ (i : Fin ν) (m : Fin ν →₀ ℕ), 2 ≤ m.degree → q i ≠ ∏ j : Fin ν, q j ^ m j :=
  Iff.rfl

/-- Weight monomial `q^n = ∏_j q_j^{n_j}` for `n ∈ ℤ^ν`. -/
noncomputable def cPowZ {ν : ℕ} (q : Fin ν → ℂ) (n : Fin ν → ℤ) : ℂ :=
  ∏ j : Fin ν, (q j) ^ (n j)

theorem cPowZ_def {ν : ℕ} (q : Fin ν → ℂ) (n : Fin ν → ℤ) :
    cPowZ q n = ∏ j : Fin ν, (q j) ^ (n j) := by rfl

theorem cPowZ_add {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ j, q j ≠ 0) (u v : Fin ν → ℤ) :
    cPowZ q (u + v) = cPowZ q u * cPowZ q v := by
  simp only [cPowZ_def, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ zpow_add₀ (hq j) (u j) (v j)

theorem cPowZ_basisVec {ν : ℕ} (q : Fin ν → ℂ) (i : Fin ν) :
    cPowZ q (basisVec ν i) = q i := by
  simp [cPowZ_def, basisVec_apply]

theorem cPowZ_natToIntVec {ν : ℕ} (q : Fin ν → ℂ) (m : Fin ν →₀ ℕ) :
    cPowZ q (natToIntVec m) = ∏ j : Fin ν, q j ^ m j := by
  simp [cPowZ_def, natToIntVec]

/-- Equivalence between `IsNonResonantDiff q` and `q^n ≠ 1` for all `n ∈ 𝒩`. -/
theorem isNonResonantDiff_iff_cPowZ {ν : ℕ} {q : Fin ν → ℂ} :
    IsNonResonantDiff q ↔ (∀ i, q i ≠ 0) ∧ ∀ n : NIndex ν, cPowZ q n ≠ 1 := by
  constructor
  · rintro ⟨hq0, hnr⟩
    refine ⟨hq0, fun n ↦ ?_⟩
    rcases n.prop with ⟨m, i, hm, hEq⟩
    have hqprod : cPowZ q n * q i = ∏ j : Fin ν, q j ^ m j := by
      have h1 : (n : Fin ν → ℤ) + basisVec ν i = natToIntVec m := by
        rw [hEq]; ext j; simp
      rw [← cPowZ_basisVec q i, ← cPowZ_add hq0 n (basisVec ν i), h1, cPowZ_natToIntVec]
    intro hc1
    rw [hc1, one_mul] at hqprod
    exact hnr i m hm hqprod
  · rintro ⟨hq0, hnr⟩
    refine ⟨hq0, fun i m hm heq ↦ ?_⟩
    let n : NIndex ν := NIndex.ofNatSub m i hm
    have h1 : (n : Fin ν → ℤ) + basisVec ν i = natToIntVec m := by
      ext j; simp [n]
    have hqprod : cPowZ q n * q i = ∏ j : Fin ν, q j ^ m j := by
      rw [← cPowZ_basisVec q i, ← cPowZ_add hq0 n (basisVec ν i), h1, cPowZ_natToIntVec]
    rw [← heq] at hqprod
    have : cPowZ q n = 1 := mul_right_cancel₀ (hq0 i) (hqprod.trans (one_mul (q i)).symm)
    exact hnr n this

/-- Euclidean distance `d(z, ℤ)` of `z ∈ ℂ` to the integers. -/
noncomputable def distInt (z : ℂ) : ℝ :=
  Metric.infDist z (Set.range (Int.cast : ℤ → ℂ))

theorem distInt_def (z : ℂ) :
    distInt z = Metric.infDist z (Set.range (Int.cast : ℤ → ℂ)) := by rfl

/-- Small-divisor function `Ω(k)` computed from a logarithmic lift `λ` of `q`. -/
noncomputable def omegaDiffViaLam {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) : ℝ :=
  if h : (smallDivisorFinset ν k).Nonempty then
    min 1 ((smallDivisorFinset ν k).inf' h fun p ↦
      distInt ((∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1))
  else 1

theorem omegaDiffViaLam_def {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) :
    omegaDiffViaLam lam k =
      if h : (smallDivisorFinset ν k).Nonempty then
        min 1 ((smallDivisorFinset ν k).inf' h fun p ↦
          distInt ((∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1))
      else 1 := by rfl

/-- Canonical logarithmic lift `λ_j = log(q_j) / (2πi)` for `q ∈ (ℂ^*)^ν`. -/
noncomputable def logLift {ν : ℕ} (q : Fin ν → ℂ) : Fin ν → ℂ :=
  fun j ↦ Complex.log (q j) / (2 * Real.pi * Complex.I)

theorem logLift_def {ν : ℕ} (q : Fin ν → ℂ) (j : Fin ν) :
    logLift q j = Complex.log (q j) / (2 * Real.pi * Complex.I) := by rfl

/-- Small-divisor function `Ω(k)` for diffeomorphisms (`def:Brunodiff`). -/
noncomputable def omegaDiff {ν : ℕ} (q : Fin ν → ℂ) (k : ℕ) : ℝ :=
  omegaDiffViaLam (logLift q) k

theorem omegaDiff_def {ν : ℕ} (q : Fin ν → ℂ) (k : ℕ) :
    omegaDiff q k = omegaDiffViaLam (logLift q) k := by rfl

/-- Bruno series `ℬ(q)` for diffeomorphisms (`eqBrunoseries`). -/
noncomputable def brunoSeriesDiff {ν : ℕ} (q : Fin ν → ℂ) : ℝ :=
  ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiff q (k + 1))

theorem brunoSeriesDiff_def {ν : ℕ} (q : Fin ν → ℂ) :
    brunoSeriesDiff q =
      ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiff q (k + 1)) := by
  rfl

/-- Bruno condition for a diffeomorphism multiplier tuple `q` (`def:Brunodiff`). -/
def IsBrunoDiff {ν : ℕ} (q : Fin ν → ℂ) : Prop :=
  IsNonResonantDiff q ∧
    Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiff q (k + 1))

theorem isBrunoDiff_def {ν : ℕ} (q : Fin ν → ℂ) :
    IsBrunoDiff q =
      (IsNonResonantDiff q ∧
        Summable fun k : ℕ ↦
          (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiff q (k + 1))) := by rfl

/-- Non-resonance of a vector field spectrum `λ ∈ ℂ^ν` (`λ_i ≠ m · λ` for `|m| ≥ 2`). -/
def IsNonResonantVF {ν : ℕ} (lam : Fin ν → ℂ) : Prop :=
  ∀ (i : Fin ν) (m : Fin ν →₀ ℕ), 2 ≤ m.degree → lam i ≠ ∑ j : Fin ν, (m j : ℂ) * lam j

theorem isNonResonantVF_def {ν : ℕ} (lam : Fin ν → ℂ) :
    IsNonResonantVF lam =
      (∀ (i : Fin ν) (m : Fin ν →₀ ℕ), 2 ≤ m.degree → lam i ≠ ∑ j : Fin ν, (m j : ℂ) * lam j) := by
  rfl

/-- Complex dot product `λ · n` for `λ ∈ ℂ^ν` and `n ∈ ℤ^ν`. -/
def cDotZ {ν : ℕ} (lam : Fin ν → ℂ) (n : Fin ν → ℤ) : ℂ :=
  ∑ j : Fin ν, lam j * (n j : ℂ)

theorem cDotZ_def {ν : ℕ} (lam : Fin ν → ℂ) (n : Fin ν → ℤ) :
    cDotZ lam n = ∑ j : Fin ν, lam j * (n j : ℂ) := by rfl

theorem isNonResonantVF_iff_cDotZ {ν : ℕ} {lam : Fin ν → ℂ} :
    IsNonResonantVF lam ↔ ∀ n : NIndex ν, cDotZ lam n ≠ 0 := by
  constructor
  · intro hnr n h0
    rcases n.prop with ⟨m, i, hm, hEq⟩
    have hdot : cDotZ lam n + lam i = ∑ j : Fin ν, (m j : ℂ) * lam j := by
      have : ∑ j : Fin ν, lam j * ((n j + basisVec ν i j : ℤ) : ℂ) =
          ∑ j : Fin ν, (m j : ℂ) * lam j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : n j + basisVec ν i j = (m j : ℤ) := by
          have := congr_fun hEq j
          simp only [Pi.sub_apply, natToIntVec_apply] at this
          omega
        rw [hj, Int.cast_natCast, mul_comm]
      simpa [cDotZ_def, basisVec_apply, mul_add, Finset.sum_add_distrib] using this
    rw [h0, zero_add] at hdot
    exact hnr i m hm hdot
  · intro hnr i m hm heq
    let n : NIndex ν := NIndex.ofNatSub m i hm
    have hdot : cDotZ lam n = 0 := by
      have : cDotZ lam n + lam i = ∑ j : Fin ν, (m j : ℂ) * lam j := by
        simp [n, cDotZ_def, basisVec_apply, sub_eq_add_neg, mul_add, Finset.sum_add_distrib,
          mul_comm]
      rw [← heq] at this
      exact add_eq_right.mp this
    exact hnr n hdot

/-- Small-divisor function `Ω_{v.f.}(k)` for vector fields (`eqBru`). -/
noncomputable def omegaVF {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) : ℝ :=
  if h : (smallDivisorFinset ν k).Nonempty then
    min 1 ((smallDivisorFinset ν k).inf' h fun p ↦
      ‖(∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1‖)
  else 1

theorem omegaVF_def {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) :
    omegaVF lam k =
      if h : (smallDivisorFinset ν k).Nonempty then
        min 1 ((smallDivisorFinset ν k).inf' h fun p ↦
          ‖(∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1‖)
      else 1 := by rfl

/-- Bruno series `ℬ_{v.f.}(λ)` for vector fields (`def:BrunoVF`). -/
noncomputable def brunoSeriesVF {ν : ℕ} (lam : Fin ν → ℂ) : ℝ :=
  ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaVF lam (k + 1))

theorem brunoSeriesVF_def {ν : ℕ} (lam : Fin ν → ℂ) :
    brunoSeriesVF lam =
      ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaVF lam (k + 1)) := by
  rfl

/-- Bruno condition for a vector field spectrum `λ` (`def:BrunoVF`). -/
def IsBrunoVF {ν : ℕ} (lam : Fin ν → ℂ) : Prop :=
  IsNonResonantVF lam ∧
    Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaVF lam (k + 1))

theorem isBrunoVF_def {ν : ℕ} (lam : Fin ν → ℂ) :
    IsBrunoVF lam =
      (IsNonResonantVF lam ∧
        Summable fun k : ℕ ↦
          (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaVF lam (k + 1))) := by rfl

/-- Universal numerical Bruno constant `γ = ∑_{k ≥ 1} (1/k - 1/(k+1)) log(k + 2)`. -/
noncomputable def brunoGamma : ℝ :=
  ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ)

theorem brunoGamma_def :
    brunoGamma = ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ) := by rfl

/-! ### Formal power series, operators, and homogeneity (`§3.1`) -/

namespace NonlinPart

@[simp]
theorem coe_mk {ν : ℕ} (f : Fin ν → FormalSeries ν) (hf : ∀ i, (2 : ℕ∞) ≤ (f i).order)
    (i : Fin ν) : (⟨f, hf⟩ : NonlinPart ν) i = f i := by rfl

theorem constantCoeff_eq_zero {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    MvPowerSeries.constantCoeff (a i) = 0 := by
  have h1 : (1 : ℕ∞) ≤ (a i).order := le_trans (by decide) (a.order_ge_two i)
  exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp h1

theorem coeff_eq_zero_of_degree_le_one {ν : ℕ} (a : NonlinPart ν) (i : Fin ν)
    {m : Fin ν →₀ ℕ} (hm : m.degree ≤ 1) : MvPowerSeries.coeff m (a i) = 0 :=
  MvPowerSeries.coeff_of_lt_order
    (lt_of_lt_of_le (show (m.degree : ℕ∞) < ((2 : ℕ) : ℕ∞) from
      ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hm)) (a.order_ge_two i))

/-- Coefficient `a_{i, n}` indexing `a_i(z) = ∑_{n ∈ 𝒩} a_{i, n} z^{n + e_i}`. -/
noncomputable def aCoeff {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) (n : NIndex ν) : ℂ :=
  if _ : n.isShiftNonneg i then MvPowerSeries.coeff (n.shiftNat i) (a i) else 0

theorem aCoeff_def {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) (n : NIndex ν) :
    a.aCoeff i n =
      if _ : n.isShiftNonneg i then MvPowerSeries.coeff (n.shiftNat i) (a i) else 0 := by rfl

theorem aCoeff_eq_zero_of_not_nonneg {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) (n : NIndex ν)
    (h : ¬ n.isShiftNonneg i) : a.aCoeff i n = 0 := by
  rw [aCoeff_def, dite_eq_right h]

@[simp]
theorem aCoeff_ofNatSub {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) (m : Fin ν →₀ ℕ)
    (hm : 2 ≤ m.degree) : a.aCoeff i (NIndex.ofNatSub m i hm) = MvPowerSeries.coeff m (a i) := by
  rw [aCoeff_def, dite_eq_left (NIndex.isShiftNonneg_ofNatSub m i hm), NIndex.shiftNat_ofNatSub]

/-- Universal positive-coefficient series `a^* ∈ \tilde{\mathscr{P}}_ν` with all `a^*_{i,m} = 1`
for `|m| ≥ 2`. -/
noncomputable def universalSeries (ν : ℕ) : NonlinPart ν where
  toFun _ := fun m ↦ if 2 ≤ m.degree then (1 : ℂ) else 0
  order_ge_two _ := MvPowerSeries.nat_le_order (n := 2) fun d hd ↦ by
    change (if 2 ≤ d.degree then (1 : ℂ) else 0) = 0
    exact ite_eq_right_iff.mpr fun h2 ↦ absurd (Nat.lt_of_le_of_lt h2 hd) (Nat.lt_irrefl _)

@[simp]
theorem aCoeff_universalSeries {ν : ℕ} (i : Fin ν) {n : NIndex ν} (h : n.isShiftNonneg i) :
    (universalSeries ν).aCoeff i n = 1 := by
  rw [aCoeff_def, dite_eq_left h, universalSeries]
  change (if 2 ≤ (n.shiftNat i).degree then (1 : ℂ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h2 ↦ absurd (NIndex.two_le_degree_shiftNat h) h2

/-- Tangent-to-identity formal diffeomorphism `id + a ∈ \tilde{\mathscr{G}}_{ν, id}`. -/
noncomputable def toCoordAuto {ν : ℕ} (a : NonlinPart ν) :
    MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  ⟨fun i ↦ MvPowerSeries.X i + a i, by
    rw [MvPowerSeries.isFormalCoordAuto_iff_isUnit_det]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp [a.constantCoeff_eq_zero i]
    · have hjac : MvPowerSeries.originJacobian (fun i ↦ MvPowerSeries.X i + a i) = 1 := by
        ext i j
        rw [MvPowerSeries.originJacobian_eq_coeff_single, map_add, MvPowerSeries.coeff_X,
          a.coeff_eq_zero_of_degree_le_one i (by simp)]
        simp [Matrix.one_apply, Finsupp.single_left_inj (one_ne_zero), eq_comm]
      rw [hjac, Matrix.det_one]
      exact isUnit_one⟩

@[simp]
theorem toCoordAuto_apply {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    a.toCoordAuto i = MvPowerSeries.X i + a i := by rfl

theorem toCoordAuto_mem_ker {ν : ℕ} (a : NonlinPart ν) :
    a.toCoordAuto ∈ (MvPowerSeries.CoordAuto.jacobianHom (σ := Fin ν) (R := ℂ)).ker := by
  rw [MvPowerSeries.CoordAuto.mem_ker_jacobianHom_iff]
  ext i j
  rw [MvPowerSeries.originJacobian_eq_coeff_single, toCoordAuto_apply, map_add,
    MvPowerSeries.coeff_X, a.coeff_eq_zero_of_degree_le_one i (by simp)]
  simp [Matrix.one_apply, Finsupp.single_left_inj (one_ne_zero), eq_comm]

end NonlinPart

/-- Diagonal linear map `R_q(z) = (q_1 z_1, …, q_ν z_ν)` as a formal coordinate family. -/
noncomputable def diagLinearFamily {ν : ℕ} (q : Fin ν → ℂ) : Fin ν → FormalSeries ν :=
  MvPowerSeries.linearFamily (Matrix.diagonal q)

theorem diagLinearFamily_apply {ν : ℕ} (q : Fin ν → ℂ) (i : Fin ν) :
    diagLinearFamily q i = MvPowerSeries.C (q i) * MvPowerSeries.X i := by
  rw [diagLinearFamily, MvPowerSeries.linearFamily_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Diagonal formal automorphism `R_q ∈ \tilde{\mathscr{G}}_ν` for `q ∈ (ℂ^*)^ν`. -/
noncomputable def diagCoordAuto {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) :
    MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  MvPowerSeries.CoordAuto.linearSection
    (Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal q) (by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i)))

@[simp]
theorem diagCoordAuto_apply {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (i : Fin ν) :
    diagCoordAuto hq i = MvPowerSeries.C (q i) * MvPowerSeries.X i := by
  rw [diagCoordAuto, MvPowerSeries.CoordAuto.linearSection_apply]
  exact diagLinearFamily_apply q i

/-- Composition algebra homomorphism `C_v : φ ↦ φ ∘ v` for `v ∈ (ℂ[[z]]_{\ge 1})^ν`. -/
noncomputable def compAlgHom {ν : ℕ} (v : Fin ν → FormalSeries ν)
    (hv : ∀ i, MvPowerSeries.constantCoeff (v i) = 0) :
    FormalSeries ν →ₐ[ℂ] FormalSeries ν :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hv)

@[simp]
theorem compAlgHom_apply {ν : ℕ} (v : Fin ν → FormalSeries ν)
    (hv : ∀ i, MvPowerSeries.constantCoeff (v i) = 0) (φ : FormalSeries ν) :
    compAlgHom v hv φ = MvPowerSeries.subst v φ := by
  rw [compAlgHom, MvPowerSeries.substAlgHom_apply]

/-- Linear operator `M_q = C_{R_q}` associated to a diagonal multiplier `q`. -/
noncomputable def diagCompOp {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) :
    FormalSeries ν ≃ₐ[ℂ] FormalSeries ν :=
  MvPowerSeries.CoordAuto.substAlgEquiv (diagCoordAuto hq)

@[simp]
theorem diagCompOp_apply {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (φ : FormalSeries ν) :
    diagCompOp hq φ = MvPowerSeries.subst (diagLinearFamily q) φ := by
  rw [diagCompOp, MvPowerSeries.CoordAuto.substAlgEquiv_apply]
  congr 1; funext i
  rw [diagCoordAuto_apply hq i, diagLinearFamily_apply q i]

/-- Derivation `X_v = ∑_i v_i ∂_i` associated to a formal vector field `v`. -/
noncomputable def derivOp {ν : ℕ} (v : Fin ν → FormalSeries ν) :
    Derivation ℂ (FormalSeries ν) (FormalSeries ν) :=
  MvPowerSeries.mkDerivation ℂ (Fin ν) v

@[simp]
theorem derivOp_apply {ν : ℕ} (v : Fin ν → FormalSeries ν) (φ : FormalSeries ν) :
    derivOp v φ = ∑ i : Fin ν, v i * MvPowerSeries.pderiv i φ := by
  rw [derivOp, MvPowerSeries.mkDerivation_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Linear vector field derivation `L_λ = ∑_i λ_i z_i ∂_i`. -/
noncomputable def linearDiagDeriv {ν : ℕ} (lam : Fin ν → ℂ) :
    Derivation ℂ (FormalSeries ν) (FormalSeries ν) :=
  derivOp (diagLinearFamily lam)

@[simp]
theorem linearDiagDeriv_apply {ν : ℕ} (lam : Fin ν → ℂ) (φ : FormalSeries ν) :
    linearDiagDeriv lam φ =
      ∑ i : Fin ν, MvPowerSeries.C (lam i) * MvPowerSeries.X i * MvPowerSeries.pderiv i φ := by
  simp [linearDiagDeriv, diagLinearFamily_apply]

/-- Tangent-to-identity formal operator: `ord(Θ φ - φ) ≥ ord φ + 1` for all `φ`. -/
def IsTangentToIdOp {ν : ℕ} (θ : FormalOp ν) : Prop :=
  ∀ φ : FormalSeries ν, φ.order + 1 ≤ (θ φ - φ).order

/-- Order-nondecreasing formal operator: `ord(D φ) ≥ ord φ` for all `φ`. -/
def IsOrderNondecreasing {ν : ℕ} (D : FormalOp ν) : Prop :=
  ∀ φ : FormalSeries ν, φ.order ≤ (D φ).order

/-- Predicate checking that `m + n ∈ ℕ^ν` for `m ∈ ℕ^ν` and `n ∈ ℤ^ν`. -/
def isShiftExponentNonneg {ν : ℕ} (m : Fin ν →₀ ℕ) (n : Fin ν → ℤ) : Prop :=
  ∀ i : Fin ν, 0 ≤ (m i : ℤ) + n i

/-- Decidability of `m + n ∈ ℕ^ν`. -/
instance instDecidableIsShiftExponentNonneg {ν : ℕ} (m : Fin ν →₀ ℕ) (n : Fin ν → ℤ) :
    Decidable (isShiftExponentNonneg m n) :=
  inferInstanceAs (Decidable (∀ i : Fin ν, 0 ≤ (m i : ℤ) + n i))

/-- Shifted multi-index `m + n ∈ ℕ^ν` when `m + n` has non-negative coordinates. -/
noncomputable def shiftExponent {ν : ℕ} (m : Fin ν →₀ ℕ) (n : Fin ν → ℤ) : Fin ν →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ ((m i : ℤ) + n i).toNat

@[simp]
theorem shiftExponent_apply_of_nonneg {ν : ℕ} {m : Fin ν →₀ ℕ} {n : Fin ν → ℤ}
    (h : isShiftExponentNonneg m n) (i : Fin ν) :
    (shiftExponent m n i : ℤ) = (m i : ℤ) + n i := by
  rw [shiftExponent, Finsupp.coe_equivFunOnFinite_symm]
  exact Int.toNat_of_nonneg (h i)

/-- Multi-homogeneous operator of degree `n ∈ ℤ^ν`: `D(ℂ z^m) ⊂ ℂ z^{m + n}` for all `m ∈ ℕ^ν`. -/
def IsMultiHomogeneous {ν : ℕ} (D : FormalOp ν) (n : Fin ν → ℤ) : Prop :=
  ∀ m : Fin ν →₀ ℕ, ∃ c : ℂ,
    D (MvPowerSeries.monomial m 1) =
      if _ : isShiftExponentNonneg m n then
        MvPowerSeries.monomial (shiftExponent m n) c
      else 0

theorem isTangentToIdOp_def {ν : ℕ} (θ : FormalOp ν) :
    IsTangentToIdOp θ = ∀ φ : FormalSeries ν, φ.order + 1 ≤ (θ φ - φ).order := by rfl

theorem isOrderNondecreasing_def {ν : ℕ} (D : FormalOp ν) :
    IsOrderNondecreasing D = ∀ φ : FormalSeries ν, φ.order ≤ (D φ).order := by rfl

theorem isMultiHomogeneous_def {ν : ℕ} (D : FormalOp ν) (n : Fin ν → ℤ) :
    IsMultiHomogeneous D n =
      (∀ m : Fin ν →₀ ℕ, ∃ c : ℂ,
        D (MvPowerSeries.monomial m 1) =
          if _ : isShiftExponentNonneg m n then
            MvPowerSeries.monomial (shiftExponent m n) c
          else 0) := by rfl

end

end Papers.arxiv_2507_13216

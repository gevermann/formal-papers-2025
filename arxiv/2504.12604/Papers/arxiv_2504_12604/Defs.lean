module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function",
   arXiv:2504.12604 (v1), https://arxiv.org/abs/2504.12604v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Discriminant
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Real
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Even
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Int.ModEq

/-!
# Core Definitions for $k$-ary Linear Codes, Construction A Lattices, and Weight Enumerators

Foundational definitions and basic API for $k$-ary linear codes over $\mathbb{Z}_k$, reusing
canonical `TauCeti` carriers (`TauCeti.LinearCode`, `Submodule.euclideanDual`,
`TauCeti.ConstructionA.lattice`, `TauCeti.ConstructionA.realLattice`) and defining the paper's
modified Euclidean weight, doubly-even and Type II predicates, complete and symmetrized weight
enumerators, and the $k$ auxiliary 1-dimensional coset theta functions $A_0(z), \dots, A_{k-1}(z)$.

## Main declarations

- `Papers.arxiv_2504_12604.codeInner`: Euclidean inner product on $\mathbb{Z}_k^n$.
- `Papers.arxiv_2504_12604.dualCode`: Dual code $C^{\bot} = \mathrm{euclideanDual}\;C$.
- `Papers.arxiv_2504_12604.IsSelfOrthogonal`, `Papers.arxiv_2504_12604.IsSelfDual`:
  Self-orthogonality ($C \subseteq C^{\bot}$) and self-duality ($C = C^{\bot}$).
- `Papers.arxiv_2504_12604.euclideanWeight`, `Papers.arxiv_2504_12604.IsDoublyEven`,
  `Papers.arxiv_2504_12604.IsTypeII`: Modified Euclidean weight, doubly-evenness modulo $2k$,
  and Type II codes for even $k$.
- `Papers.arxiv_2504_12604.modKHom`, `Papers.arxiv_2504_12604.codeLift`,
  `Papers.arxiv_2504_12604.constructionALattice`: Reduction modulo $k$, integer preimage
  $\rho^{-1}(C)$, and Construction A lattice $\Gamma_C = \frac{1}{\sqrt{k}}\rho^{-1}(C)$ in
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2504_12604.hammingWeight`, `Papers.arxiv_2504_12604.symbolWeight`,
  `Papers.arxiv_2504_12604.completeWeightEnum`, `Papers.arxiv_2504_12604.symmWeightEnumOdd`,
  `Papers.arxiv_2504_12604.symmWeightEnumEven`: Hamming weight, coordinate frequencies,
  complete weight enumerator $W_C$, and symmetrized weight enumerator $S_C$.
- `Papers.arxiv_2504_12604.cosetTheta`: Auxiliary coset theta functions $A_j(z)$ on $\mathbb{H}$.

## Source correspondence

- `arXiv:2504.12604v1`, Section II, Definition 1 (`main.tex:182-189`): `modKHom`, `codeLift`,
  `constructionALattice`, `mem_constructionALattice_iff`.
- `arXiv:2504.12604v1`, Section II, Definition 2 (`main.tex:191-194`): `codeInner`.
- `arXiv:2504.12604v1`, Section II, Definition 3 (`main.tex:196-200`): `dualCode`,
  `IsSelfOrthogonal`, `IsSelfDual`.
- `arXiv:2504.12604v1`, Section II, Definition 4 & Remark 1 (`main.tex:202-211`):
  `euclideanWeight`, `IsDoublyEven`, `IsTypeII`, `bannaiEuclideanWeight`,
  `isDoublyEven_iff_bannaiEuclideanWeight`.
- `arXiv:2504.12604v1`, Section III, Definition 7 (`main.tex:374-386`): `cosetTheta`.
- `arXiv:2504.12604v1`, Section III (`main.tex:428-446`): `hammingWeight`, `symbolWeight`,
  `completeWeightEnum`, `symmWeightEnumOdd`, `symmWeightEnumEven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12604

open scoped BigOperators UpperHalfPlane Pointwise

section CodeInnerAndDuality

/-- The standard Euclidean inner product `c₁ · c₂ = ∑ i, c₁ i * c₂ i` in `(ZMod k)^n`. -/
def codeInner {k n : ℕ} (c₁ c₂ : Fin n → ZMod k) : ZMod k :=
  c₁ ⬝ᵥ c₂

theorem codeInner_def {k n : ℕ} (c₁ c₂ : Fin n → ZMod k) :
    codeInner c₁ c₂ = ∑ i : Fin n, c₁ i * c₂ i := by
  rfl

@[simp]
theorem codeInner_zero_left {k n : ℕ} (c : Fin n → ZMod k) : codeInner 0 c = 0 := by
  simp [codeInner]

@[simp]
theorem codeInner_zero_right {k n : ℕ} (c : Fin n → ZMod k) : codeInner c 0 = 0 := by
  simp [codeInner]

theorem codeInner_comm {k n : ℕ} (c₁ c₂ : Fin n → ZMod k) :
    codeInner c₁ c₂ = codeInner c₂ c₁ :=
  dotProduct_comm c₁ c₂

/-- The dual code `C^⊥ = {c' ∈ (ZMod k)^n | ∀ c ∈ C, c · c' = 0}` of a `k`-ary linear code,
defined directly via `Submodule.euclideanDual`. -/
abbrev dualCode {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    TauCeti.LinearCode (ZMod k) (Fin n) :=
  C.euclideanDual

theorem mem_dualCode {k n : ℕ} {C : TauCeti.LinearCode (ZMod k) (Fin n)}
    {c' : Fin n → ZMod k} :
    c' ∈ dualCode C ↔ ∀ c ∈ C, codeInner c c' = 0 :=
  Submodule.mem_euclideanDual

/-- Cardinality product identity `|C| * |C^⊥| = k^n` for a linear code `C ⊆ (ZMod k)^n`. -/
theorem card_mul_card_dualCode {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    Nat.card C * Nat.card (dualCode C) = k ^ n := by
  let A := (TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower (Fin n)
  have hnondeg : A.IsNondegenerate :=
    TauCeti.FiniteBilinearModule.IsNondegenerate.coordinatePower
      (TauCeti.FiniteBilinearModule.isNondegenerate_zmodStandard (m := k)) (Fin n)
  have hcard := TauCeti.FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A hnondeg C.toAddSubgroup
  change Nat.card C * Nat.card (((TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower
      (Fin n)).orthogonalComplement C.toAddSubgroup) =
    Nat.card (Fin n → ZMod k) at hcard
  rw [TauCeti.orthogonalComplement_coordinatePower_zmodStandard (m := k) C.toAddSubgroup,
    Submodule.toAddSubgroup_toZModSubmodule] at hcard
  simpa [dualCode, Nat.card_fun, ZMod.card] using hcard

/-- Double dual identity `(C^⊥)^⊥ = C` for a linear code `C ⊆ (ZMod k)^n`. -/
theorem dualCode_dualCode {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    dualCode (dualCode C) = C := by
  apply Submodule.toAddSubgroup_injective
  let A := (TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower (Fin n)
  have hnondeg : A.IsNondegenerate :=
    TauCeti.FiniteBilinearModule.IsNondegenerate.coordinatePower
      (TauCeti.FiniteBilinearModule.isNondegenerate_zmodStandard (m := k)) (Fin n)
  have h := TauCeti.FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
    A hnondeg C.toAddSubgroup
  change ((TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower
      (Fin n)).orthogonalComplement
        (((TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower
          (Fin n)).orthogonalComplement C.toAddSubgroup) = C.toAddSubgroup at h
  rwa [TauCeti.orthogonalComplement_coordinatePower_zmodStandard (m := k) C.toAddSubgroup,
    Submodule.toAddSubgroup_toZModSubmodule,
    TauCeti.orthogonalComplement_coordinatePower_zmodStandard (m := k)
      C.euclideanDual.toAddSubgroup,
    Submodule.toAddSubgroup_toZModSubmodule] at h

/-- A `k`-ary linear code `C ⊆ (ZMod k)^n` is self-orthogonal if `C ≤ dualCode C`. -/
abbrev IsSelfOrthogonal {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) : Prop :=
  C.IsSelfOrthogonal

theorem isSelfOrthogonal_iff {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsSelfOrthogonal C ↔ ∀ c₁ ∈ C, ∀ c₂ ∈ C, codeInner c₁ c₂ = 0 :=
  Submodule.isSelfOrthogonal_iff

/-- A `k`-ary linear code `C ⊆ (ZMod k)^n` is self-dual if `C = dualCode C`. -/
abbrev IsSelfDual {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) : Prop :=
  C.IsSelfDual

theorem isSelfDual_iff {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsSelfDual C ↔ C = dualCode C :=
  Submodule.isSelfDual_iff

theorem IsSelfDual.card_sq {k n : ℕ} [NeZero k] {C : TauCeti.LinearCode (ZMod k) (Fin n)}
    (h : IsSelfDual C) : Nat.card C ^ 2 = k ^ n := by
  have hmul := card_mul_card_dualCode C
  change Nat.card C * Nat.card C.euclideanDual = k ^ n at hmul
  rw [h.euclideanDual_eq, ← sq] at hmul
  exact hmul

theorem isSelfDual_of_isSelfOrthogonal_of_card_sq {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (horth : IsSelfOrthogonal C)
    (hcard : Nat.card C ^ 2 = k ^ n) : IsSelfDual C := by
  rw [isSelfDual_iff]
  apply Submodule.toAddSubgroup_injective
  let A := (TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower (Fin n)
  have hnondeg : A.IsNondegenerate :=
    TauCeti.FiniteBilinearModule.IsNondegenerate.coordinatePower
      (TauCeti.FiniteBilinearModule.isNondegenerate_zmodStandard (m := k)) (Fin n)
  have hiso : A.IsIsotropic C.toAddSubgroup :=
    (TauCeti.isIsotropic_coordinatePower_zmodStandard_iff (m := k) C.toAddSubgroup).mpr
      ((isSelfOrthogonal_iff C).mp horth)
  have hlag : A.IsLagrangian C.toAddSubgroup :=
    TauCeti.FiniteBilinearModule.IsIsotropic.isLagrangian_of_card_sq_eq
      A hiso hnondeg (by simpa [A, Nat.card_fun, ZMod.card] using hcard)
  rw [TauCeti.FiniteBilinearModule.isLagrangian_def] at hlag
  change C.toAddSubgroup =
      ((TauCeti.FiniteBilinearModule.zmodStandard k).coordinatePower (Fin n)).orthogonalComplement
        C.toAddSubgroup at hlag
  rwa [TauCeti.orthogonalComplement_coordinatePower_zmodStandard (m := k) C.toAddSubgroup,
    Submodule.toAddSubgroup_toZModSubmodule] at hlag

end CodeInnerAndDuality

section DoublyEvenAndTypeII

/-- The modified Euclidean weight `∑ i, (c i).val ^ 2` of a codeword `c : Fin n → ZMod k`
(Section II, Definition 4). -/
def euclideanWeight {k n : ℕ} (c : Fin n → ZMod k) : ℕ :=
  ∑ i : Fin n, (c i).val ^ 2

theorem euclideanWeight_def {k n : ℕ} (c : Fin n → ZMod k) :
    euclideanWeight c = ∑ i : Fin n, (c i).val ^ 2 := by
  rfl

/-- Well-definedness of `euclideanWeight c mod 2k` independent of integer representatives when
`k` is even (`main.tex:204-208`). -/
theorem int_sum_sq_modEq_two_mul {k n : ℕ} (hk : Even k) {x y : Fin n → ℤ}
    (hxy : ∀ i, x i ≡ y i [ZMOD (k : ℤ)]) :
    (∑ i : Fin n, x i ^ 2) ≡ (∑ i : Fin n, y i ^ 2) [ZMOD (2 * k : ℤ)] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := hk
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hxy i)
  refine ⟨q * (x i + (m : ℤ) * q), ?_⟩
  have hk2 : (k : ℤ) = 2 * (m : ℤ) := by omega
  have hy : y i = x i + (k : ℤ) * q := by linarith
  calc
    (y i) ^ 2 - (x i) ^ 2 = (x i + (k : ℤ) * q) ^ 2 - (x i) ^ 2 := by rw [hy]
    _ = 2 * (k : ℤ) * (q * (x i + (m : ℤ) * q)) := by
      rw [hk2]
      ring

/-- Bannai et al.'s symmetric Euclidean weight `∑ i, min((c i).val ^ 2, (k - (c i).val) ^ 2)`
for `c : Fin n → ZMod k` (Section II, Remark 1). -/
def bannaiEuclideanWeight {k n : ℕ} (c : Fin n → ZMod k) : ℕ :=
  ∑ i : Fin n, min ((c i).val ^ 2) ((k - (c i).val) ^ 2)

/-- Equivalence of `2 * k ∣ euclideanWeight c` and `2 * k ∣ bannaiEuclideanWeight c` for even `k`
(Section II, Remark 1). -/
theorem two_mul_dvd_euclideanWeight_iff_bannai {k n : ℕ} [NeZero k] (hk : Even k)
    (c : Fin n → ZMod k) :
    2 * k ∣ euclideanWeight c ↔ 2 * k ∣ bannaiEuclideanWeight c := by
  suffices h : (euclideanWeight c : ℤ) ≡ (bannaiEuclideanWeight c : ℤ) [ZMOD (2 * k : ℤ)] by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
    exact h.dvd_iff
  push_cast [euclideanWeight_def, bannaiEuclideanWeight]
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := hk
  have hlt : (c i).val < k := ZMod.val_lt (c i)
  by_cases hle : (c i).val ≤ k - (c i).val
  · change 2 * (k : ℤ) ∣ min (((c i).val : ℤ) ^ 2) (((k - (c i).val : ℕ) : ℤ) ^ 2) -
        ((c i).val : ℤ) ^ 2
    rw [min_eq_left (by gcongr), sub_self]
    exact dvd_zero _
  · have hgt : k - (c i).val ≤ (c i).val := by omega
    change 2 * (k : ℤ) ∣ min (((c i).val : ℤ) ^ 2) (((k - (c i).val : ℕ) : ℤ) ^ 2) -
        ((c i).val : ℤ) ^ 2
    rw [min_eq_right (by gcongr)]
    have hcast : ((k - (c i).val : ℕ) : ℤ) = (k : ℤ) - ((c i).val : ℤ) := Nat.cast_sub hlt.le
    rw [hcast]
    refine ⟨(m : ℤ) - ((c i).val : ℤ), ?_⟩
    have hk2 : (k : ℤ) = 2 * (m : ℤ) := by omega
    calc
      ((k : ℤ) - ((c i).val : ℤ)) ^ 2 - ((c i).val : ℤ) ^ 2
        = (k : ℤ) * ((k : ℤ) - 2 * ((c i).val : ℤ)) := by ring
      _ = 2 * (k : ℤ) * ((m : ℤ) - ((c i).val : ℤ)) := by
        rw [hk2]
        ring

/-- For even `k`, a linear code `C ⊆ (ZMod k)^n` is doubly even if `2 * k ∣ euclideanWeight c`
for every `c ∈ C` (Section II, Definition 4). -/
def IsDoublyEven {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) : Prop :=
  Even k ∧ ∀ c ∈ C, 2 * k ∣ euclideanWeight c

theorem isDoublyEven_iff {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsDoublyEven C ↔ Even k ∧ ∀ c ∈ C, 2 * k ∣ euclideanWeight c :=
  Iff.rfl

theorem isDoublyEven_iff_bannaiEuclideanWeight {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsDoublyEven C ↔ Even k ∧ ∀ c ∈ C, 2 * k ∣ bannaiEuclideanWeight c := by
  refine ⟨fun ⟨hk, h⟩ ↦ ⟨hk, fun c hc ↦ (two_mul_dvd_euclideanWeight_iff_bannai hk c).mp (h c hc)⟩,
    fun ⟨hk, h⟩ ↦ ⟨hk, fun c hc ↦ (two_mul_dvd_euclideanWeight_iff_bannai hk c).mpr (h c hc)⟩⟩

/-- For even `k`, a linear code `C ⊆ (ZMod k)^n` is Type II if it is self-dual and doubly even
(Section II, Definition 4). -/
def IsTypeII {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) : Prop :=
  IsSelfDual C ∧ IsDoublyEven C

theorem isTypeII_iff {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsTypeII C ↔ IsSelfDual C ∧ IsDoublyEven C :=
  Iff.rfl

end DoublyEvenAndTypeII

section ConstructionALattice

/-- Coordinatewise reduction modulo `k`: `ρ : ℤ^n →+ (ZMod k)^n` (Section II, `main.tex:177`). -/
def modKHom (k n : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod k) where
  toFun v i := (v i : ZMod k)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp]
theorem modKHom_apply {k n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    modKHom k n v i = (v i : ZMod k) := by
  rfl

/-- Canonical embedding of `ℤ^n` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def intToEuclidean (n : ℕ) : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 fun i ↦ (v i : ℝ)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp]
theorem intToEuclidean_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    intToEuclidean n v i = (v i : ℝ) := by
  rfl

theorem intToEuclidean_injective (n : ℕ) : Function.Injective (intToEuclidean n) := by
  intro u v huv
  ext i
  have hi : (u i : ℝ) = (v i : ℝ) := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) huv
  exact Int.cast_injective hi

/-- The integer preimage lattice `ρ⁻¹(C) ⊆ EuclideanSpace ℝ (Fin n)` of a code `C ⊆ (ZMod k)^n`
(Section II, `main.tex:180`). -/
noncomputable def codeLift {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  AddSubgroup.toIntSubmodule
    (AddSubgroup.map (intToEuclidean n) (AddSubgroup.comap (modKHom k n) C.toAddSubgroup))

theorem mem_codeLift_iff {k n : ℕ} {C : TauCeti.LinearCode (ZMod k) (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ codeLift C ↔ ∃ v : Fin n → ℤ, modKHom k n v ∈ C ∧ intToEuclidean n v = x :=
  Iff.rfl

/-- The Construction A lattice `Γ_C = (1 / √k) ρ⁻¹(C) ⊆ EuclideanSpace ℝ (Fin n)` associated to
a `k`-ary linear code `C ⊆ (ZMod k)^n` (Section II, Definition 1). -/
noncomputable def constructionALattice {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (Real.sqrt (k : ℝ))⁻¹ • codeLift C

theorem mem_constructionALattice_iff {k n : ℕ}
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionALattice C ↔
      ∃ v : Fin n → ℤ, modKHom k n v ∈ C ∧ (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n v = x := by
  rw [constructionALattice, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_codeLift_iff.mp hy
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨intToEuclidean n v, mem_codeLift_iff.mpr ⟨v, hv, rfl⟩, rfl⟩

/-- Compatibility between `constructionALattice C` in `EuclideanSpace ℝ (Fin n)` and
`TauCeti.ConstructionA.realLattice k C.toAddSubgroup` in `Fin n → ℝ`. -/
theorem mem_constructionALattice_iff_ofLp_mem_realLattice {k n : ℕ}
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionALattice C ↔
      x.ofLp ∈ TauCeti.ConstructionA.realLattice k C.toAddSubgroup := by
  rw [mem_constructionALattice_iff, TauCeti.ConstructionA.mem_realLattice]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    ext i
    simp [div_eq_inv_mul]
  · rintro ⟨v, hv, hxv⟩
    refine ⟨v, hv, ?_⟩
    ext i
    have hi := congr_fun hxv i
    simpa [div_eq_inv_mul] using hi

/-- Equivalent coset-shift characterization `Γ_C = (1 / √k) {c + k z | c ∈ C, z ∈ ℤ^n}`
from Section II, Definition 1 (`main.tex:188`). -/
theorem mem_constructionALattice_iff_exists_codeword_add {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constructionALattice C ↔
      ∃ c ∈ C, ∃ z : Fin n → ℤ,
        (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n (fun i ↦ ((c i).val : ℤ) + (k : ℤ) * z i) =
          x := by
  rw [mem_constructionALattice_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨modKHom k n v, hv, fun i ↦ v i / (k : ℤ), ?_⟩
    congr 1
    ext i
    simp only [intToEuclidean_apply, modKHom_apply, ZMod.val_intCast]
    exact_mod_cast Int.emod_add_mul_ediv (v i) (k : ℤ)
  · rintro ⟨c, hc, z, rfl⟩
    refine ⟨fun i ↦ ((c i).val : ℤ) + (k : ℤ) * z i, ?_, rfl⟩
    have heq : modKHom k n (fun i ↦ ((c i).val : ℤ) + (k : ℤ) * z i) = c := by
      ext i
      simp [modKHom_apply]
    rw [heq]
    exact hc

end ConstructionALattice

section WeightEnumeratorsAndCosetTheta

/-- The Hamming weight `w(c) = #{i | c i ≠ 0}` of a codeword `c : Fin n → ZMod k`
(Section III, `main.tex:430`). -/
def hammingWeight {k n : ℕ} (c : Fin n → ZMod k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0).card

/-- The coordinate frequency `w_j(c) = #{i | c i = j}` of symbol `j : ZMod k` in codeword `c`
(Section III, `main.tex:434`). -/
def symbolWeight {k n : ℕ} (j : ZMod k) (c : Fin n → ZMod k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ c i = j).card

theorem symbolWeight_def {k n : ℕ} (j : ZMod k) (c : Fin n → ZMod k) :
    symbolWeight j c = (Finset.univ.filter fun i : Fin n ↦ c i = j).card := by
  rfl

theorem sum_symbolWeight_eq_length {k n : ℕ} [NeZero k] (c : Fin n → ZMod k) :
    ∑ j : ZMod k, symbolWeight j c = n := by
  simp only [symbolWeight]
  rw [← Finset.card_biUnion]
  · have huniv :
        Finset.univ.biUnion (fun j : ZMod k ↦ Finset.univ.filter (fun i : Fin n ↦ c i = j)) =
          Finset.univ := by
      ext i
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- The complete weight enumerator `W_C(X) = ∑ c ∈ C, ∏ j : ZMod k, X j ^ symbolWeight j c`
(Section III, Equation `(3.1)`). -/
noncomputable def completeWeightEnum {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : ZMod k → R) : R :=
  ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset,
    ∏ j : ZMod k, X j ^ symbolWeight j c

theorem completeWeightEnum_def {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : ZMod k → R) :
    completeWeightEnum C X =
      ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset,
        ∏ j : ZMod k, X j ^ symbolWeight j c := by
  rfl

theorem completeWeightEnum_homog {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (a : R) (X : ZMod k → R) :
    completeWeightEnum C (fun j ↦ a * X j) = a ^ n * completeWeightEnum C X := by
  simp only [completeWeightEnum_def, mul_pow, Finset.prod_mul_distrib]
  simp only [Finset.prod_pow_eq_pow_sum, sum_symbolWeight_eq_length, Finset.mul_sum]

/-- The symmetrized weight enumerator `S_C(X_0, ..., X_{(k-1)/2})` for odd `k`
(Section III, `main.tex:444`). -/
noncomputable def symmWeightEnumOdd {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : Fin ((k - 1) / 2 + 1) → R) : R :=
  ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset,
    X ⟨0, Nat.succ_pos _⟩ ^ symbolWeight (0 : ZMod k) c *
      ∏ j : Fin ((k - 1) / 2),
        X ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ^
          (symbolWeight ((j.1 + 1 : ℕ) : ZMod k) c +
            symbolWeight ((k - (j.1 + 1) : ℕ) : ZMod k) c)

theorem symmWeightEnumOdd_def {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : Fin ((k - 1) / 2 + 1) → R) :
    symmWeightEnumOdd C X =
      ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset,
        X ⟨0, Nat.succ_pos _⟩ ^ symbolWeight (0 : ZMod k) c *
          ∏ j : Fin ((k - 1) / 2),
            X ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ^
              (symbolWeight ((j.1 + 1 : ℕ) : ZMod k) c +
                symbolWeight ((k - (j.1 + 1) : ℕ) : ZMod k) c) := by
  rfl

/-- The symmetrized weight enumerator `S_C(X_0, ..., X_{k/2})` for even `k`
(Section III, `main.tex:444`). -/
noncomputable def symmWeightEnumEven {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : Fin (k / 2 + 1) → R) : R :=
  ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset,
    X ⟨0, Nat.succ_pos _⟩ ^ symbolWeight (0 : ZMod k) c *
      (∏ j : Fin ((k - 2) / 2),
        X ⟨j.1 + 1, by omega⟩ ^
          (symbolWeight ((j.1 + 1 : ℕ) : ZMod k) c +
            symbolWeight ((k - (j.1 + 1) : ℕ) : ZMod k) c)) *
      X ⟨k / 2, Nat.lt_succ_self _⟩ ^ symbolWeight ((k / 2 : ℕ) : ZMod k) c

theorem symmWeightEnumEven_def {k n : ℕ} [NeZero k] {R : Type*} [CommSemiring R]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : Fin (k / 2 + 1) → R) :
    symmWeightEnumEven C X =
      ∑ c ∈ (Set.toFinite (C : Set (Fin n → ZMod k))).toFinset,
        X ⟨0, Nat.succ_pos _⟩ ^ symbolWeight (0 : ZMod k) c *
          (∏ j : Fin ((k - 2) / 2),
            X ⟨j.1 + 1, by omega⟩ ^
              (symbolWeight ((j.1 + 1 : ℕ) : ZMod k) c +
                symbolWeight ((k - (j.1 + 1) : ℕ) : ZMod k) c)) *
          X ⟨k / 2, Nat.lt_succ_self _⟩ ^ symbolWeight ((k / 2 : ℕ) : ZMod k) c := by
  rfl

/-- The `j`-th auxiliary coset theta function
`A_j(z) = ∑_{m ∈ ℤ} exp(π i z (k m + j)^2 / k)` for `j : ZMod k` and `z ∈ ℍ`
(Section III, Definition 7). -/
noncomputable def cosetTheta (k : ℕ) (j : ZMod k) (z : ℍ) : ℂ :=
  ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * (z : ℂ) *
    (((k : ℤ) * m + (j.val : ℤ)) : ℂ) ^ 2 / (k : ℂ))

theorem cosetTheta_def (k : ℕ) (j : ZMod k) (z : ℍ) :
    cosetTheta k j z =
      ∑' m : ℤ, Complex.exp (Real.pi * Complex.I * (z : ℂ) *
        (((k : ℤ) * m + (j.val : ℤ)) : ℂ) ^ 2 / (k : ℂ)) := by
  rfl

end WeightEnumeratorsAndCosetTheta

end Papers.arxiv_2504_12604

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CotangentDeriv
public import PaperLib.NumberTheory.LSeries.MoebiusDirichlet
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Hecke's Inverse Cotangent Numbers and Matrix Inversion

This module formalizes Section 1 and the matrix-inversion half of Section 2 of Kurt Girstmair's
*"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`), developing Hecke's Möbius congruence
sums $d_j^{(r)}$, the inverse cotangent numbers $\widehat{\mathrm{ct}}_j^{(r)}$, the classical
cotangent numbers $\mathrm{ct}_j^{(r)}$, the reduced half-residue system $\mathcal{R}$, and
the matrix-inversion identity $\widehat{\mathrm{Ct}}^{(r)} = (\mathrm{Ct}^{(r)})^{-1}$.

## Main declarations

* `Papers.«arxiv-2503.01349».zetaCyc`, `Papers.«arxiv-2503.01349».cycField`,
  `Papers.«arxiv-2503.01349».maxRealCycField`: the primitive root $\zeta_n = e^{2\pi i/n}$, the
  cyclotomic field $\mathbb{Q}(\zeta_n)$, and its maximal real subfield
  $\mathbb{Q}(\zeta_n + \zeta_n^{-1})$ inside $\mathbb{C}$.
* `Papers.«arxiv-2503.01349».heckeD`: Hecke's congruence-class Möbius series $d_j^{(r)}$ (`1.2`),
  defined via symmetric partial sums (`1.3`) when $r = 1$ and absolute convergence when $r \ge 2$.
* `Papers.«arxiv-2503.01349».invCotangentNum`, `Papers.«arxiv-2503.01349».cotangentNum`: the
  inverse cotangent numbers $\widehat{\mathrm{ct}}_j^{(r)}$ (`1.4`) and cotangent numbers
  $\mathrm{ct}_j^{(r)}$ (`1.6`).
* `Papers.«arxiv-2503.01349».halfResidues`, `Papers.«arxiv-2503.01349».modRep`,
  `Papers.«arxiv-2503.01349».invMod`: the reduced half-residue system
  $\mathcal{R} = \{1 \le j \le n/2 \mid (j, n) = 1\}$, canonical representatives in
  $\{1, \dots, n\}$, and modular inverses $j^* \bmod n$.
* `Papers.«arxiv-2503.01349».cotangentMatrix`, `Papers.«arxiv-2503.01349».invCotangentMatrix`: the
  matrices $\mathrm{Ct}^{(r)}$ and $\widehat{\mathrm{Ct}}^{(r)}$ indexed by
  $\mathcal{R} \times \mathcal{R}$.
* `Papers.«arxiv-2503.01349».sum_cotangentNum_mul_invCotangentNum`,
  `Papers.«arxiv-2503.01349».invCotangentMatrix_eq_inv`: orthogonality (`2.4`) and matrix inversion
  $\widehat{\mathrm{Ct}}^{(r)} = (\mathrm{Ct}^{(r)})^{-1}$ (`2.8`).

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Eq. `(1.2)`–`(1.3)`: `heckeD`, `heckeD_one_unit_eq`, `heckeD_of_two_le_unit_eq`.
  - Eq. `(1.4)`: `invCotangentNum`.
  - Eq. `(1.6)`: `cotangentNum`, `cotangentNum_one_eq_div_zetaCyc`, `cotangentNum_eq_aeval`.
  - Proposition 1 (`\label{p1}`, eq. `(2.4)`): `sum_cotangentNum_mul_invCotangentNum`.
  - `main.tex:313–322`, eq. `(2.8)`: `cotangentMatrix`, `invCotangentMatrix`,
    `invCotangentMatrix_eq_inv`.
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-! ### Cyclotomic Roots and Fields -/

/-- The standard primitive $n$-th root of unity $\zeta_n = e^{2\pi i / n} \in \mathbb{C}$. -/
noncomputable def zetaCyc (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Definitional unfolding of `zetaCyc`. -/
theorem zetaCyc_def (n : ℕ) :
    zetaCyc n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := rfl

/-- For `n ≠ 0`, `zetaCyc n` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zetaCyc {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zetaCyc n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- The $n$-th cyclotomic field $\mathbb{Q}(\zeta_n) \subset \mathbb{C}$. -/
noncomputable def cycField (n : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮zetaCyc n⟯

/-- Definitional unfolding of `cycField`. -/
theorem cycField_def (n : ℕ) : cycField n = ℚ⟮zetaCyc n⟯ := rfl

/-- The maximal real subfield $\mathbb{Q}(\zeta_n + \zeta_n^{-1}) \subset \mathbb{C}$. -/
noncomputable def maxRealCycField (n : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮zetaCyc n + (zetaCyc n)⁻¹⟯

/-- Definitional unfolding of `maxRealCycField`. -/
theorem maxRealCycField_def (n : ℕ) :
    maxRealCycField n = ℚ⟮zetaCyc n + (zetaCyc n)⁻¹⟯ := rfl

/-- `zetaCyc n` belongs to `cycField n`. -/
theorem zetaCyc_mem_cycField (n : ℕ) : zetaCyc n ∈ cycField n :=
  IntermediateField.mem_adjoin_simple_self ℚ (zetaCyc n)

/-- For `n ≠ 0`, `cycField n` is an `n`-th cyclotomic extension of `ℚ`. -/
theorem isCyclotomicExtension_cycField {n : ℕ} [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cycField n) :=
  (isPrimitiveRoot_zetaCyc (NeZero.ne n)).isCyclotomicExtension_adjoin_singleton

/-- `maxRealCycField n` is a subfield of `cycField n`. -/
theorem maxRealCycField_le_cycField (n : ℕ) : maxRealCycField n ≤ cycField n := by
  rw [maxRealCycField_def, IntermediateField.adjoin_simple_le_iff]
  exact add_mem (zetaCyc_mem_cycField n) (inv_mem (zetaCyc_mem_cycField n))

/-! ### Hecke's Numbers `d^{(r)}_j`, Inverse Cotangent Numbers, and Cotangent Numbers -/

/-- Hecke's congruence-class Möbius series $d_j^{(r)} = \sum_{m \equiv j \pmod n} \mu(|m|)/m^r$,
interpreted via symmetric partial sums $\lim_{K \to \infty} \sum_{|m| \le K}$ when $r = 1$. -/
noncomputable def heckeD (n r : ℕ) (j : ℤ) : ℝ :=
  if r = 1 then
    limUnder atTop fun K : ℕ ↦
      ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ m ≡ j [ZMOD n]),
        (μ m.natAbs : ℝ) / (m : ℝ)
  else
    ∑' m : ℤ, if m ≡ j [ZMOD n] then (μ m.natAbs : ℝ) / (m : ℝ) ^ r else 0

/-- Definitional unfolding of `heckeD`. -/
theorem heckeD_def (n r : ℕ) (j : ℤ) :
    heckeD n r j =
      if r = 1 then
        limUnder atTop fun K : ℕ ↦
          ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ m ≡ j [ZMOD n]),
            (μ m.natAbs : ℝ) / (m : ℝ)
      else
        ∑' m : ℤ, if m ≡ j [ZMOD n] then (μ m.natAbs : ℝ) / (m : ℝ) ^ r else 0 := rfl

/-- Evaluation of `heckeD n r j` for `2 ≤ r`. -/
theorem heckeD_of_two_le (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (j : ℤ) :
    heckeD n r j =
      ∑' m : ℤ, if m ≡ j [ZMOD n] then (μ m.natAbs : ℝ) / (m : ℝ) ^ r else 0 := by
  rw [heckeD_def, ite_eq_right (by omega)]

/-- Hecke's inverse cotangent number
$\widehat{\mathrm{ct}}_j^{(r)} = \frac{-i^r \pi^r}{(r - 1)!\,n^r}\,d_j^{(r)}$. -/
noncomputable def invCotangentNum (n r : ℕ) (j : ℤ) : ℂ :=
  (-Complex.I ^ r * (Real.pi : ℂ) ^ r) /
    (((r - 1).factorial : ℂ) * (n : ℂ) ^ r) * (heckeD n r j : ℂ)

/-- Definitional unfolding of `invCotangentNum`. -/
theorem invCotangentNum_def (n r : ℕ) (j : ℤ) :
    invCotangentNum n r j =
      (-Complex.I ^ r * (Real.pi : ℂ) ^ r) /
        (((r - 1).factorial : ℂ) * (n : ℂ) ^ r) * (heckeD n r j : ℂ) := rfl

/-- The cotangent number $\mathrm{ct}_j^{(r)} = i^r \cot^{(r-1)}(\pi j / n)$. -/
noncomputable def cotangentNum (n r : ℕ) (j : ℤ) : ℂ :=
  Complex.I ^ r * Complex.ofReal
    (_root_.iteratedDeriv (𝕜 := ℝ) (r - 1) Real.cot (Real.pi * (j : ℝ) / (n : ℝ)))

/-- Definitional unfolding of `cotangentNum`. -/
theorem cotangentNum_def (n r : ℕ) (j : ℤ) :
    cotangentNum n r j =
      Complex.I ^ r * Complex.ofReal
        (_root_.iteratedDeriv (𝕜 := ℝ) (r - 1) Real.cot (Real.pi * (j : ℝ) / (n : ℝ))) := rfl

/-! ### Reduced Half-Residue System `R`, Canonical Representatives, and Modular Inverses -/

/-- The reduced half-residue set $\mathcal{R} = \{j \in \mathbb{N} \mid 1 \le j \le n/2,\;
\gcd(j, n) = 1\}$. -/
def halfResidues (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).filter (fun j ↦ Nat.Coprime j n)

/-- Definitional unfolding of `halfResidues`. -/
theorem halfResidues_def (n : ℕ) :
    halfResidues n = (Finset.Icc 1 (n / 2)).filter (fun j ↦ Nat.Coprime j n) := rfl

@[simp]
theorem mem_halfResidues_iff {n j : ℕ} :
    j ∈ halfResidues n ↔ 1 ≤ j ∧ j ≤ n / 2 ∧ Nat.Coprime j n := by
  simp [halfResidues_def, and_assoc]

/-- For `n ≥ 3`, `1` belongs to `halfResidues n`. -/
theorem one_mem_halfResidues {n : ℕ} (hn : 3 ≤ n) : 1 ∈ halfResidues n := by
  rw [mem_halfResidues_iff]
  exact ⟨le_rfl, by omega, Nat.coprime_one_left n⟩

/-- Every element `j ∈ halfResidues n` satisfies `2 * j < n` when `n ≥ 3`. -/
theorem two_mul_lt_of_mem_halfResidues {n j : ℕ} (hn : 3 ≤ n) (hj : j ∈ halfResidues n) :
    2 * j < n := by
  rw [mem_halfResidues_iff] at hj
  by_contra hge
  have h2j : 2 * j = n := by omega
  have hdvd : j ∣ n := ⟨2, by omega⟩
  have hgcd : j.gcd n = j := Nat.gcd_eq_left hdvd
  rw [hj.2.2.gcd_eq_one] at hgcd
  omega

/-- Every element `j ∈ halfResidues n` satisfies `0 < j` and `j < n` when `n ≥ 3`. -/
theorem pos_and_lt_of_mem_halfResidues {n j : ℕ} (hn : 3 ≤ n) (hj : j ∈ halfResidues n) :
    0 < j ∧ j < n := by
  have h2 := two_mul_lt_of_mem_halfResidues hn hj
  rw [mem_halfResidues_iff] at hj
  omega

/-- For `n ≥ 3`, no element of `halfResidues n` is divisible by `n`. -/
theorem not_dvd_of_mem_halfResidues {n j : ℕ} (hn : 3 ≤ n) (hj : j ∈ halfResidues n) :
    ¬ (n : ℤ) ∣ (j : ℤ) := by
  have ⟨hpos, hlt⟩ := pos_and_lt_of_mem_halfResidues hn hj
  intro hdvd
  have hle : n ≤ j := by exact_mod_cast Int.le_of_dvd (by positivity) hdvd
  omega

/-- Canonical representative of an integer `a` modulo `n` in `{1, ..., n}`. -/
def modRep (n : ℕ) (a : ℤ) : ℕ :=
  if (a : ZMod n) = 0 then n else (a : ZMod n).val

/-- Definitional unfolding of `modRep`. -/
theorem modRep_def (n : ℕ) (a : ℤ) :
    modRep n a = if (a : ZMod n) = 0 then n else (a : ZMod n).val := rfl

/-- For `n ≥ 1`, `modRep n a` lies in `{1, ..., n}`. -/
theorem modRep_mem_Icc {n : ℕ} [NeZero n] (a : ℤ) :
    1 ≤ modRep n a ∧ modRep n a ≤ n := by
  rw [modRep_def]
  split_ifs with h0
  · exact ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne n), le_rfl⟩
  · have hpos : 0 < (a : ZMod n).val :=
      Nat.pos_of_ne_zero fun hv ↦ h0 ((ZMod.val_eq_zero _).mp hv)
    exact ⟨hpos, (ZMod.val_lt _).le⟩

/-- For `n ≥ 1`, `modRep n a` casts to `(a : ZMod n)`. -/
@[simp]
theorem natCast_modRep_zmod {n : ℕ} [NeZero n] (a : ℤ) :
    ((modRep n a : ℕ) : ZMod n) = (a : ZMod n) := by
  rw [modRep_def]
  split_ifs with h0
  · simp [h0]
  · exact ZMod.natCast_zmod_val _

/-- For `n ≥ 1`, `modRep n a ≡ a [ZMOD n]`. -/
theorem modRep_modEq {n : ℕ} [NeZero n] (a : ℤ) :
    (modRep n a : ℤ) ≡ a [ZMOD n] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, natCast_modRep_zmod]

/-- Canonical modular inverse `j^*` of `j` modulo `n` in `{1, ..., n}`. -/
def invMod (n : ℕ) (j : ℤ) : ℕ :=
  modRep n (((j : ZMod n)⁻¹).val : ℤ)

/-- Definitional unfolding of `invMod`. -/
theorem invMod_def (n : ℕ) (j : ℤ) :
    invMod n j = modRep n (((j : ZMod n)⁻¹).val : ℤ) := rfl

/-- For `n ≥ 1`, `invMod n j` lies in `{1, ..., n}`. -/
theorem invMod_mem_Icc {n : ℕ} [NeZero n] (j : ℤ) :
    1 ≤ invMod n j ∧ invMod n j ≤ n :=
  modRep_mem_Icc _

/-- For `n ≥ 1`, `(invMod n j : ZMod n) = (j : ZMod n)⁻¹`. -/
@[simp]
theorem natCast_invMod_zmod {n : ℕ} [NeZero n] (j : ℤ) :
    ((invMod n j : ℕ) : ZMod n) = (j : ZMod n)⁻¹ := by
  rw [invMod_def, natCast_modRep_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An integer `j` coprime to `n` casts to a unit in `ZMod n`. -/
theorem isUnit_intCast_zmod (n : ℕ) [NeZero n] {j : ℤ} (hj : IsCoprime j n) :
    IsUnit (j : ZMod n) := by
  obtain ⟨u, v, huv⟩ := hj
  rw [isUnit_iff_exists_inv]
  refine ⟨(u : ZMod n), ?_⟩
  have hcast : ((u * j + v * (n : ℤ) : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) :=
    congrArg Int.cast huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero, Int.cast_one] at hcast
  rwa [mul_comm]

/-- Unit in `(ZMod n)ˣ` attached to an integer `j` coprime to `n`. -/
noncomputable def unitOfIsCoprime (n : ℕ) [NeZero n] {j : ℤ} (hj : IsCoprime j n) : (ZMod n)ˣ :=
  (isUnit_intCast_zmod n hj).unit

@[simp]
theorem val_unitOfIsCoprime (n : ℕ) [NeZero n] {j : ℤ} (hj : IsCoprime j n) :
    ((unitOfIsCoprime n hj : (ZMod n)ˣ) : ZMod n) = (j : ZMod n) :=
  (isUnit_intCast_zmod n hj).unit_spec

/-- For `n ≥ 1` and `IsCoprime j n`, `j * invMod n j ≡ 1 [ZMOD n]`. -/
theorem mul_invMod_modEq {n : ℕ} [NeZero n] {j : ℤ} (hj : IsCoprime j n) :
    j * (invMod n j : ℤ) ≡ 1 [ZMOD n] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod,
    Int.cast_one]
  exact ZMod.mul_inv_of_unit _ (isUnit_intCast_zmod n hj)

/-- When `n ≥ 3` and `IsCoprime j n`, `¬ (n : ℤ) ∣ j`. -/
theorem not_dvd_of_isCoprime {n : ℕ} (hn : 3 ≤ n) {j : ℤ} (hj : IsCoprime j n) :
    ¬ (n : ℤ) ∣ j := by
  intro hdvd
  have h1 : (n : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hj
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hdvd u) (dvd_mul_left (n : ℤ) v)
  have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
  omega

/-- Unit in `(ZMod n)ˣ` attached to an element of `halfResidues n`. -/
def halfResiduesUnit (n : ℕ) (j : halfResidues n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime j.1 (mem_halfResidues_iff.mp j.2).2.2

@[simp]
theorem val_halfResiduesUnit (n : ℕ) (j : halfResidues n) :
    ((halfResiduesUnit n j : (ZMod n)ˣ) : ZMod n) = (j.1 : ZMod n) :=
  ZMod.coe_unitOfCoprime j.1 (mem_halfResidues_iff.mp j.2).2.2

/-- Bijection between `halfResidues n ⊕ halfResidues n` and `(ZMod n)ˣ` for `n ≥ 3`. -/
noncomputable def halfResiduesSumEquivUnits (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    halfResidues n ⊕ halfResidues n ≃ (ZMod n)ˣ :=
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let inv : (ZMod n)ˣ → halfResidues n ⊕ halfResidues n := fun u ↦
    let a := u.val.val
    have hcop : Nat.Coprime a n := ZMod.val_coe_unit_coprime u
    have ha0 : a ≠ 0 := by
      intro h0
      have hu0 : (u : ZMod n) = 0 := (ZMod.val_eq_zero _).mp h0
      exact Units.ne_zero u hu0
    if hle : a ≤ n / 2 then
      Sum.inl ⟨a, mem_halfResidues_iff.mpr ⟨Nat.pos_of_ne_zero ha0, hle, hcop⟩⟩
    else
      have halt : a < n := ZMod.val_lt u.val
      have h2ne : 2 * a ≠ n := by
        intro h2
        have hdvd : a ∣ n := ⟨2, by omega⟩
        have hgcd : a.gcd n = a := Nat.gcd_eq_left hdvd
        rw [hcop.gcd_eq_one] at hgcd
        omega
      have hsub_le : n - a ≤ n / 2 := by omega
      have hsub_pos : 1 ≤ n - a := by omega
      have hsub_cop : Nat.Coprime (n - a) n := by
        rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub halt.le, ZMod.natCast_self, zero_sub]
        exact ((ZMod.isUnit_iff_coprime a n).mpr hcop).neg
      Sum.inr ⟨n - a, mem_halfResidues_iff.mpr ⟨hsub_pos, hsub_le, hsub_cop⟩⟩
  { toFun := Sum.elim (halfResiduesUnit n) (fun j ↦ -halfResiduesUnit n j)
    invFun := inv
    left_inv := fun x ↦ by
      rcases x with j | j
      · dsimp only [inv]
        have hval : (halfResiduesUnit n j : ZMod n).val = j.1 := by
          rw [val_halfResiduesUnit]
          exact ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hn j.2).2
        have hle : (halfResiduesUnit n j : ZMod n).val ≤ n / 2 := by
          rw [hval]
          exact (mem_halfResidues_iff.mp j.2).2.1
        rw [Sum.elim_inl, dite_eq_left hle]
        congr 1
        ext
        exact hval
      · dsimp only [inv]
        have hjlt : j.1 < n := (pos_and_lt_of_mem_halfResidues hn j.2).2
        have hj0 : (j.1 : ZMod n) ≠ 0 := by
          intro h0
          have hdvd : n ∣ j.1 := (ZMod.natCast_eq_zero_iff j.1 n).mp h0
          have := Nat.le_of_dvd (pos_and_lt_of_mem_halfResidues hn j.2).1 hdvd
          omega
        have hval : ((-halfResiduesUnit n j : (ZMod n)ˣ) : ZMod n).val = n - j.1 := by
          rw [Units.val_neg, val_halfResiduesUnit, ZMod.neg_val, ite_eq_right hj0,
            ZMod.val_natCast_of_lt hjlt]
        have h2j := two_mul_lt_of_mem_halfResidues hn j.2
        have hnle : ¬ ((-halfResiduesUnit n j : (ZMod n)ˣ) : ZMod n).val ≤ n / 2 := by
          rw [hval]
          omega
        rw [Sum.elim_inr, dite_eq_right hnle]
        congr 1
        ext
        dsimp only
        omega
    right_inv := fun u ↦ by
      dsimp only [inv]
      split_ifs with hle
      · ext
        simp [val_halfResiduesUnit]
      · ext
        have halt : (u : ZMod n).val < n := ZMod.val_lt u.val
        simp only [Sum.elim_inr, Units.val_neg, val_halfResiduesUnit, Nat.cast_sub halt.le,
          ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg] }

@[simp]
theorem halfResiduesSumEquivUnits_apply_inl {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (j : halfResidues n) :
    halfResiduesSumEquivUnits n hn (Sum.inl j) = halfResiduesUnit n j := rfl

@[simp]
theorem halfResiduesSumEquivUnits_apply_inr {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (j : halfResidues n) :
    halfResiduesSumEquivUnits n hn (Sum.inr j) = -halfResiduesUnit n j := rfl

/-- Cardinality of `halfResidues n` satisfies `2 * (halfResidues n).card = φ(n)`. -/
theorem two_mul_card_halfResidues {n : ℕ} (hn : 3 ≤ n) :
    2 * (halfResidues n).card = n.totient := by
  have : NeZero n := ⟨by omega⟩
  have hcard := Fintype.card_congr (halfResiduesSumEquivUnits n hn)
  rw [Fintype.card_sum, Fintype.card_coe, ZMod.card_units_eq_totient, ← two_mul] at hcard
  exact hcard

/-- Cardinality of `halfResidues n` equals `n.totient / 2`. -/
theorem card_halfResidues {n : ℕ} (hn : 3 ≤ n) :
    (halfResidues n).card = n.totient / 2 := by
  have h := two_mul_card_halfResidues hn
  omega

/-- `-1` is coprime to every natural number `n`. -/
theorem isCoprime_neg_one (n : ℕ) : IsCoprime (-1 : ℤ) n :=
  ⟨-1, 0, by ring⟩

/-- If `a * b ≡ 1 [ZMOD n]`, then `b` is coprime to `n`. -/
theorem isCoprime_of_mul_modEq_one {a b : ℤ} {n : ℕ} (h : a * b ≡ 1 [ZMOD n]) :
    IsCoprime b n := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  exact ⟨a, -k, by linarith⟩

/-- A `ℚ`-algebra homomorphism commutes with `Polynomial.aeval` of an integer polynomial. -/
theorem algHom_aeval_int {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A]
    [Algebra ℚ B] (f : A →ₐ[ℚ] B) (x : A) (p : Polynomial ℤ) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p := by
  change f.toRingHom (Polynomial.eval₂ (algebraMap ℤ A) x p) =
    Polynomial.eval₂ (algebraMap ℤ B) (f x) p
  rw [Polynomial.hom_eval₂]
  congr 1
  ext z
  simp

/-- Folding a sum over `(ZMod n)ˣ` onto `halfResidues n` (`j` and `-j`). -/
theorem sum_units_eq_sum_halfResidues {n : ℕ} [NeZero n] (hn : 3 ≤ n) {M : Type*}
    [AddCommMonoid M] (f : (ZMod n)ˣ → M) :
    ∑ u : (ZMod n)ˣ, f u =
      ∑ j : halfResidues n, (f (halfResiduesUnit n j) + f (-halfResiduesUnit n j)) := by
  rw [← (halfResiduesSumEquivUnits n hn).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- Folding a sum over `(ZMod n)ˣ` onto `halfResidues n` when `f (-u) = f u`. -/
theorem sum_units_eq_two_mul_sum_halfResidues {n : ℕ} [NeZero n] (hn : 3 ≤ n) {M : Type*}
    [AddCommMonoid M] (f : (ZMod n)ˣ → M) (heven : ∀ u : (ZMod n)ˣ, f (-u) = f u) :
    ∑ u : (ZMod n)ˣ, f u = 2 • ∑ j : halfResidues n, f (halfResiduesUnit n j) := by
  rw [sum_units_eq_sum_halfResidues hn f, two_nsmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [heven]

/-! ### Periodicity, Parity, and Series Formulas for `ct^{(r)}_j` and `\hat{ct}^{(r)}_j` -/

/-- `cotangentNum n 1 j` equals `(1 + (zetaCyc n)^j) / (1 - (zetaCyc n)^j)` when `0 < n` and
`¬ n ∣ j`. -/
theorem cotangentNum_one_eq_div_zetaCyc {n : ℕ} (hn : 0 < n) {j : ℤ} (hjn : ¬ (n : ℤ) ∣ j) :
    cotangentNum n 1 j = (1 + (zetaCyc n) ^ j) / (1 - (zetaCyc n) ^ j) := by
  rw [cotangentNum_def, pow_one, Nat.sub_self, iteratedDeriv_zero, Complex.ofReal_cot,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast,
    Complex.I_mul_cot_pi_mul_div hn hjn, zetaCyc_def]

/-- `cotangentNum n r j` equals `(iCotDerivPoly (r - 1)).aeval (cotangentNum n 1 j)` for `r ≥ 1`,
`0 < n`, and `¬ n ∣ j`. -/
theorem cotangentNum_eq_aeval {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) {j : ℤ}
    (hjn : ¬ (n : ℤ) ∣ j) :
    cotangentNum n r j =
      Polynomial.aeval (cotangentNum n 1 j) (Polynomial.iCotDerivPoly (r - 1)) := by
  have hsinC : Complex.sin ((Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro h
    refine Complex.sin_pi_mul_div_ne_zero hn hjn ?_
    simpa [Complex.ofReal_div, Complex.ofReal_mul] using h
  have hsinR : Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) ≠ 0 := by
    intro h
    apply hsinC
    rw [← Complex.ofReal_sin, h, Complex.ofReal_zero]
  have h1 : cotangentNum n 1 j =
      Complex.I * Complex.cot (Real.pi * (j : ℂ) / (n : ℂ)) := by
    rw [cotangentNum_def, pow_one, Nat.sub_self, iteratedDeriv_zero, Complex.ofReal_cot]
    push_cast; rfl
  have hcast : ((Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) = Real.pi * (j : ℂ) / (n : ℂ) := by
    push_cast; rfl
  have h1' : cotangentNum n 1 j =
      Complex.I * Complex.cot ((Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    rw [h1, hcast]
  rw [cotangentNum_def, Real.ofReal_iteratedDeriv_cot hsinR (r - 1), h1']
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  conv_lhs => arg 1; rw [← hr_eq]
  exact Complex.I_pow_mul_iteratedDeriv_cot_eq_aeval hsinC (r - 1)

/-- Complex iterated-derivative representation of `cotangentNum n r j`. -/
theorem cotangentNum_eq_complex {n r : ℕ} (hn : 0 < n) {j : ℤ} (hjn : ¬ (n : ℤ) ∣ j) :
    cotangentNum n r j =
      Complex.I ^ r * iteratedDeriv (r - 1) Complex.cot (Real.pi * (j : ℂ) / (n : ℂ)) := by
  have hsinC : Complex.sin ((Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro h
    refine Complex.sin_pi_mul_div_ne_zero hn hjn ?_
    simpa [Complex.ofReal_div, Complex.ofReal_mul] using h
  have hsinR : Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) ≠ 0 := by
    intro h
    apply hsinC
    rw [← Complex.ofReal_sin, h, Complex.ofReal_zero]
  rw [cotangentNum_def, Real.ofReal_iteratedDeriv_cot hsinR (r - 1)]
  push_cast; rfl

/-- `cotangentNum n r j` depends only on `j` modulo `n` when `0 < n` and `¬ n ∣ j₁`. -/
theorem cotangentNum_congr {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) {j₁ j₂ : ℤ}
    (hjn : ¬ (n : ℤ) ∣ j₁) (hmod : j₁ ≡ j₂ [ZMOD n]) :
    cotangentNum n r j₁ = cotangentNum n r j₂ := by
  have hjn₂ : ¬ (n : ℤ) ∣ j₂ := fun hd ↦ hjn (hmod.dvd_iff.mpr hd)
  have hz : (zetaCyc n) ^ j₁ = (zetaCyc n) ^ j₂ := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    have hj₂ : j₂ = j₁ + (n : ℤ) * q := by linarith
    have hpow : (zetaCyc n) ^ (n : ℤ) = 1 := by
      rw [zpow_natCast]
      exact (isPrimitiveRoot_zetaCyc hn.ne').pow_eq_one
    rw [hj₂, zpow_add₀ ((isPrimitiveRoot_zetaCyc hn.ne').ne_zero hn.ne'), _root_.zpow_mul, hpow,
      _root_.one_zpow, mul_one]
  rw [cotangentNum_eq_aeval hn hr hjn, cotangentNum_eq_aeval hn hr hjn₂,
    cotangentNum_one_eq_div_zetaCyc hn hjn, cotangentNum_one_eq_div_zetaCyc hn hjn₂, hz]

private lemma iCotDerivPoly_comp_neg_X (m : ℕ) :
    (Polynomial.iCotDerivPoly m).comp (-Polynomial.X) =
      (-1 : Polynomial ℤ) ^ (m + 1) * Polynomial.iCotDerivPoly m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hder := congr_arg Polynomial.derivative ih
    rw [Polynomial.derivative_comp, Polynomial.derivative_neg, Polynomial.derivative_X,
      neg_one_mul, Polynomial.derivative_mul] at hder
    have hconst : Polynomial.derivative ((-1 : Polynomial ℤ) ^ (m + 1)) = 0 := by
      rcases neg_one_pow_eq_or (Polynomial ℤ) (m + 1) with h1 | h1 <;> rw [h1] <;> simp
    rw [hconst, zero_mul, zero_add] at hder
    have hder' : (Polynomial.iCotDerivPoly m).derivative.comp (-Polynomial.X) =
        (-1 : Polynomial ℤ) ^ (m + 2) * (Polynomial.iCotDerivPoly m).derivative := by
      calc (Polynomial.iCotDerivPoly m).derivative.comp (-Polynomial.X)
          = -(-((Polynomial.iCotDerivPoly m).derivative.comp (-Polynomial.X))) := by ring
        _ = -((-1 : Polynomial ℤ) ^ (m + 1) * (Polynomial.iCotDerivPoly m).derivative) := by
              rw [hder]
        _ = (-1 : Polynomial ℤ) ^ (m + 2) * (Polynomial.iCotDerivPoly m).derivative := by
              rw [pow_succ]; ring
    rw [Polynomial.iCotDerivPoly_succ, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq, hder']
    ring

private lemma aeval_neg_iCotDerivPoly (m : ℕ) (x : ℂ) :
    Polynomial.aeval (-x) (Polynomial.iCotDerivPoly m) =
      (-1 : ℂ) ^ (m + 1) * Polynomial.aeval x (Polynomial.iCotDerivPoly m) := by
  have h := congr_arg (Polynomial.aeval x) (iCotDerivPoly_comp_neg_X m)
  simpa [Polynomial.aeval_comp] using h

/-- Parity relation `cotangentNum n r (-j) = (-1)^r * cotangentNum n r j` when `0 < n`, `r ≥ 1`,
and `¬ n ∣ j`. -/
theorem cotangentNum_neg {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) {j : ℤ}
    (hjn : ¬ (n : ℤ) ∣ j) :
    cotangentNum n r (-j) = (-1 : ℂ) ^ r * cotangentNum n r j := by
  have hjn_neg : ¬ (n : ℤ) ∣ (-j) := fun hd ↦ hjn (dvd_neg.mp hd)
  have h1 : cotangentNum n 1 (-j) = -cotangentNum n 1 j := by
    rw [cotangentNum_one_eq_div_zetaCyc hn hjn_neg, cotangentNum_one_eq_div_zetaCyc hn hjn]
    have hz0 : (zetaCyc n) ^ j ≠ 0 :=
      zpow_ne_zero j ((isPrimitiveRoot_zetaCyc hn.ne').ne_zero hn.ne')
    have hpow : (zetaCyc n) ^ (-j) = ((zetaCyc n) ^ j)⁻¹ := zpow_neg _ j
    have hsub : 1 - (zetaCyc n) ^ j ≠ 0 := by
      intro h0
      have heq : (zetaCyc n) ^ j = 1 := (sub_eq_zero.mp h0).symm
      exact hjn ((isPrimitiveRoot_zetaCyc hn.ne').zpow_eq_one_iff_dvd j |>.mp heq)
    rw [hpow, ← mul_div_mul_left (1 + ((zetaCyc n) ^ j)⁻¹) (1 - ((zetaCyc n) ^ j)⁻¹) hz0,
      mul_add, mul_sub, mul_one, mul_inv_cancel₀ hz0,
      show (zetaCyc n) ^ j - 1 = -(1 - (zetaCyc n) ^ j) by ring, div_neg]
    ring
  rw [cotangentNum_eq_aeval hn hr hjn_neg, cotangentNum_eq_aeval hn hr hjn, h1,
    aeval_neg_iCotDerivPoly, Nat.sub_add_cancel hr]

/-- `heckeD n r j` depends only on `j` modulo `n`. -/
theorem heckeD_congr (n r : ℕ) {j₁ j₂ : ℤ} (hmod : j₁ ≡ j₂ [ZMOD n]) :
    heckeD n r j₁ = heckeD n r j₂ := by
  have hiff : ∀ m : ℤ, (m ≡ j₁ [ZMOD n]) ↔ (m ≡ j₂ [ZMOD n]) :=
    fun m ↦ ⟨fun h ↦ h.trans hmod, fun h ↦ h.trans hmod.symm⟩
  rw [heckeD_def, heckeD_def]
  simp_rw [hiff]

/-- `invCotangentNum n r j` depends only on `j` modulo `n`. -/
theorem invCotangentNum_congr (n r : ℕ) {j₁ j₂ : ℤ} (hmod : j₁ ≡ j₂ [ZMOD n]) :
    invCotangentNum n r j₁ = invCotangentNum n r j₂ := by
  rw [invCotangentNum_def, invCotangentNum_def, heckeD_congr n r hmod]

/-- Character-sum evaluation of `heckeD n 1 (u : ZMod n).val` for `u : (ZMod n)ˣ`. -/
theorem heckeD_one_unit_eq (n : ℕ) [NeZero n]
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ n → Prop)] (u : (ZMod n)ˣ) :
    (heckeD n 1 ((u : ZMod n).val : ℤ) : ℂ) =
      (2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (u : ZMod n) * (χ.LFunction 1)⁻¹ := by
  have hcongr (m : ℤ) :
      (m ≡ ((u : ZMod n).val : ℤ) [ZMOD n]) ↔ ((m : ZMod n) = (u : ZMod n)) := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hR := ZMod.tendsto_symmetric_Icc_moebius_congruence_div_real n u
  have hC := ZMod.tendsto_symmetric_Icc_moebius_congruence_div n u
  have hlimR : heckeD n 1 ((u : ZMod n).val : ℤ) =
      ((2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (u : ZMod n) * (χ.LFunction 1)⁻¹).re := by
    rw [heckeD_def, ite_eq_left rfl]
    refine Tendsto.limUnder_eq ?_
    refine hR.congr fun K ↦ ?_
    rw [Finset.filter_congr fun m _ ↦ hcongr m]
  have hlimC : Tendsto (fun K : ℕ ↦
      ((∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (u : ZMod n)),
        (μ m.natAbs : ℝ) / (m : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((heckeD n 1 ((u : ZMod n).val : ℤ) : ℝ) : ℂ)) := by
    rw [hlimR]
    exact (Complex.continuous_ofReal.tendsto _).comp hR
  have hC' : Tendsto (fun K : ℕ ↦
      ((∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (u : ZMod n)),
        (μ m.natAbs : ℝ) / (m : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (u : ZMod n) * (χ.LFunction 1)⁻¹)) := by
    refine hC.congr fun K ↦ ?_
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; rfl
  exact tendsto_nhds_unique hlimC hC'

/-- Complex `tsum` evaluation of `heckeD n r (u : ZMod n).val` for `2 ≤ r` and `u : (ZMod n)ˣ`. -/
theorem heckeD_of_two_le_unit_eq (n : ℕ) [NeZero n] {r : ℕ} (hr : 2 ≤ r) (u : (ZMod n)ˣ) :
    (heckeD n r ((u : ZMod n).val : ℤ) : ℂ) =
      ∑' m : ℤ, if (m : ZMod n) = (u : ZMod n) then
        (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0 := by
  have hcongr (m : ℤ) :
      (m ≡ ((u : ZMod n).val : ℤ) [ZMOD n]) ↔ ((m : ZMod n) = (u : ZMod n)) := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [heckeD_of_two_le n hr,
    Complex.ofReal_tsum (f := fun m : ℤ ↦
      if m ≡ ((u : ZMod n).val : ℤ) [ZMOD n] then (μ m.natAbs : ℝ) / (m : ℝ) ^ r else 0)]
  refine tsum_congr fun m ↦ ?_
  simp only [hcongr]
  split_ifs
  · push_cast; rfl
  · simp

/-- Parity relation `heckeD n r (-j) = (-1)^r * heckeD n r j` when `0 < n`, `r ≥ 1`, and
`IsCoprime j n`. -/
theorem heckeD_neg {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) {j : ℤ} (hj : IsCoprime j n) :
    heckeD n r (-j) = (-1 : ℝ) ^ r * heckeD n r j := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hr1 : r = 1
  · subst hr1
    classical
    let u := unitOfIsCoprime n hj
    have hj_mod : j ≡ ((u : ZMod n).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        val_unitOfIsCoprime]
    have hneg_mod : -j ≡ (((-u : (ZMod n)ˣ) : ZMod n).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Units.val_neg, val_unitOfIsCoprime, Int.cast_neg]
    have hC : (heckeD n 1 (-j) : ℂ) = (-1 : ℂ) ^ 1 * (heckeD n 1 j : ℂ) := by
      rw [heckeD_congr n 1 hneg_mod, heckeD_congr n 1 hj_mod,
        @heckeD_one_unit_eq n _ (Classical.decPred _) (-u),
        @heckeD_one_unit_eq n _ (Classical.decPred _) u]
      have hsum : ∑ χ : DirichletCharacter ℂ n with χ.Odd,
            χ⁻¹ ((-u : (ZMod n)ˣ) : ZMod n) * (χ.LFunction 1)⁻¹ =
          -(∑ χ : DirichletCharacter ℂ n with χ.Odd,
            χ⁻¹ (u : ZMod n) * (χ.LFunction 1)⁻¹) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun χ hχ ↦ ?_
        have hodd : χ.Odd := (Finset.mem_filter.mp hχ).2
        have hinv_odd : χ⁻¹.Odd := by
          rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]
        rw [Units.val_neg, ← neg_one_mul, map_mul, hinv_odd]
        ring
      rw [hsum]
      ring
    exact Complex.ofReal_injective (by simpa using hC)
  · have hr2 : 2 ≤ r := by omega
    rw [heckeD_of_two_le n hr2, heckeD_of_two_le n hr2, ← tsum_mul_left,
      ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hiff : ((-m : ℤ) ≡ -j [ZMOD n]) ↔ (m ≡ j [ZMOD n]) := by
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_neg, Int.cast_neg,
        neg_inj]
    simp only [Equiv.neg_apply, Int.natAbs_neg, Int.cast_neg]
    split_ifs with h1 h2 h2
    · have hpow : (-(m : ℝ)) ^ r = (-1 : ℝ) ^ r * (m : ℝ) ^ r := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hinv : ((-1 : ℝ) ^ r)⁻¹ = (-1 : ℝ) ^ r := by
        rw [← inv_pow, inv_neg, inv_one]
      rw [hpow, div_eq_mul_inv, mul_inv, mul_div_assoc', div_eq_mul_inv, hinv]
      ring
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · ring

/-- Parity relation `invCotangentNum n r (-j) = (-1)^r * invCotangentNum n r j` when `0 < n`,
`r ≥ 1`, and `IsCoprime j n`. -/
theorem invCotangentNum_neg {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) {j : ℤ} (hj : IsCoprime j n) :
    invCotangentNum n r (-j) = (-1 : ℂ) ^ r * invCotangentNum n r j := by
  rw [invCotangentNum_def, invCotangentNum_def, heckeD_neg hn hr hj]
  push_cast
  ring

/-! ### Proposition 1 (`p1`, eq. `2.4`) and Matrix Inversion (`2.8`) -/

/-- Sign-pair invariance of `cotangentNum * invCotangentNum` on `(ZMod n)ˣ`. -/
theorem cot_mul_invCot_neg_unit {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    (u w v : (ZMod n)ˣ) :
    cotangentNum n r ((((u * (-v)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
        invCotangentNum n r (((((-v) * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
      cotangentNum n r ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
        invCotangentNum n r ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
  have hn0 : 0 < n := by omega
  let a : ℤ := (((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)
  let b : ℤ := (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)
  have ha_cop : IsCoprime a n :=
    Int.isCoprime_iff_nat_coprime.mpr (ZMod.val_coe_unit_coprime _)
  have ha_neg_cop : IsCoprime (((u * (-v)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) n :=
    Int.isCoprime_iff_nat_coprime.mpr (ZMod.val_coe_unit_coprime _)
  have hb_cop : IsCoprime b n :=
    Int.isCoprime_iff_nat_coprime.mpr (ZMod.val_coe_unit_coprime _)
  have ha_mod : (((u * (-v)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) ≡ -a [ZMOD n] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg, Units.val_mul,
      Units.val_neg, inv_neg, mul_neg]
  have hb_mod : ((((-v) * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) ≡ -b [ZMOD n] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [b, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg, Units.val_mul,
      Units.val_neg, neg_mul]
  rw [cotangentNum_congr hn0 hr (not_dvd_of_isCoprime hn ha_neg_cop) ha_mod,
    invCotangentNum_congr n r hb_mod,
    cotangentNum_neg hn0 hr (not_dvd_of_isCoprime hn ha_cop),
    invCotangentNum_neg hn0 hr hb_cop]
  have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc ((-1 : ℂ) ^ r * cotangentNum n r a) * ((-1 : ℂ) ^ r * invCotangentNum n r b)
      = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (cotangentNum n r a * invCotangentNum n r b) := by ring
    _ = cotangentNum n r a * invCotangentNum n r b := by rw [hsq, one_mul]

/-- Full-unit-group orthogonality sum for `cotangentNum` and `invCotangentNum`. -/
theorem sum_units_cot_mul_invCot {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    (u w : (ZMod n)ˣ) :
    ∑ v : (ZMod n)ˣ,
      cotangentNum n r ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
        invCotangentNum n r ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
      2 * ((if u = w then (1 : ℂ) else 0) + (-1 : ℂ) ^ r * (if u = -w then 1 else 0)) := by
  classical
  have hn0 : 0 < n := by omega
  by_cases hr1 : r = 1
  · subst hr1
    have hlim1 := ZMod.tendsto_sum_units_cot_mul_symmetric_Icc_moebius n u w
    have hlim2 : Tendsto (fun K : ℕ ↦ ((Real.pi : ℂ) / n) * ∑ v : (ZMod n)ˣ,
        Complex.cot (Real.pi * ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n)) *
          ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter
              (fun m : ℤ ↦ (m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)),
            (μ m.natAbs : ℂ) / (m : ℂ)) atTop
        (𝓝 (∑ v : (ZMod n)ˣ,
          cotangentNum n 1 ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            invCotangentNum n 1 ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)))) := by
      have hmul_sum : ∀ K : ℕ, ((Real.pi : ℂ) / n) * ∑ v : (ZMod n)ˣ,
          Complex.cot (Real.pi * ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n)) *
            ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter
                (fun m : ℤ ↦ (m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)),
              (μ m.natAbs : ℂ) / (m : ℂ) =
          ∑ v : (ZMod n)ˣ, ((Real.pi : ℂ) / n) *
            Complex.cot (Real.pi * ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n)) *
            ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter
                (fun m : ℤ ↦ (m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)),
              (μ m.natAbs : ℂ) / (m : ℂ) := fun K ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      simp_rw [hmul_sum]
      refine tendsto_finsetSum Finset.univ fun v _ ↦ ?_
      have hcongr (m : ℤ) :
          (m ≡ (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) [ZMOD n]) ↔
            ((m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)) := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hR := ZMod.tendsto_symmetric_Icc_moebius_congruence_div_real n (v * w⁻¹)
      have hD : Tendsto (fun K : ℕ ↦
          ∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter
              (fun m : ℤ ↦ (m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)),
            (μ m.natAbs : ℂ) / (m : ℂ)) atTop
          (𝓝 (heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℂ)) := by
        have hlimR : heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) =
            ((2 / (n.totient : ℂ)) *
              ∑ χ : DirichletCharacter ℂ n with χ.Odd,
                χ⁻¹ ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n) * (χ.LFunction 1)⁻¹).re := by
          rw [heckeD_def, ite_eq_left rfl]
          refine Tendsto.limUnder_eq (hR.congr fun K ↦ ?_)
          rw [Finset.filter_congr fun m _ ↦ hcongr m]
        have hC' := ZMod.tendsto_symmetric_Icc_moebius_congruence_div n (v * w⁻¹)
        have hC'' : Tendsto (fun K : ℕ ↦
            ((∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter
                (fun m : ℤ ↦ (m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)),
              (μ m.natAbs : ℝ) / (m : ℝ) : ℝ) : ℂ)) atTop
            (𝓝 ((heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℝ) : ℂ)) := by
          rw [hlimR]
          exact (Complex.continuous_ofReal.tendsto _).comp hR
        have hC''' : Tendsto (fun K : ℕ ↦
            ((∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter
                (fun m : ℤ ↦ (m : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n)),
              (μ m.natAbs : ℝ) / (m : ℝ) : ℝ) : ℂ)) atTop
            (𝓝 ((2 / (n.totient : ℂ)) *
              ∑ χ : DirichletCharacter ℂ n with χ.Odd,
                χ⁻¹ ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n) * (χ.LFunction 1)⁻¹)) := by
          refine hC'.congr fun K ↦ ?_
          simp only [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          push_cast; rfl
        rw [tendsto_nhds_unique hC'' hC''']
        exact hC'
      have hpref : ((Real.pi : ℂ) / n) *
            Complex.cot (Real.pi * ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n)) *
            (heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℂ) =
          cotangentNum n 1 ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            invCotangentNum n 1 ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
        rw [cotangentNum_def, invCotangentNum_def]
        simp only [Nat.sub_self, iteratedDeriv_zero, pow_one, Nat.factorial_zero, Nat.cast_one,
          one_mul, Complex.ofReal_cot, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_natCast]
        have hI : Complex.I * (-Complex.I) = 1 := by
          rw [mul_neg, Complex.I_mul_I, neg_neg]
        calc ((Real.pi : ℂ) / n) *
              Complex.cot (Real.pi * ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n)) *
              (heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℂ)
            = (Complex.I * (-Complex.I)) * (((Real.pi : ℂ) / n) *
                Complex.cot (Real.pi * (((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n) *
                (heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℂ)) := by
              rw [hI, one_mul, mul_div_assoc]
          _ = Complex.I *
                Complex.cot (Real.pi * (((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n) *
                ((-Complex.I * Real.pi) / n *
                  (heckeD n 1 (((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) : ℂ)) := by ring
      rw [← hpref]
      exact (hD.const_mul _).congr fun K ↦ by ring
    rw [tendsto_nhds_unique hlim2 hlim1]
    split_ifs <;> ring
  · have hr2 : 2 ≤ r := by omega
    have hsum := ZMod.sum_units_tsum_congruence_div_pow_mul_moebius n hr2 u w
    have hterm (v : (ZMod n)ˣ) :
        cotangentNum n r ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          invCotangentNum n r ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
        (∑' k : ℤ, if (k : ZMod n) = ((u * v⁻¹ : (ZMod n)ˣ) : ZMod n) then
          (1 : ℂ) / (k : ℂ) ^ r else 0) *
        (∑' j : ℤ, if (j : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n) then
          (μ j.natAbs : ℂ) / (j : ℂ) ^ r else 0) := by
      let a : ℕ := ((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val
      have ha_cop : IsCoprime (a : ℤ) n :=
        Int.isCoprime_iff_nat_coprime.mpr (ZMod.val_coe_unit_coprime _)
      have hna : ¬ (n : ℤ) ∣ (a : ℤ) := not_dvd_of_isCoprime hn ha_cop
      have hct := cotangentNum_eq_complex (n := n) (r := r) hn0 hna
      have hpf := Complex.iteratedDeriv_cot_pi_mul_div_eq_tsum (k := r - 1) (by omega) hn0 hna
      have hr_sub : (r - 1) + 1 = r := Nat.sub_add_cancel hr
      rw [hr_sub] at hpf
      rw [hct, hpf, invCotangentNum_def, heckeD_of_two_le_unit_eq n hr2 (v * w⁻¹)]
      have hcongr (k : ℤ) :
          (k ≡ (a : ℤ) [ZMOD n]) ↔ ((k : ZMod n) = ((u * v⁻¹ : (ZMod n)ˣ) : ZMod n)) := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      have htsum_eq :
          (∑' k : ℤ, if k ≡ (a : ℤ) [ZMOD n] then (1 : ℂ) / (k : ℂ) ^ r else 0) =
            ∑' k : ℤ, if (k : ZMod n) = ((u * v⁻¹ : (ZMod n)ˣ) : ZMod n) then
              (1 : ℂ) / (k : ℂ) ^ r else 0 :=
        tsum_congr fun k ↦ by simp [hcongr]
      rw [htsum_eq]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((r - 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsign : Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * (-Complex.I ^ r) = 1 := by
        have hI2 : Complex.I ^ r * Complex.I ^ r = (-1 : ℂ) ^ r := by
          rw [← mul_pow, Complex.I_mul_I]
        have hpow1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - 1) = -1 := by
          rw [← pow_add, show r + (r - 1) = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul,
            neg_one_sq, one_pow, one_mul]
        calc Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * (-Complex.I ^ r)
            = -(Complex.I ^ r * Complex.I ^ r * (-1 : ℂ) ^ (r - 1)) := by ring
          _ = -((-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - 1)) := by rw [hI2]
          _ = 1 := by rw [hpow1, neg_neg]
      have hconst : Complex.I ^ r * ((-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) *
            ((n : ℂ) / Real.pi) ^ r) *
            ((-Complex.I ^ r * (Real.pi : ℂ) ^ r) /
              (((r - 1).factorial : ℂ) * (n : ℂ) ^ r)) = 1 := by
        rw [div_pow]
        have h1 : Complex.I ^ r * ((-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) *
              ((n : ℂ) ^ r / (Real.pi : ℂ) ^ r)) *
              ((-Complex.I ^ r * (Real.pi : ℂ) ^ r) /
                (((r - 1).factorial : ℂ) * (n : ℂ) ^ r)) =
            (Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * (-Complex.I ^ r)) *
              (((r - 1).factorial : ℂ) * (n : ℂ) ^ r * (Real.pi : ℂ) ^ r) /
              (((r - 1).factorial : ℂ) * (n : ℂ) ^ r * (Real.pi : ℂ) ^ r) := by ring
        rw [h1, hsign, one_mul, div_self]
        exact mul_ne_zero (mul_ne_zero hfac (pow_ne_zero _ hnC)) (pow_ne_zero _ hpi)
      calc Complex.I ^ r * ((-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) *
            ((n : ℂ) / Real.pi) ^ r *
            ∑' k : ℤ, if (k : ZMod n) = ((u * v⁻¹ : (ZMod n)ˣ) : ZMod n) then
              (1 : ℂ) / (k : ℂ) ^ r else 0) *
            ((-Complex.I ^ r * (Real.pi : ℂ) ^ r) /
              (((r - 1).factorial : ℂ) * (n : ℂ) ^ r) *
              ∑' j : ℤ, if (j : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n) then
                (μ j.natAbs : ℂ) / (j : ℂ) ^ r else 0)
          = (Complex.I ^ r * ((-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) *
              ((n : ℂ) / Real.pi) ^ r) *
              ((-Complex.I ^ r * (Real.pi : ℂ) ^ r) /
                (((r - 1).factorial : ℂ) * (n : ℂ) ^ r))) *
            ((∑' k : ℤ, if (k : ZMod n) = ((u * v⁻¹ : (ZMod n)ˣ) : ZMod n) then
              (1 : ℂ) / (k : ℂ) ^ r else 0) *
            (∑' j : ℤ, if (j : ZMod n) = ((v * w⁻¹ : (ZMod n)ˣ) : ZMod n) then
              (μ j.natAbs : ℂ) / (j : ℂ) ^ r else 0)) := by ring
        _ = _ := by rw [hconst, one_mul]
    simp_rw [hterm]
    exact hsum

/-- For $n \ge 3$, $r \ge 1$, and $s, t \in \mathcal{R}$,
$\sum_{l \in \mathcal{R}} \mathrm{ct}_{s l^*}^{(r)}\,\widehat{\mathrm{ct}}_{l t^*}^{(r)} =
\delta_{s, t}$. -/
theorem sum_cotangentNum_mul_invCotangentNum {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    {s t : ℕ} (hs : s ∈ halfResidues n) (ht : t ∈ halfResidues n) :
    ∑ l ∈ halfResidues n,
      cotangentNum n r ((s : ℤ) * (invMod n l : ℤ)) *
        invCotangentNum n r ((l : ℤ) * (invMod n t : ℤ)) =
      if s = t then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  let u : (ZMod n)ˣ := halfResiduesUnit n ⟨s, hs⟩
  let w : (ZMod n)ˣ := halfResiduesUnit n ⟨t, ht⟩
  have hhalf_eq (l : halfResidues n) :
      cotangentNum n r ((s : ℤ) * (invMod n l.1 : ℤ)) *
          invCotangentNum n r ((l.1 : ℤ) * (invMod n t : ℤ)) =
        cotangentNum n r ((((u * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          invCotangentNum n r
            ((((halfResiduesUnit n l * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
    have hcop_l : IsCoprime (l.1 : ℤ) n :=
      Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp l.2).2.2
    have hcop1 : IsCoprime ((s : ℤ) * (invMod n l.1 : ℤ)) n := by
      refine IsCoprime.mul_left (Int.isCoprime_iff_nat_coprime.mpr
        (mem_halfResidues_iff.mp hs).2.2) ?_
      exact isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_l)
    have h1 : (s : ℤ) * (invMod n l.1 : ℤ) ≡
        (((u * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [u, Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod, ZMod.natCast_zmod_val,
        Units.val_mul, val_halfResiduesUnit, ← ZMod.inv_coe_unit]
    have h2 : (l.1 : ℤ) * (invMod n t : ℤ) ≡
        (((halfResiduesUnit n l * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [w, Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod, ZMod.natCast_zmod_val,
        Units.val_mul, val_halfResiduesUnit, ← ZMod.inv_coe_unit]
    rw [cotangentNum_congr hn0 hr (not_dvd_of_isCoprime hn hcop1) h1,
      invCotangentNum_congr n r h2]
  have hfold : 2 * ∑ l ∈ halfResidues n,
        cotangentNum n r ((s : ℤ) * (invMod n l : ℤ)) *
          invCotangentNum n r ((l : ℤ) * (invMod n t : ℤ)) =
      ∑ v : (ZMod n)ˣ,
        cotangentNum n r ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          invCotangentNum n r ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
    rw [sum_units_eq_two_mul_sum_halfResidues hn
      (fun v : (ZMod n)ˣ ↦ cotangentNum n r ((((u * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
        invCotangentNum n r ((((v * w⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ)))
      (cot_mul_invCot_neg_unit hn hr u w), nsmul_eq_mul, Nat.cast_ofNat]
    refine congrArg (2 * ·) ?_
    rw [← Finset.sum_coe_sort (halfResidues n)]
    exact Finset.sum_congr rfl fun l _ ↦ hhalf_eq l
  have huw_neg : u ≠ -w := by
    intro heq
    have hval : (u : ZMod n) = (-w : ZMod n) := congrArg Units.val heq
    simp only [u, w, val_halfResiduesUnit] at hval
    have hsum0 : ((s + t : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, hval, neg_add_cancel]
    have hdvd : n ∣ s + t := (ZMod.natCast_eq_zero_iff (s + t) n).mp hsum0
    have hpos_s := (pos_and_lt_of_mem_halfResidues hn hs).1
    have hpos_t := (pos_and_lt_of_mem_halfResidues hn ht).1
    have h2s := two_mul_lt_of_mem_halfResidues hn hs
    have h2t := two_mul_lt_of_mem_halfResidues hn ht
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have huw_eq : (u = w) ↔ (s = t) := by
    constructor
    · intro heq
      have hval : (u : ZMod n) = (w : ZMod n) := congrArg Units.val heq
      rw [val_halfResiduesUnit, val_halfResiduesUnit,
        ZMod.natCast_eq_natCast_iff] at hval
      exact Nat.ModEq.eq_of_lt_of_lt hval (pos_and_lt_of_mem_halfResidues hn hs).2
        (pos_and_lt_of_mem_halfResidues hn ht).2
    · rintro rfl; rfl
  rw [sum_units_cot_mul_invCot hn hr u w, ite_eq_right huw_neg, mul_zero, add_zero] at hfold
  by_cases hst : s = t
  · rw [ite_eq_left (huw_eq.mpr hst)] at hfold
    rw [ite_eq_left hst]
    exact mul_left_cancel₀ (two_ne_zero' ℂ) hfold
  · rw [ite_eq_right (mt huw_eq.mp hst)] at hfold
    rw [ite_eq_right hst]
    exact mul_left_cancel₀ (two_ne_zero' ℂ) hfold

/-- The cotangent matrix
$\mathrm{Ct}^{(r)} = (\mathrm{ct}_{j k^*}^{(r)})_{j, k \in \mathcal{R}}$. -/
noncomputable def cotangentMatrix (n r : ℕ) : Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ cotangentNum n r (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `cotangentMatrix`. -/
theorem cotangentMatrix_def (n r : ℕ) :
    cotangentMatrix n r =
      Matrix.of fun j k ↦ cotangentNum n r (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

/-- Entry evaluation for `cotangentMatrix` when `n ≥ 3` and `r ≥ 1`. -/
theorem cotangentMatrix_apply {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (j k : halfResidues n) :
    cotangentMatrix n r j k = cotangentNum n r ((j.1 : ℤ) * (invMod n k.1 : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [cotangentMatrix_def, Matrix.of_apply]
  have hcop_k : IsCoprime (k.1 : ℤ) n :=
    Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp k.2).2.2
  have hcop : IsCoprime ((j.1 : ℤ) * (invMod n k.1 : ℤ)) n :=
    IsCoprime.mul_left (Int.isCoprime_iff_nat_coprime.mpr (mem_halfResidues_iff.mp j.2).2.2)
      (isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_k))
  have hcop_rep : IsCoprime (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ) n := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp
      (modRep_modEq (n := n) ((j.1 : ℤ) * (invMod n k.1 : ℤ)))
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨u, u * q + v, by linear_combination huv - u * hq⟩
  exact cotangentNum_congr (by omega) hr (not_dvd_of_isCoprime hn hcop_rep) (modRep_modEq _)

/-- The inverse cotangent matrix
$\widehat{\mathrm{Ct}}^{(r)} = (\widehat{\mathrm{ct}}_{j k^*}^{(r)})_{j, k \in \mathcal{R}}$. -/
noncomputable def invCotangentMatrix (n r : ℕ) : Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ invCotangentNum n r (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `invCotangentMatrix`. -/
theorem invCotangentMatrix_def (n r : ℕ) :
    invCotangentMatrix n r =
      Matrix.of fun j k ↦ invCotangentNum n r (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

/-- Entry evaluation for `invCotangentMatrix` when `n ≥ 3`. -/
theorem invCotangentMatrix_apply {n r : ℕ} (hn : 3 ≤ n) (j k : halfResidues n) :
    invCotangentMatrix n r j k = invCotangentNum n r ((j.1 : ℤ) * (invMod n k.1 : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [invCotangentMatrix_def, Matrix.of_apply]
  exact invCotangentNum_congr n r (modRep_modEq _)

/-- Right-inverse identity $\mathrm{Ct}^{(r)} \cdot \widehat{\mathrm{Ct}}^{(r)} = I$. -/
theorem cotangentMatrix_mul_invCotangentMatrix {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    cotangentMatrix n r * invCotangentMatrix n r = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ l : halfResidues n, cotangentMatrix n r j l * invCotangentMatrix n r l k =
      ∑ l ∈ halfResidues n,
        cotangentNum n r ((j.1 : ℤ) * (invMod n l : ℤ)) *
          invCotangentNum n r ((l : ℤ) * (invMod n k.1 : ℤ)) := by
    rw [← Finset.sum_coe_sort (halfResidues n)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [cotangentMatrix_apply hn hr j l, invCotangentMatrix_apply hn l k]
  rw [hsum, sum_cotangentNum_mul_invCotangentNum hn hr j.2 k.2]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
    rw [ite_eq_right hne, ite_eq_right hjk]

/-- Left-inverse identity $\widehat{\mathrm{Ct}}^{(r)} \cdot \mathrm{Ct}^{(r)} = I$. -/
theorem invCotangentMatrix_mul_cotangentMatrix {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    invCotangentMatrix n r * cotangentMatrix n r = 1 :=
  _root_.mul_eq_one_comm.mp (cotangentMatrix_mul_invCotangentMatrix hn hr)

/-- Matrix inversion identity $\widehat{\mathrm{Ct}}^{(r)} = (\mathrm{Ct}^{(r)})^{-1}$. -/
theorem invCotangentMatrix_eq_inv {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    invCotangentMatrix n r = (cotangentMatrix n r)⁻¹ :=
  (Matrix.inv_eq_right_inv (cotangentMatrix_mul_invCotangentMatrix hn hr)).symm

/-- Invertibility of `cotangentMatrix n r` (`IsUnit (cotangentMatrix n r)`). -/
theorem isUnit_cotangentMatrix {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    IsUnit (cotangentMatrix n r) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse
    (cotangentMatrix_mul_invCotangentMatrix hn hr))

end Papers.arxiv_2503_01349

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Determinant

/-!
# Foundational Definitions, Weak Separability, and Discrete Floquet Transform (`arXiv:2511.03940`)

This module formalizes the lattice-periodic discrete Schrödinger operator framework, Section 2
(weak separability and block separability), and Section 3 (`lemunitary` and `defferisotrans`
isospectrality definitions) from Jifeng Chu, Kang Lyu, and Chuan-Fu Yang, *Weak separability and
partial Fermi isospectrality of discrete periodic Schrödinger operators* (`arXiv:2511.03940v1`),
proved under standard Lean axioms.

## Main Definitions and Results

1. **Lattice periodicity, fundamental domain, and discrete Fourier transform**:
   `IsLatticePeriodic`, `FundDom`, `totalPeriod`, `zeroFundDom`, `fundDomToInt`, `intToFundDom`,
   `rho`, `latticeAvg`, `dftCoeff`, `fourier_inversion`.
2. **Weak separability and block separability (Section 2)**:
   `dropCoord`, `IsPairSeparable` (`defstsep`), `isPairSeparable_iff_dftCoeff_eq_zero`
   (`stseparablefermi`), `blockStart`, `blockIndex`, `blockSlice`, `pairBlockIndex`,
   `pairBlockSlice`, `IsBlockSeparable`, `IsWeakBlockSeparable` (`defstseptilde`),
   `isWeakBlockSeparable_iff_pairwise_isPairSeparable` (`theoremoplussp`), and
   `isBlockSeparable_iff_pairwise_isPairSeparable` (`d1d2drnewsepafermith`).
3. **Floquet-Bloch matrix, unitary/similarity equivalence, and isospectrality (Section 3)**:
   `floquetMatrix`, `quasiperiodicLift`, `floquetMatrix_mulVec_eq`, `floquetMatrix_dim_one_apply`,
   `blochCharPoly`, `floquetCharPoly`, `rescaledFloquetMatrix`, `rescaledBlochCharPoly`,
   `diagLaplacianMatrix`, `fourierPotentialMatrix`, `floquetTransformMatrix`,
   `unitary_conj_rescaledFloquetMatrix`, `similarity_conj_rescaledFloquetMatrix`,
   `rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential` (`lemunitary`),
   `isHermitian_fourierPotentialMatrix`, `IsGenPartialFermiIsospectral`,
   `IsPartialFermiIsospectral`, `IsGenFermiIsospectral`, `IsFermiIsospectral`, and
   `IsFloquetIsospectral` (`defferisotrans`).
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix

variable {d : ℕ} {q : Fin d → ℕ}

/-! ### 1. Lattice Periodicity and Fundamental Domain -/

/-- A function on `ℤ^d` is `Γ`-periodic with respect to period vector `q : Fin d → ℕ`. -/
def IsLatticePeriodic {α : Type*} (q : Fin d → ℕ) (V : (Fin d → ℤ) → α) : Prop :=
  ∀ (n : Fin d → ℤ) (j : Fin d), V (n + Pi.single j (q j : ℤ)) = V n

lemma isLatticePeriodic_def {α : Type*} (q : Fin d → ℕ) (V : (Fin d → ℤ) → α) :
    IsLatticePeriodic q V ↔ ∀ (n : Fin d → ℤ) (j : Fin d), V (n + Pi.single j (q j : ℤ)) = V n :=
  Iff.rfl

lemma isLatticePeriodic_sub_single {α : Type*} {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (n : Fin d → ℤ) (j : Fin d) :
    V (n - Pi.single j (q j : ℤ)) = V n := by
  have h := hV (n - Pi.single j (q j : ℤ)) j; rw [sub_add_cancel] at h; exact h.symm

lemma isLatticePeriodic_add_zsmul_single {α : Type*} {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (n : Fin d → ℤ) (j : Fin d) (k : ℤ) :
    V (n + k • Pi.single j (q j : ℤ)) = V n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m hm =>
      rw [show n + ((m : ℤ) + 1) • Pi.single j (q j : ℤ) =
          (n + (m : ℤ) • Pi.single j (q j : ℤ)) + Pi.single j (q j : ℤ) by module, hV, hm]
  | pred m hm =>
      rw [show n + (-(m : ℤ) - 1) • Pi.single j (q j : ℤ) =
          (n + (-(m : ℤ)) • Pi.single j (q j : ℤ)) - Pi.single j (q j : ℤ) by module,
        isLatticePeriodic_sub_single hV, hm]

lemma isLatticePeriodic_add_mul {α : Type*} {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (n k : Fin d → ℤ) : V (n + fun j ↦ k j * (q j : ℤ)) = V n := by
  rw [show (fun j : Fin d ↦ k j * (q j : ℤ)) =
      ∑ j : Fin d, k j • (Pi.single j (q j : ℤ) : Fin d → ℤ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  suffices h : ∀ s : Finset (Fin d),
      V (n + ∑ j ∈ s, k j • (Pi.single j (q j : ℤ) : Fin d → ℤ)) = V n from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm (k a • _), ← add_assoc,
        isLatticePeriodic_add_zsmul_single hV, ih]

lemma isLatticePeriodic_mod {α : Type*} {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (n : Fin d → ℤ) : V (fun j ↦ n j % (q j : ℤ)) = V n := by
  conv_rhs => rw [show n = (fun j ↦ n j % (q j : ℤ)) + fun j ↦ (n j / (q j : ℤ)) * (q j : ℤ) by
    ext j; simp only [Pi.add_apply]; linarith [Int.emod_add_mul_ediv (n j) (q j : ℤ)]]
  exact (isLatticePeriodic_add_mul hV _ _).symm

lemma IsLatticePeriodic.add {α : Type*} [Add α] {V Y : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y) :
    IsLatticePeriodic q (fun n ↦ V n + Y n) := fun n j ↦ by simp [hV n j, hY n j]

lemma IsLatticePeriodic.sub {α : Type*} [Sub α] {V Y : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y) :
    IsLatticePeriodic q (fun n ↦ V n - Y n) := fun n j ↦ by simp [hV n j, hY n j]

lemma IsLatticePeriodic.neg {α : Type*} [Neg α] {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) : IsLatticePeriodic q (fun n ↦ -V n) := fun n j ↦ by simp [hV n j]

lemma IsLatticePeriodic.smul {R α : Type*} [SMul R α] {V : (Fin d → ℤ) → α}
    (c : R) (hV : IsLatticePeriodic q V) : IsLatticePeriodic q (fun n ↦ c • V n) :=
  fun n j ↦ by simp [hV n j]

lemma isLatticePeriodic_const {α : Type*} (q : Fin d → ℕ) (c : α) :
    IsLatticePeriodic q (fun _ ↦ c) := fun _ _ ↦ rfl

lemma IsLatticePeriodic.add_const {α : Type*} [Add α] {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (c : α) : IsLatticePeriodic q (fun n ↦ V n + c) :=
  hV.add (isLatticePeriodic_const q c)

lemma IsLatticePeriodic.sub_const {α : Type*} [Sub α] {V : (Fin d → ℤ) → α}
    (hV : IsLatticePeriodic q V) (c : α) : IsLatticePeriodic q (fun n ↦ V n - c) :=
  hV.sub (isLatticePeriodic_const q c)

lemma IsLatticePeriodic.ofReal {V : (Fin d → ℤ) → ℝ} (hV : IsLatticePeriodic q V) :
    IsLatticePeriodic q (fun n ↦ (V n : ℂ)) := fun n j ↦ by simp [hV n j]

/-- Fundamental domain `W = {n ∈ ℤ^d : 0 ≤ n_j < q_j}`. -/
abbrev FundDom (q : Fin d → ℕ) : Type := ∀ j : Fin d, Fin (q j)

/-- Total period `Q = ∏ j, q j`. -/
def totalPeriod (q : Fin d → ℕ) : ℕ := ∏ j : Fin d, q j

lemma totalPeriod_def (q : Fin d → ℕ) : totalPeriod q = ∏ j : Fin d, q j := by
  unfold totalPeriod; rfl

lemma card_fundDom (q : Fin d → ℕ) : Fintype.card (FundDom q) = totalPeriod q := by
  simp [totalPeriod_def]

lemma totalPeriod_pos (hq : ∀ j, 0 < q j) : 0 < totalPeriod q := by
  rw [totalPeriod_def]; exact Finset.prod_pos fun j _ ↦ hq j

lemma totalPeriod_ne_zero (hq : ∀ j, 0 < q j) : (totalPeriod q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (totalPeriod_pos hq).ne'

/-- Origin `0 ∈ W`. -/
def zeroFundDom (hq : ∀ j, 0 < q j) : FundDom q := fun j ↦ ⟨0, hq j⟩

@[simp] lemma zeroFundDom_apply (hq : ∀ j, 0 < q j) (j : Fin d) : (zeroFundDom hq j : ℕ) = 0 := by
  unfold zeroFundDom; rfl

/-- Embed `W` into `ℤ^d`. -/
def fundDomToInt (n : FundDom q) : Fin d → ℤ := fun j ↦ ((n j : ℕ) : ℤ)

@[simp] lemma fundDomToInt_apply (n : FundDom q) (j : Fin d) :
    fundDomToInt n j = ((n j : ℕ) : ℤ) := by unfold fundDomToInt; rfl

@[simp] lemma fundDomToInt_zeroFundDom (hq : ∀ j, 0 < q j) : fundDomToInt (zeroFundDom hq) = 0 := by
  ext j; simp

lemma fundDomToInt_injective (q : Fin d → ℕ) : Function.Injective (fundDomToInt (q := q)) :=
  fun _ _ h ↦ funext fun j ↦ Fin.ext <| Int.ofNat.inj <| by simpa using congrFun h j

lemma fundDomToInt_eq_zero_iff (hq : ∀ j, 0 < q j) (n : FundDom q) :
    fundDomToInt n = 0 ↔ n = zeroFundDom hq := by
  rw [← fundDomToInt_zeroFundDom hq]; exact (fundDomToInt_injective q).eq_iff

/-- Reduce `n ∈ ℤ^d` modulo `q` into `W`. -/
def intToFundDom (hq : ∀ j, 0 < q j) (n : Fin d → ℤ) : FundDom q :=
  fun j ↦ ⟨(n j % (q j : ℤ)).toNat, by
    have hq0 : (0 : ℤ) < q j := Int.natCast_pos.mpr (hq j)
    have hlt := Int.emod_lt_of_pos (n j) hq0; have hnn := Int.emod_nonneg (n j) hq0.ne'; omega⟩

@[simp] lemma intToFundDom_apply (hq : ∀ j, 0 < q j) (n : Fin d → ℤ) (j : Fin d) :
    (intToFundDom hq n j : ℕ) = (n j % (q j : ℤ)).toNat := by unfold intToFundDom; rfl

@[simp] lemma fundDomToInt_intToFundDom (hq : ∀ j, 0 < q j) (n : Fin d → ℤ) :
    fundDomToInt (intToFundDom hq n) = fun j ↦ n j % (q j : ℤ) := by
  ext j; simp [Int.toNat_of_nonneg (Int.emod_nonneg (n j) (Int.natCast_ne_zero.mpr (hq j).ne'))]

@[simp] lemma intToFundDom_fundDomToInt (hq : ∀ j, 0 < q j) (m : FundDom q) :
    intToFundDom hq (fundDomToInt m) = m := by
  ext j; simp only [intToFundDom_apply, fundDomToInt_apply]
  rw [show ((m j : ℕ) : ℤ) % (q j : ℤ) = (m j : ℕ) by exact_mod_cast Nat.mod_eq_of_lt (m j).isLt]
  simp

@[simp] lemma intToFundDom_zero (hq : ∀ j, 0 < q j) : intToFundDom hq 0 = zeroFundDom hq := by
  ext j; simp

lemma IsLatticePeriodic.apply_fundDomToInt_intToFundDom {α : Type*}
    {V : (Fin d → ℤ) → α} (hq : ∀ j, 0 < q j) (hV : IsLatticePeriodic q V) (n : Fin d → ℤ) :
    V (fundDomToInt (intToFundDom hq n)) = V n := by
  rw [fundDomToInt_intToFundDom]; exact isLatticePeriodic_mod hV n

/-! ### 2. Primitive Roots `rho`, Discrete Fourier Transform, and Inversion -/

/-- Root of unity factor `ρ^j_m = exp(2π i m / q_j)`. -/
noncomputable def rho (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q j : ℂ))

lemma rho_def (q : Fin d → ℕ) (j : Fin d) (m : ℤ) :
    rho q j m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q j : ℂ)) := by unfold rho; rfl
@[simp] lemma rho_zero (q : Fin d → ℕ) (j : Fin d) : rho q j 0 = 1 := by simp [rho_def]
lemma rho_add (q : Fin d → ℕ) (j : Fin d) (a b : ℤ) : rho q j (a + b) = rho q j a * rho q j b := by
  simp only [rho_def, Int.cast_add, ← Complex.exp_add]; congr 1; ring
lemma rho_neg (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : rho q j (-m) = (rho q j m)⁻¹ := by
  simp only [rho_def, Int.cast_neg, ← Complex.exp_neg]; congr 1; ring
lemma rho_sub (q : Fin d → ℕ) (j : Fin d) (a b : ℤ) :
    rho q j (a - b) = rho q j a * (rho q j b)⁻¹ := by rw [sub_eq_add_neg, rho_add, rho_neg]
@[simp] lemma star_rho (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : star (rho q j m) = rho q j (-m) := by
  simp only [rho_def, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, Int.cast_neg]; congr 1; ring
lemma rho_mul_star_rho (q : Fin d → ℕ) (j : Fin d) (m : ℤ) :
    rho q j m * star (rho q j m) = 1 := by rw [star_rho, ← rho_add, add_neg_cancel, rho_zero]
lemma star_rho_mul_rho (q : Fin d → ℕ) (j : Fin d) (m : ℤ) :
    star (rho q j m) * rho q j m = 1 := by rw [mul_comm, rho_mul_star_rho]
lemma rho_ne_zero (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : rho q j m ≠ 0 := by
  rw [rho_def]; exact Complex.exp_ne_zero _
@[simp] lemma norm_rho (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : ‖rho q j m‖ = 1 := by
  rw [rho_def, show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q j : ℂ) =
      (((2 * Real.pi * (m : ℝ) / (q j : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
lemma rho_zpow (q : Fin d → ℕ) (j : Fin d) (k m : ℤ) : rho q j (k * m) = rho q j m ^ k := by
  rw [rho_def, rho_def, ← Complex.exp_int_mul]; congr 1; push_cast; ring
lemma rho_pow (q : Fin d → ℕ) (j : Fin d) (k : ℕ) (m : ℤ) :
    rho q j ((k : ℤ) * m) = rho q j m ^ k := by rw [rho_zpow, zpow_natCast]
@[simp] lemma rho_add_period (q : Fin d → ℕ) (j : Fin d) (m : ℤ) :
    rho q j (m + (q j : ℤ)) = rho q j m := by
  by_cases hq0 : q j = 0
  · simp [hq0]
  · have hqC : (q j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    rw [rho_def, rho_def, show 2 * (Real.pi : ℂ) * Complex.I * ((m + (q j : ℤ) : ℤ) : ℂ) /
        (q j : ℂ) = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q j : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hqC],
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
@[simp] lemma rho_sub_period (q : Fin d → ℕ) (j : Fin d) (m : ℤ) :
    rho q j (m - (q j : ℤ)) = rho q j m := by
  simpa [sub_add_cancel] using (rho_add_period q j (m - (q j : ℤ))).symm
lemma rho_add_mul_period (q : Fin d → ℕ) (j : Fin d) (m k : ℤ) :
    rho q j (m + k * (q j : ℤ)) = rho q j m := by
  rw [rho_add, rho_zpow, show rho q j (q j : ℤ) = 1 by simpa using rho_add_period q j 0,
    _root_.one_zpow, mul_one]
lemma rho_mod (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : rho q j (m % (q j : ℤ)) = rho q j m := by
  conv_rhs => rw [show m = m % (q j : ℤ) + (m / (q j : ℤ)) * (q j : ℤ) by
    linarith [Int.emod_add_mul_ediv m (q j : ℤ)]]
  exact (rho_add_mul_period q j _ _).symm
@[simp] lemma rho_pow_eq_one (q : Fin d → ℕ) (j : Fin d) (m : ℤ) : rho q j m ^ q j = 1 := by
  rw [← rho_pow, mul_comm]; simpa using rho_add_mul_period q j 0 m

lemma rho_eq_one_iff {j : Fin d} (hq : 0 < q j) (m : ℤ) : rho q j m = 1 ↔ (q j : ℤ) ∣ m := by
  rw [rho_def, Complex.exp_eq_one_iff]; have hqC : (q j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hk' : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (q j : ℂ) := by
      simpa [div_mul_cancel₀ _ hqC, mul_assoc] using congrArg (· * (q j : ℂ)) hk
    exact Int.cast_injective <| mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      (2 * (Real.pi : ℂ) * Complex.I) ≠ 0) (by push_cast; linear_combination hk')
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; field_simp [hqC]⟩

lemma rho_nat_eq_one_iff {j : Fin d} (m : Fin (q j)) : rho q j (m : ℕ) = 1 ↔ (m : ℕ) = 0 := by
  rw [rho_eq_one_iff (Nat.zero_lt_of_lt m.isLt)]
  exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) m.isLt, fun h ↦ by simp [h]⟩

/-- Discrete orthogonality of `rho` along coordinate `j`. -/
lemma sum_rho_eq_ite (q : Fin d → ℕ) (j : Fin d) (l : ℤ) :
    (∑ n : Fin (q j), rho q j ((n : ℕ) * l)) = if (q j : ℤ) ∣ l then (q j : ℂ) else 0 := by
  by_cases hq0 : q j = 0
  · let _ : IsEmpty (Fin (q j)) := ⟨fun x ↦ by have := x.isLt; omega⟩; simp [hq0]
  · have hq : 0 < q j := Nat.pos_of_ne_zero hq0
    split_ifs with hdvd
    · simp [show ∀ n : Fin (q j), rho q j ((n : ℕ) * l) = 1 from fun n ↦ by
        rw [rho_pow, (rho_eq_one_iff hq l).mpr hdvd, one_pow]]
    · have hne : rho q j l - 1 ≠ 0 := fun h ↦ hdvd ((rho_eq_one_iff hq l).mp (sub_eq_zero.mp h))
      have hgeom : (∑ n : Fin (q j), rho q j ((n : ℕ) * l)) * (rho q j l - 1) = 0 := by
        rw [show (∑ n : Fin (q j), rho q j ((n : ℕ) * l)) =
            ∑ n ∈ Finset.range (q j), rho q j l ^ n by
          rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun n _ ↦ rho_pow q j n l,
          geom_sum_mul, rho_pow_eq_one, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right hne

lemma sum_rho_neg_eq_ite (q : Fin d → ℕ) (j : Fin d) (l : ℤ) :
    (∑ n : Fin (q j), rho q j (-((n : ℕ) * l))) = if (q j : ℤ) ∣ l then (q j : ℂ) else 0 := by
  rw [show (∑ n : Fin (q j), rho q j (-((n : ℕ) * l))) =
      ∑ n : Fin (q j), rho q j ((n : ℕ) * (-l)) from
    Finset.sum_congr rfl fun n _ ↦ by ring_nf, sum_rho_eq_ite]; simp only [dvd_neg]

/-- Multivariate discrete orthogonality of `rho` over `FundDom q`. -/
lemma sum_prod_rho_eq_ite (q : Fin d → ℕ) (l : Fin d → ℤ) :
    (∑ n : FundDom q, ∏ j : Fin d, rho q j ((n j : ℕ) * l j)) =
      if ∀ j, (q j : ℤ) ∣ l j then (totalPeriod q : ℂ) else 0 := by
  rw [← Fintype.prod_sum (fun j (m : Fin (q j)) ↦ rho q j ((m : ℕ) * l j))]
  simp_rw [sum_rho_eq_ite]; split_ifs with h
  · simp [h, totalPeriod_def]
  · push Not at h; obtain ⟨j₀, hj₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

lemma sum_prod_rho_neg_eq_ite (q : Fin d → ℕ) (l : Fin d → ℤ) :
    (∑ n : FundDom q, ∏ j : Fin d, rho q j (-((n j : ℕ) * l j))) =
      if ∀ j, (q j : ℤ) ∣ l j then (totalPeriod q : ℂ) else 0 := by
  rw [show (∑ n : FundDom q, ∏ j : Fin d, rho q j (-((n j : ℕ) * l j))) =
      ∑ n : FundDom q, ∏ j : Fin d, rho q j ((n j : ℕ) * (-l j)) from
    Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring_nf,
    sum_prod_rho_eq_ite]; simp only [dvd_neg]

lemma sum_prod_rho_sub_eq_ite (q : Fin d → ℕ) (m m' : FundDom q) : (∑ n : FundDom q,
        ∏ j : Fin d, rho q j (((n j : ℕ) : ℤ) * (((m j : ℕ) : ℤ) - ((m' j : ℕ) : ℤ)))) =
      if m = m' then (totalPeriod q : ℂ) else 0 := by
  by_cases hq : ∀ j, 0 < q j
  · rw [sum_prod_rho_eq_ite]
    have hiff : (∀ j : Fin d, (q j : ℤ) ∣ ((m j : ℕ) : ℤ) - ((m' j : ℕ) : ℤ)) ↔ m = m' := by
      refine ⟨fun h ↦ funext fun j ↦ Fin.ext ?_, fun h j ↦ by subst h; simp⟩
      obtain ⟨k, hk⟩ := h j
      have hlt1 : ((m j : ℕ) : ℤ) < (q j : ℤ) := Int.ofNat_lt.mpr (m j).isLt
      have hlt2 : ((m' j : ℕ) : ℤ) < (q j : ℤ) := Int.ofNat_lt.mpr (m' j).isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    simp [hiff]
  · push Not at hq; obtain ⟨j₀, hj₀⟩ := hq
    let _ : IsEmpty (Fin (q j₀)) := ⟨fun x ↦ by have := x.isLt; omega⟩; exact isEmptyElim (m j₀)

lemma sum_prod_rho_fundDom_sub (q : Fin d → ℕ) (n n' : FundDom q) : (∑ l : FundDom q,
        ∏ j : Fin d, rho q j ((((n j : ℕ) : ℤ) - ((n' j : ℕ) : ℤ)) * ((l j : ℕ) : ℤ))) =
      if n = n' then (totalPeriod q : ℂ) else 0 := by
  simpa [mul_comm] using sum_prod_rho_sub_eq_ite q n n'

/-- Cell average `[V] = (1 / Q) ∑_{n ∈ W} V(n)`. -/
noncomputable def latticeAvg (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) : ℂ :=
  ((totalPeriod q : ℂ))⁻¹ * ∑ n : FundDom q, V (fundDomToInt n)

lemma latticeAvg_def (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) :
    latticeAvg q V = ((totalPeriod q : ℂ))⁻¹ * ∑ n : FundDom q, V (fundDomToInt n) := by
  unfold latticeAvg; rfl

lemma latticeAvg_add (q : Fin d → ℕ) (V Y : (Fin d → ℤ) → ℂ) :
    latticeAvg q (fun n ↦ V n + Y n) = latticeAvg q V + latticeAvg q Y := by
  simp only [latticeAvg_def, Finset.sum_add_distrib, mul_add]

lemma latticeAvg_sub (q : Fin d → ℕ) (V Y : (Fin d → ℤ) → ℂ) :
    latticeAvg q (fun n ↦ V n - Y n) = latticeAvg q V - latticeAvg q Y := by
  simp only [latticeAvg_def, Finset.sum_sub_distrib, mul_sub]

lemma latticeAvg_neg (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) :
    latticeAvg q (fun n ↦ -V n) = -latticeAvg q V := by
  simp only [latticeAvg_def, Finset.sum_neg_distrib, mul_neg]

lemma latticeAvg_smul (q : Fin d → ℕ) (c : ℂ) (V : (Fin d → ℤ) → ℂ) :
    latticeAvg q (fun n ↦ c * V n) = c * latticeAvg q V := by
  simp only [latticeAvg_def, ← Finset.mul_sum]; ring

lemma latticeAvg_const (hq : ∀ j, 0 < q j) (c : ℂ) : latticeAvg q (fun _ ↦ c) = c := by
  simp only [latticeAvg_def, Finset.sum_const, Finset.card_univ, card_fundDom, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (totalPeriod_ne_zero hq), one_mul]

/-- Discrete Fourier coefficient `V̂(l) = (1 / Q) ∑_{n ∈ W} V(n) ∏_j ρ^j_{-(l_j n_j)}`. -/
noncomputable def dftCoeff (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) : ℂ :=
  ((totalPeriod q : ℂ))⁻¹ *
    ∑ n : FundDom q, V (fundDomToInt n) * ∏ j : Fin d, rho q j (-(l j * ((n j : ℕ) : ℤ)))

lemma dftCoeff_def (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    dftCoeff q V l = ((totalPeriod q : ℂ))⁻¹ *
      ∑ n : FundDom q, V (fundDomToInt n) * ∏ j : Fin d, rho q j (-(l j * ((n j : ℕ) : ℤ))) := by
  unfold dftCoeff; rfl

@[simp] lemma dftCoeff_zero (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) :
    dftCoeff q V 0 = latticeAvg q V := by simp [dftCoeff_def, latticeAvg_def]

lemma latticeAvg_eq_dftCoeff_zero (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) :
    latticeAvg q V = dftCoeff q V 0 := (dftCoeff_zero q V).symm

lemma dftCoeff_periodic (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) :
    IsLatticePeriodic q (dftCoeff q V) := by
  intro l i; simp only [dftCoeff_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ <| Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
    rw [show -((l j + (q j : ℤ)) * ((n j : ℕ) : ℤ)) =
      -(l j * ((n j : ℕ) : ℤ)) + (-((n j : ℕ) : ℤ)) * (q j : ℤ) by ring, rho_add_mul_period]
  · simp [Pi.single_eq_of_ne hj]

lemma dftCoeff_add (q : Fin d → ℕ) (V Y : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    dftCoeff q (fun n ↦ V n + Y n) l = dftCoeff q V l + dftCoeff q Y l := by
  simp only [dftCoeff_def, add_mul, Finset.sum_add_distrib, mul_add]

lemma dftCoeff_sub (q : Fin d → ℕ) (V Y : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    dftCoeff q (fun n ↦ V n - Y n) l = dftCoeff q V l - dftCoeff q Y l := by
  simp only [dftCoeff_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma dftCoeff_neg (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    dftCoeff q (fun n ↦ -V n) l = -dftCoeff q V l := by
  simp only [dftCoeff_def, neg_mul, Finset.sum_neg_distrib, mul_neg]

lemma dftCoeff_smul (q : Fin d → ℕ) (c : ℂ) (V : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    dftCoeff q (fun n ↦ c * V n) l = c * dftCoeff q V l := by
  simp only [dftCoeff_def, mul_assoc, ← Finset.mul_sum]; ring

lemma dftCoeff_const (hq : ∀ j, 0 < q j) (c : ℂ) (l : Fin d → ℤ) :
    dftCoeff q (fun _ ↦ c) l = if ∀ j, (q j : ℤ) ∣ l j then c else 0 := by
  simp only [dftCoeff_def, ← Finset.mul_sum, mul_comm (l _)]
  rw [sum_prod_rho_neg_eq_ite]; split_ifs with h
  · rw [mul_left_comm, inv_mul_cancel₀ (totalPeriod_ne_zero hq), mul_one]
  · simp

lemma dftCoeff_const_fundDom (hq : ∀ j, 0 < q j) (c : ℂ) (l : FundDom q) :
    dftCoeff q (fun _ ↦ c) (fundDomToInt l) = if l = zeroFundDom hq then c else 0 := by
  rw [dftCoeff_const hq]; congr 1
  refine propext ⟨fun h ↦ funext fun j ↦ Fin.ext ?_, fun h j ↦ by subst h; simp⟩
  simpa using Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp (h j)) (l j).isLt

lemma star_dftCoeff (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    star (dftCoeff q V l) = dftCoeff q (fun n ↦ star (V n)) (-l) := by
  simp only [dftCoeff_def, star_mul', star_inv₀, star_natCast, star_sum, star_prod, star_rho,
    Pi.neg_apply, neg_mul, neg_neg]

lemma dftCoeff_real_conj (q : Fin d → ℕ) (V₀ : (Fin d → ℤ) → ℝ) (l : Fin d → ℤ) :
    dftCoeff q (fun n ↦ (V₀ n : ℂ)) (-l) = star (dftCoeff q (fun n ↦ (V₀ n : ℂ)) l) := by
  rw [star_dftCoeff]; simp

lemma norm_dftCoeff_neg_of_real (q : Fin d → ℕ) (V₀ : (Fin d → ℤ) → ℝ) (l : Fin d → ℤ) :
    ‖dftCoeff q (fun n ↦ (V₀ n : ℂ)) (-l)‖ = ‖dftCoeff q (fun n ↦ (V₀ n : ℂ)) l‖ := by
  rw [dftCoeff_real_conj, Complex.star_def, Complex.norm_conj]

/-- Exact discrete Fourier inversion on `FundDom q`. -/
theorem fourier_inversion_fundDom (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) (n : FundDom q) :
    ∑ l : FundDom q,
      dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (((n j : ℕ) : ℤ) * ((l j : ℕ) : ℤ)) =
      V (fundDomToInt n) := by
  simp only [dftCoeff_def, fundDomToInt_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  trans ∑ m : FundDom q, (if n = m then V (fundDomToInt n) else 0)
  · refine Finset.sum_congr (M := ℂ) rfl fun m _ ↦ ?_
    have hprod : ∀ l : FundDom q,
        (∏ j : Fin d, rho q j (-(((l j : ℕ) : ℤ) * ((m j : ℕ) : ℤ)))) *
          ∏ j : Fin d, rho q j (((n j : ℕ) : ℤ) * ((l j : ℕ) : ℤ)) =
        ∏ j : Fin d, rho q j ((((n j : ℕ) : ℤ) - ((m j : ℕ) : ℤ)) * ((l j : ℕ) : ℤ)) := fun l ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← rho_add]; congr 1; ring
    simp_rw [mul_assoc, hprod, ← mul_assoc, ← Finset.mul_sum, sum_prod_rho_fundDom_sub q n]
    simp only [mul_ite, mul_zero]
    split_ifs with hmn
    · subst hmn
      rw [mul_comm (((totalPeriod q : ℂ))⁻¹), mul_assoc, inv_mul_cancel₀ (totalPeriod_ne_zero hq),
        mul_one]
    · rfl
  · simp

/-- Exact discrete Fourier inversion on all of `ℤ^d` for `Γ`-periodic functions. -/
theorem fourier_inversion (hq : ∀ j, 0 < q j) {V : (Fin d → ℤ) → ℂ}
    (hV : IsLatticePeriodic q V) (n : Fin d → ℤ) :
    ∑ l : FundDom q, dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ)) =
      V n := by
  have h1 := fourier_inversion_fundDom hq V (intToFundDom hq n)
  rw [hV.apply_fundDomToInt_intToFundDom hq n] at h1; refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ <| Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [intToFundDom_apply]
  have hnn := Int.emod_nonneg (n j) (Int.natCast_ne_zero.mpr (hq j).ne')
  rw [Int.toNat_of_nonneg hnn, ← rho_mod q j (n j * ((l j : ℕ) : ℤ)),
    show (n j * ((l j : ℕ) : ℤ)) % (q j : ℤ) =
      ((n j % (q j : ℤ)) * ((l j : ℕ) : ℤ)) % (q j : ℤ) by simp [Int.mul_emod], rho_mod q j]

/-! ### 3. Coordinate Deletion, `(s, t)`-Separability, and Block Separability (Section 2) -/

/-- Delete coordinate `t : Fin d` from `n : Fin d → α`. -/
def dropCoord {α : Type*} (t : Fin d) (n : Fin d → α) : Fin (d - 1) → α :=
  fun k ↦ if h : (k : ℕ) < (t : ℕ) then n ⟨k, by omega⟩ else n ⟨k + 1, by omega⟩

lemma dropCoord_apply {α : Type*} (t : Fin d) (n : Fin d → α) (k : Fin (d - 1)) :
    dropCoord t n k = if h : (k : ℕ) < (t : ℕ) then n ⟨k, by omega⟩ else n ⟨k + 1, by omega⟩ := by
  unfold dropCoord; rfl

lemma dropCoord_eq_of_forall_ne {α : Type*} {t : Fin d} {n m : Fin d → α}
    (h : ∀ j, j ≠ t → n j = m j) : dropCoord t n = dropCoord t m := by
  ext k; simp only [dropCoord_apply]; split_ifs <;> exact h _ (by simp [Fin.ext_iff]; omega)

/-- Insert `0` at coordinate `s : Fin d` into a `(d - 1)`-vector `u`. -/
def insertZeroCoord (s : Fin d) (u : Fin (d - 1) → ℤ) : Fin d → ℤ :=
  fun j ↦ if h1 : (j : ℕ) < (s : ℕ) then u ⟨j, by omega⟩
    else if h2 : (j : ℕ) = (s : ℕ) then 0 else u ⟨j - 1, by omega⟩

lemma insertZeroCoord_apply (s : Fin d) (u : Fin (d - 1) → ℤ) (j : Fin d) :
    insertZeroCoord s u j = if h1 : (j : ℕ) < (s : ℕ) then u ⟨j, by omega⟩
      else if h2 : (j : ℕ) = (s : ℕ) then 0 else u ⟨j - 1, by omega⟩ := by
  unfold insertZeroCoord; rfl

@[simp] lemma dropCoord_insertZeroCoord (s : Fin d) (u : Fin (d - 1) → ℤ) :
    dropCoord s (insertZeroCoord s u) = u := by
  ext k; simp only [dropCoord_apply, insertZeroCoord_apply]; split_ifs <;> simp_all <;> omega

lemma insertZeroCoord_dropCoord_ne {s j : Fin d} (u : Fin d → ℤ) (hj : j ≠ s) :
    insertZeroCoord s (dropCoord s u) j = u j := by
  by_cases h1 : (j : ℕ) < (s : ℕ)
  · simp [insertZeroCoord_apply, dropCoord_apply, h1]
  · have hne : (j : ℕ) ≠ (s : ℕ) := fun h ↦ hj (Fin.ext h)
    have hnot : ¬ ((j : ℕ) - 1 < (s : ℕ)) := by omega
    simp only [insertZeroCoord_apply, dropCoord_apply, h1, hne, hnot, ↓reduceDIte]
    exact congrArg u (Fin.ext (by dsimp only; omega))

@[simp] lemma insertZeroCoord_dropCoord_self (s : Fin d) (u : Fin d → ℤ) :
    insertZeroCoord s (dropCoord s u) s = 0 := by simp [insertZeroCoord_apply]

/-- Definition `defstsep`: `V` is `(s, t)`-separable if `V n = V_s(drop_t n) + V_t(drop_s n)`. -/
def IsPairSeparable (s t : Fin d) (V : (Fin d → ℤ) → ℂ) : Prop :=
  ∃ Vs Vt : (Fin (d - 1) → ℤ) → ℂ, ∀ n : Fin d → ℤ, V n = Vs (dropCoord t n) + Vt (dropCoord s n)

lemma isPairSeparable_def (s t : Fin d) (V : (Fin d → ℤ) → ℂ) :
    IsPairSeparable s t V ↔ ∃ Vs Vt : (Fin (d - 1) → ℤ) → ℂ,
      ∀ n : Fin d → ℤ, V n = Vs (dropCoord t n) + Vt (dropCoord s n) := Iff.rfl

lemma IsPairSeparable.symm {s t : Fin d} {V : (Fin d → ℤ) → ℂ} (h : IsPairSeparable s t V) :
    IsPairSeparable t s V := by
  obtain ⟨Vs, Vt, hV⟩ := h; exact ⟨Vt, Vs, fun n ↦ by rw [hV n, add_comm]⟩

private lemma sum_dropCoord_mul_prod_rho_eq_zero (t : Fin d) (l : FundDom q)
    (hlt : (l t : ℕ) ≠ 0) (F : (Fin (d - 1) → ℤ) → ℂ) :
    ∑ n : FundDom q, F (dropCoord t (fundDomToInt n)) *
        ∏ j : Fin d, rho q j (-((l j : ℕ) * ((n j : ℕ) : ℤ))) = 0 := by
  let e : FundDom q ≃ Fin (q t) × (∀ j : {j : Fin d // j ≠ t}, Fin (q j.1)) :=
    { toFun := fun n ↦ (n t, fun j ↦ n j.1)
      invFun := fun p j ↦ if h : j = t then Fin.cast (congrArg q h.symm) p.1 else p.2 ⟨j, h⟩
      left_inv := fun n ↦ funext fun j ↦ Fin.ext (by
        dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl)
      right_inv := fun p ↦ Prod.ext (Fin.ext (by simp)) (funext fun x ↦ Fin.ext (by simp [x.2])) }
  rw [Fintype.sum_equiv e _ (fun p ↦ F (dropCoord t (fundDomToInt (e.symm p))) *
      ∏ j : Fin d, rho q j (-((l j : ℕ) * ((e.symm p j : ℕ) : ℤ)))) (fun n ↦ by simp),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  let fBase : ℂ := F (dropCoord t (fun j ↦ if h : j = t then 0 else ((r ⟨j, h⟩ : ℕ) : ℤ))) *
    ∏ j : Fin d, if h : j = t then 1 else rho q j (-((l j : ℕ) * ((r ⟨j, h⟩ : ℕ) : ℤ)))
  have hterm : ∀ m : Fin (q t), F (dropCoord t (fundDomToInt (e.symm (m, r)))) *
      ∏ j : Fin d, rho q j (-((l j : ℕ) * ((e.symm (m, r) j : ℕ) : ℤ))) =
      fBase * rho q t (-((m : ℕ) * ((l t : ℕ) : ℤ))) := by
    intro m
    have hd : dropCoord t (fundDomToInt (e.symm (m, r))) =
        dropCoord t (fun j ↦ if h : j = t then 0 else ((r ⟨j, h⟩ : ℕ) : ℤ)) :=
      dropCoord_eq_of_forall_ne fun j hj ↦ by simp [e, hj]
    have hp : (∏ j : Fin d, rho q j (-((l j : ℕ) * ((e.symm (m, r) j : ℕ) : ℤ)))) =
        rho q t (-((m : ℕ) * ((l t : ℕ) : ℤ))) *
          ∏ j : Fin d, if h : j = t then 1 else rho q j (-((l j : ℕ) * ((r ⟨j, h⟩ : ℕ) : ℤ))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Fin.val_cast, one_mul]
      exact congrArg₂ (· * ·) (by congr 1; ring)
        (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
    rw [hd, hp]; dsimp [fBase]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rho_neg_eq_ite]
  have hndvd : ¬ (q t : ℤ) ∣ ((l t : ℕ) : ℤ) := fun h ↦
    hlt (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) (l t).isLt)
  simp [hndvd]

lemma isPairSeparable_iff_dftCoeff_eq_zero_of_ne (hq : ∀ j, 0 < q j)
    {V : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) {s t : Fin d} :
    IsPairSeparable s t V ↔
      ∀ l : FundDom q, (l s : ℕ) ≠ 0 → (l t : ℕ) ≠ 0 → dftCoeff q V (fundDomToInt l) = 0 := by
  constructor
  · rintro ⟨Vs, Vt, hsep⟩ l hls hlt; simp only [dftCoeff_def, fundDomToInt_apply]
    rw [show (∑ n : FundDom q, V (fundDomToInt n) *
          ∏ j : Fin d, rho q j (-((l j : ℕ) * ((n j : ℕ) : ℤ)))) =
        (∑ n : FundDom q, Vs (dropCoord t (fundDomToInt n)) *
          ∏ j : Fin d, rho q j (-((l j : ℕ) * ((n j : ℕ) : ℤ)))) +
        (∑ n : FundDom q, Vt (dropCoord s (fundDomToInt n)) *
          ∏ j : Fin d, rho q j (-((l j : ℕ) * ((n j : ℕ) : ℤ)))) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hsep (fundDomToInt n), add_mul],
      sum_dropCoord_mul_prod_rho_eq_zero t l hlt Vs,
      sum_dropCoord_mul_prod_rho_eq_zero s l hls Vt, add_zero, mul_zero]
  · intro hhat
    refine ⟨fun u ↦ ∑ l ∈ Finset.univ.filter (fun l : FundDom q ↦ (l t : ℕ) = 0),
        dftCoeff q V (fundDomToInt l) * ∏ j, rho q j (insertZeroCoord t u j * ((l j : ℕ) : ℤ)),
      fun u ↦ ∑ l ∈ Finset.univ.filter (fun l : FundDom q ↦ (l s : ℕ) = 0 ∧ (l t : ℕ) ≠ 0),
        dftCoeff q V (fundDomToInt l) * ∏ j, rho q j (insertZeroCoord s u j * ((l j : ℕ) : ℤ)),
      fun n ↦ ?_⟩
    dsimp only; rw [← fourier_inversion hq hV n]
    have hrep : ∀ (c : Fin d) (P : FundDom q → Prop) [DecidablePred P],
        (∀ l, P l → (l c : ℕ) = 0) →
        (∑ l ∈ Finset.univ.filter P, dftCoeff q V (fundDomToInt l) *
          ∏ j : Fin d, rho q j (insertZeroCoord c (dropCoord c n) j * ((l j : ℕ) : ℤ))) =
        ∑ l ∈ Finset.univ.filter P,
          dftCoeff q V (fundDomToInt l) * ∏ j, rho q j (n j * ((l j : ℕ) : ℤ)) :=
      fun c P _ hP ↦ Finset.sum_congr rfl fun l hl ↦ congrArg _ <|
        Finset.prod_congr rfl fun j _ ↦ by
          by_cases hj : j = c
          · subst hj; simp [hP l (Finset.mem_filter.mp hl).2]
          · rw [insertZeroCoord_dropCoord_ne n hj]
    rw [hrep t _ (fun _ h ↦ h), hrep s _ (fun _ h ↦ h.1),
      ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ ht hs ↦ hs.2 ht),
      ← zero_add (∑ l ∈ _ ∪ _, _), ← show (∑ l ∈ (Finset.univ \ (Finset.univ.filter
        (fun l : FundDom q ↦ (l t : ℕ) = 0) ∪ Finset.univ.filter
        (fun l : FundDom q ↦ (l s : ℕ) = 0 ∧ (l t : ℕ) ≠ 0))),
        dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ))) = 0 from
      Finset.sum_eq_zero fun l hl ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, not_or, not_and, not_not] at hl
        rw [hhat l (fun hls ↦ hl.1 (hl.2 hls)) hl.1, zero_mul],
      Finset.sum_sdiff (Finset.subset_univ _)]

/-- Lemma 2.1 (`\ref{stseparablefermi}`): characterization of `(s, t)`-separability via DFT. -/
theorem isPairSeparable_iff_dftCoeff_eq_zero (hq : ∀ j, 0 < q j)
    {V : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) {s t : Fin d} :
    IsPairSeparable s t V ↔
      ∀ l : FundDom q, (l s : ℕ) ≠ 0 → (l t : ℕ) ≠ 0 → dftCoeff q V (fundDomToInt l) = 0 :=
  isPairSeparable_iff_dftCoeff_eq_zero_of_ne hq hV

/-- Starting coordinate offset `∑_{j < m} b j` for block `m`. -/
def blockStart {r : ℕ} (b : Fin r → ℕ) (m : Fin r) : ℕ := ∑ j ∈ Finset.univ.filter (· < m), b j

lemma blockStart_def {r : ℕ} (b : Fin r → ℕ) (m : Fin r) :
    blockStart b m = ∑ j ∈ Finset.univ.filter (· < m), b j := by unfold blockStart; rfl

private lemma blockStart_add_le_sum {r : ℕ} (b : Fin r → ℕ) (m : Fin r) :
    blockStart b m + b m ≤ ∑ j : Fin r, b j := by
  rw [show blockStart b m + b m = ∑ j ∈ insert m (Finset.univ.filter (· < m)), b j by
    rw [Finset.sum_insert (by simp), blockStart_def, add_comm]]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma blockStart_add_le_blockStart {r : ℕ} (b : Fin r → ℕ) {m₁ m₂ : Fin r}
    (h : m₁ < m₂) : blockStart b m₁ + b m₁ ≤ blockStart b m₂ := by
  rw [show blockStart b m₁ + b m₁ = ∑ j ∈ insert m₁ (Finset.univ.filter (· < m₁)), b j by
    rw [Finset.sum_insert (by simp), blockStart_def, add_comm], blockStart_def]
  exact Finset.sum_le_sum_of_subset fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj <;> [exact h; exact hj.trans h]

/-- Coordinate in `Fin d` corresponding to the `k`-th entry of block `m`. -/
def blockIndex {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (m : Fin r) (k : Fin (b m)) : Fin d :=
  ⟨blockStart b m + k,
    lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (hb ▸ blockStart_add_le_sum b m)⟩

lemma blockIndex_apply {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (m : Fin r) (k : Fin (b m)) :
    (blockIndex hb m k : ℕ) = blockStart b m + k := by unfold blockIndex; rfl

lemma blockIndex_lt_of_lt {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (m : Fin r)
    {k₁ k₂ : Fin (b m)} (hk : k₁ < k₂) : blockIndex hb m k₁ < blockIndex hb m k₂ := by
  simp only [Fin.lt_def, blockIndex_apply]; omega

lemma blockIndex_lt_of_block_lt {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) {m₁ m₂ : Fin r}
    (hm : m₁ < m₂) (k₁ : Fin (b m₁)) (k₂ : Fin (b m₂)) :
    blockIndex hb m₁ k₁ < blockIndex hb m₂ k₂ := by
  simp only [Fin.lt_def, blockIndex_apply]
  have h1 : blockStart b m₁ + (k₁ : ℕ) < blockStart b m₁ + b m₁ := Nat.add_lt_add_left k₁.isLt _
  have h2 := blockStart_add_le_blockStart b hm; omega

lemma blockIndex_injective {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) :
    Function.Injective (fun p : (m : Fin r) × Fin (b m) ↦ blockIndex hb p.1 p.2) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact False.elim ((blockIndex_lt_of_block_lt hb hm k₁ k₂).ne h)
  · have hk : k₁ = k₂ := by
      ext; have := congrArg Fin.val h; simp only [blockIndex_apply] at this; omega
    subst hk; rfl
  · exact False.elim ((blockIndex_lt_of_block_lt hb hm k₂ k₁).ne h.symm)

private lemma blockIndex_eq_fst {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) {m₁ m₂ : Fin r}
    {k₁ : Fin (b m₁)} {k₂ : Fin (b m₂)} (h : blockIndex hb m₁ k₁ = blockIndex hb m₂ k₂) :
    m₁ = m₂ := congrArg Sigma.fst (@blockIndex_injective d r b hb ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h)

/-- Equivalence between sigma coordinates `(m, k)` across blocks and `Fin d`. -/
noncomputable def blockEquiv {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) :
    ((m : Fin r) × Fin (b m)) ≃ Fin d := Equiv.ofBijective (fun p ↦ blockIndex hb p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨blockIndex_injective hb, by simp [hb]⟩)

lemma blockIndex_surjective {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) :
    ∀ j : Fin d, ∃ (m : Fin r) (k : Fin (b m)), blockIndex hb m k = j := fun j ↦ by
  obtain ⟨⟨m, k⟩, hk⟩ := (blockEquiv hb).surjective j; exact ⟨m, k, hk⟩

/-- Slice of a `d`-tuple onto the `m`-th block of size `b m`. -/
def blockSlice {r : ℕ} {b : Fin r → ℕ} {α : Type*} (hb : ∑ m, b m = d) (m : Fin r)
    (n : Fin d → α) : Fin (b m) → α := fun k ↦ n (blockIndex hb m k)

lemma blockSlice_def {r : ℕ} {b : Fin r → ℕ} {α : Type*} (hb : ∑ m, b m = d) (m : Fin r)
    (n : Fin d → α) : blockSlice hb m n = fun k ↦ n (blockIndex hb m k) := by unfold blockSlice; rfl

@[simp] lemma blockSlice_apply {r : ℕ} {b : Fin r → ℕ} {α : Type*} (hb : ∑ m, b m = d) (m : Fin r)
    (n : Fin d → α) (k : Fin (b m)) : blockSlice hb m n k = n (blockIndex hb m k) := by
  unfold blockSlice; rfl

/-- Coordinate in `Fin d` indexing `(ñ_m, ñ_r)` of size `b m + b (r - 1)`. -/
def pairBlockIndex {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r) (m : Fin (r - 1))
    (k : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩)) : Fin d :=
  if h : (k : ℕ) < b ⟨m, by omega⟩ then blockIndex hb ⟨m, by omega⟩ ⟨k, h⟩
  else blockIndex hb ⟨r - 1, by omega⟩ ⟨k - b ⟨m, by omega⟩, by omega⟩

lemma pairBlockIndex_apply {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (m : Fin (r - 1)) (k : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩)) :
    pairBlockIndex hb hr m k =
      if h : (k : ℕ) < b ⟨m, by omega⟩ then blockIndex hb ⟨m, by omega⟩ ⟨k, h⟩
      else blockIndex hb ⟨r - 1, by omega⟩ ⟨k - b ⟨m, by omega⟩, by omega⟩ := by
  unfold pairBlockIndex; rfl

/-- Slice of a `d`-tuple onto `(ñ_m, ñ_r)`. -/
def pairBlockSlice {r : ℕ} {b : Fin r → ℕ} {α : Type*} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (m : Fin (r - 1)) (n : Fin d → α) : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → α :=
  fun k ↦ n (pairBlockIndex hb hr m k)

lemma pairBlockSlice_def {r : ℕ} {b : Fin r → ℕ} {α : Type*} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (m : Fin (r - 1)) (n : Fin d → α) :
    pairBlockSlice hb hr m n = fun k ↦ n (pairBlockIndex hb hr m k) := by unfold pairBlockSlice; rfl

@[simp] lemma pairBlockSlice_apply {r : ℕ} {b : Fin r → ℕ} {α : Type*} (hb : ∑ m, b m = d)
    (hr : 2 ≤ r) (m : Fin (r - 1)) (n : Fin d → α)
    (k : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩)) :
    pairBlockSlice hb hr m n k = n (pairBlockIndex hb hr m k) := by unfold pairBlockSlice; rfl

/-- `(d₁, ..., dᵣ)`-separability: `V n = ∑ m, V_m(ñ_m)`. -/
def IsBlockSeparable {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (V : (Fin d → ℤ) → ℂ) : Prop :=
  ∃ Vblk : ∀ m : Fin r, (Fin (b m) → ℤ) → ℂ,
    ∀ n : Fin d → ℤ, V n = ∑ m : Fin r, Vblk m (blockSlice hb m n)

lemma isBlockSeparable_def {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (V : (Fin d → ℤ) → ℂ) :
    IsBlockSeparable hb V ↔ ∃ Vblk : ∀ m : Fin r, (Fin (b m) → ℤ) → ℂ,
      ∀ n : Fin d → ℤ, V n = ∑ m : Fin r, Vblk m (blockSlice hb m n) := Iff.rfl

/-- Definition `defstseptilde`: `(d₁, ..., d_{r-1}) ⊕ dᵣ`-separability. -/
def IsWeakBlockSeparable {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (V : (Fin d → ℤ) → ℂ) : Prop :=
  ∃ Vblk : ∀ m : Fin (r - 1), (Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) → ℂ,
    ∀ n : Fin d → ℤ, V n = ∑ m : Fin (r - 1), Vblk m (pairBlockSlice hb hr m n)

lemma isWeakBlockSeparable_def {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (V : (Fin d → ℤ) → ℂ) : IsWeakBlockSeparable hb hr V ↔
      ∃ Vblk : ∀ m : Fin (r - 1), (Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) → ℂ,
        ∀ n : Fin d → ℤ, V n = ∑ m : Fin (r - 1), Vblk m (pairBlockSlice hb hr m n) := Iff.rfl

private def liftPairBlockAux {r : ℕ} {b : Fin r → ℕ} (hr : 2 ≤ r) (m : Fin (r - 1))
    (u : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) (p : (mi : Fin r) × Fin (b mi)) : ℤ :=
  if hp1 : p.1 = ⟨m, by omega⟩ then u ⟨p.2, by rw [← hp1]; exact Nat.lt_add_right _ p.2.isLt⟩
  else if hp2 : p.1 = ⟨r - 1, by omega⟩ then
    u ⟨b ⟨m, by omega⟩ + p.2, by rw [← hp2]; exact Nat.add_lt_add_left p.2.isLt _⟩
  else 0

private noncomputable def liftPairBlock {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (m : Fin (r - 1)) (u : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) : Fin d → ℤ :=
  fun j ↦ liftPairBlockAux hr m u ((blockEquiv hb).symm j)

private lemma liftPairBlock_pairBlockSlice_eq {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (hr : 2 ≤ r) (m : Fin (r - 1)) (n : Fin d → ℤ) {mi : Fin r} (ki : Fin (b mi))
    (hmi : mi = ⟨m, by omega⟩ ∨ mi = ⟨r - 1, by omega⟩) :
    liftPairBlock hb hr m (pairBlockSlice hb hr m n) (blockIndex hb mi ki) =
      n (blockIndex hb mi ki) := by
  have heq : (blockEquiv hb).symm (blockIndex hb mi ki) = ⟨mi, ki⟩ :=
    (blockEquiv hb).symm_apply_apply ⟨mi, ki⟩
  unfold liftPairBlock; rw [heq]; unfold liftPairBlockAux
  rcases hmi with h1 | h2
  · have hlt : (ki : ℕ) < b ⟨m, by omega⟩ := h1 ▸ ki.isLt
    simp only [h1, ↓reduceDIte, pairBlockSlice_apply, pairBlockIndex_apply, hlt]; cases h1; rfl
  · have hmne : (⟨r - 1, by omega⟩ : Fin r) ≠ ⟨m, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hge : ¬ (b ⟨m, by omega⟩ + (ki : ℕ) < b ⟨m, by omega⟩) := by omega
    simp only [h2, hmne, ↓reduceDIte, pairBlockSlice_apply, pairBlockIndex_apply, hge]; cases h2
    congr 2; ext; exact Nat.add_sub_cancel_left _ _

private lemma pairBlockIndex_ne_of_block_ne {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (hr : 2 ≤ r) {j : Fin (r - 1)} {mi : Fin r} (h1 : mi ≠ ⟨j, by omega⟩)
    (h2 : mi ≠ ⟨r - 1, by omega⟩) (ki : Fin (b mi))
    (k : Fin (b ⟨j, by omega⟩ + b ⟨r - 1, by omega⟩)) :
    pairBlockIndex hb hr j k ≠ blockIndex hb mi ki := by
  intro heq; simp only [pairBlockIndex_apply] at heq
  split_ifs at heq with hk
  · exact h1 (blockIndex_eq_fst hb heq).symm
  · exact h2 (blockIndex_eq_fst hb heq).symm

/-- Theorem 2.1 (`\ref{theoremoplussp}`): `(d₁, ..., d_{r-1}) ⊕ dᵣ`-separability holds iff
`V` is `(s, t)`-separable for all coordinate pairs `(s, t)` from distinct blocks `i < m ≤ r - 1`. -/
theorem isWeakBlockSeparable_iff_pairwise_isPairSeparable (hq : ∀ j, 0 < q j)
    {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r) {V : (Fin d → ℤ) → ℂ}
    (hV : IsLatticePeriodic q V) :
    IsWeakBlockSeparable hb hr V ↔
      ∀ (i m : Fin (r - 1)), i < m →
        ∀ (ks : Fin (b ⟨i, by omega⟩)) (kt : Fin (b ⟨m, by omega⟩)),
          IsPairSeparable (blockIndex hb ⟨i, by omega⟩ ks)
            (blockIndex hb ⟨m, by omega⟩ kt) V := by classical
  constructor
  · rintro ⟨Vblk, hVblk⟩ i m _ ks kt
    let s := blockIndex hb ⟨i, by omega⟩ ks; let t := blockIndex hb ⟨m, by omega⟩ kt
    refine ⟨fun u ↦ ∑ j ∈ Finset.univ.erase m,
        Vblk j (pairBlockSlice hb hr j (insertZeroCoord t u)),
      fun u ↦ Vblk m (pairBlockSlice hb hr m (insertZeroCoord s u)), fun n ↦ ?_⟩
    rw [hVblk n, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ m)]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ congrArg (Vblk j) <| funext fun k ↦ ?_
      have hjm : j ≠ m := Finset.ne_of_mem_erase hj
      exact (insertZeroCoord_dropCoord_ne n <| pairBlockIndex_ne_of_block_ne hb hr
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) kt k).symm
    · exact congrArg (Vblk m) <| funext fun k ↦ (insertZeroCoord_dropCoord_ne n <|
        pairBlockIndex_ne_of_block_ne hb hr
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) ks k).symm
  · intro hpair
    have hcoeff : ∀ (l : FundDom q) (i m : Fin (r - 1)), i ≠ m →
        (∃ ks : Fin (b ⟨i, by omega⟩), (l (blockIndex hb ⟨i, by omega⟩ ks) : ℕ) ≠ 0) →
        (∃ kt : Fin (b ⟨m, by omega⟩), (l (blockIndex hb ⟨m, by omega⟩ kt) : ℕ) ≠ 0) →
        dftCoeff q V (fundDomToInt l) = 0 := by
      intro l i m him ⟨ks, hks⟩ ⟨kt, hkt⟩
      rcases lt_or_gt_of_ne him with hlt | hgt
      · exact (isPairSeparable_iff_dftCoeff_eq_zero hq hV).mp
          (hpair i m hlt ks kt) l hks hkt
      · exact (isPairSeparable_iff_dftCoeff_eq_zero hq hV).mp
          (hpair m i hgt kt ks) l hkt hks
    let blockZero (m : Fin (r - 1)) (l : FundDom q) : Prop :=
      ∀ k : Fin (b ⟨m, by omega⟩), (l (blockIndex hb ⟨m, by omega⟩ k) : ℕ) = 0
    let Vblk : ∀ m : Fin (r - 1), (Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) → ℂ :=
      fun m u ↦ (∑ l ∈ Finset.univ.filter
          (fun l : FundDom q ↦ ∀ i : Fin (r - 1), i ≠ m → blockZero i l),
          dftCoeff q V (fundDomToInt l) *
            ∏ j : Fin d, rho q j (liftPairBlock hb hr m u j * ((l j : ℕ) : ℤ))) -
        if m = ⟨0, by omega⟩ then ((r - 2 : ℕ) : ℂ) *
          ∑ l ∈ Finset.univ.filter (fun l : FundDom q ↦ ∀ i : Fin (r - 1), blockZero i l),
            dftCoeff q V (fundDomToInt l) *
              ∏ j : Fin d, rho q j (liftPairBlock hb hr m u j * ((l j : ℕ) : ℤ)) else 0
    refine ⟨Vblk, fun n ↦ ?_⟩; rw [← fourier_inversion hq hV n]
    have hreplace : ∀ (m : Fin (r - 1)) (l : FundDom q),
        (∀ i : Fin (r - 1), i ≠ m → blockZero i l) →
        (∏ j : Fin d, rho q j (liftPairBlock hb hr m (pairBlockSlice hb hr m n) j *
          ((l j : ℕ) : ℤ))) = ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ)) := by
      intro m l hl; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hlj : (l j : ℕ) = 0
      · simp [hlj]
      · obtain ⟨mi, ki, rfl⟩ := blockIndex_surjective hb j
        have hmi : mi = ⟨m, by omega⟩ ∨ mi = ⟨r - 1, by omega⟩ := by
          by_contra hnot; push Not at hnot
          have hlt : (mi : ℕ) < r - 1 := by
            have := mi.isLt; have hne : (mi : ℕ) ≠ r - 1 := fun e ↦ hnot.2 (Fin.ext e); omega
          exact hlj (hl ⟨mi, hlt⟩ (fun h ↦ hnot.1 (Fin.ext (congrArg (@Fin.val (r - 1)) h))) ki)
        rw [liftPairBlock_pairBlockSlice_eq hb hr m n ki hmi]
    simp_rw [show ∀ m : Fin (r - 1), Vblk m (pairBlockSlice hb hr m n) =
        (∑ l : FundDom q, if ∀ i : Fin (r - 1), i ≠ m → blockZero i l then
          dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ)) else 0) -
        if m = ⟨0, by omega⟩ then ((r - 2 : ℕ) : ℂ) * ∑ l : FundDom q,
          if ∀ i : Fin (r - 1), blockZero i l then
            dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ)) else 0
        else 0 from fun m ↦ by
      simp only [Vblk, Finset.sum_filter]; congr 1
      · exact Finset.sum_congr rfl fun l _ ↦ by split_ifs with h <;> [rw [hreplace m l h]; rfl]
      · split_ifs with hm
        · exact congrArg _ <| Finset.sum_congr rfl fun l _ ↦ by
            split_ifs with h <;> [rw [hreplace m l (fun i _ ↦ h i)]; rfl]
        · rfl]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, by omega⟩ : Fin (r - 1))]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; rw [Finset.sum_comm,
      show (∑ l : FundDom q, ((r - 2 : ℕ) : ℂ) * if ∀ i : Fin (r - 1), blockZero i l then
            dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ)) else 0) =
          ∑ l : FundDom q, if ∀ i : Fin (r - 1), blockZero i l then ((r - 2 : ℕ) : ℂ) *
            (dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ))) else 0 by
        exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let term := dftCoeff q V (fundDomToInt l) * ∏ j : Fin d, rho q j (n j * ((l j : ℕ) : ℤ))
    by_cases hall : ∀ i : Fin (r - 1), blockZero i l
    · simp only [hall, implies_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcard : ((r - 1 : ℕ) : ℂ) - ((r - 2 : ℕ) : ℂ) = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hr]; push_cast; ring
      change term = ((r - 1 : ℕ) : ℂ) * term - ((r - 2 : ℕ) : ℂ) * term
      linear_combination -hcard * term
    · push Not at hall; obtain ⟨m₀, hm₀⟩ := hall
      have hne0 : ∃ k : Fin (b ⟨m₀, by omega⟩),
          (l (blockIndex hb ⟨m₀, by omega⟩ k) : ℕ) ≠ 0 := by simpa [blockZero] using hm₀
      by_cases hother : ∃ i : Fin (r - 1), i ≠ m₀ ∧ ¬ blockZero i l
      · obtain ⟨i₀, hi₀, hni₀⟩ := hother
        simp [hcoeff l i₀ m₀ hi₀ (by simpa [blockZero] using hni₀) hne0]
      · push Not at hother
        have huniq : ∀ m : Fin (r - 1), (∀ i : Fin (r - 1), i ≠ m → blockZero i l) ↔ m = m₀ :=
          fun m ↦ ⟨fun hm ↦ by by_contra hmm; exact hm₀ (hm m₀ (Ne.symm hmm)),
            fun hm i hi ↦ by subst hm; exact hother i hi⟩
        simp only [huniq, show ¬ ∀ i : Fin (r - 1), blockZero i l from fun h ↦ hm₀ (h m₀),
          ↓reduceIte, sub_zero, Finset.sum_ite_eq', Finset.mem_univ]

/-- Theorem 2.2 (`\ref{d1d2drnewsepafermith}`): `(d₁, ..., dᵣ)`-separability holds iff
`V` is `(s, t)`-separable for all coordinate pairs `(s, t)` from distinct blocks `i < m ≤ r`. -/
theorem isBlockSeparable_iff_pairwise_isPairSeparable (hq : ∀ j, 0 < q j)
    {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r) {V : (Fin d → ℤ) → ℂ}
    (hV : IsLatticePeriodic q V) :
    IsBlockSeparable hb V ↔
      ∀ (i m : Fin r), i < m →
        ∀ (ks : Fin (b i)) (kt : Fin (b m)),
          IsPairSeparable (blockIndex hb i ks) (blockIndex hb m kt) V := by
  let b' : Fin (r + 1) → ℕ := fun m ↦ if h : (m : ℕ) < r then b ⟨m, h⟩ else 0
  have hb'_eq : ∀ (m : ℕ) (hm : m < r), b' ⟨m, by omega⟩ = b ⟨m, hm⟩ := fun m hm ↦ by simp [b', hm]
  have hb'_last : b' ⟨r + 1 - 1, by omega⟩ = 0 := by simp [b']
  have hb' : ∑ m : Fin (r + 1), b' m = d := by
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ ↦ show b' i.castSucc = b i by
      simp [b', i.isLt]), show b' (Fin.last r) = 0 by simp [b'], add_zero, hb]
  have hr' : 2 ≤ r + 1 := by omega
  have hstart : ∀ (m : ℕ) (hm : m < r), blockStart b' ⟨m, by omega⟩ = blockStart b ⟨m, hm⟩ := by
    intro m hm; simp only [blockStart_def, Finset.sum_filter, Fin.sum_univ_castSucc, Fin.lt_def,
      Fin.val_castSucc, Fin.val_last, show ¬ (r < m) by omega, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [simp [b', j.isLt]; rfl]
  have hcast_eq : ∀ (m : ℕ) (hm : m < r) (k : Fin (b ⟨m, hm⟩)),
      blockIndex hb' ⟨m, by omega⟩ (k.cast (hb'_eq m hm).symm) = blockIndex hb ⟨m, hm⟩ k :=
    fun m hm _ ↦ Fin.ext (by rw [blockIndex_apply, blockIndex_apply, hstart m hm]; rfl)
  have hweak : IsWeakBlockSeparable hb' hr' V ↔ IsBlockSeparable hb V := by
    refine ⟨fun ⟨Vblk, hVblk⟩ ↦ ⟨fun m u ↦ Vblk ⟨m, by omega⟩ (fun k ↦ u ⟨k.1, by
        linarith [hb'_eq m m.isLt, hb'_last, k.isLt]⟩), fun n ↦ ?_⟩,
      fun ⟨Vblk, hVblk⟩ ↦ ⟨fun m u ↦ Vblk ⟨m, by omega⟩ (fun k ↦ u ⟨k.1, by
        linarith [hb'_eq m m.isLt, hb'_last, k.isLt]⟩), fun n ↦ ?_⟩⟩
    all_goals
      rw [hVblk n]
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (Vblk ⟨m, by omega⟩) <| funext fun k ↦ ?_
      have hk : (k : ℕ) < b' ⟨m, by omega⟩ := by linarith [hb'_eq m m.isLt, hb'_last, k.isLt]
      simp only [pairBlockSlice_apply, pairBlockIndex_apply, hk, ↓reduceDIte, blockSlice_apply]
      congr 1; ext; rw [blockIndex_apply, blockIndex_apply, hstart m m.isLt]
      first | done | refine congrArg₂ (· + ·) (congrArg (blockStart b) (Fin.ext rfl)) rfl
  rw [← hweak, isWeakBlockSeparable_iff_pairwise_isPairSeparable hq hb' hr' hV]
  refine ⟨fun h i m him ks kt ↦ ?_, fun h i m him ks kt ↦ ?_⟩
  · have h0 := h ⟨i, by omega⟩ ⟨m, by omega⟩ him
      (ks.cast (hb'_eq i i.isLt).symm) (kt.cast (hb'_eq m m.isLt).symm)
    rwa [hcast_eq i i.isLt ks, hcast_eq m m.isLt kt] at h0
  · have h0 := h ⟨i, by omega⟩ ⟨m, by omega⟩ him
      (ks.cast (hb'_eq i (by omega))) (kt.cast (hb'_eq m (by omega)))
    rwa [← hcast_eq i (by omega) _, ← hcast_eq m (by omega) _] at h0

/-! ### 4. Floquet-Bloch Matrix, Lemma 3.1 (`lemunitary`), and Isospectrality -/

/-- Forward unit-step shift modulo `q` in coordinate `j`. -/
def fundDomShiftFwd (hq : ∀ j, 0 < q j) (j : Fin d) (n : FundDom q) : FundDom q :=
  fun i ↦ if h : i = j then Fin.cast (congrArg q h.symm)
    ⟨((n j : ℕ) + 1) % q j, Nat.mod_lt _ (hq j)⟩ else n i

/-- Backward unit-step shift modulo `q` in coordinate `j`. -/
def fundDomShiftBwd (hq : ∀ j, 0 < q j) (j : Fin d) (n : FundDom q) : FundDom q :=
  fun i ↦ if h : i = j then Fin.cast (congrArg q h.symm)
    ⟨((n j : ℕ) + q j - 1) % q j, Nat.mod_lt _ (hq j)⟩ else n i

lemma fundDomShiftFwd_apply_self (hq : ∀ j, 0 < q j) (j : Fin d) (n : FundDom q) :
    (fundDomShiftFwd hq j n j : ℕ) = ((n j : ℕ) + 1) % q j := by unfold fundDomShiftFwd; simp

lemma fundDomShiftFwd_apply_ne (hq : ∀ j, 0 < q j) {i j : Fin d} (hij : i ≠ j)
    (n : FundDom q) : fundDomShiftFwd hq j n i = n i := by unfold fundDomShiftFwd; simp [hij]

lemma fundDomShiftBwd_apply_self (hq : ∀ j, 0 < q j) (j : Fin d) (n : FundDom q) :
    (fundDomShiftBwd hq j n j : ℕ) = ((n j : ℕ) + q j - 1) % q j := by unfold fundDomShiftBwd; simp

lemma fundDomShiftBwd_apply_ne (hq : ∀ j, 0 < q j) {i j : Fin d} (hij : i ≠ j)
    (n : FundDom q) : fundDomShiftBwd hq j n i = n i := by unfold fundDomShiftBwd; simp [hij]

/-- The `Q × Q` Floquet-Bloch matrix `D_V(z)` on `FundDom q`. -/
noncomputable def floquetMatrix (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) : Matrix (FundDom q) (FundDom q) ℂ :=
  Matrix.of fun n n' ↦ (if n = n' then V (fundDomToInt n) else 0) + ∑ j : Fin d,
    ((if n' = fundDomShiftFwd hq j n then if (n j : ℕ) + 1 = q j then z j else 1 else 0) +
     (if n' = fundDomShiftBwd hq j n then if (n j : ℕ) = 0 then (z j)⁻¹ else 1 else 0))

lemma floquetMatrix_apply (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (n n' : FundDom q) :
    floquetMatrix hq V z n n' = (if n = n' then V (fundDomToInt n) else 0) + ∑ j : Fin d,
      ((if n' = fundDomShiftFwd hq j n then if (n j : ℕ) + 1 = q j then z j else 1 else 0) +
       (if n' = fundDomShiftBwd hq j n then if (n j : ℕ) = 0 then (z j)⁻¹ else 1 else 0)) := by
  unfold floquetMatrix; rfl

/-- Quasiperiodic lift of `v : FundDom q → ℂ` satisfying `u(m + q_j e_j) = z_j u(m)`. -/
noncomputable def quasiperiodicLift (hq : ∀ j, 0 < q j) (z : Fin d → ℂ)
    (v : FundDom q → ℂ) (m : Fin d → ℤ) : ℂ :=
  v (intToFundDom hq m) * ∏ j : Fin d, z j ^ (m j / (q j : ℤ))

lemma quasiperiodicLift_apply (hq : ∀ j, 0 < q j) (z : Fin d → ℂ) (v : FundDom q → ℂ)
    (m : Fin d → ℤ) : quasiperiodicLift hq z v m =
      v (intToFundDom hq m) * ∏ j : Fin d, z j ^ (m j / (q j : ℤ)) := by
  unfold quasiperiodicLift; rfl

@[simp] lemma quasiperiodicLift_fundDom (hq : ∀ j, 0 < q j) (z : Fin d → ℂ)
    (v : FundDom q → ℂ) (n : FundDom q) : quasiperiodicLift hq z v (fundDomToInt n) = v n := by
  simp only [quasiperiodicLift_apply, intToFundDom_fundDomToInt, fundDomToInt_apply]
  have hdiv : ∀ j : Fin d, ((n j : ℕ) : ℤ) / (q j : ℤ) = 0 := fun j ↦
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (n j).isLt)
  simp [hdiv]

lemma quasiperiodicLift_periodic_mul (hq : ∀ j, 0 < q j) {z : Fin d → ℂ}
    (hz : ∀ j, z j ≠ 0) (v : FundDom q → ℂ) (m : Fin d → ℤ) (i : Fin d) :
    quasiperiodicLift hq z v (m + Pi.single i (q i : ℤ)) = z i * quasiperiodicLift hq z v m := by
  simp only [quasiperiodicLift_apply]
  have hind : intToFundDom hq (m + Pi.single i (q i : ℤ)) = intToFundDom hq m := by
    ext j; simp only [intToFundDom_apply, Pi.add_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hind, ← mul_left_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
  have hq0 : (q i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hq i).ne'
  have heq : (m + (Pi.single i (q i : ℤ) : Fin d → ℤ)) i / (q i : ℤ) = m i / (q i : ℤ) + 1 := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [Int.add_ediv_of_dvd_right (dvd_refl (q i : ℤ)), Int.ediv_self hq0]
  rw [heq, zpow_add₀ (hz i), zpow_one, mul_comm _ (z i), mul_assoc]
  exact congrArg (z i * ·) <| congrArg _ <| Finset.prod_congr rfl fun j hj ↦ by
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]

private lemma prod_zpow_shift_eq (z : Fin d → ℂ) (n : FundDom q) (j : Fin d) (delta : ℤ) :
    (∏ i : Fin d, z i ^ ((fundDomToInt n i + if i = j then delta else 0) / (q i : ℤ))) =
      z j ^ ((((n j : ℕ) : ℤ) + delta) / (q j : ℤ)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Finset.prod_eq_one
    (fun i hi ↦ by
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, add_zero, fundDomToInt_apply]
      rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (n i).isLt),
        zpow_zero]), mul_one]; simp [fundDomToInt_apply]

private lemma intToFundDom_add_single (hq : ∀ j, 0 < q j) (n : FundDom q) (j : Fin d) :
    intToFundDom hq (fundDomToInt n + Pi.single j 1) = fundDomShiftFwd hq j n := by
  ext i; by_cases hi : i = j
  · subst hi; simp only [intToFundDom_apply, Pi.add_apply, fundDomToInt_apply,
      Pi.single_eq_same, fundDomShiftFwd_apply_self]
    rw [show ((n i : ℕ) : ℤ) + 1 = (((n i : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl,
      ← Int.natCast_emod, Int.toNat_natCast]
  · simp only [intToFundDom_apply, Pi.add_apply, fundDomToInt_apply, Pi.single_eq_of_ne hi,
      add_zero, fundDomShiftFwd_apply_ne hq hi]
    rw [show ((n i : ℕ) : ℤ) % (q i : ℤ) = ((n i : ℕ) : ℤ) from
      by exact_mod_cast Nat.mod_eq_of_lt (n i).isLt, Int.toNat_natCast]

private lemma intToFundDom_sub_single (hq : ∀ j, 0 < q j) (n : FundDom q) (j : Fin d) :
    intToFundDom hq (fundDomToInt n - Pi.single j 1) = fundDomShiftBwd hq j n := by
  ext i; by_cases hi : i = j
  · subst hi; simp only [intToFundDom_apply, Pi.sub_apply, fundDomToInt_apply,
      Pi.single_eq_same, fundDomShiftBwd_apply_self]; have hlt := (n i).isLt
    rw [show (((n i : ℕ) : ℤ) - 1) % (q i : ℤ) = ((((n i : ℕ) + q i - 1) % q i : ℕ) : ℤ) by
      rw [show ((n i : ℕ) : ℤ) - 1 = (((n i : ℕ) + q i - 1 : ℕ) : ℤ) + (-1) * (q i : ℤ)
        by omega, Int.add_mul_emod_self_right, ← Int.natCast_emod], Int.toNat_natCast]
  · simp only [intToFundDom_apply, Pi.sub_apply, fundDomToInt_apply, Pi.single_eq_of_ne hi,
      sub_zero, fundDomShiftBwd_apply_ne hq hi]
    rw [show ((n i : ℕ) : ℤ) % (q i : ℤ) = ((n i : ℕ) : ℤ) from
      by exact_mod_cast Nat.mod_eq_of_lt (n i).isLt, Int.toNat_natCast]

/-- Exact equivalence of `floquetMatrix hq V z *ᵥ v` with `(Δ + V)(quasiperiodicLift hq z v)`. -/
theorem floquetMatrix_mulVec_eq (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (v : FundDom q → ℂ) (n : FundDom q) :
    (floquetMatrix hq V z *ᵥ v) n =
      (∑ j : Fin d, (quasiperiodicLift hq z v (fundDomToInt n + Pi.single j 1) +
        quasiperiodicLift hq z v (fundDomToInt n - Pi.single j 1))) +
        V (fundDomToInt n) * quasiperiodicLift hq z v (fundDomToInt n) := by
  simp only [Matrix.mulVec, dotProduct, floquetMatrix_apply, add_mul, Finset.sum_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    quasiperiodicLift_fundDom]
  rw [add_comm (V (fundDomToInt n) * v n)]; refine congrArg (· + _) ?_
  refine congrArg₂ (HAdd.hAdd (α := ℂ))
    (Finset.sum_comm.trans (Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_))
    (Finset.sum_comm.trans (Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_))
  · rw [Finset.sum_ite_eq' (Finset.univ : Finset (FundDom q))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hp1 :
        (∏ i : Fin d, z i ^ ((fundDomToInt n + (Pi.single j (1 : ℤ) : Fin d → ℤ)) i / (q i : ℤ))) =
          z j ^ ((((n j : ℕ) : ℤ) + 1) / (q j : ℤ)) := by
      refine (congrArg (fun h : Fin d → ℤ ↦ ∏ i : Fin d, z i ^ h i) ?_).trans
        (prod_zpow_shift_eq (q := q) z n j (1 : ℤ))
      ext i; simp [Pi.add_apply, Pi.single_apply]
    have := hq j
    rw [quasiperiodicLift_apply, intToFundDom_add_single, hp1]; split_ifs with hq1
    · rw [show (((n j : ℕ) : ℤ) + 1) / (q j : ℤ) = 1 by
        rw [show ((n j : ℕ) : ℤ) + 1 = (q j : ℤ) by omega,
          Int.ediv_self (Int.natCast_ne_zero.mpr (hq j).ne')], zpow_one, mul_comm]
    · have hlt : (((n j : ℕ) : ℤ) + 1) < (q j : ℤ) := by have := (n j).isLt; omega
      rw [Int.ediv_eq_zero_of_lt (by omega) hlt, zpow_zero, one_mul, mul_one]
  · rw [Finset.sum_ite_eq' (Finset.univ : Finset (FundDom q))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hp2 :
        (∏ i : Fin d, z i ^ ((fundDomToInt n - (Pi.single j (1 : ℤ) : Fin d → ℤ)) i / (q i : ℤ))) =
          z j ^ ((((n j : ℕ) : ℤ) + (-1)) / (q j : ℤ)) := by
      refine (congrArg (fun h : Fin d → ℤ ↦ ∏ i : Fin d, z i ^ h i) ?_).trans
        (prod_zpow_shift_eq (q := q) z n j (-1 : ℤ))
      ext i; simp only [Pi.sub_apply, fundDomToInt_apply, Pi.single_apply]; split_ifs <;> rfl
    have := hq j
    rw [quasiperiodicLift_apply, intToFundDom_sub_single, hp2]; split_ifs with hn0
    · rw [show (((n j : ℕ) : ℤ) + (-1)) / (q j : ℤ) = -1 by
        rw [hn0, Nat.cast_zero, zero_add]
        nth_rw 1 [show (-1 : ℤ) = ((q j : ℤ) - 1) + (q j : ℤ) * (-1) by ring]
        rw [Int.add_mul_ediv_left ((q j : ℤ) - 1) (-1) (Int.natCast_ne_zero.mpr (hq j).ne'),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add], _root_.zpow_neg_one, mul_comm]
    · have hlt : ((n j : ℕ) : ℤ) + (-1) < (q j : ℤ) := by have := (n j).isLt; omega
      rw [Int.ediv_eq_zero_of_lt (by omega) hlt, zpow_zero, one_mul, mul_one]

/-- Display check in dimension `d = 1` with `q 0 ≥ 3`: cyclic tridiagonal Floquet matrix. -/
theorem floquetMatrix_dim_one_apply {q : Fin 1 → ℕ} (hq : ∀ j, 0 < q j) (hq3 : 3 ≤ q 0)
    (V : (Fin 1 → ℤ) → ℂ) (z : Fin 1 → ℂ) (n n' : FundDom q) :
    floquetMatrix hq V z n n' =
      if n = n' then V (fundDomToInt n)
      else if (n' 0 : ℕ) = (n 0 : ℕ) + 1 then 1
      else if (n 0 : ℕ) = (n' 0 : ℕ) + 1 then 1
      else if (n 0 : ℕ) = 0 ∧ (n' 0 : ℕ) = q 0 - 1 then (z 0)⁻¹
      else if (n 0 : ℕ) = q 0 - 1 ∧ (n' 0 : ℕ) = 0 then z 0
      else 0 := by
  rw [floquetMatrix_apply, Fin.sum_univ_one]
  have h0 : ∀ a b : FundDom q, a = b ↔ (a 0 : ℕ) = (b 0 : ℕ) := fun a b ↦
    ⟨fun h ↦ by rw [h], fun h ↦ by ext j; rw [Fin.fin_one_eq_zero j]; exact h⟩
  simp only [h0, fundDomShiftFwd_apply_self, fundDomShiftBwd_apply_self]
  have hn := (n 0).isLt; have hn' := (n' 0).isLt
  rw [show ((n 0 : ℕ) + 1) % q 0 = if (n 0 : ℕ) + 1 = q 0 then 0 else (n 0 : ℕ) + 1 by
      split_ifs with h <;> [rw [h, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)],
    show ((n 0 : ℕ) + q 0 - 1) % q 0 = if (n 0 : ℕ) = 0 then q 0 - 1 else (n 0 : ℕ) - 1 by
      split_ifs with h
      · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show (n 0 : ℕ) + q 0 - 1 = ((n 0 : ℕ) - 1) + q 0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Characteristic polynomial `P_V(z, λ) = det(D_V(z) - λ I)`. -/
noncomputable def blochCharPoly (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (lam : ℂ) : ℂ :=
  (floquetMatrix hq V z - lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det

lemma blochCharPoly_def (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) (lam : ℂ) :
    blochCharPoly hq V z lam =
      (floquetMatrix hq V z - lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  unfold blochCharPoly; rfl

/-- Floquet characteristic polynomial `P_V(k, λ) = P_V(exp(2π i k), λ)`. -/
noncomputable def floquetCharPoly (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℂ) (lam : ℂ) : ℂ :=
  blochCharPoly hq V (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * k j)) lam

lemma floquetCharPoly_def (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) (k : Fin d → ℂ) (lam : ℂ) :
    floquetCharPoly hq V k lam =
      blochCharPoly hq V (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * k j)) lam := by
  unfold floquetCharPoly; rfl

/-- Rescaled Floquet matrix `D̃_V(z) = D_V(z_1^{q_1}, ..., z_d^{q_d})`. -/
noncomputable def rescaledFloquetMatrix (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) : Matrix (FundDom q) (FundDom q) ℂ := floquetMatrix hq V (fun j ↦ z j ^ q j)

lemma rescaledFloquetMatrix_def (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) :
    rescaledFloquetMatrix hq V z = floquetMatrix hq V (fun j ↦ z j ^ q j) := by
  unfold rescaledFloquetMatrix; rfl

/-- Rescaled Bloch polynomial `P̃_V(z, λ) = det(D̃_V(z) - λ I)`. -/
noncomputable def rescaledBlochCharPoly (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (lam : ℂ) : ℂ :=
  (rescaledFloquetMatrix hq V z - lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det

lemma rescaledBlochCharPoly_def (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ)
    (lam : ℂ) : rescaledBlochCharPoly hq V z lam =
      (rescaledFloquetMatrix hq V z - lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  unfold rescaledBlochCharPoly; rfl

lemma rescaledBlochCharPoly_eq_blochCharPoly (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ)
    (z : Fin d → ℂ) (lam : ℂ) :
    rescaledBlochCharPoly hq V z lam = blochCharPoly hq V (fun j ↦ z j ^ q j) lam := by
  rw [rescaledBlochCharPoly_def, blochCharPoly_def, rescaledFloquetMatrix_def]

/-- Diagonal Laplacian matrix `A_z` with entries `∑_j (ρ^j_{n_j} z_j + (ρ^j_{n_j} z_j)⁻¹)`. -/
noncomputable def diagLaplacianMatrix (q : Fin d → ℕ) (z : Fin d → ℂ) :
    Matrix (FundDom q) (FundDom q) ℂ :=
  Matrix.diagonal fun n ↦ ∑ j : Fin d, (rho q j (n j : ℕ) * z j + (rho q j (n j : ℕ) * z j)⁻¹)

lemma diagLaplacianMatrix_apply (q : Fin d → ℕ) (z : Fin d → ℂ) (n n' : FundDom q) :
    diagLaplacianMatrix q z n n' =
      if n = n' then ∑ j : Fin d, (rho q j (n j : ℕ) * z j + (rho q j (n j : ℕ) * z j)⁻¹)
      else 0 := by unfold diagLaplacianMatrix; simp [Matrix.diagonal_apply]

/-- Fourier potential matrix `B_V(n; n') = V̂(n - n')`. -/
noncomputable def fourierPotentialMatrix (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) :
    Matrix (FundDom q) (FundDom q) ℂ :=
  Matrix.of fun n n' ↦ dftCoeff q V (fundDomToInt n - fundDomToInt n')

lemma fourierPotentialMatrix_apply (q : Fin d → ℕ) (V : (Fin d → ℤ) → ℂ) (n n' : FundDom q) :
    fourierPotentialMatrix q V n n' = dftCoeff q V (fundDomToInt n - fundDomToInt n') := by
  unfold fourierPotentialMatrix; rfl

/-- Discrete Floquet transform matrix `P_z(n, m) = Q^{-1/2} ∏_j (ρ^j_{m_j} z_j)^{n_j}`. -/
noncomputable def floquetTransformMatrix (q : Fin d → ℕ) (z : Fin d → ℂ) :
    Matrix (FundDom q) (FundDom q) ℂ := Matrix.of fun n m ↦
    ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ * ∏ j : Fin d, (rho q j (m j : ℕ) * z j) ^ (n j : ℕ)

/-- Inverse Floquet transform matrix `P_z^{-1}(m, n) = Q^{-1/2} ∏_j (ρ^j_{m_j} z_j)^{-n_j}`. -/
noncomputable def floquetTransformMatrixInv (q : Fin d → ℕ) (z : Fin d → ℂ) :
    Matrix (FundDom q) (FundDom q) ℂ := Matrix.of fun m n ↦
    ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ * ∏ j : Fin d, (rho q j (m j : ℕ) * z j)⁻¹ ^ (n j : ℕ)

lemma floquetTransformMatrix_apply (q : Fin d → ℕ) (z : Fin d → ℂ) (n m : FundDom q) :
    floquetTransformMatrix q z n m = ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
      ∏ j : Fin d, (rho q j (m j : ℕ) * z j) ^ (n j : ℕ) := by unfold floquetTransformMatrix; rfl

lemma floquetTransformMatrixInv_apply (q : Fin d → ℕ) (z : Fin d → ℂ) (m n : FundDom q) :
    floquetTransformMatrixInv q z m n = ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
      ∏ j : Fin d, (rho q j (m j : ℕ) * z j)⁻¹ ^ (n j : ℕ) := by
  unfold floquetTransformMatrixInv; rfl

private lemma inv_sqrt_mul_inv_sqrt (q : Fin d → ℕ) :
    ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ * ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ =
      ((totalPeriod q : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

lemma floquetTransformMatrixInv_eq_conjTranspose (q : Fin d → ℕ) {z : Fin d → ℂ}
    (hz : ∀ j, ‖z j‖ = 1) : floquetTransformMatrixInv q z = (floquetTransformMatrix q z)ᴴ := by
  ext m n; simp only [floquetTransformMatrixInv_apply, Matrix.conjTranspose_apply,
    floquetTransformMatrix_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    map_prod, map_pow]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1
  have hstar_z : star (z j) = (z j)⁻¹ := by
    rw [Complex.star_def]; exact (inv_eq_of_mul_eq_one_right (by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz j]; norm_num)).symm
  rw [← Complex.star_def, star_rho, rho_neg, hstar_z, mul_inv, mul_comm]

private lemma rho_z_inv_mul_rho_z {z : ℂ} (hz : z ≠ 0) (j : Fin d) (a b : ℕ) :
    (rho q j a)⁻¹ * z⁻¹ * (rho q j b * z) = rho q j ((b : ℤ) - (a : ℤ)) := by
  calc
    _ = (rho q j a)⁻¹ * rho q j b * (z⁻¹ * z) := by ring
    _ = rho q j ((b : ℤ) - (a : ℤ)) := by
        rw [inv_mul_cancel₀ hz, mul_one, ← rho_neg, mul_comm, ← rho_add, ← sub_eq_add_neg]

lemma floquetTransformMatrixInv_mul_self (hq : ∀ j, 0 < q j) {z : Fin d → ℂ}
    (hz : ∀ j, z j ≠ 0) : floquetTransformMatrixInv q z * floquetTransformMatrix q z = 1 := by
  ext m m'; simp only [Matrix.mul_apply, floquetTransformMatrixInv_apply,
    floquetTransformMatrix_apply, Matrix.one_apply]
  simp_rw [show ∀ n : FundDom q, (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
        ∏ j : Fin d, (rho q j (m j : ℕ) * z j)⁻¹ ^ (n j : ℕ)) *
      (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
        ∏ j : Fin d, (rho q j (m' j : ℕ) * z j) ^ (n j : ℕ)) = ((totalPeriod q : ℂ))⁻¹ *
      ∏ j : Fin d, rho q j (((n j : ℕ) : ℤ) * (((m' j : ℕ) : ℤ) - ((m j : ℕ) : ℤ))) from
    fun n ↦ by
      rw [mul_mul_mul_comm, inv_sqrt_mul_inv_sqrt q, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_pow, mul_inv, rho_z_inv_mul_rho_z (hz j), ← rho_pow]]
  rw [← Finset.mul_sum, sum_prod_rho_sub_eq_ite q m' m]
  by_cases h : m = m'
  · subst h; simp [inv_mul_cancel₀ (totalPeriod_ne_zero hq)]
  · simp [h, Ne.symm h]

lemma self_mul_floquetTransformMatrixInv (hq : ∀ j, 0 < q j) {z : Fin d → ℂ}
    (hz : ∀ j, z j ≠ 0) : floquetTransformMatrix q z * floquetTransformMatrixInv q z = 1 :=
  _root_.mul_eq_one_comm.mp (floquetTransformMatrixInv_mul_self hq hz)

lemma floquetTransformMatrix_mem_unitaryGroup (hq : ∀ j, 0 < q j) {z : Fin d → ℂ}
    (hz : ∀ j, ‖z j‖ = 1) : floquetTransformMatrix q z ∈ Matrix.unitaryGroup (FundDom q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hz0 : ∀ j, z j ≠ 0 := fun j h ↦ by have := hz j; simp [h] at this
  rw [Matrix.star_eq_conjTranspose, ← floquetTransformMatrixInv_eq_conjTranspose q hz]
  exact floquetTransformMatrixInv_mul_self hq hz0

/-- Unitary matrix element for `floquetTransformMatrix q z` when `∀ j, ‖z j‖ = 1`. -/
noncomputable def floquetTransformMatrixUnitary (hq : ∀ j, 0 < q j)
    {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ = 1) : Matrix.unitaryGroup (FundDom q) ℂ :=
  ⟨floquetTransformMatrix q z, floquetTransformMatrix_mem_unitaryGroup hq hz⟩

@[simp] lemma coe_floquetTransformMatrixUnitary (hq : ∀ j, 0 < q j) {z : Fin d → ℂ}
    (hz : ∀ j, ‖z j‖ = 1) :
    (floquetTransformMatrixUnitary hq hz : Matrix (FundDom q) (FundDom q) ℂ) =
      floquetTransformMatrix q z := by unfold floquetTransformMatrixUnitary; rfl

private lemma prod_rho_z_coord_shift (q : Fin d → ℕ) (z : Fin d → ℂ) (m n f : FundDom q)
    (j : Fin d) (hf : ∀ i ≠ j, f i = n i) :
    (∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (f i : ℕ)) =
      (rho q j (m j : ℕ) * z j) ^ (f j : ℕ) *
        ∏ i ∈ Finset.univ.erase j, (rho q i (m i : ℕ) * z i) ^ (n i : ℕ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  exact congrArg _ <| Finset.prod_congr rfl fun i hi ↦ by rw [hf i (Finset.ne_of_mem_erase hi)]

private lemma rescaledLaplacian_mul_floquetTransformMatrix (hq : ∀ j, 0 < q j)
    {z : Fin d → ℂ} (hz : ∀ j, z j ≠ 0) :
    rescaledFloquetMatrix hq (fun _ ↦ 0) z * floquetTransformMatrix q z =
      floquetTransformMatrix q z * diagLaplacianMatrix q z := by
  ext n m; simp only [Matrix.mul_apply, rescaledFloquetMatrix_def, floquetMatrix_apply,
    floquetTransformMatrix_apply, diagLaplacianMatrix_apply, ite_self, zero_add, Finset.sum_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.univ : Finset (FundDom q))]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_
  simp only [add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib (M := ℂ),
    Finset.sum_ite_eq' (Finset.univ : Finset (FundDom q)),
    Finset.sum_ite_eq' (Finset.univ : Finset (FundDom q))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hw_fwd : (if (n j : ℕ) + 1 = q j then z j ^ q j else 1) *
        ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftFwd hq j n i : ℕ) =
      rho q j (m j : ℕ) * z j * ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (n i : ℕ) := by
    rw [prod_rho_z_coord_shift q z m n _ j (fun i hi ↦ fundDomShiftFwd_apply_ne hq hi n),
      prod_rho_z_coord_shift q z m n n j (fun _ _ ↦ rfl), fundDomShiftFwd_apply_self,
      ← mul_assoc, ← mul_assoc]; congr 1
    split_ifs with hq1
    · rw [hq1, Nat.mod_self, pow_zero, mul_one, ← pow_succ', hq1, mul_pow,
        rho_pow_eq_one, one_mul]
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (n j).isLt hq1), one_mul, pow_succ']
  have hw_bwd : (if (n j : ℕ) = 0 then (z j ^ q j)⁻¹ else 1) *
        ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftBwd hq j n i : ℕ) =
      (rho q j (m j : ℕ) * z j)⁻¹ * ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (n i : ℕ) := by
    rw [prod_rho_z_coord_shift q z m n _ j (fun i hi ↦ fundDomShiftBwd_apply_ne hq hi n),
      prod_rho_z_coord_shift q z m n n j (fun _ _ ↦ rfl), fundDomShiftBwd_apply_self,
      ← mul_assoc, ← mul_assoc]; congr 1
    have hne : rho q j (m j : ℕ) * z j ≠ 0 := mul_ne_zero (rho_ne_zero q j _) (hz j)
    split_ifs with hn0
    · rw [hn0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (hq j) one_pos), pow_zero, mul_one,
        ← show (rho q j (m j : ℕ) * z j) ^ q j = z j ^ q j by rw [mul_pow, rho_pow_eq_one, one_mul]]
      nth_rw 2 [← Nat.sub_add_cancel (hq j)]
      rw [pow_succ', _root_.mul_inv_rev, Nat.succ_eq_add_one, zero_add, mul_right_comm,
        inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
    · have hge1 : 1 ≤ (n j : ℕ) := Nat.pos_of_ne_zero hn0
      rw [show ((n j : ℕ) + q j - 1) % q j = (n j : ℕ) - 1 by
        rw [show (n j : ℕ) + q j - 1 = ((n j : ℕ) - 1) + q j by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)], one_mul]
      conv_rhs => rw [← Nat.sub_add_cancel hge1]
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hpull_fwd :
      (if (n j : ℕ) + 1 = q j then
        z j ^ q j * (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
          ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftFwd hq j n i : ℕ))
      else 1 * (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
          ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftFwd hq j n i : ℕ))) =
      ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
        ((if (n j : ℕ) + 1 = q j then z j ^ q j else 1) *
          ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftFwd hq j n i : ℕ)) := by
    split_ifs <;> ring
  have hpull_bwd :
      (if (n j : ℕ) = 0 then
        (z j ^ q j)⁻¹ * (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
          ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftBwd hq j n i : ℕ))
      else 1 * (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
          ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftBwd hq j n i : ℕ))) =
      ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
        ((if (n j : ℕ) = 0 then (z j ^ q j)⁻¹ else 1) *
          ∏ i : Fin d, (rho q i (m i : ℕ) * z i) ^ (fundDomShiftBwd hq j n i : ℕ)) := by
    split_ifs <;> ring
  rw [hpull_fwd, hpull_bwd, ← mul_add, hw_fwd, hw_bwd]; ring

private lemma potDiag_conj (V : (Fin d → ℤ) → ℂ) {z : Fin d → ℂ} (hz : ∀ j, z j ≠ 0) :
    floquetTransformMatrixInv q z * Matrix.diagonal (fun n ↦ V (fundDomToInt n)) *
        floquetTransformMatrix q z = fourierPotentialMatrix q V := by
  ext m m'; rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.diagonal_mul, floquetTransformMatrixInv_apply, floquetTransformMatrix_apply]
  rw [fourierPotentialMatrix_apply, dftCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hrearr :
      (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
          ∏ j : Fin d, (rho q j (m j : ℕ) * z j)⁻¹ ^ (n j : ℕ)) *
        (V (fundDomToInt n) * (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ *
          ∏ j : Fin d, (rho q j (m' j : ℕ) * z j) ^ (n j : ℕ))) =
      (((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹ * ((Real.sqrt (totalPeriod q : ℝ) : ℂ))⁻¹) *
        (V (fundDomToInt n) * ((∏ j : Fin d, (rho q j (m j : ℕ) * z j)⁻¹ ^ (n j : ℕ)) *
          ∏ j : Fin d, (rho q j (m' j : ℕ) * z j) ^ (n j : ℕ))) := by ring
  rw [hrearr, inv_sqrt_mul_inv_sqrt q, ← Finset.prod_mul_distrib]
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← mul_pow, mul_inv, rho_z_inv_mul_rho_z (hz j), ← rho_pow]
  congr 1; simp only [Pi.sub_apply, fundDomToInt_apply]; ring

private lemma rescaledFloquetMatrix_eq_add_diagonal (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) (z : Fin d → ℂ) : rescaledFloquetMatrix hq V z =
      rescaledFloquetMatrix hq (fun _ ↦ 0) z + Matrix.diagonal (fun n ↦ V (fundDomToInt n)) := by
  ext n n'; simp [rescaledFloquetMatrix_def, floquetMatrix_apply, Matrix.diagonal_apply]; ring

/-- Lemma 3.1 (`\ref{lemunitary}`), similarity form: `P_z⁻¹ D̃_V(z) P_z = A_z + B_V`. -/
theorem similarity_conj_rescaledFloquetMatrix (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) {z : Fin d → ℂ} (hz : ∀ j, z j ≠ 0) :
    floquetTransformMatrixInv q z * rescaledFloquetMatrix hq V z * floquetTransformMatrix q z =
      diagLaplacianMatrix q z + fourierPotentialMatrix q V := by
  rw [rescaledFloquetMatrix_eq_add_diagonal, Matrix.mul_add, Matrix.add_mul,
    potDiag_conj V hz, Matrix.mul_assoc, rescaledLaplacian_mul_floquetTransformMatrix hq hz,
    ← Matrix.mul_assoc, floquetTransformMatrixInv_mul_self hq hz, Matrix.one_mul]

/-- Lemma 3.1 (`\ref{lemunitary}`), unitary form: for `‖z_j‖ = 1`, `Uᴴ D̃_V(z) U = A_z + B_V`. -/
theorem unitary_conj_rescaledFloquetMatrix (hq : ∀ j, 0 < q j)
    (V : (Fin d → ℤ) → ℂ) {z : Fin d → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    ((floquetTransformMatrixUnitary hq hz : Matrix (FundDom q) (FundDom q) ℂ))ᴴ *
        rescaledFloquetMatrix hq V z *
        (floquetTransformMatrixUnitary hq hz : Matrix (FundDom q) (FundDom q) ℂ) =
      diagLaplacianMatrix q z + fourierPotentialMatrix q V := by
  have hz0 : ∀ j, z j ≠ 0 := fun j h ↦ by have := hz j; simp [h] at this
  rw [coe_floquetTransformMatrixUnitary, ← floquetTransformMatrixInv_eq_conjTranspose q hz]
  exact similarity_conj_rescaledFloquetMatrix hq V hz0

/-- Lemma 3.1 (`\ref{lemunitary}`), determinant identity: `P̃_V(z, λ) = det(A_z + B_V - λ I)`. -/
theorem rescaledBlochCharPoly_eq_det_diagLaplacian_add_fourierPotential
    (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) {z : Fin d → ℂ} (hz : ∀ j, z j ≠ 0) (lam : ℂ) :
    rescaledBlochCharPoly hq V z lam = (diagLaplacianMatrix q z + fourierPotentialMatrix q V -
      lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).det := by
  rw [rescaledBlochCharPoly_def, ← similarity_conj_rescaledFloquetMatrix hq V hz,
    ← Matrix.det_conj_of_mul_eq_one
      (floquetTransformMatrixInv_mul_self hq hz) (self_mul_floquetTransformMatrixInv hq hz),
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    floquetTransformMatrixInv_mul_self hq hz]

/-- For real-valued `V₀`, the Fourier potential matrix `B_V` is Hermitian. -/
theorem isHermitian_fourierPotentialMatrix (q : Fin d → ℕ) (V₀ : (Fin d → ℤ) → ℝ) :
    (fourierPotentialMatrix q (fun n ↦ (V₀ n : ℂ))).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [fourierPotentialMatrix_apply]; rw [← dftCoeff_real_conj]; congr 1; ring

/-! ### 5. Isospectrality Definitions (`defferisotrans`) -/

/-- Definition `defferisotrans`: generalized partial Fermi isospectrality with respect to
`(S, λ₁, λ₂)`. -/
def IsGenPartialFermiIsospectral (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ)
    (S : Finset (Fin d)) (lam1 lam2 : ℂ) : Prop :=
  S.Nonempty ∧ ∃ kStar : Fin d → ℝ, ∀ k : Fin d → ℝ, (∀ j, j ∉ S → k j = kStar j) →
    floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam1 = floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam2

lemma isGenPartialFermiIsospectral_def (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ)
    (S : Finset (Fin d)) (lam1 lam2 : ℂ) :
    IsGenPartialFermiIsospectral hq V Y S lam1 lam2 ↔
      S.Nonempty ∧ ∃ kStar : Fin d → ℝ, ∀ k : Fin d → ℝ, (∀ j, j ∉ S → k j = kStar j) →
        floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam1 =
          floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam2 := Iff.rfl

lemma isGenPartialFermiIsospectral_iff_ite (hq : ∀ j, 0 < q j)
    (V Y : (Fin d → ℤ) → ℂ) (S : Finset (Fin d)) (lam1 lam2 : ℂ) :
    IsGenPartialFermiIsospectral hq V Y S lam1 lam2 ↔
      S.Nonempty ∧ ∃ kStar : Fin d → ℝ, ∀ k : Fin d → ℝ,
        floquetCharPoly hq V (fun j ↦ if j ∈ S then (k j : ℂ) else (kStar j : ℂ)) lam1 =
          floquetCharPoly hq Y (fun j ↦ if j ∈ S then (k j : ℂ) else (kStar j : ℂ)) lam2 := by
  refine ⟨fun ⟨hS, kStar, hk⟩ ↦ ⟨hS, kStar, fun k ↦ ?_⟩,
    fun ⟨hS, kStar, hk⟩ ↦ ⟨hS, kStar, fun k hkout ↦ ?_⟩⟩
  · convert hk (fun j ↦ if j ∈ S then k j else kStar j) (fun j hj ↦ by simp [hj]) using 2 <;>
      (ext j; split_ifs <;> rfl)
  · convert hk k using 2 <;> (ext j; split_ifs with hj <;> [rfl; rw [hkout j hj]])

lemma IsGenPartialFermiIsospectral.mono {hq : ∀ j, 0 < q j}
    {V Y : (Fin d → ℤ) → ℂ} {S S' : Finset (Fin d)} {lam1 lam2 : ℂ}
    (hS' : S'.Nonempty) (hsub : S' ⊆ S) (h : IsGenPartialFermiIsospectral hq V Y S lam1 lam2) :
    IsGenPartialFermiIsospectral hq V Y S' lam1 lam2 := by
  obtain ⟨_, kStar, hk⟩ := h
  exact ⟨hS', fun j ↦ if j ∈ S then 0 else kStar j, fun k hkout ↦ hk k fun j hj ↦ by
    simpa [hj] using hkout j (fun hmem ↦ hj (hsub hmem))⟩

/-- Partial Fermi isospectrality: generalized partial Fermi isospectrality with `λ₁ = λ₂ = λ`. -/
def IsPartialFermiIsospectral (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ)
    (S : Finset (Fin d)) (lam : ℂ) : Prop := IsGenPartialFermiIsospectral hq V Y S lam lam

lemma isPartialFermiIsospectral_def (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ)
    (S : Finset (Fin d)) (lam : ℂ) : IsPartialFermiIsospectral hq V Y S lam ↔
      IsGenPartialFermiIsospectral hq V Y S lam lam := Iff.rfl

/-- Generalized Fermi isospectrality: `P_V(k, λ₁) = P_Y(k, λ₂)` for all `k ∈ ℝ^d`. -/
def IsGenFermiIsospectral (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ)
    (lam1 lam2 : ℂ) : Prop := ∀ k : Fin d → ℝ,
  floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam1 = floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam2

lemma isGenFermiIsospectral_def (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ)
    (lam1 lam2 : ℂ) : IsGenFermiIsospectral hq V Y lam1 lam2 ↔ ∀ k : Fin d → ℝ,
      floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam1 =
        floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam2 := Iff.rfl

lemma isGenPartialFermiIsospectral_univ_iff (hq : ∀ j, 0 < q j) (hd : 0 < d)
    (V Y : (Fin d → ℤ) → ℂ) (lam1 lam2 : ℂ) :
    IsGenPartialFermiIsospectral hq V Y Finset.univ lam1 lam2 ↔
      IsGenFermiIsospectral hq V Y lam1 lam2 :=
  ⟨fun ⟨_, _, hk⟩ k ↦ hk k (by simp), fun h ↦ ⟨⟨⟨0, hd⟩, Finset.mem_univ _⟩, 0, fun k _ ↦ h k⟩⟩

lemma IsGenFermiIsospectral.isGenPartialFermiIsospectral {hq : ∀ j, 0 < q j}
    {V Y : (Fin d → ℤ) → ℂ} {lam1 lam2 : ℂ} (h : IsGenFermiIsospectral hq V Y lam1 lam2)
    {S : Finset (Fin d)} (hS : S.Nonempty) : IsGenPartialFermiIsospectral hq V Y S lam1 lam2 :=
  ⟨hS, 0, fun k _ ↦ h k⟩

/-- Fermi isospectrality: `P_V(k, λ₀) = P_Y(k, λ₀)` for all `k ∈ ℝ^d`. -/
def IsFermiIsospectral (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ) (lam : ℂ) : Prop :=
  ∀ k : Fin d → ℝ,
    floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam = floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam

lemma isFermiIsospectral_def (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ) (lam : ℂ) :
    IsFermiIsospectral hq V Y lam ↔ ∀ k : Fin d → ℝ,
      floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam =
        floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam := Iff.rfl

lemma IsFermiIsospectral.isGenFermiIsospectral {hq : ∀ j, 0 < q j}
    {V Y : (Fin d → ℤ) → ℂ} {lam : ℂ} (h : IsFermiIsospectral hq V Y lam) :
    IsGenFermiIsospectral hq V Y lam lam := h

lemma IsFermiIsospectral.isPartialFermiIsospectral {hq : ∀ j, 0 < q j}
    {V Y : (Fin d → ℤ) → ℂ} {lam : ℂ} (h : IsFermiIsospectral hq V Y lam) {S : Finset (Fin d)}
    (hS : S.Nonempty) : IsPartialFermiIsospectral hq V Y S lam :=
  h.isGenFermiIsospectral.isGenPartialFermiIsospectral hS

/-- Floquet isospectrality: `P_V(k, λ) = P_Y(k, λ)` for all `k ∈ ℝ^d` and `λ ∈ ℂ`. -/
def IsFloquetIsospectral (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ (k : Fin d → ℝ) (lam : ℂ),
    floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam = floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam

lemma isFloquetIsospectral_def (hq : ∀ j, 0 < q j) (V Y : (Fin d → ℤ) → ℂ) :
    IsFloquetIsospectral hq V Y ↔ ∀ (k : Fin d → ℝ) (lam : ℂ),
      floquetCharPoly hq V (fun j ↦ (k j : ℂ)) lam =
        floquetCharPoly hq Y (fun j ↦ (k j : ℂ)) lam := Iff.rfl

lemma IsFloquetIsospectral.isFermiIsospectral {hq : ∀ j, 0 < q j}
    {V Y : (Fin d → ℤ) → ℂ} (h : IsFloquetIsospectral hq V Y) (lam : ℂ) :
    IsFermiIsospectral hq V Y lam := fun k ↦ h k lam
end Papers.arxiv_2511_03940

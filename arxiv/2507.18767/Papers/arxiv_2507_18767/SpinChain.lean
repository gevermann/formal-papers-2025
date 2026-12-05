module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Gabriella Escobar, Valentin Garcia,
   Anastasiia Minenkova, "Early State Exclusion in 7-Qubit Spin Chains", arXiv:2507.18767 (v1),
   https://arxiv.org/abs/2507.18767. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PersymmetricJacobi
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Spin Chains, Perfect State Transfer, Early State Exclusion, and `7 × 7` Reconstruction

Formalization of Sections 1, 2, 3.1 (`t = π` derivatives), and 3.3 of Escobar, Garcia, and
Minenkova, *Early State Exclusion in 7-Qubit Spin Chains* (`arXiv:2507.18767v1`), under standard
Lean axioms: PST, ESE, Kay's criterion, and coprime earliest time (`Section 1`); Algorithm 1,
explicit `7 × 7` persymmetric reconstruction, repaired Sylvester expansion, and Eqs. `(2.1)`–`(2.2)`
(`Section 2`); derivative multiplicity and alternating signs at `t = π` (`Section 3.1`); and
general affine rescaling/translation invariance (`Section 3.3`). See
`README.md#formalization-notes` for Section 2.2 Sylvester inner-product repairs.
-/

@[expose] public section

namespace Papers.arxiv_2507_18767

open Matrix Polynomial
open scoped BigOperators Matrix

/-! ### 1. Spin Chains, PST, ESE, Kay's Criterion, and Coprime Earliest Time -/

section DefinitionsAndKay

/-- A real `(N + 1) × (N + 1)` matrix `J` realizes PST from site `0` to site `N` at time `T` if
`exp (-i T J) e_0 = exp (i φ) e_N` for some real phase `φ`. -/
def RealizesPST {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (T : ℝ) : Prop :=
  ∃ φ : ℝ, NormedSpace.exp ((-Complex.I * (T : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1 =
    Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last N) 1

/-- Definitional expansion of `RealizesPST`. -/
theorem realizesPST_def {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (T : ℝ) :
    RealizesPST J T = (∃ φ : ℝ, NormedSpace.exp ((-Complex.I * (T : ℂ)) • J.map Complex.ofReal) *ᵥ
      Pi.single 0 1 = Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last N) 1) := rfl

/-- Equivalence characterization of `RealizesPST`. -/
@[simp, grind =]
theorem realizesPST_iff {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (T : ℝ) :
    RealizesPST J T ↔ ∃ φ : ℝ, NormedSpace.exp ((-Complex.I * (T : ℂ)) • J.map Complex.ofReal) *ᵥ
      Pi.single 0 1 = Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last N) 1 := Iff.rfl

/-- `T` is the earliest positive PST time for `J` if `0 < T`, `RealizesPST J T`, and `T ≤ t`
for every `t > 0` with `RealizesPST J t`. -/
def IsEarliestPSTTime {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (T : ℝ) : Prop :=
  0 < T ∧ RealizesPST J T ∧ ∀ t : ℝ, 0 < t → RealizesPST J t → T ≤ t

/-- Definitional expansion of `IsEarliestPSTTime`. -/
theorem isEarliestPSTTime_def {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (T : ℝ) :
    IsEarliestPSTTime J T =
      (0 < T ∧ RealizesPST J T ∧ ∀ t : ℝ, 0 < t → RealizesPST J t → T ≤ t) := rfl

/-- Equivalence characterization of `IsEarliestPSTTime`. -/
@[simp, grind =]
theorem isEarliestPSTTime_iff {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (T : ℝ) :
    IsEarliestPSTTime J T ↔
      0 < T ∧ RealizesPST J T ∧ ∀ t : ℝ, 0 < t → RealizesPST J t → T ≤ t := Iff.rfl

/-- Uniqueness of the earliest positive PST time. -/
theorem IsEarliestPSTTime.eq {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {T₁ T₂ : ℝ}
    (hT₁ : IsEarliestPSTTime J T₁) (hT₂ : IsEarliestPSTTime J T₂) : T₁ = T₂ :=
  le_antisymm (hT₁.2.2 T₂ hT₂.1 hT₂.2.1) (hT₂.2.2 T₁ hT₁.1 hT₁.2.1)

/-- `J` exhibits early state exclusion (ESE) at time `τ` if `τ ∈ (0, T)` for the earliest PST
time `T` of `J` and `(exp (-i τ J) e_0)_0 = 0`. -/
def HasESEAt {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (τ : ℝ) : Prop :=
  ∃ T : ℝ, IsEarliestPSTTime J T ∧ 0 < τ ∧ τ < T ∧
    (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1) 0 = 0

/-- Definitional expansion of `HasESEAt`. -/
theorem hasESEAt_def {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (τ : ℝ) :
    HasESEAt J τ = (∃ T : ℝ, IsEarliestPSTTime J T ∧ 0 < τ ∧ τ < T ∧ (NormedSpace.exp
      ((-Complex.I * (τ : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1) 0 = 0) := rfl

/-- Characterization of `HasESEAt` when the earliest PST time `T` is known. -/
theorem hasESEAt_iff_of_isEarliestPSTTime {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {T : ℝ} (hT : IsEarliestPSTTime J T) (τ : ℝ) : HasESEAt J τ ↔ 0 < τ ∧ τ < T ∧
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1) 0 = 0 :=
  ⟨fun ⟨_, hT', hτ⟩ ↦ by rwa [hT'.eq hT] at hτ, fun hτ ↦ ⟨T, hT, hτ⟩⟩

/-- `J` exhibits early state exclusion (ESE) if `HasESEAt J τ` holds for some `τ`. -/
def HasESE {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop := ∃ τ : ℝ, HasESEAt J τ

/-- Definitional expansion of `HasESE`. -/
theorem hasESE_def {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasESE J = ∃ τ : ℝ, HasESEAt J τ := rfl

/-- Equivalence characterization of `HasESE`. -/
theorem hasESE_iff {N : ℕ} (J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasESE J ↔ ∃ τ : ℝ, HasESEAt J τ := Iff.rfl

/-- Characterization of `HasESE` when the earliest PST time `T` is known. -/
theorem hasESE_iff_of_isEarliestPSTTime {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {T : ℝ} (hT : IsEarliestPSTTime J T) : HasESE J ↔ ∃ τ ∈ Set.Ioo 0 T,
      (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1) 0 = 0 := by
  simp only [hasESE_iff, hasESEAt_iff_of_isEarliestPSTTime hT, Set.mem_Ioo, and_assoc]

/-- Kay's necessary and sufficient PST criterion for a real Jacobi matrix `J` at `T > 0`. -/
theorem realizesPST_iff_kay {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hJ : J.IsJacobiMatrix) {T : ℝ} (hT : 0 < T) :
    RealizesPST J T ↔ J.IsCentrosymmetric ∧ ∀ k : Fin N, ∃ m : ℕ,
      hJ.orderedEigenvalues k.succ - hJ.orderedEigenvalues k.castSucc =
        (2 * (m : ℝ) + 1) * Real.pi / T := by
  rw [realizesPST_iff]; exact hJ.realizesPST_iff_isPersymmetric_and_gaps hT

/-- A tuple `lam : Fin n → ℝ` is symmetric about `0` if `lam k.rev = -lam k` for all `k`. -/
def IsSymmetricSpectrum {n : ℕ} (lam : Fin n → ℝ) : Prop := ∀ k : Fin n, lam k.rev = -lam k

/-- Definitional expansion of `IsSymmetricSpectrum`. -/
theorem isSymmetricSpectrum_def {n : ℕ} (lam : Fin n → ℝ) :
    IsSymmetricSpectrum lam = (∀ k : Fin n, lam k.rev = -lam k) := rfl

/-- Equivalence characterization of `IsSymmetricSpectrum`. -/
@[simp, grind =]
theorem isSymmetricSpectrum_iff {n : ℕ} (lam : Fin n → ℝ) :
    IsSymmetricSpectrum lam ↔ ∀ k : Fin n, lam k.rev = -lam k := Iff.rfl

private lemma symmetric_mid_eq_zero {m : ℕ} {lam : Fin (2 * m + 1) → ℝ}
    (hsym : IsSymmetricSpectrum lam) : lam ⟨m, by omega⟩ = 0 := by
  have h := hsym ⟨m, by omega⟩
  rw [show (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ from
    Fin.ext (by simp [Fin.val_rev]; omega)] at h; linarith

private lemma natAbs_cast_eq_of_pos {z : ℤ} (hz : 0 < z) : ((z.natAbs : ℕ) : ℝ) = z := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz.le]

private lemma int_diff_pos {n : ℕ} {J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hJ : J.IsJacobiMatrix) {eigs : Fin (n + 1) → ℤ}
    (heig : ∀ k, hJ.orderedEigenvalues k = eigs k) (j : Fin n) :
    0 < eigs j.succ - eigs j.castSucc := by
  have hlt := hJ.orderedEigenvalues_strictMono (Fin.castSucc_lt_succ (i := j))
  rw [heig, heig] at hlt; exact_mod_cast sub_pos.mpr hlt

private lemma coprime_pst_time_spec {m : ℕ} (hm : 1 ≤ m)
    {J : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hJ : J.IsJacobiMatrix)
    (eigs : Fin (2 * m + 1) → ℤ) (heig : ∀ k, hJ.orderedEigenvalues k = eigs k)
    (hsym : IsSymmetricSpectrum hJ.orderedEigenvalues)
    (hcop : Finset.gcd (Finset.Ici ⟨m + 1, by omega⟩) (fun k ↦ (eigs k).natAbs) = 1)
    {T : ℝ} (hT : 0 < T) (hpst : RealizesPST J T) :
    ∃ p : ℕ, 1 ≤ p ∧ T = p * Real.pi ∧
      ∀ j : Fin (2 * m), ∃ n : ℕ, (eigs j.succ - eigs j.castSucc).natAbs * p = 2 * n + 1 := by
  obtain ⟨_, hgaps⟩ := (realizesPST_iff_kay hJ hT).mp hpst
  have hmid0 : eigs ⟨m, by omega⟩ = 0 := by
    exact_mod_cast (heig ⟨m, by omega⟩).symm.trans (symmetric_mid_eq_zero hsym)
  have hpos_eig : ∀ k : Fin (2 * m + 1), m < k.1 → 0 < eigs k := fun k hk ↦ by
    have hlt := hJ.orderedEigenvalues_strictMono
      (show (⟨m, by omega⟩ : Fin (2 * m + 1)) < k from Fin.lt_def.mpr hk)
    rw [heig, heig, hmid0] at hlt; exact_mod_cast hlt
  obtain ⟨n₀, hn₀⟩ := hgaps ⟨m, by omega⟩
  have ha0_pos : 0 < eigs ⟨m + 1, by omega⟩ := hpos_eig ⟨m + 1, by omega⟩ (by dsimp; omega)
  let a₀ := (eigs ⟨m + 1, by omega⟩).natAbs
  have ha0_nat_pos : 0 < a₀ := Int.natAbs_pos.mpr ha0_pos.ne'
  have hT_rat : T / Real.pi = ((2 * n₀ + 1 : ℕ) : ℝ) / (a₀ : ℝ) := by
    rw [show (⟨m, by omega⟩ : Fin (2 * m)).succ = ⟨m + 1, by omega⟩ from rfl,
      show (⟨m, by omega⟩ : Fin (2 * m)).castSucc = ⟨m, by omega⟩ from rfl,
      heig, heig, hmid0, Int.cast_zero, sub_zero, ← natAbs_cast_eq_of_pos ha0_pos] at hn₀
    rw [div_eq_div_iff Real.pi_ne_zero (Nat.cast_ne_zero.mpr ha0_nat_pos.ne'), hn₀,
      mul_div_cancel₀ _ hT.ne']; push_cast; ring
  let b₀ := 2 * n₀ + 1; let g := Nat.gcd b₀ a₀; let p := b₀ / g; let q := a₀ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b₀ ha0_nat_pos
  have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left b₀ a₀)) hg_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd ha0_nat_pos (Nat.gcd_dvd_right b₀ a₀)) hg_pos
  have hT_pq : T / Real.pi = (p : ℝ) / (q : ℝ) := by
    rw [hT_rat, show (b₀ : ℝ) = p * g by exact_mod_cast (Nat.div_mul_cancel
        (Nat.gcd_dvd_left b₀ a₀)).symm, show (a₀ : ℝ) = q * g by exact_mod_cast
        (Nat.div_mul_cancel (Nat.gcd_dvd_right b₀ a₀)).symm,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
  have hTq : T * (q : ℝ) = Real.pi * (p : ℝ) := by
    rw [div_eq_div_iff Real.pi_ne_zero (Nat.cast_ne_zero.mpr hq_pos.ne')] at hT_pq; linarith
  have hgap_nat : ∀ j : Fin (2 * m), ∃ n : ℕ,
      (eigs j.succ - eigs j.castSucc).natAbs * p = (2 * n + 1) * q := fun j ↦ by
    obtain ⟨n, hn⟩ := hgaps j
    have hT_mul : T * ((eigs j.succ - eigs j.castSucc).natAbs : ℝ) =
        (2 * (n : ℝ) + 1) * Real.pi := by
      rw [natAbs_cast_eq_of_pos (int_diff_pos hJ heig j), Int.cast_sub, ← heig, ← heig, hn,
        mul_div_cancel₀ _ hT.ne']
    refine ⟨n, Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hT.ne' ?_)⟩
    push_cast; linear_combination (p : ℝ) * hT_mul - (2 * (n : ℝ) + 1) * hTq
  have hq_dvd_diff : ∀ j : Fin (2 * m), q ∣ (eigs j.succ - eigs j.castSucc).natAbs := fun j ↦
    let ⟨n, hn⟩ := hgap_nat j
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm.dvd_of_dvd_mul_right ⟨2 * n + 1, by rw [hn, mul_comm]⟩
  have hq_dvd_eig : ∀ t : ℕ, (ht : m + t < 2 * m + 1) → q ∣ (eigs ⟨m + t, ht⟩).natAbs := by
    intro t; induction t with
    | zero =>
      intro ht; rw [show (⟨m + 0, ht⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ from rfl, hmid0]
      simp
    | succ t ih =>
      intro ht; let j : Fin (2 * m) := ⟨m + t, by omega⟩
      have h0_le : 0 ≤ eigs j.castSucc := if ht0 : t = 0 then
          by rw [show j.castSucc = ⟨m, by omega⟩ from Fin.ext (by dsimp [j]; omega), hmid0]
        else (hpos_eig j.castSucc (by dsimp [j]; omega)).le
      have hsum_nat : (eigs j.succ).natAbs =
          (eigs j.castSucc).natAbs + (eigs j.succ - eigs j.castSucc).natAbs := by
        have hdiff_le := (int_diff_pos hJ heig j).le
        zify; rw [abs_of_nonneg (by linarith), abs_of_nonneg h0_le, abs_of_nonneg hdiff_le]; ring
      rw [show (⟨m + (t + 1), ht⟩ : Fin (2 * m + 1)) = j.succ from Fin.ext (by dsimp [j]; omega),
        hsum_nat]
      exact Nat.dvd_add
        ((show j.castSucc = ⟨m + t, by omega⟩ from rfl) ▸ ih (by omega)) (hq_dvd_diff j)
  have hq1 : q = 1 := Nat.dvd_one.mp (hcop ▸ Finset.dvd_gcd fun k hk ↦ by
    have hk_ge : m + 1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Ici.mp hk)
    rw [show k = ⟨m + (k.1 - m), by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hq_dvd_eig (k.1 - m) (by omega))
  rw [hq1, Nat.cast_one, div_one] at hT_pq
  refine ⟨p, hp_pos, (div_eq_iff Real.pi_ne_zero).mp hT_pq, fun j ↦ ?_⟩
  obtain ⟨n, hn⟩ := hgap_nat j; rw [hq1, mul_one] at hn; exact ⟨n, hn⟩

/-- If an odd-order (`2m + 1`, `m ≥ 1`) real Jacobi matrix `J` has symmetric integer spectrum whose
positive eigenvalues have `gcd = 1`, and `J` realizes PST at some positive time, then `π` is the
earliest positive PST time of `J`. -/
theorem isEarliestPSTTime_pi_of_coprime {m : ℕ} (hm : 1 ≤ m)
    {J : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hJ : J.IsJacobiMatrix)
    (eigs : Fin (2 * m + 1) → ℤ) (heig : ∀ k, hJ.orderedEigenvalues k = eigs k)
    (hsym : IsSymmetricSpectrum hJ.orderedEigenvalues)
    (hcop : Finset.gcd (Finset.Ici ⟨m + 1, by omega⟩) (fun k ↦ (eigs k).natAbs) = 1)
    (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T) : IsEarliestPSTTime J Real.pi := by
  obtain ⟨T₀, hT₀, hpst₀⟩ := hpst
  obtain ⟨hcent, _⟩ := (realizesPST_iff_kay hJ hT₀).mp hpst₀
  obtain ⟨_, _, _, hgaps_odd⟩ := coprime_pst_time_spec hm hJ eigs heig hsym hcop hT₀ hpst₀
  refine ⟨Real.pi_pos, (realizesPST_iff_kay hJ Real.pi_pos).mpr ⟨hcent, fun j ↦ ?_⟩,
    fun t ht hpt ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hgaps_odd j
    obtain ⟨k, hk⟩ := (Nat.odd_mul.mp
      (⟨n, hn⟩ : Odd ((eigs j.succ - eigs j.castSucc).natAbs * _))).1
    refine ⟨k, ?_⟩
    rw [heig, heig, ← Int.cast_sub, ← natAbs_cast_eq_of_pos (int_diff_pos hJ heig j), hk,
      mul_div_cancel_right₀ _ Real.pi_ne_zero]; push_cast; ring
  · obtain ⟨p, hp, rfl, _⟩ := coprime_pst_time_spec hm hJ eigs heig hsym hcop ht hpt
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ p by exact_mod_cast hp]

/-- The symmetric seven-element spectrum `![-z, -y, -x, 0, x, y, z]`. -/
def symmetricSevenSpectrum (x y z : ℝ) : Fin 7 → ℝ := ![-z, -y, -x, 0, x, y, z]

/-- Definitional expansion of `symmetricSevenSpectrum`. -/
theorem symmetricSevenSpectrum_def (x y z : ℝ) :
    symmetricSevenSpectrum x y z = ![-z, -y, -x, 0, x, y, z] := rfl

/-- Pointwise evaluation of `symmetricSevenSpectrum`. -/
@[simp, grind =]
theorem symmetricSevenSpectrum_apply (x y z : ℝ) (k : Fin 7) :
    symmetricSevenSpectrum x y z k = ![-z, -y, -x, 0, x, y, z] k := rfl

/-- When `0 < x < y < z`, `symmetricSevenSpectrum x y z` is strictly increasing. -/
theorem symmetricSevenSpectrum_strictMono {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    StrictMono (symmetricSevenSpectrum x y z) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [symmetricSevenSpectrum_apply] <;> linarith

/-- `symmetricSevenSpectrum x y z` is always symmetric about `0`. -/
theorem isSymmetricSpectrum_symmetricSevenSpectrum (x y z : ℝ) :
    IsSymmetricSpectrum (symmetricSevenSpectrum x y z) := fun k ↦ by
  fin_cases k <;> simp [symmetricSevenSpectrum_apply]

/-- For a `7 × 7` real Jacobi matrix with integer symmetric spectrum `{0, ±x, ±y, ±z}`, `J`
realizes PST at `T = π` iff `J` is centrosymmetric, `Odd x`, `Even y`, and `Odd z`. -/
theorem realizesPST_seven_coprime_iff {x y z : ℕ} {J : Matrix (Fin 7) (Fin 7) ℝ}
    (hJ : J.IsJacobiMatrix) (heig : hJ.orderedEigenvalues = symmetricSevenSpectrum x y z) :
    RealizesPST J Real.pi ↔ J.IsCentrosymmetric ∧ Odd x ∧ Even y ∧ Odd z := by
  have hgap_val : ∀ k : Fin 6,
      symmetricSevenSpectrum (x : ℝ) y z k.succ - symmetricSevenSpectrum (x : ℝ) y z k.castSucc =
        ![(z : ℝ) - y, (y : ℝ) - x, (x : ℝ), (x : ℝ), (y : ℝ) - x, (z : ℝ) - y] k := fun k ↦ by
    fin_cases k <;> simp [symmetricSevenSpectrum_apply] <;> ring
  rw [realizesPST_iff_kay hJ Real.pi_pos]; constructor
  · rintro ⟨hcent, hgaps⟩
    obtain ⟨m3, hm3⟩ := hgaps 3; obtain ⟨m4, hm4⟩ := hgaps 4; obtain ⟨m5, hm5⟩ := hgaps 5
    rw [heig, hgap_val] at hm3 hm4 hm5
    simp only [Matrix.cons_val, mul_div_cancel_right₀ _ Real.pi_ne_zero] at hm3 hm4 hm5
    have hy : y = 2 * (m3 + m4 + 1) := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    have hz : z = 2 * (m3 + m4 + m5 + 1) + 1 :=
      Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    exact ⟨hcent, ⟨m3, by exact_mod_cast hm3⟩, ⟨m3 + m4 + 1, by omega⟩, ⟨m3 + m4 + m5 + 1, hz⟩⟩
  · rintro ⟨hcent, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    have hxy : x < y := by
      exact_mod_cast show (x : ℝ) < y from by
        simpa [heig, symmetricSevenSpectrum_apply] using
          hJ.orderedEigenvalues_strictMono (by decide : (4 : Fin 7) < 5)
    have hyz : y < z := by
      exact_mod_cast show (y : ℝ) < z from by
        simpa [heig, symmetricSevenSpectrum_apply] using
          hJ.orderedEigenvalues_strictMono (by decide : (5 : Fin 7) < 6)
    have hgap (u v k : ℕ) (huv : u ≤ v) (hk : v - u = 2 * k + 1) :
        (v : ℝ) - u = (2 * (k : ℝ) + 1) * Real.pi / Real.pi := by
      rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, ← Nat.cast_sub huv]; exact_mod_cast hk
    have hx' : (x : ℝ) = (2 * (a : ℝ) + 1) * Real.pi / Real.pi := by
      rw [mul_div_cancel_right₀ _ Real.pi_ne_zero]; exact_mod_cast ha
    have hyx' := hgap x y (b - a - 1) hxy.le (by omega)
    have hzy' := hgap y z (c - b) hyz.le (by omega)
    refine ⟨hcent, fun k ↦ ?_⟩; rw [heig, hgap_val k]
    fin_cases k <;> [exact ⟨c - b, hzy'⟩; exact ⟨b - a - 1, hyx'⟩; exact ⟨a, hx'⟩;
      exact ⟨a, hx'⟩; exact ⟨b - a - 1, hyx'⟩; exact ⟨c - b, hzy'⟩]

/-- If a `7 × 7` real Jacobi matrix has coprime integer symmetric spectrum `{0, ±x, ±y, ±z}` and
realizes PST at any positive time, then `π` is its earliest PST time. -/
theorem isEarliestPSTTime_pi_seven_of_coprime {x y z : ℕ} (hcop : Nat.gcd x (Nat.gcd y z) = 1)
    {J : Matrix (Fin 7) (Fin 7) ℝ} (hJ : J.IsJacobiMatrix)
    (heig : hJ.orderedEigenvalues = symmetricSevenSpectrum x y z)
    (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T) : IsEarliestPSTTime J Real.pi := by
  let eigs : Fin 7 → ℤ := ![- (z : ℤ), -(y : ℤ), -(x : ℤ), 0, (x : ℤ), (y : ℤ), (z : ℤ)]
  have heig_int : ∀ k : Fin 7, hJ.orderedEigenvalues k = eigs k := fun k ↦ by
    rw [heig]; fin_cases k <;> simp [symmetricSevenSpectrum_apply, eigs]
  have hmem : ∀ i : Fin 7, (4 : Fin 7) ≤ i → Finset.gcd (Finset.Ici (⟨3 + 1, by omega⟩ : Fin 7))
      (fun k ↦ (eigs k).natAbs) ∣ (eigs i).natAbs := fun _ hi ↦
    Finset.gcd_dvd (Finset.mem_Ici.mpr hi)
  have gx := hmem 4 le_rfl; have gy := hmem 5 (by decide); have gz := hmem 6 (by decide)
  simp only [eigs, Matrix.cons_val, Int.natAbs_natCast] at gx gy gz
  exact isEarliestPSTTime_pi_of_coprime (m := 3) (by omega) hJ eigs heig_int
    (heig ▸ isSymmetricSpectrum_symmetricSevenSpectrum x y z)
    (Nat.dvd_one.mp ((Nat.dvd_gcd gx (Nat.dvd_gcd gy gz)).trans (by rw [hcop]))) hpst

end DefinitionsAndKay

/-! ### 2. Algorithm 1, Explicit `7 × 7` Matrix, Sylvester Expansion, and Eqs. `(2.1)`–`(2.2)` -/

section AlgorithmAndJacobi7

/-- Symmetric-spectrum three-term orthogonal polynomial recurrence pair `(p_k, p_{k+1})` starting
from `p_0 = 1`, `p_1 = X`, and `p_{k+1} = X p_k - b_k^2 p_{k-1}`. -/
noncomputable def symSpecAlgRec {n : ℕ} (lam : Fin n → ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, X)
  | k + 1 => let w := jacobiWeight lam; let p := symSpecAlgRec lam k
    (p.2, X * p.2 - C (jacobiPolyNormSq lam w p.2 / jacobiPolyNormSq lam w p.1) * p.1)

/-- Definitional expansion of `symSpecAlgRec`. -/
theorem symSpecAlgRec_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    symSpecAlgRec lam k = match k with
      | 0 => (1, X)
      | m + 1 => let w := jacobiWeight lam; let p := symSpecAlgRec lam m
        (p.2, X * p.2 - C (jacobiPolyNormSq lam w p.2 / jacobiPolyNormSq lam w p.1) * p.1) :=
  match k with | 0 => rfl | _ + 1 => rfl

/-- Base case (`k = 0`) of `symSpecAlgRec`. -/
@[simp, grind =]
theorem symSpecAlgRec_zero {n : ℕ} (lam : Fin n → ℝ) : symSpecAlgRec lam 0 = (1, X) := rfl

/-- Step case (`k + 1`) of `symSpecAlgRec`. -/
@[simp, grind =]
theorem symSpecAlgRec_succ {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    symSpecAlgRec lam (k + 1) = let w := jacobiWeight lam; let p := symSpecAlgRec lam k
      (p.2, X * p.2 - C (jacobiPolyNormSq lam w p.2 / jacobiPolyNormSq lam w p.1) * p.1) := rfl

/-- The `k`-th monic orthogonal polynomial produced by `symSpecAlgRec`. -/
noncomputable def symSpecAlgPoly {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ[X] := (symSpecAlgRec lam k).1

/-- Definitional expansion of `symSpecAlgPoly`. -/
theorem symSpecAlgPoly_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    symSpecAlgPoly lam k = (symSpecAlgRec lam k).1 := rfl

/-- Base case (`k = 0`) of `symSpecAlgPoly`. -/
@[simp, grind =]
theorem symSpecAlgPoly_zero {n : ℕ} (lam : Fin n → ℝ) : symSpecAlgPoly lam 0 = 1 := rfl

/-- Step case (`k + 1`) of `symSpecAlgPoly`. -/
@[simp, grind =]
theorem symSpecAlgPoly_succ {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    symSpecAlgPoly lam (k + 1) = (symSpecAlgRec lam k).2 := rfl

/-- The `k`-th off-diagonal entry `‖p_{k+1}‖_w / ‖p_k‖_w` from `symSpecAlgRec`. -/
noncomputable def symSpecAlgOffDiag {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (jacobiPolyNormSq lam (jacobiWeight lam) (symSpecAlgPoly lam (k + 1))) /
    Real.sqrt (jacobiPolyNormSq lam (jacobiWeight lam) (symSpecAlgPoly lam k))

/-- Definitional expansion of `symSpecAlgOffDiag`. -/
theorem symSpecAlgOffDiag_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    symSpecAlgOffDiag lam k =
      Real.sqrt (jacobiPolyNormSq lam (jacobiWeight lam) (symSpecAlgPoly lam (k + 1))) /
        Real.sqrt (jacobiPolyNormSq lam (jacobiWeight lam) (symSpecAlgPoly lam k)) := rfl

private lemma jacobiWeight_rev_of_sym {n : ℕ} {lam : Fin n → ℝ}
    (hsym : IsSymmetricSpectrum lam) (j : Fin n) :
    jacobiWeight lam j.rev = jacobiWeight lam j := by
  rw [jacobiWeight_def, jacobiWeight_def]; congr 1
  refine Finset.prod_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.rev_eq_iff.mp h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun i hi ↦ ⟨i.rev, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.rev_injective h), Finset.mem_univ _⟩,
      Fin.rev_rev i⟩) fun i _ ↦ ?_
  rw [hsym j, hsym i, show -lam j - lam i = -(lam j - -lam i) by ring, abs_neg]

private lemma jacobiPolyInner_eq_zero_of_parity {n : ℕ} {lam w : Fin n → ℝ}
    (hsym : IsSymmetricSpectrum lam) (hw : ∀ j : Fin n, w j.rev = w j)
    {f g : ℝ[X]} {s₁ s₂ : ℝ} (hf : ∀ t : ℝ, f.eval (-t) = s₁ * f.eval t)
    (hg : ∀ t : ℝ, g.eval (-t) = s₂ * g.eval t) (hs : s₁ * s₂ = -1) :
    jacobiPolyInner lam w f g = 0 := by
  have hneg : jacobiPolyInner lam w f g = -jacobiPolyInner lam w f g := by
    rw [jacobiPolyInner_def]
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm fun j ↦ f.eval (lam j) * g.eval (lam j) * w j]
    rw [← neg_one_mul, ← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Fin.revPerm_apply, hsym j, hw j, hf (lam j), hg (lam j)]; ring
  linarith

private lemma symSpecAlgRec_eq_deBoorGolubRec_and_parity {n : ℕ} {lam : Fin n → ℝ}
    (hsym : IsSymmetricSpectrum lam) (k : ℕ) :
    symSpecAlgRec lam k = deBoorGolubRec lam (jacobiWeight lam) k ∧
      (∀ t : ℝ, (symSpecAlgRec lam k).1.eval (-t) = (-1 : ℝ) ^ k * (symSpecAlgRec lam k).1.eval t) ∧
      (∀ t : ℝ, (symSpecAlgRec lam k).2.eval (-t) =
        (-1 : ℝ) ^ (k + 1) * (symSpecAlgRec lam k).2.eval t) := by
  set w := jacobiWeight lam; have hw := jacobiWeight_rev_of_sym hsym
  induction k with
  | zero =>
    have hX1 := jacobiPolyInner_eq_zero_of_parity hsym hw (s₁ := -1) (s₂ := 1)
      (f := X * 1) (g := 1) (fun _ ↦ by simp) (fun _ ↦ by simp) (by norm_num)
    refine ⟨?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    rw [symSpecAlgRec_zero, deBoorGolubRec_zero, hX1, zero_div, C_0, sub_zero]
  | succ m ih =>
    rcases ih with ⟨hrec, hp1, hp2⟩
    have hXp2 : ∀ t : ℝ, (X * (symSpecAlgRec lam m).2).eval (-t) =
        (-((-1 : ℝ) ^ (m + 1))) * (X * (symSpecAlgRec lam m).2).eval t := fun t ↦ by
      rw [eval_mul, eval_X, hp2 t, eval_mul, eval_X]; ring
    have ha1 := jacobiPolyInner_eq_zero_of_parity hsym hw hXp2 hp2 (by
      rw [neg_mul, ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow])
    refine ⟨?_, hp2, fun t ↦ ?_⟩
    · rw [symSpecAlgRec_succ, deBoorGolubRec_succ, ← hrec]; dsimp only
      rw [ha1, zero_div, C_0, sub_zero]
    · rw [symSpecAlgRec_succ]; dsimp only
      simp only [eval_sub, eval_mul, eval_X, eval_C, hp2 t, hp1 t]
      rw [show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add, neg_one_sq, mul_one],
        show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by rw [pow_succ]; ring]; ring

/-- For any symmetric spectrum `lam`, `symSpecAlgOffDiag lam k` coincides with
`deBoorGolubOffDiag lam (jacobiWeight lam) k`. -/
theorem symSpecAlgOffDiag_eq_deBoorGolubOffDiag {n : ℕ} {lam : Fin n → ℝ}
    (hsym : IsSymmetricSpectrum lam) (k : ℕ) :
    symSpecAlgOffDiag lam k = deBoorGolubOffDiag lam (jacobiWeight lam) k := by
  have hp (r : ℕ) : symSpecAlgPoly lam r = deBoorGolubPoly lam (jacobiWeight lam) r := by
    rw [symSpecAlgPoly_def, deBoorGolubPoly_def,
      (symSpecAlgRec_eq_deBoorGolubRec_and_parity hsym r).1]
  rw [symSpecAlgOffDiag_def, deBoorGolubOffDiag_def, hp k, hp (k + 1)]

/-- Every persymmetric Jacobi matrix with symmetric ordered eigenvalues `lam` equals
`symTridiag n 0 (fun i ↦ symSpecAlgOffDiag lam i.1)`. -/
theorem IsPersymmetricJacobiMatrix.eq_symTridiag_symSpecAlg {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsPersymmetricJacobiMatrix)
    (hsym : IsSymmetricSpectrum hJ.isJacobiMatrix.orderedEigenvalues) :
    J = symTridiag n 0 (fun i ↦ symSpecAlgOffDiag hJ.isJacobiMatrix.orderedEigenvalues i.1) := by
  set lam := hJ.isJacobiMatrix.orderedEigenvalues
  have hrec := hJ.eq_deBoorGolubMatrix; rw [deBoorGolubMatrix_def] at hrec
  have hdiag : (fun i : Fin n ↦ deBoorGolubDiag lam (jacobiWeight lam) i.1) = 0 := by
    ext i; have hi := congrFun (congrFun hrec i) i; rw [symTridiag_apply_self] at hi
    rw [← hi, hJ.diag_eq_zero_of_isSymmetricSpectrum hsym i, Pi.zero_apply]
  have hoff : (fun i : Fin (n - 1) ↦ deBoorGolubOffDiag lam (jacobiWeight lam) i.1) =
      fun i ↦ symSpecAlgOffDiag lam i.1 := by
    ext i; exact (symSpecAlgOffDiag_eq_deBoorGolubOffDiag hsym i.1).symm
  rw [hrec, hdiag, hoff]

/-- First off-diagonal weight `b_1 = x z / √(x^2 - y^2 + z^2)` of `jacobi7 x y z`. -/
noncomputable def jacobi7B1 (x y z : ℝ) : ℝ := x * z / Real.sqrt (x ^ 2 - y ^ 2 + z ^ 2)

/-- Definitional expansion of `jacobi7B1`. -/
theorem jacobi7B1_def (x y z : ℝ) :
    jacobi7B1 x y z = x * z / Real.sqrt (x ^ 2 - y ^ 2 + z ^ 2) := rfl

/-- Second off-diagonal weight `b_2 = √(((y^2 - x^2)(z^2 - y^2)) / (x^2 - y^2 + z^2))`. -/
noncomputable def jacobi7B2 (x y z : ℝ) : ℝ :=
  Real.sqrt (((y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2)) / (x ^ 2 - y ^ 2 + z ^ 2))

/-- Definitional expansion of `jacobi7B2`. -/
theorem jacobi7B2_def (x y z : ℝ) : jacobi7B2 x y z =
    Real.sqrt (((y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2)) / (x ^ 2 - y ^ 2 + z ^ 2)) := rfl

/-- Third (middle) off-diagonal weight `b_3 = √((x^2 - y^2 + z^2) / 2)` of `jacobi7 x y z`. -/
noncomputable def jacobi7B3 (x y z : ℝ) : ℝ := Real.sqrt ((x ^ 2 - y ^ 2 + z ^ 2) / 2)

/-- Definitional expansion of `jacobi7B3`. -/
theorem jacobi7B3_def (x y z : ℝ) :
    jacobi7B3 x y z = Real.sqrt ((x ^ 2 - y ^ 2 + z ^ 2) / 2) := rfl

/-- Explicit `7 × 7` zero-diagonal persymmetric tridiagonal matrix with spectrum `{0, ±x, ±y, ±z}`.
-/
noncomputable def jacobi7 (x y z : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  symTridiag 7 0 ![jacobi7B1 x y z, jacobi7B2 x y z, jacobi7B3 x y z,
    jacobi7B3 x y z, jacobi7B2 x y z, jacobi7B1 x y z]

/-- Definitional expansion of `jacobi7`. -/
theorem jacobi7_def (x y z : ℝ) :
    jacobi7 x y z = symTridiag 7 0 ![jacobi7B1 x y z, jacobi7B2 x y z, jacobi7B3 x y z,
      jacobi7B3 x y z, jacobi7B2 x y z, jacobi7B1 x y z] := rfl

private lemma jacobi7_denom_pos {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < x ^ 2 - y ^ 2 + z ^ 2 := by have := hx.trans hxy; nlinarith [sq_pos_of_pos hx]

private lemma jacobi7_nz_facts {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 2 ≠ 0 ∧ y ^ 2 ≠ 0 ∧ z ^ 2 ≠ 0 ∧
      y ^ 2 - x ^ 2 ≠ 0 ∧ z ^ 2 - x ^ 2 ≠ 0 ∧ z ^ 2 - y ^ 2 ≠ 0 ∧
      x ^ 2 - y ^ 2 + z ^ 2 ≠ 0 ∧ 2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2) ≠ 0 := by
  have hy := hx.trans hxy; have hz := hy.trans hyz; have hD := jacobi7_denom_pos hx hxy hyz
  obtain ⟨hyx, hzx, hzy⟩ : 0 < y ^ 2 - x ^ 2 ∧ 0 < z ^ 2 - x ^ 2 ∧ 0 < z ^ 2 - y ^ 2 :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  exact ⟨hx.ne', hy.ne', hz.ne', (sq_pos_of_pos hx).ne', (sq_pos_of_pos hy).ne',
    (sq_pos_of_pos hz).ne', hyx.ne', hzx.ne', hzy.ne', hD.ne', by positivity⟩

/-- Positivity of `jacobi7B1 x y z` when `0 < x < y < z`. -/
theorem jacobi7B1_pos {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < jacobi7B1 x y z :=
  div_pos (mul_pos hx (by linarith)) (Real.sqrt_pos.mpr (jacobi7_denom_pos hx hxy hyz))

/-- Positivity of `jacobi7B2 x y z` when `0 < x < y < z`. -/
theorem jacobi7B2_pos {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < jacobi7B2 x y z :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by nlinarith) (by nlinarith)) (jacobi7_denom_pos hx hxy hyz))

/-- Positivity of `jacobi7B3 x y z` when `0 < x < y < z`. -/
theorem jacobi7B3_pos {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < jacobi7B3 x y z := Real.sqrt_pos.mpr (div_pos (jacobi7_denom_pos hx hxy hyz) two_pos)

/-- For `0 < x < y < z`, `jacobi7 x y z` is a persymmetric Jacobi matrix. -/
theorem isPersymmetricJacobiMatrix_jacobi7 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (jacobi7 x y z).IsPersymmetricJacobiMatrix := by
  rw [jacobi7_def, isPersymmetricJacobiMatrix_symTridiag_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_⟩
  · fin_cases i <;> first | exact jacobi7B1_pos hx hxy hyz |
      exact jacobi7B2_pos hx hxy hyz | exact jacobi7B3_pos hx hxy hyz
  · fin_cases i <;> rfl

/-- Exact factored characteristic polynomial of `jacobi7 x y z` for `0 < x < y < z`. -/
theorem charpoly_jacobi7 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (jacobi7 x y z).charpoly =
      X * (X ^ 2 - C (x ^ 2)) * (X ^ 2 - C (y ^ 2)) * (X ^ 2 - C (z ^ 2)) := by
  set D := x ^ 2 - y ^ 2 + z ^ 2; have hD : 0 < D := jacobi7_denom_pos hx hxy hyz
  have hD_ne : D ≠ 0 := hD.ne'
  set b : Fin 6 → ℝ := ![jacobi7B1 x y z, jacobi7B2 x y z, jacobi7B3 x y z,
    jacobi7B3 x y z, jacobi7B2 x y z, jacobi7B1 x y z]
  let p := jacobiRecPoly (0 : Fin 7 → ℝ) b
  have hb_ne : ∀ i : Fin 6, b i ≠ 0 := fun i ↦ by
    fin_cases i <;> first | exact (jacobi7B1_pos hx hxy hyz).ne' |
      exact (jacobi7B2_pos hx hxy hyz).ne' | exact (jacobi7B3_pos hx hxy hyz).ne'
  have hb1_sq : (jacobi7B1 x y z) ^ 2 = x ^ 2 * z ^ 2 / D := by
    rw [jacobi7B1_def, div_pow, mul_pow, Real.sq_sqrt hD.le]
  have hb2_sq : (jacobi7B2 x y z) ^ 2 = (y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) / D := by
    rw [jacobi7B2_def, Real.sq_sqrt (div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) hD.le)]
  have hb3_sq : (jacobi7B3 x y z) ^ 2 = D / 2 := by
    rw [jacobi7B3_def, Real.sq_sqrt (div_nonneg hD.le two_pos.le)]
  have hstep (k : ℕ) (hk : k < 6) : p (k + 2) = X * p (k + 1) - C ((b ⟨k, hk⟩) ^ 2) * p k := by
    dsimp [p]; rw [jacobiRecPoly_add_two]
    simp only [show k + 1 < 7 by omega, show k < 7 - 1 from hk, ↓reduceDIte, Pi.zero_apply,
      C_0, sub_zero]
  have hp0 : p 0 = 1 := jacobiRecPoly_zero _ _
  have hp1 : p 1 = X := by
    rw [show p 1 = jacobiRecPoly (0 : Fin 7 → ℝ) b 1 from rfl, jacobiRecPoly_one]; simp
  have hCD (u : ℝ) : C D * C (u / D) = C u := by rw [← C_mul, mul_div_cancel₀ _ hD_ne]
  have hC2D : C (2 : ℝ) * C (D / 2) = C D := by rw [← C_mul, mul_div_cancel₀ _ two_ne_zero]
  have hp2 : C D * p 2 = C D * X ^ 2 - C (x ^ 2 * z ^ 2) := by
    rw [hstep 0 (by omega), hp1, hp0, show b ⟨0, by omega⟩ = jacobi7B1 x y z from rfl, hb1_sq,
      mul_sub, mul_one, ← mul_assoc, hCD]; ring
  have hp3 : p 3 = X ^ 3 - C (y ^ 2) * X := mul_left_cancel₀ (C_ne_zero.mpr hD_ne) (by
    rw [hstep 1 (by omega), show (1 + 1 : ℕ) = 2 from rfl, hp1,
      show b ⟨1, by omega⟩ = jacobi7B2 x y z from rfl, hb2_sq, mul_sub,
      show C D * (X * p 2) = X * (C D * p 2) by ring, hp2, ← mul_assoc, hCD]
    simp only [D, C_add, C_sub, C_mul, C_pow]; ring)
  have hp4 : C (2 : ℝ) * p 4 =
      C (2 : ℝ) * X ^ 4 - C (x ^ 2 + y ^ 2 + z ^ 2) * X ^ 2 + C (x ^ 2 * z ^ 2) :=
    mul_left_cancel₀ (C_ne_zero.mpr hD_ne) (by
      rw [hstep 2 (by omega), show (2 + 1 : ℕ) = 3 from rfl,
        show b ⟨2, by omega⟩ = jacobi7B3 x y z from rfl, hb3_sq, mul_sub, mul_sub,
        show C D * (C 2 * (X * p 3)) = C D * C 2 * X * p 3 by ring,
        show C D * (C 2 * (C (D / 2) * p 2)) = (C 2 * C (D / 2)) * (C D * p 2) by ring,
        hC2D, hp3, hp2]
      simp only [D, C_add, C_sub, C_mul, C_pow, C_ofNat]; ring)
  have hp5 : C (2 : ℝ) * p 5 =
      C (2 : ℝ) * X ^ 5 - C (2 * (x ^ 2 + z ^ 2)) * X ^ 3 + C (x ^ 2 * z ^ 2 + y ^ 2 * D) * X := by
    rw [hstep 3 (by omega), show (3 + 1 : ℕ) = 4 from rfl,
      show b ⟨3, by omega⟩ = jacobi7B3 x y z from rfl, hb3_sq, mul_sub,
      mul_left_comm (C (2 : ℝ)) X _, ← mul_assoc (C (2 : ℝ)), hC2D, hp4, hp3]
    simp only [D, C_add, C_sub, C_mul, C_pow, C_ofNat]; ring
  have hmul : C (2 * D) * p 7 =
      C (2 * D) * (X * (X ^ 2 - C (x ^ 2)) * (X ^ 2 - C (y ^ 2)) * (X ^ 2 - C (z ^ 2))) := by
    rw [hstep 5 (by omega), show (5 + 1 : ℕ) = 6 from rfl, hstep 4 (by omega),
      show (4 + 1 : ℕ) = 5 from rfl, show b ⟨5, by omega⟩ = jacobi7B1 x y z from rfl,
      show b ⟨4, by omega⟩ = jacobi7B2 x y z from rfl, hb1_sq, hb2_sq, C_mul,
      show C 2 * C D * (X * (X * p 5 - C ((y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) / D) * p 4) -
          C (x ^ 2 * z ^ 2 / D) * p 5) =
        C D * X ^ 2 * (C 2 * p 5) - (C D * C ((y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) / D)) * X *
          (C 2 * p 4) - (C D * C (x ^ 2 * z ^ 2 / D)) * (C 2 * p 5) by ring, hCD, hCD, hp5, hp4]
    simp only [D, C_add, C_sub, C_mul, C_pow, C_ofNat]; ring
  rw [jacobi7_def, ← jacobiRecPoly_last_eq_charpoly (0 : Fin 7 → ℝ) b hb_ne]
  exact mul_left_cancel₀ (C_ne_zero.mpr (by positivity)) hmul

private lemma strictMono_fin_eq_id {n : ℕ} (σ : Fin n → Fin n) (hσ : StrictMono σ) (i : Fin n) :
    σ i = i := by
  have hge : ∀ (f : Fin n → Fin n), StrictMono f →
      ∀ k : ℕ, (hk : k < n) → k ≤ (f ⟨k, hk⟩).1 := fun f hf k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt := hf (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
      have := ih (by omega); rw [Fin.lt_def] at hlt; omega
  have h1 : i.1 ≤ (σ i).1 := by simpa only [Fin.eta] using hge σ hσ i.1 i.isLt
  have h2 : i.rev.1 ≤ (σ i).rev.1 := by
    simpa only [Fin.eta, Fin.rev_rev] using hge (fun j ↦ (σ j.rev).rev) (fun a b hab ↦ by
      simp only [Fin.lt_def, Fin.val_rev] at hab ⊢
      have := hσ (Fin.lt_def.mpr (show b.rev.1 < a.rev.1 by simp [Fin.val_rev]; omega))
      rw [Fin.lt_def] at this; omega) i.rev.1 i.rev.isLt
  rw [Fin.val_rev, Fin.val_rev] at h2
  exact Fin.ext (by have := i.2; have := (σ i).2; omega)

private lemma prod_univ_seven {M : Type*} [CommMonoid M] (f : Fin 7 → M) :
    ∏ i : Fin 7, f i = f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * f 6))))) := by
  rw [show (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  (iterate 6 rw [Finset.prod_insert (by decide)]); rw [Finset.prod_singleton]

private lemma sum_univ_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [show (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  (iterate 6 rw [Finset.sum_insert (by decide)]); rw [Finset.sum_singleton]

/-- Ordered eigenvalues of `jacobi7 x y z` equal `symmetricSevenSpectrum x y z`. -/
theorem orderedEigenvalues_jacobi7 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (isPersymmetricJacobiMatrix_jacobi7 hx hxy hyz).isJacobiMatrix.orderedEigenvalues =
      symmetricSevenSpectrum x y z := by
  set hJ := (isPersymmetricJacobiMatrix_jacobi7 hx hxy hyz).isJacobiMatrix
  have hprod : (∏ k : Fin 7, (X - C (hJ.orderedEigenvalues k))) =
      ∏ k : Fin 7, (X - C (symmetricSevenSpectrum x y z k)) := by
    rw [← hJ.charpoly_eq_prod_orderedEigenvalues, charpoly_jacobi7 hx hxy hyz, prod_univ_seven]
    simp only [symmetricSevenSpectrum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, C_neg, C_0, sub_zero, C_pow]; ring
  have hex : ∀ i : Fin 7,
      ∃ k : Fin 7, hJ.orderedEigenvalues k = symmetricSevenSpectrum x y z i := fun i ↦ by
    have hev := congrArg (Polynomial.eval (symmetricSevenSpectrum x y z i)) hprod
    simp only [eval_prod, eval_sub, eval_X, eval_C] at hev
    have hrhs : (∏ k : Fin 7,
        (symmetricSevenSpectrum x y z i - symmetricSevenSpectrum x y z k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hrhs, Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨k, _, hk⟩; exact ⟨k, (sub_eq_zero.mp hk).symm⟩
  let σ : Fin 7 → Fin 7 := fun i ↦ (hex i).choose
  have hσ_spec : ∀ i : Fin 7, hJ.orderedEigenvalues (σ i) = symmetricSevenSpectrum x y z i :=
    fun i ↦ (hex i).choose_spec
  have hσ_strict : StrictMono σ := fun i j hij ↦
    hJ.orderedEigenvalues_strictMono.lt_iff_lt.mp
      (by rw [hσ_spec, hσ_spec]; exact symmetricSevenSpectrum_strictMono hx hxy hyz hij)
  ext i; rw [← hσ_spec i, strictMono_fin_eq_id σ hσ_strict i]

/-- Hochstadt uniqueness specialization for `jacobi7 x y z`. -/
theorem eq_jacobi7_of_spectrum {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    {J : Matrix (Fin 7) (Fin 7) ℝ} (hJ : J.IsPersymmetricJacobiMatrix)
    (heig : hJ.isJacobiMatrix.orderedEigenvalues = symmetricSevenSpectrum x y z) :
    J = jacobi7 x y z :=
  Matrix.hochstadt_uniqueness hJ (isPersymmetricJacobiMatrix_jacobi7 hx hxy hyz)
    (heig.trans (orderedEigenvalues_jacobi7 hx hxy hyz).symm)

/-- Closed-form first-qubit survival amplitude `A(t) = ⟨exp (-i t J) e_0, e_0⟩` of `jacobi7 x y z`.
-/
noncomputable def amp7 (x y z t : ℝ) : ℝ :=
  ((y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) +
      y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) * Real.cos (x * t) +
      x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2) * Real.cos (y * t) +
      x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2) * Real.cos (z * t)) /
    (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2))

/-- Definitional expansion of `amp7`. -/
theorem amp7_def (x y z t : ℝ) :
    amp7 x y z t = ((y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) +
        y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) * Real.cos (x * t) +
        x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2) * Real.cos (y * t) +
        x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2) * Real.cos (z * t)) /
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) := rfl

/-- Normalized spectral cosine coefficients `c_k` (`k : Fin 4`) for `0, x, y, z`. -/
noncomputable def coeff7 (x y z : ℝ) (k : Fin 4) : ℝ :=
  let lamSq : Fin 4 → ℝ := ![0, x ^ 2, y ^ 2, z ^ 2]
  let unnorm : Fin 4 → ℝ := fun j ↦ (∏ i ∈ Finset.univ.erase j, |lamSq j - lamSq i|)⁻¹
  unnorm k / ∑ j : Fin 4, unnorm j

/-- Definitional expansion of `coeff7`. -/
theorem coeff7_def (x y z : ℝ) (k : Fin 4) :
    coeff7 x y z k =
      let lamSq : Fin 4 → ℝ := ![0, x ^ 2, y ^ 2, z ^ 2]
      let unnorm : Fin 4 → ℝ := fun j ↦ (∏ i ∈ Finset.univ.erase j, |lamSq j - lamSq i|)⁻¹
      unnorm k / ∑ j : Fin 4, unnorm j := rfl

private lemma prod_erase_abs_sub {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    ∏ i ∈ Finset.univ.erase k, |v k - v i| =
      ∏ i : Fin m, if i = k then (1 : ℝ) else |v k - v i| := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left_iff.mpr (by simp),
    one_mul]
  exact Finset.prod_congr rfl fun i hi ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1).symm

private lemma coeff7_unnorm_vals {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    let lamSq : Fin 4 → ℝ := ![0, x ^ 2, y ^ 2, z ^ 2]
    let unnorm : Fin 4 → ℝ := fun j ↦ (∏ i ∈ Finset.univ.erase j, |lamSq j - lamSq i|)⁻¹
    unnorm 0 = (x ^ 2 * y ^ 2 * z ^ 2)⁻¹ ∧
      unnorm 1 = (x ^ 2 * (y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2))⁻¹ ∧
      unnorm 2 = (y ^ 2 * (y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2))⁻¹ ∧
      unnorm 3 = (z ^ 2 * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2))⁻¹ := by
  dsimp only; have hy := hx.trans hxy; have hz := hy.trans hyz
  have hx2 := sq_pos_of_pos hx; have hy2 := sq_pos_of_pos hy; have hz2 := sq_pos_of_pos hz
  obtain ⟨hyx, hzx, hzy⟩ : 0 < y ^ 2 - x ^ 2 ∧ 0 < z ^ 2 - x ^ 2 ∧ 0 < z ^ 2 - y ^ 2 :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  simp_rw [prod_erase_abs_sub (![0, x ^ 2, y ^ 2, z ^ 2] : Fin 4 → ℝ)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_sub, sub_zero, abs_neg]
  · rw [abs_of_pos hx2, abs_of_pos hy2, abs_of_pos hz2, mul_assoc]
  · rw [abs_of_pos hx2, abs_sub_comm (x ^ 2) (y ^ 2), abs_sub_comm (x ^ 2) (z ^ 2),
      abs_of_pos hyx, abs_of_pos hzx]
  · rw [abs_of_pos hy2, abs_of_pos hyx, abs_sub_comm (y ^ 2) (z ^ 2), abs_of_pos hzy]
  · rw [abs_of_pos hz2, abs_of_pos hzx, abs_of_pos hzy]

private lemma coeff7_eq_vals {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    let D := 2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)
    coeff7 x y z 0 = ((y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2)) / D ∧
      coeff7 x y z 1 = (y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2)) / D ∧
      coeff7 x y z 2 = (x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2)) / D ∧
      coeff7 x y z 3 = (x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2)) / D := by
  dsimp only; obtain ⟨u0, u1, u2, u3⟩ := coeff7_unnorm_vals hx hxy hyz; dsimp only at u0 u1 u2 u3
  obtain ⟨hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy, _, hD⟩ := jacobi7_nz_facts hx hxy hyz
  have hsum : (∑ j : Fin 4,
      (∏ i ∈ Finset.univ.erase j, |(![0, x ^ 2, y ^ 2, z ^ 2] : Fin 4 → ℝ) j -
        ![0, x ^ 2, y ^ 2, z ^ 2] i|)⁻¹) =
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) /
        (x ^ 2 * y ^ 2 * z ^ 2 * (y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2)) := by
    rw [Fin.sum_univ_four, u0, u1, u2, u3]
    field_simp [hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy]; ring
  simp only [coeff7_def]; rw [hsum]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [u0]; rw [u1]; rw [u2]; rw [u3]] <;>
    field_simp [hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy, hD]

/-- Closed-form expression for `coeff7 x y z 0` when `0 < x < y < z`. -/
theorem coeff7_zero_eq {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 0 = ((y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2)) /
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) := (coeff7_eq_vals hx hxy hyz).1

/-- Closed-form expression for `coeff7 x y z 1` when `0 < x < y < z`. -/
theorem coeff7_one_eq {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 1 = (y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2)) /
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) := (coeff7_eq_vals hx hxy hyz).2.1

/-- Closed-form expression for `coeff7 x y z 2` when `0 < x < y < z`. -/
theorem coeff7_two_eq {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 2 = (x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2)) /
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) := (coeff7_eq_vals hx hxy hyz).2.2.1

/-- Closed-form expression for `coeff7 x y z 3` when `0 < x < y < z`. -/
theorem coeff7_three_eq {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    coeff7 x y z 3 = (x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2)) /
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) := (coeff7_eq_vals hx hxy hyz).2.2.2

/-- Cosine-series expansion of `amp7 x y z t` in terms of `coeff7 x y z`. -/
theorem amp7_eq_sum_coeff7 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    amp7 x y z t = coeff7 x y z 0 + coeff7 x y z 1 * Real.cos (x * t) +
      coeff7 x y z 2 * Real.cos (y * t) + coeff7 x y z 3 * Real.cos (z * t) := by
  rw [amp7_def, coeff7_zero_eq hx hxy hyz, coeff7_one_eq hx hxy hyz, coeff7_two_eq hx hxy hyz,
    coeff7_three_eq hx hxy hyz]; ring

/-- Normalization `amp7 x y z 0 = 1` when `0 < x < y < z`. -/
theorem amp7_zero {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) : amp7 x y z 0 = 1 := by
  rw [amp7_def]; simp only [mul_zero, Real.cos_zero, mul_one]
  obtain ⟨_, hyn, _, _, _, _, _, hzx, _, hD1, hD⟩ := jacobi7_nz_facts hx hxy hyz
  field_simp [hyn, hzx, hD1, hD]; ring

private lemma jacobiWeight_symmetricSevenSpectrum {x y z : ℝ} (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) :
    let lam := symmetricSevenSpectrum x y z
    jacobiWeight lam 3 = (x ^ 2 * y ^ 2 * z ^ 2)⁻¹ ∧
      jacobiWeight lam 4 = (2 * x ^ 2 * (y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2))⁻¹ ∧
      jacobiWeight lam 5 = (2 * y ^ 2 * (y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2))⁻¹ ∧
      jacobiWeight lam 6 = (2 * z ^ 2 * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2))⁻¹ := by
  dsimp only; have hyp := hx.trans hxy; have hzp := hyp.trans hyz
  obtain ⟨hyxp, hzx_p, hzy_p⟩ : 0 < y - x ∧ 0 < z - x ∧ 0 < z - y :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hxy_ne, hxz_ne, hyz_ne⟩ : x + y ≠ 0 ∧ x + z ≠ 0 ∧ y + z ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy, _, _⟩ := jacobi7_nz_facts hx hxy hyz
  simp_rw [jacobiWeight_def, prod_erase_abs_sub (symmetricSevenSpectrum x y z)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [prod_univ_seven, symmetricSevenSpectrum_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one,
      zero_sub, sub_zero, sub_neg_eq_add, abs_neg]
  · rw [abs_of_pos hx, abs_of_pos hyp, abs_of_pos hzp]; ring_nf
  · rw [abs_of_pos hx, abs_of_pos (by linarith : 0 < x + x), abs_of_pos (by linarith : 0 < x + y),
      abs_of_pos (by linarith : 0 < x + z), abs_sub_comm x y, abs_sub_comm x z,
      abs_of_pos hyxp, abs_of_pos hzx_p]
    field_simp [hxn, hyxp.ne', hzx_p.ne', hxy_ne, hxz_ne, hx2, hyx, hzx]; ring
  · rw [abs_of_pos hyp, abs_of_pos hyxp, abs_of_pos (by linarith : 0 < y + x),
      abs_of_pos (by linarith : 0 < y + y), abs_of_pos (by linarith : 0 < y + z),
      abs_sub_comm y z, abs_of_pos hzy_p]
    field_simp [hyn, hyxp.ne', hzy_p.ne', hxy_ne, hyz_ne, hy2, hyx, hzy]; ring
  · rw [abs_of_pos hzp, abs_of_pos hzx_p, abs_of_pos hzy_p,
      abs_of_pos (by linarith : 0 < z + x), abs_of_pos (by linarith : 0 < z + y),
      abs_of_pos (by linarith : 0 < z + z)]
    field_simp [hzn, hzx_p.ne', hzy_p.ne', hxz_ne, hyz_ne, hz2, hzx, hzy]; ring

private lemma orderedEigenvector_sq_zero_jacobi7 {x y z : ℝ} (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) :
    let u := (isPersymmetricJacobiMatrix_jacobi7 hx hxy hyz).isJacobiMatrix.orderedEigenvector
    (u 3 0) ^ 2 = coeff7 x y z 0 ∧
      (u 2 0) ^ 2 = coeff7 x y z 1 / 2 ∧ (u 4 0) ^ 2 = coeff7 x y z 1 / 2 ∧
      (u 1 0) ^ 2 = coeff7 x y z 2 / 2 ∧ (u 5 0) ^ 2 = coeff7 x y z 2 / 2 ∧
      (u 0 0) ^ 2 = coeff7 x y z 3 / 2 ∧ (u 6 0) ^ 2 = coeff7 x y z 3 / 2 := by
  dsimp only
  set hPJ := isPersymmetricJacobiMatrix_jacobi7 hx hxy hyz; set hJ := hPJ.isJacobiMatrix
  have heig := orderedEigenvalues_jacobi7 hx hxy hyz
  have hrev_w := jacobiWeight_rev_of_sym (isSymmetricSpectrum_symmetricSevenSpectrum x y z)
  obtain ⟨w3, w4, w5, w6⟩ := jacobiWeight_symmetricSevenSpectrum hx hxy hyz
  obtain ⟨hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy, _, hD⟩ := jacobi7_nz_facts hx hxy hyz
  have hsum_w : ∑ j : Fin 7, jacobiWeight (symmetricSevenSpectrum x y z) j =
      (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) /
        (x ^ 2 * y ^ 2 * z ^ 2 * (y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2)) := by
    rw [sum_univ_seven, show (0 : Fin 7) = (6 : Fin 7).rev from rfl,
      show (1 : Fin 7) = (5 : Fin 7).rev from rfl, show (2 : Fin 7) = (4 : Fin 7).rev from rfl,
      hrev_w 6, hrev_w 5, hrev_w 4, w3, w4, w5, w6]
    field_simp [hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy]; ring
  have hsq (k : Fin 7) : (hJ.orderedEigenvector k 0) ^ 2 =
      jacobiWeight (symmetricSevenSpectrum x y z) k /
        ∑ j : Fin 7, jacobiWeight (symmetricSevenSpectrum x y z) j := by
    simpa only [heig] using hPJ.orderedEigenvector_sq_zero_eq_div k
  have hsq_rev (k : Fin 7) :
      (hJ.orderedEigenvector k.rev 0) ^ 2 = (hJ.orderedEigenvector k 0) ^ 2 := by
    rw [hsq k.rev, hsq k, hrev_w k]
  obtain ⟨hu3, hu4, hu5, hu6⟩ : (hJ.orderedEigenvector 3 0) ^ 2 = coeff7 x y z 0 ∧
      (hJ.orderedEigenvector 4 0) ^ 2 = coeff7 x y z 1 / 2 ∧
      (hJ.orderedEigenvector 5 0) ^ 2 = coeff7 x y z 2 / 2 ∧
      (hJ.orderedEigenvector 6 0) ^ 2 = coeff7 x y z 3 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [rw [hsq 3, w3, coeff7_zero_eq hx hxy hyz]; rw [hsq 4, w4, coeff7_one_eq hx hxy hyz];
       rw [hsq 5, w5, coeff7_two_eq hx hxy hyz]; rw [hsq 6, w6, coeff7_three_eq hx hxy hyz]] <;>
      rw [hsum_w] <;> field_simp [hxn, hyn, hzn, hx2, hy2, hz2, hyx, hzx, hzy, hD]
  exact ⟨hu3, by simpa using (hsq_rev 4).trans hu4, hu4,
    by simpa using (hsq_rev 5).trans hu5, hu5, by simpa using (hsq_rev 6).trans hu6, hu6⟩

private lemma aeval_jacobi7_mulVec_single_zero {x y z : ℝ} (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (f : ℝ[X]) :
    (Polynomial.aeval (jacobi7 x y z) f *ᵥ Pi.single 0 1) 0 =
      coeff7 x y z 0 * f.eval 0 + coeff7 x y z 1 * ((f.eval (-x) + f.eval x) / 2) +
        coeff7 x y z 2 * ((f.eval (-y) + f.eval y) / 2) +
        coeff7 x y z 3 * ((f.eval (-z) + f.eval z) / 2) := by
  set hJ := (isPersymmetricJacobiMatrix_jacobi7 hx hxy hyz).isJacobiMatrix
  have hdot := hJ.dotProduct_aeval_single_zero f 1
  rw [map_one, one_mulVec, dotProduct_single, mul_one, jacobiPolyInner_def, sum_univ_seven] at hdot
  obtain ⟨u3, u2, u4, u1, u5, u0, u6⟩ := orderedEigenvector_sq_zero_jacobi7 hx hxy hyz
  dsimp only at u3 u2 u4 u1 u5 u0 u6
  rw [hdot]; simp only [eval_one, mul_one, orderedEigenvalues_jacobi7 hx hxy hyz,
    symmetricSevenSpectrum_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [u0, u1, u2, u3, u4, u5, u6]; ring

private lemma map_complex_poly_eval_zero (J : Matrix (Fin 7) (Fin 7) ℝ) (f : ℝ[X]) :
    (Polynomial.aeval (J.map Complex.ofReal) (f.map Complex.ofRealHom) *ᵥ Pi.single 0 1) 0 =
      (((Polynomial.aeval J f *ᵥ Pi.single 0 1) 0 : ℝ) : ℂ) := by
  rw [show J.map Complex.ofReal = J.map Complex.ofRealHom from rfl, Matrix.aeval_map]
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Complex.ofRealHom_eq_coe]

/-- Repaired Sylvester inner product for the `0` eigenvalue projection of `jacobi7 x y z`. -/
theorem sylvester_inner_zero {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    let JC := (jacobi7 x y z).map Complex.ofReal
    ((-(1 / ((x : ℂ) ^ 2 * (y : ℂ) ^ 2 * (z : ℂ) ^ 2)) •
        ((JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (y : ℂ) ^ 2 • 1) *
          (JC ^ 2 - (z : ℂ) ^ 2 • 1))) *ᵥ Pi.single 0 1) 0 =
      (((y ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) / (2 * y ^ 2 * (x ^ 2 - y ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
  dsimp only; set JC := (jacobi7 x y z).map Complex.ofReal
  let f : ℝ[X] := (X ^ 2 - C (x ^ 2)) * (X ^ 2 - C (y ^ 2)) * (X ^ 2 - C (z ^ 2))
  have hf_map : (JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (y : ℂ) ^ 2 • 1) *
      (JC ^ 2 - (z : ℂ) ^ 2 • 1) = Polynomial.aeval JC (f.map Complex.ofRealHom) := by
    simp only [f, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.ofRealHom_eq_coe, map_mul, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow]
  rw [hf_map, smul_mulVec, Pi.smul_apply, smul_eq_mul, map_complex_poly_eval_zero,
    aeval_jacobi7_mulVec_single_zero hx hxy hyz f]
  simp only [f, eval_mul, eval_sub, eval_pow, eval_X, eval_C, zero_pow two_ne_zero, zero_sub,
    neg_sq, sub_self, mul_zero, zero_mul]
  obtain ⟨hxn, hyn, hzn, hx2, hy2, hz2, _, hzx, _, hD, _⟩ := jacobi7_nz_facts hx hxy hyz
  norm_cast; rw [coeff7_zero_eq hx hxy hyz]
  field_simp [hxn, hyn, hzn, hx2, hy2, hz2, hzx, hD]; ring

private lemma sylvester_inner_pair {x y z lam a b t : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hcases : (lam = x ∧ a = y ∧ b = z) ∨ (lam = y ∧ a = x ∧ b = z) ∨
      (lam = z ∧ a = x ∧ b = y)) :
    let JC := (jacobi7 x y z).map Complex.ofReal
    (((JC ^ 2 - (a : ℂ) ^ 2 • 1) * (JC ^ 2 - (b : ℂ) ^ 2 • 1) *
        ((Real.cos (lam * t) : ℂ) • JC ^ 2 -
          (Complex.I * (lam : ℂ) * (Real.sin (lam * t) : ℂ)) • JC)) *ᵥ Pi.single 0 1) 0 =
      ((lam ^ 2 * (lam ^ 2 - a ^ 2) * (lam ^ 2 - b ^ 2) * Real.cos (lam * t) *
        coeff7 x y z (if lam = x then 1 else if lam = y then 2 else 3) : ℝ) : ℂ) := by
  dsimp only; set J := jacobi7 x y z; set JC := J.map Complex.ofReal
  let fe : ℝ[X] := (X ^ 2 - C (a ^ 2)) * (X ^ 2 - C (b ^ 2)) * X ^ 2
  let fo : ℝ[X] := (X ^ 2 - C (a ^ 2)) * (X ^ 2 - C (b ^ 2)) * X
  have hQ : (JC ^ 2 - (a : ℂ) ^ 2 • 1) * (JC ^ 2 - (b : ℂ) ^ 2 • 1) = Polynomial.aeval JC
      (((X ^ 2 - C (a ^ 2)) * (X ^ 2 - C (b ^ 2))).map Complex.ofRealHom) := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.ofRealHom_eq_coe, map_mul, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow]
  have hfe : (JC ^ 2 - (a : ℂ) ^ 2 • 1) * (JC ^ 2 - (b : ℂ) ^ 2 • 1) * JC ^ 2 =
      Polynomial.aeval JC (fe.map Complex.ofRealHom) := by rw [hQ]; simp [fe]
  have hfo : (JC ^ 2 - (a : ℂ) ^ 2 • 1) * (JC ^ 2 - (b : ℂ) ^ 2 • 1) * JC =
      Polynomial.aeval JC (fo.map Complex.ofRealHom) := by rw [hQ]; simp [fo]
  have hodd : (Polynomial.aeval J fo *ᵥ Pi.single 0 1) 0 = 0 := by
    rw [aeval_jacobi7_mulVec_single_zero hx hxy hyz fo]
    simp only [fo, eval_mul, eval_sub, eval_pow, eval_X, eval_C]; ring
  have heval : coeff7 x y z 0 * fe.eval 0 + coeff7 x y z 1 * ((fe.eval (-x) + fe.eval x) / 2) +
      coeff7 x y z 2 * ((fe.eval (-y) + fe.eval y) / 2) +
      coeff7 x y z 3 * ((fe.eval (-z) + fe.eval z) / 2) =
      lam ^ 2 * (lam ^ 2 - a ^ 2) * (lam ^ 2 - b ^ 2) *
        coeff7 x y z (if lam = x then 1 else if lam = y then 2 else 3) := by
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [fe, eval_mul, eval_sub, eval_pow, eval_X, eval_C, zero_pow two_ne_zero,
        mul_zero, add_zero, neg_sq, sub_self, zero_mul]
    · simp only [↓reduceIte]; ring
    · simp only [hxy.ne', ↓reduceIte]; ring
    · simp only [show lam ≠ a by linarith, show lam ≠ b by linarith, ↓reduceIte]; ring
  rw [mul_sub, mul_smul_comm, mul_smul_comm, hfe, hfo, sub_mulVec, smul_mulVec, smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    map_complex_poly_eval_zero, map_complex_poly_eval_zero,
    aeval_jacobi7_mulVec_single_zero hx hxy hyz fe, hodd, Complex.ofReal_zero, mul_zero,
    sub_zero, heval]; push_cast; ring

/-- Repaired Sylvester inner product for the `±x` eigenvalue pair of `jacobi7 x y z`. -/
theorem sylvester_inner_x {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    let JC := (jacobi7 x y z).map Complex.ofReal
    (((1 / ((x : ℂ) ^ 2 * ((y : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (x : ℂ) ^ 2))) •
        ((JC ^ 2 - (y : ℂ) ^ 2 • 1) * (JC ^ 2 - (z : ℂ) ^ 2 • 1) *
          ((Real.cos (x * t) : ℂ) • JC ^ 2 -
            (Complex.I * (x : ℂ) * (Real.sin (x * t) : ℂ)) • JC))) *ᵥ Pi.single 0 1) 0 =
      (((z ^ 2 * (z ^ 2 - y ^ 2) * Real.cos (x * t)) /
        (2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
  dsimp only; have hp := sylvester_inner_pair (t := t) hx hxy hyz (Or.inl ⟨rfl, rfl, rfl⟩)
  simp only [↓reduceIte] at hp; rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, hp]
  obtain ⟨hxn, hyn, _, hx2, hy2, _, hyx, hzx, _, hD, _⟩ := jacobi7_nz_facts hx hxy hyz
  norm_cast; rw [coeff7_one_eq hx hxy hyz]; field_simp [hxn, hyn, hx2, hy2, hyx, hzx, hD]; ring

/-- Repaired Sylvester inner product for the `±y` eigenvalue pair of `jacobi7 x y z`. -/
theorem sylvester_inner_y {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    let JC := (jacobi7 x y z).map Complex.ofReal
    ((-(1 / ((y : ℂ) ^ 2 * ((y : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2))) •
        ((JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (z : ℂ) ^ 2 • 1) *
          ((Real.cos (y * t) : ℂ) • JC ^ 2 -
            (Complex.I * (y : ℂ) * (Real.sin (y * t) : ℂ)) • JC))) *ᵥ Pi.single 0 1) 0 =
      (((x ^ 2 * z ^ 2 * Real.cos (y * t)) / (2 * y ^ 2 * (x ^ 2 - y ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
  dsimp only; have hp := sylvester_inner_pair (t := t) hx hxy hyz (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  simp only [hxy.ne', ↓reduceIte] at hp; rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, hp]
  obtain ⟨_, hyn, _, _, hy2, _, hyx, hzx, hzy, hD, _⟩ := jacobi7_nz_facts hx hxy hyz
  norm_cast; rw [coeff7_two_eq hx hxy hyz]; field_simp [hyn, hy2, hyx, hzx, hzy, hD]; ring

/-- Repaired Sylvester inner product for the `±z` eigenvalue pair of `jacobi7 x y z`. -/
theorem sylvester_inner_z {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    let JC := (jacobi7 x y z).map Complex.ofReal
    (((1 / ((z : ℂ) ^ 2 * ((z : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2))) •
        ((JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (y : ℂ) ^ 2 • 1) *
          ((Real.cos (z * t) : ℂ) • JC ^ 2 -
            (Complex.I * (z : ℂ) * (Real.sin (z * t) : ℂ)) • JC))) *ᵥ Pi.single 0 1) 0 =
      (((x ^ 2 * (y ^ 2 - x ^ 2) * Real.cos (z * t)) /
        (2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
  dsimp only; have hp := sylvester_inner_pair (t := t) hx hxy hyz (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  simp only [show z ≠ x by linarith, hyz.ne', ↓reduceIte] at hp
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, hp]
  obtain ⟨_, hyn, hzn, _, hy2, hz2, _, hzx, hzy, hD, _⟩ := jacobi7_nz_facts hx hxy hyz
  norm_cast; rw [coeff7_three_eq hx hxy hyz]; field_simp [hyn, hzn, hy2, hz2, hzx, hzy, hD]

private lemma sylvesterProjector_eq_c_mul_sextic {v : Fin 7 → ℂ} (hv_inj : Function.Injective v)
    (JC : Matrix (Fin 7) (Fin 7) ℂ) (k : Fin 7) (c a b : ℂ) (p₃ : ℂ[X]) (hdeg : p₃.natDegree ≤ 2)
    (h1 : (C c * ((X ^ 2 - C a) * (X ^ 2 - C b) * p₃)).eval (v k) = 1)
    (h0 : ∀ i : Fin 7, i ≠ k → (C c * ((X ^ 2 - C a) * (X ^ 2 - C b) * p₃)).eval (v i) = 0) :
    sylvesterProjector Finset.univ v JC k =
      c • ((JC ^ 2 - a • 1) * (JC ^ 2 - b • 1) * Polynomial.aeval JC p₃) := by
  let P : ℂ[X] := C c * ((X ^ 2 - C a) * (X ^ 2 - C b) * p₃)
  have hq (r : ℂ) : (X ^ 2 - C r).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hb : Lagrange.basis Finset.univ v k = P := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hv_inj
    · intro i; by_cases hik : i = k
      · subst hik; rw [Lagrange.eval_basis_self hv_inj.injOn (Finset.mem_univ _)]; exact h1.symm
      · rw [Lagrange.eval_basis_of_ne (Ne.symm hik) (Finset.mem_univ _)]; exact (h0 i hik).symm
    · rw [Lagrange.natDegree_basis hv_inj.injOn (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (by omega) ((natDegree_C_mul_le c _).trans
        (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
          (add_le_add (hq a) (hq b))) hdeg))))
  rw [sylvesterProjector_def, hb]
  simp only [P, map_mul, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

private lemma lagrange_basis_pair_sign {v : Fin 7 → ℂ} (hv_inj : Function.Injective v)
    (JC : Matrix (Fin 7) (Fin 7) ℂ) (s a b : ℂ) (hs : s ≠ 0) (ha : a ^ 2 ≠ s ^ 2)
    (hb : b ^ 2 ≠ s ^ 2) {k : Fin 7} (hk : v k = s)
    (hother : ∀ i : Fin 7, i ≠ k → v i = -s ∨ v i = 0 ∨ (v i) ^ 2 = a ^ 2 ∨ (v i) ^ 2 = b ^ 2) :
    sylvesterProjector Finset.univ v JC k =
      ((2 * s ^ 2 * (a ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2))⁻¹) •
        ((JC ^ 2 - a ^ 2 • 1) * (JC ^ 2 - b ^ 2 • 1) * (JC ^ 2 + s • JC)) := by
  have h2d_ne : 2 * s ^ 2 * (a ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs))
      (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hb)
  have hdeg : (X ^ 2 + C s * X).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] using sylvesterProjector_eq_c_mul_sextic hv_inj JC k
    ((2 * s ^ 2 * (a ^ 2 - s ^ 2) * (b ^ 2 - s ^ 2))⁻¹) (a ^ 2) (b ^ 2) (X ^ 2 + C s * X) hdeg
    (by simp only [hk, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]
        field_simp [h2d_ne]; ring)
    (fun i hik ↦ by rcases hother i hik with h | h | h | h <;>
      simp only [h, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C] <;> ring)

private lemma sylvesterProjector_pair_block {v : Fin 7 → ℂ} (hv_inj : Function.Injective v)
    (JC : Matrix (Fin 7) (Fin 7) ℂ) (lam a b t : ℝ) (hlam : (lam : ℂ) ≠ 0)
    (ha : (a : ℂ) ^ 2 ≠ (lam : ℂ) ^ 2) (hb : (b : ℂ) ^ 2 ≠ (lam : ℂ) ^ 2)
    {k₁ k₂ : Fin 7} (hk₁ : v k₁ = -(lam : ℂ)) (hk₂ : v k₂ = (lam : ℂ))
    (hother : ∀ i : Fin 7, i ≠ k₁ → i ≠ k₂ →
      v i = 0 ∨ (v i) ^ 2 = (a : ℂ) ^ 2 ∨ (v i) ^ 2 = (b : ℂ) ^ 2) :
    Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) • sylvesterProjector Finset.univ v JC k₁ +
      Complex.exp (-Complex.I * ((lam * t : ℝ) : ℂ)) •
        sylvesterProjector Finset.univ v JC k₂ =
      (1 / ((lam : ℂ) ^ 2 * ((a : ℂ) ^ 2 - (lam : ℂ) ^ 2) *
        ((b : ℂ) ^ 2 - (lam : ℂ) ^ 2))) •
        ((JC ^ 2 - (a : ℂ) ^ 2 • 1) * (JC ^ 2 - (b : ℂ) ^ 2 • 1) *
          ((Real.cos (lam * t) : ℂ) • JC ^ 2 -
            (Complex.I * (lam : ℂ) * (Real.sin (lam * t) : ℂ)) • JC)) := by
  have hP1 := lagrange_basis_pair_sign hv_inj JC (-(lam : ℂ)) (a : ℂ) (b : ℂ)
    (neg_ne_zero.mpr hlam) (by simpa [neg_sq] using ha) (by simpa [neg_sq] using hb) hk₁
    fun i hi1 ↦ if hi2 : i = k₂ then Or.inl (by rw [hi2, hk₂, neg_neg])
      else Or.inr (hother i hi1 hi2)
  have hP2 := lagrange_basis_pair_sign hv_inj JC (lam : ℂ) (a : ℂ) (b : ℂ) hlam ha hb hk₂
    fun i hi2 ↦ if hi1 : i = k₁ then Or.inl (by rw [hi1, hk₁]) else Or.inr (hother i hi1 hi2)
  simp only [neg_sq, neg_smul, ← sub_eq_add_neg] at hP1; rw [hP1, hP2]
  let d : ℂ := (lam : ℂ) ^ 2 * ((a : ℂ) ^ 2 - (lam : ℂ) ^ 2) * ((b : ℂ) ^ 2 - (lam : ℂ) ^ 2)
  set Q : Matrix (Fin 7) (Fin 7) ℂ := (JC ^ 2 - (a : ℂ) ^ 2 • 1) * (JC ^ 2 - (b : ℂ) ^ 2 • 1)
  let ep := Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))
  let em := Complex.exp (-Complex.I * ((lam * t : ℝ) : ℂ))
  have hexp (s : ℝ) :
      Complex.exp (Complex.I * (s : ℂ)) = (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_p : ep = (Real.cos (lam * t) : ℂ) + (Real.sin (lam * t) : ℂ) * Complex.I :=
    hexp (lam * t)
  have hexp_m : em = (Real.cos (lam * t) : ℂ) - (Real.sin (lam * t) : ℂ) * Complex.I := by
    rw [show em = Complex.exp (Complex.I * ((-(lam * t) : ℝ) : ℂ)) by
        dsimp [em]; push_cast; ring_nf, hexp, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hcomb : ep • (Q * (JC ^ 2 - (lam : ℂ) • JC)) + em • (Q * (JC ^ 2 + (lam : ℂ) • JC)) =
      (2 : ℂ) • (Q * ((Real.cos (lam * t) : ℂ) • JC ^ 2 -
        (Complex.I * (lam : ℂ) * (Real.sin (lam * t) : ℂ)) • JC)) := by
    simp only [mul_sub, mul_add, mul_smul_comm, smul_sub, smul_add, smul_smul]
    rw [show ep • (Q * JC ^ 2) - (ep * (lam : ℂ)) • (Q * JC) + (em • (Q * JC ^ 2) +
          (em * (lam : ℂ)) • (Q * JC)) = (ep + em) • (Q * JC ^ 2) +
          ((em - ep) * (lam : ℂ)) • (Q * JC) by module,
      show ep + em = 2 * (Real.cos (lam * t) : ℂ) by rw [hexp_p, hexp_m]; ring,
      show (em - ep) * (lam : ℂ) = -(2 * (Complex.I * (lam : ℂ) * (Real.sin (lam * t) : ℂ))) by
        rw [hexp_p, hexp_m]; ring, neg_smul, ← sub_eq_add_neg]
  rw [show 2 * (lam : ℂ) ^ 2 * ((a : ℂ) ^ 2 - (lam : ℂ) ^ 2) * ((b : ℂ) ^ 2 - (lam : ℂ) ^ 2) =
      2 * d by dsimp [d]; ring, smul_smul, smul_smul, mul_comm _ (2 * d)⁻¹,
    mul_comm _ (2 * d)⁻¹, ← smul_smul, ← smul_smul, ← smul_add, hcomb, smul_smul, one_div]
  congr 1; rw [mul_inv, mul_comm (2 : ℂ)⁻¹ d⁻¹, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

/-- Matrix-level Sylvester--Lagrange spectral expansion of `exp ((-i t) • (jacobi7 x y z))`. -/
theorem exp_neg_I_smul_jacobi7_eq_sylvester {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (t : ℝ) :
    let JC := (jacobi7 x y z).map Complex.ofReal
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • JC) =
      (-(1 / ((x : ℂ) ^ 2 * (y : ℂ) ^ 2 * (z : ℂ) ^ 2)) •
          ((JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (y : ℂ) ^ 2 • 1) *
            (JC ^ 2 - (z : ℂ) ^ 2 • 1))) +
        ((1 / ((x : ℂ) ^ 2 * ((y : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (x : ℂ) ^ 2))) •
          ((JC ^ 2 - (y : ℂ) ^ 2 • 1) * (JC ^ 2 - (z : ℂ) ^ 2 • 1) *
            ((Real.cos (x * t) : ℂ) • JC ^ 2 -
              (Complex.I * (x : ℂ) * (Real.sin (x * t) : ℂ)) • JC))) +
        (-(1 / ((y : ℂ) ^ 2 * ((y : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2))) •
          ((JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (z : ℂ) ^ 2 • 1) *
            ((Real.cos (y * t) : ℂ) • JC ^ 2 -
              (Complex.I * (y : ℂ) * (Real.sin (y * t) : ℂ)) • JC))) +
        ((1 / ((z : ℂ) ^ 2 * ((z : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2))) •
          ((JC ^ 2 - (x : ℂ) ^ 2 • 1) * (JC ^ 2 - (y : ℂ) ^ 2 • 1) *
            ((Real.cos (z * t) : ℂ) • JC ^ 2 -
              (Complex.I * (z : ℂ) * (Real.sin (z * t) : ℂ)) • JC))) := by
  dsimp only; set J := jacobi7 x y z; set JC := J.map Complex.ofReal
  let v : Fin 7 → ℂ := fun k ↦ (symmetricSevenSpectrum x y z k : ℂ)
  have hv_inj : Function.Injective v :=
    Complex.ofReal_injective.comp (symmetricSevenSpectrum_strictMono hx hxy hyz).injective
  have hchar : JC.charpoly = ∏ k : Fin 7, (X - C (v k)) := by
    rw [show JC = J.map (Complex.ofRealHom : ℝ →+* ℂ) from rfl, Matrix.charpoly_map,
      charpoly_jacobi7 hx hxy hyz, prod_univ_seven]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.ofRealHom_eq_coe, v, symmetricSevenSpectrum_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero, C_neg, C_0, sub_zero, C_pow]; ring
  rw [Matrix.exp_smul_eq_sum_of_charpoly_eq_prod hv_inj hchar (-Complex.I * (t : ℂ)),
    sum_univ_seven]
  simp only [← Complex.exp_eq_exp_ℂ, v, symmetricSevenSpectrum_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  have hr (a : ℝ) : -(Complex.I * (t : ℂ) * a) = -Complex.I * ↑(a * t) := by push_cast; ring
  have hl (a : ℝ) : Complex.I * (t : ℂ) * a = Complex.I * ↑(a * t) := by push_cast; ring
  rw [hr x, hl x, hr y, hl y, hr z, hl z]
  set P := sylvesterProjector Finset.univ v JC
  let ep (a : ℝ) := Complex.exp (Complex.I * ((a * t : ℝ) : ℂ))
  let em (a : ℝ) := Complex.exp (-Complex.I * ((a * t : ℝ) : ℂ))
  have hsum7 : ep z • P 0 + (ep y • P 1 + (ep x • P 2 + (P 3 +
        (em x • P 4 + (em y • P 5 + em z • P 6))))) = P 3 + (ep x • P 2 + em x • P 4) +
      (ep y • P 1 + em y • P 5) + (ep z • P 0 + em z • P 6) := by abel
  dsimp only [P, ep, em, v, symmetricSevenSpectrum_apply] at hsum7; rw [hsum7]
  obtain ⟨hxn, hyn, hzn, _, _, _, hyx, hzx, hzy, _, _⟩ := jacobi7_nz_facts hx hxy hyz
  have hP3 := sylvesterProjector_eq_c_mul_sextic hv_inj JC 3
    (-((x : ℂ) ^ 2 * (y : ℂ) ^ 2 * (z : ℂ) ^ 2)⁻¹) ((x : ℂ) ^ 2) ((y : ℂ) ^ 2)
    (X ^ 2 - C ((z : ℂ) ^ 2)) ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    (by simp only [v, symmetricSevenSpectrum_apply, Matrix.cons_val, Complex.ofReal_zero,
          eval_mul, eval_sub, eval_pow, eval_X, eval_C]
        field_simp [Complex.ofReal_ne_zero.mpr hxn, Complex.ofReal_ne_zero.mpr hyn,
          Complex.ofReal_ne_zero.mpr hzn]; ring)
    (fun i hi3 ↦ by fin_cases i <;> simp_all [v, symmetricSevenSpectrum_apply])
  simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, _root_.smul_pow,
    one_pow, ← one_div] at hP3
  have hyxC : (y : ℂ) ^ 2 ≠ (x : ℂ) ^ 2 := by exact_mod_cast sub_ne_zero.mp hyx
  have hzxC : (z : ℂ) ^ 2 ≠ (x : ℂ) ^ 2 := by exact_mod_cast sub_ne_zero.mp hzx
  have hzyC : (z : ℂ) ^ 2 ≠ (y : ℂ) ^ 2 := by exact_mod_cast sub_ne_zero.mp hzy
  have hPx := sylvesterProjector_pair_block hv_inj JC x y z t (Complex.ofReal_ne_zero.mpr hxn)
    hyxC hzxC (k₁ := 2) (k₂ := 4) (by simp [v, symmetricSevenSpectrum_apply])
    (by simp [v, symmetricSevenSpectrum_apply])
    (fun i h1 h2 ↦ by fin_cases i <;> simp_all [v, symmetricSevenSpectrum_apply])
  have hPy := sylvesterProjector_pair_block hv_inj JC y x z t (Complex.ofReal_ne_zero.mpr hyn)
    hyxC.symm hzyC (k₁ := 1) (k₂ := 5) (by simp [v, symmetricSevenSpectrum_apply])
    (by simp [v, symmetricSevenSpectrum_apply])
    (fun i h1 h2 ↦ by fin_cases i <;> simp_all [v, symmetricSevenSpectrum_apply])
  rw [show (y : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2) =
      -((y : ℂ) ^ 2 * ((y : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2)) by ring,
    div_neg] at hPy
  have hPz := sylvesterProjector_pair_block hv_inj JC z x y t (Complex.ofReal_ne_zero.mpr hzn)
    hzxC.symm hzyC.symm (k₁ := 0) (k₂ := 6) (by simp [v, symmetricSevenSpectrum_apply])
    (by simp [v, symmetricSevenSpectrum_apply])
    (fun i h1 h2 ↦ by fin_cases i <;> simp_all [v, symmetricSevenSpectrum_apply])
  rw [show (z : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (z : ℂ) ^ 2) * ((y : ℂ) ^ 2 - (z : ℂ) ^ 2) =
    (z : ℂ) ^ 2 * ((z : ℂ) ^ 2 - (x : ℂ) ^ 2) * ((z : ℂ) ^ 2 - (y : ℂ) ^ 2) by ring] at hPz
  dsimp only [v, symmetricSevenSpectrum_apply] at hP3 hPx hPy hPz; rw [hP3, hPx, hPy, hPz]

/-- Exact first-site time evolution amplitude `(exp (-i t J) e_0)_0 = amp7 x y z t` on
`jacobi7 x y z` when `0 < x < y < z`. -/
theorem exp_neg_I_smul_jacobi7_apply_zero {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (jacobi7 x y z).map Complex.ofReal) *ᵥ
        Pi.single 0 1) 0 = (amp7 x y z t : ℂ) := by
  rw [exp_neg_I_smul_jacobi7_eq_sylvester hx hxy hyz t, add_mulVec, add_mulVec, add_mulVec,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, sylvester_inner_zero hx hxy hyz,
    sylvester_inner_x hx hxy hyz t, sylvester_inner_y hx hxy hyz t,
    sylvester_inner_z hx hxy hyz t, amp7_def]
  obtain ⟨_, hyn, _, _, hy2, _, _, hzx, _, hD, _⟩ := jacobi7_nz_facts hx hxy hyz
  norm_cast; field_simp [hyn, hy2, hzx, hD]

/-- Characterization of ESE at time `τ` on `jacobi7 x y z` for coprime parity-admissible integers
`0 < x < y < z`. -/
theorem hasESEAt_jacobi7_iff {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hcop : Nat.gcd x (Nat.gcd y z) = 1) (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z)
    (τ : ℝ) :
    HasESEAt (jacobi7 x y z) τ ↔ 0 < τ ∧ τ < Real.pi ∧ amp7 x y z τ = 0 := by
  obtain ⟨hxR, hxyR, hyzR⟩ : (0 : ℝ) < x ∧ (x : ℝ) < y ∧ (y : ℝ) < z :=
    ⟨by exact_mod_cast hx, by exact_mod_cast hxy, by exact_mod_cast hyz⟩
  have hPJ := isPersymmetricJacobiMatrix_jacobi7 hxR hxyR hyzR
  have heig := orderedEigenvalues_jacobi7 hxR hxyR hyzR
  have hpst : RealizesPST (jacobi7 x y z) Real.pi :=
    (realizesPST_seven_coprime_iff hPJ.isJacobiMatrix heig).mpr
      ⟨hPJ.isCentrosymmetric, hx_odd, hy_even, hz_odd⟩
  have hT := isEarliestPSTTime_pi_seven_of_coprime hcop hPJ.isJacobiMatrix heig
    ⟨Real.pi, Real.pi_pos, hpst⟩
  rw [hasESEAt_iff_of_isEarliestPSTTime hT τ, exp_neg_I_smul_jacobi7_apply_zero hxR hxyR hyzR τ,
    Complex.ofReal_eq_zero]

/-- Characterization of ESE on `jacobi7 x y z` for coprime parity-admissible integers
`0 < x < y < z`. -/
theorem hasESE_jacobi7_iff {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hcop : Nat.gcd x (Nat.gcd y z) = 1) (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) :
    HasESE (jacobi7 x y z) ↔ ∃ τ ∈ Set.Ioo 0 Real.pi, amp7 x y z τ = 0 := by
  simp only [hasESE_iff, hasESEAt_jacobi7_iff hx hxy hyz hcop hx_odd hy_even hz_odd,
    Set.mem_Ioo, and_assoc]

end AlgorithmAndJacobi7

/-! ### 3. Derivatives of `amp7` and Multiplicity at `t = π` -/

section DerivativesAndMultiplicity

private lemma iteratedDeriv_amp7_eq (x y z : ℝ) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    let D := 2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)
    iteratedDeriv m (amp7 x y z) t =
      (y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) / D) * x ^ m * iteratedDeriv m Real.cos (x * t) +
        (x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2) / D) * y ^ m * iteratedDeriv m Real.cos (y * t) +
        (x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2) / D) * z ^ m * iteratedDeriv m Real.cos (z * t) := by
  dsimp only; set D := 2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)
  set a₁ := y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) / D
  set a₂ := x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2) / D
  set a₃ := x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2) / D
  have hcd (c w : ℝ) : ContDiffAt ℝ m (fun s ↦ c * Real.cos (w * s)) t :=
    (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).contDiffAt.of_le le_top
  have hcd23 : ContDiffAt ℝ m
      ((fun s ↦ a₂ * Real.cos (y * s)) + (fun s ↦ a₃ * Real.cos (z * s))) t :=
    (hcd a₂ y).add (hcd a₃ z)
  have hfun : amp7 x y z = fun s ↦ ((y ^ 2 - x ^ 2) * (z ^ 2 - x ^ 2) * (z ^ 2 - y ^ 2) / D) +
      ((fun s ↦ a₁ * Real.cos (x * s)) +
        ((fun s ↦ a₂ * Real.cos (y * s)) + (fun s ↦ a₃ * Real.cos (z * s)))) s := by
    ext s; simp only [Pi.add_apply, amp7_def]; ring
  rw [hfun, iteratedDeriv_const_add hm, iteratedDeriv_add (hcd a₁ x) hcd23,
    iteratedDeriv_add (hcd a₂ y) (hcd a₃ z), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hc (w : ℝ) : iteratedDeriv m (fun s ↦ Real.cos (w * s)) t =
      w ^ m * iteratedDeriv m Real.cos (w * t) := by
    simpa [smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left m w Real.cos) t
  rw [hc x, hc y, hc z]; ring

private lemma sin_nat_mul_int_mul_pi (a : ℕ) (k : ℤ) :
    Real.sin ((a : ℝ) * ((k : ℝ) * Real.pi)) = 0 := by
  rw [← mul_assoc]; exact_mod_cast Real.sin_int_mul_pi (a * k)

private lemma cos_nat_mul_pi (a : ℕ) : Real.cos ((a : ℝ) * Real.pi) = (-1 : ℝ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add_pi, ih, pow_succ]; ring

/-- Every odd-order derivative of `amp7 x y z` (`x y z : ℕ`) vanishes at every integer multiple
of `π`. -/
theorem amp7_iteratedDeriv_odd_at_mul_pi (x y z : ℕ) (k : ℤ) (n : ℕ) :
    iteratedDeriv (2 * n + 1) (amp7 x y z) ((k : ℝ) * Real.pi) = 0 := by
  rw [iteratedDeriv_amp7_eq x y z (by omega : 1 ≤ 2 * n + 1), Real.iteratedDeriv_odd_cos n]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
    sin_nat_mul_int_mul_pi, mul_zero, add_zero]

/-- Explicit alternating expression for the `(2n)`-th derivative (`n ≥ 1`) of `amp7 x y z` at
`t = π` when `0 < x < y < z` satisfy `Odd x`, `Even y`, and `Odd z`. -/
theorem amp7_iteratedDeriv_even_at_pi {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv (2 * n) (amp7 x y z) Real.pi = (-1 : ℝ) ^ (n + 1) *
      (coeff7 x y z 1 * (x : ℝ) ^ (2 * n) - coeff7 x y z 2 * (y : ℝ) ^ (2 * n) +
        coeff7 x y z 3 * (z : ℝ) ^ (2 * n)) := by
  obtain ⟨hxR, hxyR, hyzR⟩ : (0 : ℝ) < x ∧ (x : ℝ) < y ∧ (y : ℝ) < z :=
    ⟨by exact_mod_cast hx, by exact_mod_cast hxy, by exact_mod_cast hyz⟩
  rw [iteratedDeriv_amp7_eq x y z (by omega : 1 ≤ 2 * n), Real.iteratedDeriv_even_cos n]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, cos_nat_mul_pi,
    hx_odd.neg_one_pow, hy_even.neg_one_pow, hz_odd.neg_one_pow]
  rw [← coeff7_one_eq hxR hxyR hyzR, ← coeff7_two_eq hxR hxyR hyzR,
    ← coeff7_three_eq hxR hxyR hyzR, pow_succ (-1 : ℝ) n]; ring

/-- Complete homogeneous symmetric polynomial `h_k(u, v, w)` of degree `k` in three variables. -/
def schur3 (k : ℕ) (u v w : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a), u ^ a * v ^ b * w ^ (k - a - b)

/-- Definitional expansion of `schur3`. -/
theorem schur3_def (k : ℕ) (u v w : ℝ) : schur3 k u v w =
    ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      u ^ a * v ^ b * w ^ (k - a - b) := rfl

/-- Positivity of `schur3 k u v w` when `0 < u`, `0 < v`, `0 < w`. -/
theorem schur3_pos (k : ℕ) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < schur3 k u v w :=
  Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    ⟨0, Finset.mem_range.mpr k.succ_pos, Finset.sum_pos' (fun _ _ ↦ by positivity)
      ⟨0, Finset.mem_range.mpr (by omega), by positivity⟩⟩

private lemma sum_pow_succ_pull (k : ℕ) (a b : ℝ) :
    ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k + 1 - i) =
      b * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

private lemma sub_mul_geom_sum_pow (a b : ℝ) (m : ℕ) :
    (b - a) * ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) = b ^ (m + 1) - a ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, sum_pow_succ_pull, ← mul_assoc, mul_comm (b - a) b,
      mul_assoc, ih]; simp only [Nat.sub_self, pow_zero, mul_one]; ring

private lemma vandermonde_three_eq_schur3 (k : ℕ) (u v w : ℝ) :
    (w - v) * u ^ (k + 2) - (w - u) * v ^ (k + 2) + (v - u) * w ^ (k + 2) =
      (w - v) * (w - u) * (v - u) * schur3 k u v w := by
  have hinner (a : ℕ) (ha : a ∈ Finset.range (k + 1)) :
      (w - v) * ∑ b ∈ Finset.range (k + 1 - a), u ^ a * v ^ b * w ^ (k - a - b) =
        u ^ a * w ^ (k + 1 - a) - u ^ a * v ^ (k + 1 - a) := by
    have hak := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : ∑ b ∈ Finset.range (k + 1 - a), u ^ a * v ^ b * w ^ (k - a - b) =
        u ^ a * ∑ b ∈ Finset.range ((k - a) + 1), v ^ b * w ^ (k - a - b) := by
      rw [show k + 1 - a = (k - a) + 1 by omega, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← mul_assoc, mul_comm (w - v) (u ^ a), mul_assoc, sub_mul_geom_sum_pow v w (k - a),
      show k - a + 1 = k + 1 - a by omega]; ring
  have hstep1 : (w - v) * schur3 k u v w = ∑ a ∈ Finset.range (k + 1), u ^ a * w ^ (k + 1 - a) -
      ∑ a ∈ Finset.range (k + 1), u ^ a * v ^ (k + 1 - a) := by
    rw [schur3_def, Finset.mul_sum, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hpull (r : ℝ) : (r - u) * ∑ a ∈ Finset.range (k + 1), u ^ a * r ^ (k + 1 - a) =
      r * (r ^ (k + 1) - u ^ (k + 1)) := by
    rw [sum_pow_succ_pull, ← mul_assoc, mul_comm (r - u) r, mul_assoc, sub_mul_geom_sum_pow]
  linear_combination -(w - u) * (v - u) * hstep1 - (v - u) * hpull w + (w - u) * hpull v

private lemma coeff7_alt_sum_eq_schur3 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (k : ℕ) :
    coeff7 x y z 1 * x ^ (2 * (k + 3)) - coeff7 x y z 2 * y ^ (2 * (k + 3)) +
        coeff7 x y z 3 * z ^ (2 * (k + 3)) =
      x ^ 2 * y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) * (z ^ 2 - x ^ 2) * (y ^ 2 - x ^ 2) *
        schur3 k (x ^ 2) (y ^ 2) (z ^ 2) /
        (2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)) := by
  have hpow (r : ℝ) : r ^ (2 * (k + 3)) = r ^ 2 * (r ^ 2) ^ (k + 2) := by rw [pow_mul, pow_succ']
  rw [coeff7_one_eq hx hxy hyz, coeff7_two_eq hx hxy hyz, coeff7_three_eq hx hxy hyz,
    hpow x, hpow y, hpow z]
  set D := 2 * y ^ 2 * (z ^ 2 - x ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2)
  rw [show y ^ 2 * z ^ 2 * (z ^ 2 - y ^ 2) / D * (x ^ 2 * (x ^ 2) ^ (k + 2)) -
      x ^ 2 * z ^ 2 * (z ^ 2 - x ^ 2) / D * (y ^ 2 * (y ^ 2) ^ (k + 2)) +
      x ^ 2 * y ^ 2 * (y ^ 2 - x ^ 2) / D * (z ^ 2 * (z ^ 2) ^ (k + 2)) =
      x ^ 2 * y ^ 2 * z ^ 2 * ((z ^ 2 - y ^ 2) * (x ^ 2) ^ (k + 2) -
        (z ^ 2 - x ^ 2) * (y ^ 2) ^ (k + 2) + (y ^ 2 - x ^ 2) * (z ^ 2) ^ (k + 2)) / D by ring,
    vandermonde_three_eq_schur3 k (x ^ 2) (y ^ 2) (z ^ 2)]; ring

/-- Under coprime-parity integer parameters `0 < x < y < z` (`Odd x`, `Even y`, `Odd z`),
`amp7 x y z` has a root at `t = π` of multiplicity at least `6`. -/
theorem amp7_iteratedDeriv_lt_six_eq_zero {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) {m : ℕ} (hm : m < 6) :
    iteratedDeriv m (amp7 x y z) Real.pi = 0 := by
  obtain ⟨hxR, hxyR, hyzR⟩ : (0 : ℝ) < x ∧ (x : ℝ) < y ∧ (y : ℝ) < z :=
    ⟨by exact_mod_cast hx, by exact_mod_cast hxy, by exact_mod_cast hyz⟩
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | hn12
    · rw [mul_zero, iteratedDeriv_zero, amp7_def, cos_nat_mul_pi, cos_nat_mul_pi,
        cos_nat_mul_pi, hx_odd.neg_one_pow, hy_even.neg_one_pow, hz_odd.neg_one_pow]; ring
    · rw [amp7_iteratedDeriv_even_at_pi hx hxy hyz hx_odd hy_even hz_odd (by omega),
        coeff7_one_eq hxR hxyR hyzR, coeff7_two_eq hxR hxyR hyzR, coeff7_three_eq hxR hxyR hyzR]
      rcases hn12 with rfl | rfl <;> ring
  · simpa using amp7_iteratedDeriv_odd_at_mul_pi x y z 1 n

/-- For all `n ≥ 3` and parity-admissible integers `0 < x < y < z`, the `(2n)`-th derivative of
`amp7 x y z` at `π` has sign `(-1) ^ (n + 1)`. -/
theorem amp7_iteratedDeriv_even_sign {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) {n : ℕ} (hn : 3 ≤ n) :
    0 < (-1 : ℝ) ^ (n + 1) * iteratedDeriv (2 * n) (amp7 x y z) Real.pi := by
  obtain ⟨hxR, hxyR, hyzR⟩ : (0 : ℝ) < x ∧ (x : ℝ) < y ∧ (y : ℝ) < z :=
    ⟨by exact_mod_cast hx, by exact_mod_cast hxy, by exact_mod_cast hyz⟩
  have hyR := hxR.trans hxyR; have hzR := hyR.trans hyzR
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [amp7_iteratedDeriv_even_at_pi hx hxy hyz hx_odd hy_even hz_odd (by omega), ← mul_assoc,
    ← sq, ← pow_mul, show (k + 3 + 1) * 2 = 2 * (k + 4) by ring, pow_mul, neg_one_sq, one_pow,
    one_mul, coeff7_alt_sum_eq_schur3 hxR hxyR hyzR k]
  have hD1 := jacobi7_denom_pos hxR hxyR hyzR
  have hzy : (0 : ℝ) < (z : ℝ) ^ 2 - y ^ 2 := by nlinarith
  have hzx : (0 : ℝ) < (z : ℝ) ^ 2 - x ^ 2 := by nlinarith
  have hyx : (0 : ℝ) < (y : ℝ) ^ 2 - x ^ 2 := by nlinarith
  exact div_pos (mul_pos (by positivity) (schur3_pos k (sq_pos_of_pos hxR)
    (sq_pos_of_pos hyR) (sq_pos_of_pos hzR))) (by positivity)

/-- Positivity of the 6th derivative of `amp7 x y z` at `π`. -/
theorem amp7_iteratedDeriv_six_pos {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) :
    0 < iteratedDeriv 6 (amp7 x y z) Real.pi := by
  have h := amp7_iteratedDeriv_even_sign hx hxy hyz hx_odd hy_even hz_odd (n := 3) (by omega)
  norm_num at h; exact h

/-- Negativity of the 8th derivative of `amp7 x y z` at `π`. -/
theorem amp7_iteratedDeriv_eight_neg {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) :
    iteratedDeriv 8 (amp7 x y z) Real.pi < 0 := by
  have h := amp7_iteratedDeriv_even_sign hx hxy hyz hx_odd hy_even hz_odd (n := 4) (by omega)
  norm_num at h; linarith

/-- Positivity of the 10th derivative of `amp7 x y z` at `π`. -/
theorem amp7_iteratedDeriv_ten_pos {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) :
    0 < iteratedDeriv 10 (amp7 x y z) Real.pi := by
  have h := amp7_iteratedDeriv_even_sign hx hxy hyz hx_odd hy_even hz_odd (n := 5) (by omega)
  norm_num at h; exact h

/-- Negativity of the 12th derivative of `amp7 x y z` at `π`. -/
theorem amp7_iteratedDeriv_twelve_neg {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hx_odd : Odd x) (hy_even : Even y) (hz_odd : Odd z) :
    iteratedDeriv 12 (amp7 x y z) Real.pi < 0 := by
  have h := amp7_iteratedDeriv_even_sign hx hxy hyz hx_odd hy_even hz_odd (n := 6) (by omega)
  norm_num at h; linarith

end DerivativesAndMultiplicity

/-! ### 4. General Affine Rescaling and Translation Invariance -/

section AffineInvariance

/-- Affine rescaling and translation invariance of `RealizesPST`: `c • J + μ • 1` realizes PST
at time `T` iff `J` realizes PST at time `c * T`. -/
theorem realizesPST_smul_add_smul_one_iff {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (c μ T : ℝ) :
    RealizesPST (c • J + μ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) T ↔
      RealizesPST J (c * T) := by
  rw [realizesPST_iff, realizesPST_iff, Matrix.exp_neg_I_smul_smul_add_smul_one, smul_mulVec]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ + μ * T, ?_⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ - μ * T, ?_⟩⟩
  · have hmul := congrArg (Complex.exp (Complex.I * ((μ * T : ℝ) : ℂ)) • ·) hφ
    rw [smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add] at hmul
    rwa [show Complex.I * ((μ * T : ℝ) : ℂ) + -Complex.I * (μ : ℂ) * (T : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero, one_smul,
      show Complex.I * ((μ * T : ℝ) : ℂ) + Complex.I * (φ : ℂ) =
        Complex.I * ((φ + μ * T : ℝ) : ℂ) by push_cast; ring] at hmul
  · rw [hψ, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Affine rescaling and translation invariance of `IsEarliestPSTTime`. -/
theorem isEarliestPSTTime_smul_add_smul_one_iff {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {c T : ℝ} (hc : 0 < c) (μ : ℝ) :
    IsEarliestPSTTime (c • J + μ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) T ↔
      IsEarliestPSTTime J (c * T) := by
  rw [isEarliestPSTTime_iff, isEarliestPSTTime_iff]
  refine ⟨fun ⟨hT, hPST, hmin⟩ ↦ ⟨mul_pos hc hT, (realizesPST_smul_add_smul_one_iff c μ T).mp hPST,
      fun s hs hsPST ↦ (le_div_iff₀' hc).mp (hmin (s / c) (div_pos hs hc)
        ((realizesPST_smul_add_smul_one_iff c μ (s / c)).mpr (by rwa [mul_div_cancel₀ _ hc.ne'])))⟩,
    fun ⟨hcT, hPST, hmin⟩ ↦ ⟨pos_of_mul_pos_right hcT hc.le,
      (realizesPST_smul_add_smul_one_iff c μ T).mpr hPST, fun t ht htPST ↦
        (mul_le_mul_iff_right₀ hc).mp (hmin (c * t) (mul_pos hc ht)
          ((realizesPST_smul_add_smul_one_iff c μ t).mp htPST))⟩⟩

/-- Affine rescaling and translation invariance of `HasESEAt`. -/
theorem hasESEAt_smul_add_smul_one_iff {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {c τ : ℝ} (hc : 0 < c) (μ : ℝ) :
    HasESEAt (c • J + μ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) τ ↔ HasESEAt J (c * τ) := by
  rw [hasESEAt_def, hasESEAt_def]
  refine ⟨fun ⟨T, hT, hτ0, hτT, hamp⟩ ↦ ⟨c * T, (isEarliestPSTTime_smul_add_smul_one_iff hc μ).mp
      hT, mul_pos hc hτ0, mul_lt_mul_of_pos_left hτT hc, ?_⟩,
    fun ⟨T', hT', hτ0, hτT, hamp⟩ ↦ ⟨T' / c, ?_, pos_of_mul_pos_right hτ0 hc.le,
      (lt_div_iff₀' hc).mpr hτT, ?_⟩⟩
  · rw [Matrix.exp_neg_I_smul_smul_add_smul_one, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      mul_eq_zero] at hamp; exact hamp.resolve_left (Complex.exp_ne_zero _)
  · rw [isEarliestPSTTime_smul_add_smul_one_iff hc μ, mul_div_cancel₀ _ hc.ne']; exact hT'
  · rw [Matrix.exp_neg_I_smul_smul_add_smul_one, smul_mulVec, Pi.smul_apply, smul_eq_mul, hamp,
      mul_zero]

/-- Affine rescaling and translation invariance of `HasESE`. -/
theorem hasESE_smul_add_smul_one_iff {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    HasESE (c • J + μ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) ↔ HasESE J := by
  rw [hasESE_iff, hasESE_iff]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨c * τ, (hasESEAt_smul_add_smul_one_iff hc μ).mp hτ⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨τ / c, by rwa [hasESEAt_smul_add_smul_one_iff hc μ, mul_div_cancel₀ _ hc.ne']⟩⟩

end AffineInvariance

end Papers.arxiv_2507_18767

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05402.FiniteModes
public import Papers.arxiv_2501_05402.Dispersion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Band-Gap Characterization of Localised Modes

Formalization of the band-gap localisation characterization from Section 3.2
(`main.tex:443–454`, `\label{Theorem:alphaGap}`) of `arXiv:2501.05402v1`, together with its
bridges to `IsLocalisedMode` and `prop_pow_two_bandGap` (`\label{prop:Proposition33}`):
extending unit-cell eigenmodes to `IsFreqSolution` via `infiniteModeSeq`, computing the
eigenvalues `{α, α⁻¹}` and trace `α + α⁻¹` of `cellTransferMatrix`, proving `thm_alphaGap`,
and verifying concrete witnesses in both the band-gap (`|α| ≠ 1`) and periodic-band (`|α| = 1`)
regimes.

## Main declarations

- `infiniteModeSeq`, `infiniteModeSeq_def`, `infiniteModeSeq_add_mul`, `infiniteModeSeq_shift`,
  `infiniteModeSeq_zero`, `infiniteModeSeq_one`, `infiniteModeSeq_of_pos_lt`,
  `infiniteModeSeq_neg_one`, `isFreqSolution_infiniteModeSeq`: infinite-chain mode extension and
  recurrence verification.
- `cellTransferMatrix_mulVec_eigen`, `localisationFactor_isRoot_charpoly_cellTransfer`,
  `trace_cellTransferMatrix_eq_add_inv`, `inv_localisationFactor_isRoot_charpoly_cellTransfer`,
  `charpoly_cellTransferMatrix_eq_mul`, `isFloquetSolution_of_abs_localisationFactor_eq_one`:
  spectral properties of `cellTransferMatrix` and Floquet-Bloch extension when `|α| = 1`.
- `isInPeriodicBand_iff_abs_localisationFactor_eq_one`, `thm_alphaGap`,
  `isLocalisedMode_iff_not_isInPeriodicBand`, `pow_two_bandGap_isLocalisedMode`: band-gap
  equivalence, edge-localisation bridge, and `2^q`-cell corollary.
- `witness_bandGap_localised_three`, `witness_bandGap_localised_two`,
  `witness_periodicBand_delocalised_three`: non-vacuity witnesses for both `|α| ≠ 1` and `|α| = 1`.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{Theorem:alphaGap}`,
  `main.tex:443–454`, and bridge from `\label{prop:Proposition33}`, `main.tex:388–404`).
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators Matrix

section InfiniteModeSequence

/-- Infinite-lattice mode extension `(v_j)_{j ∈ ℤ}` formed from a unit-cell vector `v₀` and
localisation factor `α`: index `j = q * N + r` (`0 ≤ r < N`) maps to `0` if `r = 0` and to
`α ^ q * v₀ (r - 1)` if `1 ≤ r ≤ N - 1`. -/
noncomputable def infiniteModeSeq {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v₀ : Fin (N - 1) → ℝ)
    (j : ℤ) : ℂ :=
  if (j % (N : ℤ)).toNat = 0 then 0
  else (α : ℂ) ^ (j / (N : ℤ)) *
    (v₀ ⟨(j % (N : ℤ)).toNat - 1, by
      have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
      omega⟩ : ℂ)

/-- Definitional equation for `infiniteModeSeq`. -/
theorem infiniteModeSeq_def {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v₀ : Fin (N - 1) → ℝ) (j : ℤ) :
    infiniteModeSeq hN α v₀ j =
      if (j % (N : ℤ)).toNat = 0 then 0
      else (α : ℂ) ^ (j / (N : ℤ)) *
        (v₀ ⟨(j % (N : ℤ)).toNat - 1, by
          have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
          omega⟩ : ℂ) := by
  rw [infiniteModeSeq]

/-- Scaling behavior of `infiniteModeSeq` under integer cell shifts `j ↦ j + q * N` when
`α ≠ 0`. -/
theorem infiniteModeSeq_add_mul {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α ≠ 0)
    (v₀ : Fin (N - 1) → ℝ) (j q : ℤ) :
    infiniteModeSeq hN α v₀ (j + q * N) = (α : ℂ) ^ q * infiniteModeSeq hN α v₀ j := by
  rw [infiniteModeSeq_def, infiniteModeSeq_def]
  have hmod : (j + q * (N : ℤ)) % (N : ℤ) = j % (N : ℤ) := Int.add_mul_emod_self_right j q N
  have hdiv : (j + q * (N : ℤ)) / (N : ℤ) = j / (N : ℤ) + q :=
    Int.add_mul_ediv_right j q (by omega)
  have hr_eq : ((j + q * (N : ℤ)) % (N : ℤ)).toNat = (j % (N : ℤ)).toNat := by rw [hmod]
  by_cases hr : (j % (N : ℤ)).toNat = 0
  · simp [hr]
  · have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
    have hlt' : (j + q * (N : ℤ)) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hr' : ((j + q * (N : ℤ)) % (N : ℤ)).toNat ≠ 0 := by rw [hr_eq]; exact hr
    rw [ite_eq_right hr', ite_eq_right hr]
    have hfin : (⟨((j + q * (N : ℤ)) % (N : ℤ)).toNat - 1, by omega⟩ : Fin (N - 1)) =
        ⟨(j % (N : ℤ)).toNat - 1, by omega⟩ := Fin.ext (by dsimp only; rw [hr_eq])
    rw [hdiv, hfin, zpow_add₀ (Complex.ofReal_ne_zero.mpr hα)]; ring

/-- One-cell shift identity `v (j + N) = α * v j` for `infiniteModeSeq` when `α ≠ 0`. -/
theorem infiniteModeSeq_shift {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α ≠ 0)
    (v₀ : Fin (N - 1) → ℝ) (j : ℤ) :
    infiniteModeSeq hN α v₀ (j + N) = (α : ℂ) * infiniteModeSeq hN α v₀ j := by
  simpa using infiniteModeSeq_add_mul hN hα v₀ j 1

/-- Value of `infiniteModeSeq` at `0`. -/
@[simp]
theorem infiniteModeSeq_zero {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v₀ : Fin (N - 1) → ℝ) :
    infiniteModeSeq hN α v₀ 0 = 0 := by
  rw [infiniteModeSeq_def]; simp

/-- Value of `infiniteModeSeq` at an interior unit-cell site `1 ≤ r < N`. -/
theorem infiniteModeSeq_of_pos_lt {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v₀ : Fin (N - 1) → ℝ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    infiniteModeSeq hN α v₀ (r : ℤ) = (v₀ ⟨r - 1, by omega⟩ : ℂ) := by
  rw [infiniteModeSeq_def]
  have hmod : (r : ℤ) % (N : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have hdiv : (r : ℤ) / (N : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have htoNat : ((r : ℤ) % (N : ℤ)).toNat = r := by rw [hmod, Int.toNat_natCast]
  have hr0 : ((r : ℤ) % (N : ℤ)).toNat ≠ 0 := by rw [htoNat]; omega
  rw [ite_eq_right hr0, hdiv, zpow_zero, one_mul]
  congr 2; exact Fin.ext (by dsimp only; rw [htoNat])

/-- Value of `infiniteModeSeq` at `1`. -/
@[simp]
theorem infiniteModeSeq_one {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v₀ : Fin (N - 1) → ℝ) :
    infiniteModeSeq hN α v₀ 1 = (v₀ ⟨0, by omega⟩ : ℂ) := by
  simpa using infiniteModeSeq_of_pos_lt hN α v₀ le_rfl (by omega)

/-- Value of `infiniteModeSeq` at `-1`. -/
theorem infiniteModeSeq_neg_one {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v₀ : Fin (N - 1) → ℝ) :
    infiniteModeSeq hN α v₀ (-1) = (α : ℂ)⁻¹ * (v₀ ⟨N - 2, by omega⟩ : ℂ) := by
  rw [infiniteModeSeq_def]
  have hdecomp : (-1 : ℤ) = ((N - 1 : ℕ) : ℤ) + (-1 : ℤ) * (N : ℤ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hmod : (-1 : ℤ) % (N : ℤ) = ((N - 1 : ℕ) : ℤ) := by
    nth_rw 1 [hdecomp]; rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hdiv : (-1 : ℤ) / (N : ℤ) = -1 := by
    nth_rw 1 [hdecomp]
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  have htoNat : ((-1 : ℤ) % (N : ℤ)).toNat = N - 1 := by rw [hmod, Int.toNat_natCast]
  have hr0 : ((-1 : ℤ) % (N : ℤ)).toNat ≠ 0 := by rw [htoNat]; omega
  rw [ite_eq_right hr0, hdiv, zpow_neg_one]
  congr 3; exact Fin.ext (by dsimp only; rw [htoNat]; omega)

private lemma periodicDistZ_add_mul {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j q : ℤ) :
    periodicDistZ hN d (j + q * N) = periodicDistZ hN d j := by
  rw [periodicDistZ_def, periodicDistZ_def]
  congr 1; apply Fin.ext; dsimp only; rw [Int.add_mul_emod_self_right]

/-- Given a nonzero `ωSq`-eigenvector `v₀` of `unitCellMatrix hN d`, `infiniteModeSeq` with
`α = localisationFactor hN d ωSq` satisfies the infinite harmonic difference equation
`IsFreqSolution hN d ωSq`. -/
theorem isFreqSolution_infiniteModeSeq {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} {v₀ : Fin (N - 1) → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀ : unitCellMatrix hN d *ᵥ v₀ = ωSq • v₀) :
    IsFreqSolution hN d ωSq (infiniteModeSeq hN (localisationFactor hN d ωSq) v₀) := by
  let α : ℝ := localisationFactor hN d ωSq
  have hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d) :=
    (mem_spectrum_real_iff_exists_mulVec _ _).mpr ⟨v₀, hv₀_ne, hv₀⟩
  have hα_ne : α ≠ 0 := localisationFactor_ne_zero hN hd hω
  have hα_eq : α =
      -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) * (v₀ ⟨N - 2, by omega⟩ / v₀ ⟨0, by omega⟩) :=
    localisationFactor_eq_of_eigenvector hN hd hv₀_ne hv₀
  have hv₀' : springMatrix hN d (N - 1) *ᵥ v₀ = ωSq • v₀ := by rwa [← unitCellMatrix_def]
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv₀_ne hv₀'
  have hunit : ∀ k : ℕ, k < N →
      infiniteModeSeq hN α v₀ ((k : ℤ) + 1) =
        (periodicDistZ hN d (k : ℤ) : ℂ) *
          (1 / (periodicDistZ hN d (k : ℤ) : ℂ) +
            1 / (periodicDistZ hN d ((k : ℤ) - 1) : ℂ) - ωSq) *
          infiniteModeSeq hN α v₀ (k : ℤ) -
        ((periodicDistZ hN d (k : ℤ) : ℂ) / (periodicDistZ hN d ((k : ℤ) - 1) : ℂ)) *
          infiniteModeSeq hN α v₀ ((k : ℤ) - 1) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · have hd0 : periodicDistZ hN d (0 : ℤ) = d ⟨0, by omega⟩ := by
        rw [← Nat.cast_zero, periodicDistZ_ofNat, periodicDist_def]
        exact congrArg d (Fin.ext (Nat.zero_mod N))
      have hd_neg1 : periodicDistZ hN d ((0 : ℤ) - 1) = d ⟨N - 1, by omega⟩ := by
        have h1 : (0 : ℤ) - 1 + 1 * (N : ℤ) = ((N - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← periodicDistZ_add_mul hN d ((0 : ℤ) - 1) 1, h1, periodicDistZ_ofNat, periodicDist_def]
        exact congrArg d (Fin.ext (Nat.mod_eq_of_lt (by omega)))
      rw [Nat.cast_zero, hd0, hd_neg1, zero_add, infiniteModeSeq_one, infiniteModeSeq_zero,
        zero_sub, infiniteModeSeq_neg_one, mul_zero, zero_sub]
      have hd0_C : (d ⟨0, by omega⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd _).ne'
      have hdn_C : (d ⟨N - 1, by omega⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd _).ne'
      have hv0_C : (v₀ ⟨0, by omega⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbd.1
      have hv_last_C : (v₀ ⟨N - 2, by omega⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
        (Fin.ext (by dsimp; omega) : (⟨N - 1 - 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩) ▸
          hbd.2
      have hα_C : (α : ℂ) =
          -((d ⟨0, by omega⟩ : ℂ) / (d ⟨N - 1, by omega⟩ : ℂ)) *
            ((v₀ ⟨N - 2, by omega⟩ : ℂ) / (v₀ ⟨0, by omega⟩ : ℂ)) := by exact_mod_cast hα_eq
      rw [hα_C]; field_simp [hd0_C, hdn_C, hv0_C, hv_last_C]
    · let i : Fin (N - 1) := ⟨k - 1, by omega⟩
      have hrow := congrFun hv₀' i
      rw [springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
      have hprev_C : infiniteModeSeq hN α v₀ ((k : ℤ) - 1) =
          ((if hi0 : 0 < i.1 then v₀ ⟨i.1 - 1, by omega⟩ else 0 : ℝ) : ℂ) := by
        by_cases hi0 : 0 < i.1
        · rw [dite_eq_left hi0, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
            infiniteModeSeq_of_pos_lt hN α v₀ (by dsimp [i] at hi0; omega) (by omega)]
        · rw [dite_eq_right hi0, show (k : ℤ) - 1 = 0 by dsimp [i] at hi0; omega,
            infiniteModeSeq_zero, Complex.ofReal_zero]
      have hcurr_C : infiniteModeSeq hN α v₀ (k : ℤ) = (v₀ i : ℂ) :=
        infiniteModeSeq_of_pos_lt hN α v₀ (by omega) hk
      have hnext_C : infiniteModeSeq hN α v₀ ((k : ℤ) + 1) =
          ((if hi1 : i.1 + 1 < N - 1 then v₀ ⟨i.1 + 1, hi1⟩ else 0 : ℝ) : ℂ) := by
        by_cases hi1 : i.1 + 1 < N - 1
        · rw [dite_eq_left hi1, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
            infiniteModeSeq_of_pos_lt hN α v₀ (by omega) (by dsimp [i] at hi1; omega)]
          have hfin : (⟨k + 1 - 1, by dsimp [i] at hi1; omega⟩ : Fin (N - 1)) =
              ⟨i.1 + 1, hi1⟩ := Fin.ext (by change k + 1 - 1 = (k - 1) + 1; omega)
          rw [hfin]
        · have hkN : k + 1 = N := by dsimp [i] at hi1; omega
          rw [dite_eq_right hi1, show (k : ℤ) + 1 = (0 : ℤ) + (N : ℤ) by omega,
            infiniteModeSeq_shift hN hα_ne, infiniteModeSeq_zero, mul_zero, Complex.ofReal_zero]
      have hdk : periodicDistZ hN d (k : ℤ) = periodicDist hN d (i.1 + 1) := by
        rw [periodicDistZ_ofNat]; congr 1; dsimp [i]; omega
      have hdk1 : periodicDistZ hN d ((k : ℤ) - 1) = periodicDist hN d i.1 := by
        rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, periodicDistZ_ofNat]
      have hprev_mul : (if hi0 : 0 < i.1 then
            -(1 / periodicDist hN d i.1) * v₀ ⟨i.1 - 1, by omega⟩ else 0) =
          -(1 / periodicDist hN d i.1) *
            (if hi0 : 0 < i.1 then v₀ ⟨i.1 - 1, by omega⟩ else 0) := by split_ifs <;> ring
      have hnext_mul : (if hi1 : i.1 + 1 < N - 1 then
            -(1 / periodicDist hN d (i.1 + 1)) * v₀ ⟨i.1 + 1, hi1⟩ else 0) =
          -(1 / periodicDist hN d (i.1 + 1)) *
            (if hi1 : i.1 + 1 < N - 1 then v₀ ⟨i.1 + 1, hi1⟩ else 0) := by split_ifs <;> ring
      rw [hprev_mul, hnext_mul] at hrow
      have hd1_pos : periodicDist hN d (i.1 + 1) ≠ 0 := (periodicDist_pos hN hd _).ne'
      have hd0_pos : periodicDist hN d i.1 ≠ 0 := (periodicDist_pos hN hd _).ne'
      have hreal : (if hi1 : i.1 + 1 < N - 1 then v₀ ⟨i.1 + 1, hi1⟩ else 0) =
          periodicDist hN d (i.1 + 1) *
            (1 / periodicDist hN d (i.1 + 1) + 1 / periodicDist hN d i.1 - ωSq) * v₀ i -
          (periodicDist hN d (i.1 + 1) / periodicDist hN d i.1) *
            (if hi0 : 0 < i.1 then v₀ ⟨i.1 - 1, by omega⟩ else 0) := by
        field_simp [hd1_pos, hd0_pos] at hrow ⊢; linarith
      have hcast := congrArg Complex.ofReal hreal
      push_cast at hcast; rw [hnext_C, hcurr_C, hprev_C, hdk, hdk1]; exact hcast
  rw [isFreqSolution_iff]; intro j
  have h0 : 0 ≤ j % (N : ℤ) := Int.emod_nonneg j (by omega)
  have hlt : j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos j (by omega)
  let q : ℤ := j / (N : ℤ); let k : ℕ := (j % (N : ℤ)).toNat
  have hj_eq : j = (k : ℤ) + q * (N : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv j N
    have hk_cast : (k : ℤ) = j % (N : ℤ) := Int.toNat_of_nonneg h0
    dsimp [q]; linarith
  rw [show j + 1 = ((k : ℤ) + 1) + q * (N : ℤ) by omega,
    show j - 1 = ((k : ℤ) - 1) + q * (N : ℤ) by omega, hj_eq,
    infiniteModeSeq_add_mul hN hα_ne, infiniteModeSeq_add_mul hN hα_ne,
    infiniteModeSeq_add_mul hN hα_ne, periodicDistZ_add_mul, periodicDistZ_add_mul,
    hunit k (by omega)]
  ring

end InfiniteModeSequence

section TransferEigenvaluesAndAlphaGap

/-- For any nonzero `ωSq`-eigenvector `v₀` of `unitCellMatrix hN d`, `![v₀ 0, 0]` is an
eigenvector of `cellTransferMatrix hN d ωSq` with eigenvalue `localisationFactor hN d ωSq`. -/
theorem cellTransferMatrix_mulVec_eigen {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} {v₀ : Fin (N - 1) → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀ : unitCellMatrix hN d *ᵥ v₀ = ωSq • v₀) :
    cellTransferMatrix hN d ωSq *ᵥ ![v₀ ⟨0, by omega⟩, 0] =
      localisationFactor hN d ωSq • ![v₀ ⟨0, by omega⟩, 0] := by
  let α : ℝ := localisationFactor hN d ωSq
  let v := infiniteModeSeq hN α v₀
  have hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d) :=
    (mem_spectrum_real_iff_exists_mulVec _ _).mpr ⟨v₀, hv₀_ne, hv₀⟩
  have hα_ne : α ≠ 0 := localisationFactor_ne_zero hN hd hω
  have hcmul := cellTransferMatrix_mulVec_of_isFreqSolution hN d ωSq v
    (isFreqSolution_infiniteModeSeq hN hd hv₀_ne hv₀)
  have hv0 : v 0 = 0 := infiniteModeSeq_zero hN α v₀
  have hv1 : v 1 = (v₀ ⟨0, by omega⟩ : ℂ) := infiniteModeSeq_one hN α v₀
  have hvN : v (N : ℤ) = 0 := by
    dsimp only [v]
    rw [show (N : ℤ) = 0 + N by ring, infiniteModeSeq_shift hN hα_ne,
      infiniteModeSeq_zero, mul_zero]
  have hvN1 : v ((N + 1 : ℕ) : ℤ) = (α * v₀ ⟨0, by omega⟩ : ℂ) := by
    dsimp only [v]
    rw [Nat.cast_add, Nat.cast_one, add_comm (N : ℤ) 1, infiniteModeSeq_shift hN hα_ne,
      infiniteModeSeq_one]
  rw [hv0, hv1, hvN, hvN1] at hcmul
  ext i
  refine Complex.ofReal_injective ?_
  have hof : (((cellTransferMatrix hN d ωSq *ᵥ ![v₀ ⟨0, by omega⟩, 0]) i : ℝ) : ℂ) =
      ((cellTransferMatrix hN d ωSq).map Complex.ofReal *ᵥ ![(v₀ ⟨0, by omega⟩ : ℂ), 0]) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  rw [hof, congrFun hcmul i]
  fin_cases i <;> simp [α]

/-- For every `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`, `localisationFactor hN d ωSq` is a root of
`(cellTransferMatrix hN d ωSq).charpoly`. -/
theorem localisationFactor_isRoot_charpoly_cellTransfer {N : ℕ} (hN : 2 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    (cellTransferMatrix hN d ωSq).charpoly.IsRoot (localisationFactor hN d ωSq) := by
  obtain ⟨v₀, hv₀_ne, hv₀⟩ := (mem_spectrum_real_iff_exists_mulVec _ _).mp hω
  have hv₀' : springMatrix hN d (N - 1) *ᵥ v₀ = ωSq • v₀ := by rwa [← unitCellMatrix_def]
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv₀_ne hv₀'
  let w : Fin 2 → ℝ := ![v₀ ⟨0, by omega⟩, 0]
  have hw_ne : w ≠ 0 := fun h0 ↦ hbd.1 (by simpa [w] using congrFun h0 0)
  have hsub : (Matrix.scalar (Fin 2) (localisationFactor hN d ωSq) -
      cellTransferMatrix hN d ωSq) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, cellTransferMatrix_mulVec_eigen hN hd hv₀_ne hv₀]
    ext i; fin_cases i <;> simp [Matrix.scalar_apply, w]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hsub⟩

/-- Trace identity for `cellTransferMatrix`: `tr(T(ω)) = α + α⁻¹` whenever
`ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`. -/
theorem trace_cellTransferMatrix_eq_add_inv {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    (cellTransferMatrix hN d ωSq).trace =
      localisationFactor hN d ωSq + (localisationFactor hN d ωSq)⁻¹ := by
  have hroot := localisationFactor_isRoot_charpoly_cellTransfer hN hd hω
  rw [Polynomial.IsRoot, charpoly_cellTransferMatrix hN hd ωSq] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hroot
  have hα_ne : localisationFactor hN d ωSq ≠ 0 := localisationFactor_ne_zero hN hd hω
  field_simp [hα_ne] at hroot ⊢; linarith

/-- For every `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`, `(localisationFactor hN d ωSq)⁻¹` is also
a root of `(cellTransferMatrix hN d ωSq).charpoly`. -/
theorem inv_localisationFactor_isRoot_charpoly_cellTransfer {N : ℕ} (hN : 2 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    (cellTransferMatrix hN d ωSq).charpoly.IsRoot (localisationFactor hN d ωSq)⁻¹ := by
  rw [Polynomial.IsRoot, charpoly_cellTransferMatrix hN hd ωSq,
    trace_cellTransferMatrix_eq_add_inv hN hd hω]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  field_simp [localisationFactor_ne_zero hN hd hω]; ring

/-- Complete factorization of `(cellTransferMatrix hN d ωSq).charpoly` as
`(X - C α) * (X - C α⁻¹)` for `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`. -/
theorem charpoly_cellTransferMatrix_eq_mul {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    (cellTransferMatrix hN d ωSq).charpoly =
      (Polynomial.X - Polynomial.C (localisationFactor hN d ωSq)) *
        (Polynomial.X - Polynomial.C (localisationFactor hN d ωSq)⁻¹) := by
  have hα_ne : localisationFactor hN d ωSq ≠ 0 := localisationFactor_ne_zero hN hd hω
  rw [charpoly_cellTransferMatrix hN hd ωSq, trace_cellTransferMatrix_eq_add_inv hN hd hω,
    sub_mul, mul_sub, mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ hα_ne, Polynomial.C_1,
    Polynomial.C_add]
  ring

/-- When `|localisationFactor hN d ωSq| = 1`, `infiniteModeSeq` is a Floquet-Bloch solution
with wavenumber `k = 0` when `α = 1` and `k = π / N` when `α = -1`. -/
theorem isFloquetSolution_of_abs_localisationFactor_eq_one {N : ℕ} (hN : 2 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {ωSq : ℝ} {v₀ : Fin (N - 1) → ℝ}
    (hv₀_ne : v₀ ≠ 0) (hv₀ : unitCellMatrix hN d *ᵥ v₀ = ωSq • v₀)
    (habs : |localisationFactor hN d ωSq| = 1) :
    IsFloquetSolution hN d ωSq
      (if localisationFactor hN d ωSq = 1 then 0 else Real.pi / N)
      (infiniteModeSeq hN (localisationFactor hN d ωSq) v₀) := by
  let α : ℝ := localisationFactor hN d ωSq
  have hv₀' : springMatrix hN d (N - 1) *ᵥ v₀ = ωSq • v₀ := by rwa [← unitCellMatrix_def]
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv₀_ne hv₀'
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [show localisationFactor hN d ωSq = α from rfl, h0, abs_zero] at habs
    exact zero_ne_one habs
  have hexp : Complex.exp
      (Complex.I * N * ((if α = 1 then (0 : ℝ) else Real.pi / N : ℝ) : ℂ)) = (α : ℂ) := by
    rcases (abs_eq (zero_le_one' ℝ)).mp habs with h1 | h1
    · change α = 1 at h1; rw [ite_eq_left h1, h1]; simp
    · change α = -1 at h1
      rw [ite_eq_right (by linarith : α ≠ 1), h1]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : Complex.I * (N : ℂ) * ((Real.pi / N : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast; field_simp [hN_ne]
      rw [harg, Complex.exp_pi_mul_I]; norm_num
  rw [isFloquetSolution_iff]
  refine ⟨isFreqSolution_infiniteModeSeq hN hd hv₀_ne hv₀, ⟨1, ?_⟩, fun j ↦ ?_⟩
  · rw [infiniteModeSeq_one]; exact Complex.ofReal_ne_zero.mpr hbd.1
  · rw [infiniteModeSeq_shift hN hα_ne, hexp]

/-- Periodic-band characterization for unit-cell eigenvalues: for
`ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`, `IsInPeriodicBand hN d ωSq ↔ |localisationFactor| = 1`. -/
theorem isInPeriodicBand_iff_abs_localisationFactor_eq_one {N : ℕ} (hN : 2 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    IsInPeriodicBand hN d ωSq ↔ |localisationFactor hN d ωSq| = 1 := by
  constructor
  · intro hband
    obtain ⟨k, v, hv⟩ := (isInPeriodicBand_iff_exists_isFloquetSolution hN hd ωSq).mp hband
    have hroot := (isFloquetSolution_eigenvalue_cellTransfer hN hd hv).2.2.1
    rw [charpoly_cellTransferMatrix_eq_mul hN hd hω, map_mul, map_sub, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, mul_eq_zero] at hroot
    have hnorm : ‖Complex.exp (Complex.I * N * k)‖ = 1 := by
      rw [show Complex.I * (N : ℂ) * (k : ℂ) = ((N * k : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (N * k)
    rcases hroot with hα | hinv
    · rw [sub_eq_zero.mp hα] at hnorm; simpa [Real.norm_eq_abs] using hnorm
    · rw [sub_eq_zero.mp hinv] at hnorm
      simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, abs_inv] at hnorm
      exact inv_eq_one.mp hnorm
  · intro habs
    obtain ⟨v₀, hv₀_ne, hv₀⟩ := (mem_spectrum_real_iff_exists_mulVec _ _).mp hω
    exact (isInPeriodicBand_iff_exists_isFloquetSolution hN hd ωSq).mpr
      ⟨_, _, isFloquetSolution_of_abs_localisationFactor_eq_one hN hd hv₀_ne hv₀ habs⟩

/-- For any eigenvalue `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`, `ωSq` lies in a band gap of
the infinitely periodic system (`¬ IsInPeriodicBand hN d ωSq`) if and only if
`|localisationFactor hN d ωSq| ≠ 1`. -/
theorem thm_alphaGap {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    ¬ IsInPeriodicBand hN d ωSq ↔ |localisationFactor hN d ωSq| ≠ 1 :=
  not_congr (isInPeriodicBand_iff_abs_localisationFactor_eq_one hN hd hω)

/-- For any unit-cell eigenvalue `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`,
`IsLocalisedMode hN d ωSq` holds if and only if `ωSq` lies in a periodic band gap
(`¬ IsInPeriodicBand hN d ωSq`). -/
theorem isLocalisedMode_iff_not_isInPeriodicBand {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    IsLocalisedMode hN d ωSq ↔ ¬ IsInPeriodicBand hN d ωSq := by
  rw [thm_alpha1 hN hd hω, thm_alphaGap hN hd hω]

/-- Any eigenvalue `ωSq` of `multiCellMatrix hN d (2 ^ q)` that lies in a periodic band gap
(`¬ IsInPeriodicBand hN d ωSq`) is an eigenvalue of the single unit-cell matrix
`unitCellMatrix hN d` and is edge-localised (`IsLocalisedMode hN d ωSq`). -/
theorem pow_two_bandGap_isLocalisedMode {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (q : ℕ)
    (hmem : ωSq ∈ spectrum ℝ (multiCellMatrix hN d (2 ^ q)))
    (hgap : ¬ IsInPeriodicBand hN d ωSq) :
    ωSq ∈ spectrum ℝ (unitCellMatrix hN d) ∧ IsLocalisedMode hN d ωSq := by
  have hunit := prop_pow_two_bandGap hN hd q hmem hgap
  exact ⟨hunit, (isLocalisedMode_iff_not_isInPeriodicBand hN hd hunit).mpr hgap⟩

end TransferEigenvaluesAndAlphaGap

section NonVacuityWitnesses

private lemma witness_bandGap_of_eigenvector {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq α : ℝ} {v₀ : Fin (N - 1) → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀ : unitCellMatrix hN d *ᵥ v₀ = ωSq • v₀)
    (hα_val : -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) *
      (v₀ ⟨N - 2, by omega⟩ / v₀ ⟨0, by omega⟩) = α) (habs : |α| ≠ 1) :
    ωSq ∈ spectrum ℝ (unitCellMatrix hN d) ∧
      localisationFactor hN d ωSq = α ∧
      ¬ IsInPeriodicBand hN d ωSq ∧
      IsLocalisedMode hN d ωSq := by
  have hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d) :=
    (mem_spectrum_real_iff_exists_mulVec _ _).mpr ⟨v₀, hv₀_ne, hv₀⟩
  have hα : localisationFactor hN d ωSq = α :=
    (localisationFactor_eq_of_eigenvector hN hd hv₀_ne hv₀).trans hα_val
  have hne : |localisationFactor hN d ωSq| ≠ 1 := by rwa [hα]
  exact ⟨hω, hα, (thm_alphaGap hN hd hω).mpr hne, (thm_alpha1 hN hd hω).mpr hne⟩

private lemma witness_periodicBand_of_eigenvector {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq α : ℝ} {v₀ : Fin (N - 1) → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀ : unitCellMatrix hN d *ᵥ v₀ = ωSq • v₀)
    (hα_val : -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) *
      (v₀ ⟨N - 2, by omega⟩ / v₀ ⟨0, by omega⟩) = α) (habs : |α| = 1) :
    ωSq ∈ spectrum ℝ (unitCellMatrix hN d) ∧
      localisationFactor hN d ωSq = α ∧
      IsInPeriodicBand hN d ωSq ∧
      ¬ IsLocalisedMode hN d ωSq := by
  have hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d) :=
    (mem_spectrum_real_iff_exists_mulVec _ _).mpr ⟨v₀, hv₀_ne, hv₀⟩
  have hα : localisationFactor hN d ωSq = α :=
    (localisationFactor_eq_of_eigenvector hN hd hv₀_ne hv₀).trans hα_val
  have heq : |localisationFactor hN d ωSq| = 1 := by rwa [hα]
  exact ⟨hω, hα, (isInPeriodicBand_iff_abs_localisationFactor_eq_one hN hd hω).mpr heq,
    fun h ↦ (thm_alpha1 hN hd hω).mp h heq⟩

/-- Non-vacuity witness in a periodic band gap (`N = 3`, `d = ![1, 2, 4]`, `ωSq = 1 / 2`):
`1 / 2` is an eigenvalue of `unitCellMatrix` with `localisationFactor = -1 / 2`, so it lies in a
band gap and is edge-localised. -/
theorem witness_bandGap_localised_three :
    let d : Fin 3 → ℝ := ![1, 2, 4]
    (1 / 2 : ℝ) ∈ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 3) d) ∧
      localisationFactor (by omega : 2 ≤ 3) d (1 / 2) = -1 / 2 ∧
      ¬ IsInPeriodicBand (by omega : 2 ≤ 3) d (1 / 2) ∧
      IsLocalisedMode (by omega : 2 ≤ 3) d (1 / 2) := by
  intro d
  have hd : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
  let v₀ : Fin 2 → ℝ := ![1, 2]
  have hv₀ : unitCellMatrix (by omega : 2 ≤ 3) d *ᵥ v₀ = (1 / 2 : ℝ) • v₀ := by
    ext i; rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [periodicDist_def, d, v₀]; norm_num
  exact witness_bandGap_of_eigenvector (by omega : 2 ≤ 3) hd
    (fun h0 ↦ by simpa [v₀] using congrFun h0 0) hv₀ (by simp [d, v₀]; norm_num) (by norm_num)

/-- Non-vacuity witness in a periodic band gap (`N = 2`, `d = ![1, 2]`, `ωSq = 3 / 2`):
`unitCellMatrix` is `[[3 / 2]]` with `localisationFactor = -1 / 2`, lying in a band gap and
edge-localised. -/
theorem witness_bandGap_localised_two :
    let d : Fin 2 → ℝ := ![1, 2]
    (3 / 2 : ℝ) ∈ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 2) d) ∧
      localisationFactor (by omega : 2 ≤ 2) d (3 / 2) = -1 / 2 ∧
      ¬ IsInPeriodicBand (by omega : 2 ≤ 2) d (3 / 2) ∧
      IsLocalisedMode (by omega : 2 ≤ 2) d (3 / 2) := by
  intro d
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
  let v₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hv₀ : unitCellMatrix (by omega : 2 ≤ 2) d *ᵥ v₀ = (3 / 2 : ℝ) • v₀ := by
    ext i; rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i; simp [periodicDist_def, d, v₀]; norm_num
  exact witness_bandGap_of_eigenvector (by omega : 2 ≤ 2) hd
    (fun h0 ↦ by simpa [v₀] using congrFun h0 0) hv₀ (by simp [d, v₀]; norm_num) (by norm_num)

/-- Non-vacuity witness inside the periodic band (`N = 3`, `d = ![1, 2, 1]`): `ωSq = 1` gives
`localisationFactor = -1` (`k = π / 3`) and `ωSq = 2` gives `localisationFactor = 1` (`k = 0`),
both lying in `IsInPeriodicBand` and not edge-localised. -/
theorem witness_periodicBand_delocalised_three :
    let d : Fin 3 → ℝ := ![1, 2, 1]
    ((1 : ℝ) ∈ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 3) d) ∧
        localisationFactor (by omega : 2 ≤ 3) d 1 = -1 ∧
        IsInPeriodicBand (by omega : 2 ≤ 3) d 1 ∧
        ¬ IsLocalisedMode (by omega : 2 ≤ 3) d 1) ∧
      ((2 : ℝ) ∈ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 3) d) ∧
        localisationFactor (by omega : 2 ≤ 3) d 2 = 1 ∧
        IsInPeriodicBand (by omega : 2 ≤ 3) d 2 ∧
        ¬ IsLocalisedMode (by omega : 2 ≤ 3) d 2) := by
  intro d
  have hd : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
  let v₁ : Fin 2 → ℝ := ![1, 1]
  have hv₁ : unitCellMatrix (by omega : 2 ≤ 3) d *ᵥ v₁ = (1 : ℝ) • v₁ := by
    ext i; rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [periodicDist_def, d, v₁]
  let v₂ : Fin 2 → ℝ := ![1, -1]
  have hv₂ : unitCellMatrix (by omega : 2 ≤ 3) d *ᵥ v₂ = (2 : ℝ) • v₂ := by
    ext i; rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [periodicDist_def, d, v₂] <;> norm_num
  exact ⟨witness_periodicBand_of_eigenvector (by omega : 2 ≤ 3) hd
      (fun h0 ↦ by simpa [v₁] using congrFun h0 0) hv₁ (by simp [d, v₁]) (by norm_num),
    witness_periodicBand_of_eigenvector (by omega : 2 ≤ 3) hd
      (fun h0 ↦ by simpa [v₂] using congrFun h0 0) hv₂ (by simp [d, v₂]) (by norm_num)⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_05402

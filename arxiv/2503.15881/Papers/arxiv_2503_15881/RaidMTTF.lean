module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sharuvan, Ahmed Naufal Abdul Hadee,
   "Using Data Redundancy Techniques to Detect and Correct Errors in Logical Data",
   arXiv:2503.15881, https://arxiv.org/abs/2503.15881, DOI:
   https://doi.org/10.1109/ICEST65883.2025.11428699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# RAID Mean Time To Failure Formulas (Section III.A)

This module formalizes the hardware RAID Mean Time To Failure (MTTF) formulas reviewed in
Section III.A of Sharuvan and Abdul Hadee (`arXiv:2503.15881`, `paper.md` lines 41–99):

- **Equation (1)** (`paper.md` line 44): For a disk array of `N` disks with independent
  exponentially distributed times to failure of rate `r > 0` (single-disk MTTF `1 / r`), the time
  to first disk failure is exponentially distributed with rate `N * r` and its expected value
  (array MTTF) equals `MTTF_Disk / N`.
- **Equation (2)** (`paper.md` line 50): Single-failure-tolerant RAID MTTF formula
  `MTTF_Disk ^ 2 / ((D + C * n_G) * (G + C - 1) * MTTR)`.
- **Equation (3)** (`paper.md` line 97): Dual-check-data RAID level 6 MTTF formula
  `MTTF_Disk ^ 3 / (n * (G - 1) * (G - 2) * MTTR ^ 2)`.

## Main definitions

- `Papers.arxiv_2503_15881.mttfDiskArray` — Equation (1) array MTTF formula.
- `Papers.arxiv_2503_15881.mttfRaid` — Equation (2) RAID MTTF formula.
- `Papers.arxiv_2503_15881.mttfRaid6` — Equation (3) RAID level 6 MTTF formula.

## Main results

- `Papers.arxiv_2503_15881.hasLaw_diskArrayLifetime` — The time to first failure of `ι`-indexed
  i.i.d. exponential disks follows `expMeasure (card ι * r)` (reusing
  `TauCeti.Probability.hasLaw_min_iid_expMeasure`).
- `Papers.arxiv_2503_15881.integral_diskArrayLifetime_eq_mttfDiskArray` — Exact proof of
  Equation (1) from independent exponential failure times.
- `Papers.arxiv_2503_15881.mttfDiskArray_strictAnti` — Adding disks strictly lowers array MTTF.
- `Papers.arxiv_2503_15881.mttfRaid_gt_mttfDiskArray` — Single-parity RAID exceeds bare-array
  MTTF when `MTTF_Disk` sufficiently exceeds `MTTR`.
- `Papers.arxiv_2503_15881.mttfRaid6_gt_mttfRaid` — RAID level 6 exceeds single-parity RAID MTTF
  under small repair times relative to disk lifetime.
- `Papers.arxiv_2503_15881.raidMTTF_nonvacuity` — Unconditional intended-domain witness on a
  4-disk product probability space of independent exponential lifetimes.
-/

public section

namespace Papers.arxiv_2503_15881

open MeasureTheory ProbabilityTheory

/-- Equation (1) (`paper.md` line 44): Mean Time To Failure of a non-redundant array of `n`
identical disks with individual MTTF `mttfDisk`. -/
noncomputable def mttfDiskArray (mttfDisk : ℝ) (n : ℕ) : ℝ :=
  mttfDisk / (n : ℝ)

/-- Equation (2) (`paper.md` line 50): Mean Time To Failure of a single-failure-tolerant RAID
organization with `D` total data disks, `C` check disks per reliability group, `nG` reliability
groups, `G` data disks per group, single-disk MTTF `mttfDisk`, and single-disk repair time
`mttr`. -/
noncomputable def mttfRaid (mttfDisk mttr : ℝ) (D C nG G : ℕ) : ℝ :=
  mttfDisk ^ 2 / (((D + C * nG : ℕ) : ℝ) * ((G + C - 1 : ℕ) : ℝ) * mttr)

/-- Equation (3) (`paper.md` line 97): Mean Time To Failure of a RAID level 6 array with `n` total
disks, `G` disks per group, single-disk MTTF `mttfDisk`, and single-disk repair time `mttr`. -/
noncomputable def mttfRaid6 (mttfDisk mttr : ℝ) (n G : ℕ) : ℝ :=
  mttfDisk ^ 3 / ((n : ℝ) * ((G - 1 : ℕ) : ℝ) * ((G - 2 : ℕ) : ℝ) * mttr ^ 2)

/-- For a nonempty finite array of disks with independent exponential failure times of common
rate `r > 0`, the time to first disk failure has exponential law of rate `(card ι) * r`. -/
theorem hasLaw_diskArrayLifetime {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {r : ℝ} (hr : 0 < r) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) :
    HasLaw (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω)
      (expMeasure ((Fintype.card ι : ℝ) * r)) P :=
  TauCeti.Probability.hasLaw_min_iid_expMeasure hr hindep hlaw

/-- Equation (1) (`paper.md` line 44): Under independent exponentially distributed disk failure
times with common failure rate `r > 0`, the single-disk MTTF is `r⁻¹` and the expected time to
first failure of the array equals `mttfDiskArray (r⁻¹) (Fintype.card ι) = MTTF_Disk / N`. -/
theorem integral_diskArrayLifetime_eq_mttfDiskArray {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : ι → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) (i₀ : ι) :
    ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) ∂P =
      mttfDiskArray (∫ ω, X i₀ ω ∂P) (Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ‹Nonempty ι›
  have hmin : HasLaw (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω)
      (expMeasure ((Fintype.card ι : ℝ) * r)) P :=
    hasLaw_diskArrayLifetime hr hindep hlaw
  have hsingle : ∫ ω, X i₀ ω ∂P = r⁻¹ :=
    ((hlaw i₀).integral_comp (f := fun x ↦ x) measurable_id.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_id_expMeasure hr)
  have harray : ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) ∂P =
      ((Fintype.card ι : ℝ) * r)⁻¹ :=
    (hmin.integral_comp (f := fun x ↦ x) measurable_id.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_id_expMeasure (mul_pos hcard hr))
  rw [harray, hsingle, mttfDiskArray, div_eq_mul_inv, mul_inv, mul_comm]

/-- Section III.A (`paper.md` line 47): Adding disks to a non-redundant array strictly reduces
the array MTTF whenever single-disk MTTF is positive. -/
theorem mttfDiskArray_strictAnti {mttfDisk : ℝ} (hm : 0 < mttfDisk) {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (h : n₁ < n₂) :
    mttfDiskArray mttfDisk n₂ < mttfDiskArray mttfDisk n₁ := by
  unfold mttfDiskArray
  have h1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have h12 : (n₁ : ℝ) < n₂ := Nat.cast_lt.mpr h
  exact div_lt_div_of_pos_left hm h1 h12

/-- For a single-group single-parity RAID array (`nG = 1`, `C = 1`, `D = G`), Equation (2)
simplifies to `mttfDisk ^ 2 / ((G + 1) * G * mttr)`. -/
theorem mttfRaid_singleGroup {mttfDisk mttr : ℝ} {G : ℕ} :
    mttfRaid mttfDisk mttr G 1 1 G =
      mttfDisk ^ 2 / (((G + 1 : ℕ) : ℝ) * (G : ℝ) * mttr) := by
  simp [mttfRaid]

/-- Comparing Equation (2) with Equation (1) for a RAID array of `n = D + C * nG` total disks:
RAID strictly increases MTTF over a bare array of the same `n` disks whenever
`(G + C - 1) * mttr < mttfDisk`. -/
theorem mttfRaid_gt_mttfDiskArray {mttfDisk mttr : ℝ} {D C nG G : ℕ}
    (hm : 0 < mttfDisk) (hr : 0 < mttr) (hn : 0 < D + C * nG) (hgc : 1 < G + C)
    (hfast : ((G + C - 1 : ℕ) : ℝ) * mttr < mttfDisk) :
    mttfDiskArray mttfDisk (D + C * nG) < mttfRaid mttfDisk mttr D C nG G := by
  unfold mttfDiskArray mttfRaid
  have hnR : (0 : ℝ) < (D + C * nG : ℕ) := Nat.cast_pos.mpr hn
  have hgcR : (0 : ℝ) < (G + C - 1 : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hgc)
  have hden : 0 < ((D + C * nG : ℕ) : ℝ) * ((G + C - 1 : ℕ) : ℝ) * mttr := by positivity
  rw [div_lt_div_iff₀ hnR hden]
  have hmul : mttfDisk * (((G + C - 1 : ℕ) : ℝ) * mttr) < mttfDisk * mttfDisk :=
    mul_lt_mul_of_pos_left hfast hm
  have hmul' : mttfDisk * (((G + C - 1 : ℕ) : ℝ) * mttr) * ((D + C * nG : ℕ) : ℝ) <
      mttfDisk * mttfDisk * ((D + C * nG : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_right hmul hnR
  nlinarith

/-- Comparing Equation (3) (RAID level 6) against Equation (2) (single-check RAID on `n` total
disks with `C = 1`, `n = D + nG`): RAID level 6 strictly improves MTTF whenever
`(G - 2) * mttr < mttfDisk`. -/
theorem mttfRaid6_gt_mttfRaid {mttfDisk mttr : ℝ} {D nG G : ℕ}
    (hm : 0 < mttfDisk) (hr : 0 < mttr) (hn : 0 < D + nG) (hG : 2 < G)
    (hfast : ((G - 2 : ℕ) : ℝ) * mttr < mttfDisk) :
    mttfRaid mttfDisk mttr D 1 nG G < mttfRaid6 mttfDisk mttr (D + nG) G := by
  unfold mttfRaid mttfRaid6
  have hG1 : 0 < G - 1 := by omega
  have hG2 : 0 < G - 2 := by omega
  have hG1_eq : G + 1 - 1 = G := by omega
  have hD1 : D + 1 * nG = D + nG := by omega
  rw [hG1_eq, hD1]
  have hnR : (0 : ℝ) < (D + nG : ℕ) := Nat.cast_pos.mpr hn
  have hGR : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  have hG1R : (0 : ℝ) < (G - 1 : ℕ) := Nat.cast_pos.mpr hG1
  have hG2R : (0 : ℝ) < (G - 2 : ℕ) := Nat.cast_pos.mpr hG2
  have hG1leG : ((G - 1 : ℕ) : ℝ) ≤ G := by exact_mod_cast Nat.sub_le G 1
  have hden1 : 0 < ((D + nG : ℕ) : ℝ) * (G : ℝ) * mttr := by positivity
  have hden2 : 0 < ((D + nG : ℕ) : ℝ) * ((G - 1 : ℕ) : ℝ) * ((G - 2 : ℕ) : ℝ) * mttr ^ 2 := by
    positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hstep1 : ((G - 1 : ℕ) : ℝ) * (((G - 2 : ℕ) : ℝ) * mttr) < (G : ℝ) * mttfDisk := by
    calc ((G - 1 : ℕ) : ℝ) * (((G - 2 : ℕ) : ℝ) * mttr)
        ≤ (G : ℝ) * (((G - 2 : ℕ) : ℝ) * mttr) :=
          mul_le_mul_of_nonneg_right hG1leG (by positivity)
      _ < (G : ℝ) * mttfDisk := mul_lt_mul_of_pos_left hfast hGR
  have hscale : 0 < mttfDisk ^ 2 * ((D + nG : ℕ) : ℝ) * mttr := by positivity
  have hmul := mul_lt_mul_of_pos_left hstep1 hscale
  linarith [show mttfDisk ^ 2 * ((D + nG : ℕ) : ℝ) * mttr *
      (((G - 1 : ℕ) : ℝ) * (((G - 2 : ℕ) : ℝ) * mttr)) =
      mttfDisk ^ 2 * (((D + nG : ℕ) : ℝ) * ((G - 1 : ℕ) : ℝ) * ((G - 2 : ℕ) : ℝ) * mttr ^ 2) by
      ring,
    show mttfDisk ^ 2 * ((D + nG : ℕ) : ℝ) * mttr * ((G : ℝ) * mttfDisk) =
      mttfDisk ^ 3 * (((D + nG : ℕ) : ℝ) * (G : ℝ) * mttr) by ring]

/-- Unconditional intended-domain non-vacuity witness for `hasLaw_diskArrayLifetime` and
`integral_diskArrayLifetime_eq_mttfDiskArray` on a concrete 4-disk product probability space of
independent `Exp(1)` lifetimes (giving array MTTF `1 / 4`). -/
theorem raidMTTF_nonvacuity :
    let P : Measure (Fin 4 → ℝ) := Measure.pi (fun _ : Fin 4 ↦ expMeasure 1)
    let X : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun X P ∧
      (∀ i, HasLaw (X i) (expMeasure 1) P) ∧
      ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) ∂P = 1 / 4 := by
  intro P X
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hindep : iIndepFun X P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i, HasLaw (X i) (expMeasure 1) P := fun i ↦ by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    exact measurePreserving_eval (fun _ : Fin 4 ↦ expMeasure 1) i |>.map_eq
  refine ⟨hindep, hlaw, ?_⟩
  rw [integral_diskArrayLifetime_eq_mttfDiskArray one_pos hindep hlaw 0]
  have h0 : ∫ ω, X 0 ω ∂P = 1 := by
    calc ∫ ω, X 0 ω ∂P = ∫ x, x ∂expMeasure 1 :=
          (hlaw 0).integral_comp (f := fun x ↦ x) measurable_id.aestronglyMeasurable
      _ = 1 := by rw [TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]
  rw [h0, mttfDiskArray]
  norm_num

end Papers.arxiv_2503_15881

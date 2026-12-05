module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP
public import Papers.arxiv_2511_18025.CSDPGeneralization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Tight Privacy-Leakage Bound: User-Split and Bayes-Chain Factorization

This module formalizes the user-split coordinate decomposition and Appendix C Bayes-chain
conditional probability factorization (`appendix:thm2`, Step 2) of Section V.B of Luo, Zhang, Xu,
Chen, and Huang, *Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`), under standard
Lean axioms:

- `OtherUsers` and `splitUserEquiv`: splitting a snapshot `Fin s → 𝒳` at user `i` into
  `(x_i, x_{-i})`.
- `jointAgedProb`, `sliceMarginalReal`, and single-user / complement marginals
  (`condZ_iGivenX_i`, `condZ_complGivenX_compl`, `condX_iGivenX_compl`, etc.).
- Likelihood-ratio factors `ratioR1`, `ratioR2`, `ratioR3` and the exact Bayes-chain factorization
  `condAged_factorization_r1_r2_r3`.

Literal Definition 10 (`def:bdtv`) and counterexamples to literal Theorem 2 (`thm:tight`) appear
in `TightBoundCounterexamples`, and the repaired tight leakage bound appears in `TightBoundTheorem`.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### User-split equivalence and Appendix C conditional probability factorization -/

section UserSplit

/-- Index type `OtherUsers s i` collecting all user coordinates `j : Fin s` distinct from `i`. -/
@[expose] def OtherUsers (s : ℕ) (i : Fin s) : Type :=
  {j : Fin s // j ≠ i}

/-- Unfolding formula for `OtherUsers`. -/
lemma otherUsers_def (s : ℕ) (i : Fin s) :
    OtherUsers s i = {j : Fin s // j ≠ i} := by
  rfl

/-- `Fintype` instance on `OtherUsers s i`. -/
scoped instance instFintypeOtherUsers (s : ℕ) (i : Fin s) : Fintype (OtherUsers s i) :=
  inferInstanceAs (Fintype {j : Fin s // j ≠ i})

/-- `DecidableEq` instance on `OtherUsers s i`. -/
scoped instance instDecidableEqOtherUsers (s : ℕ) (i : Fin s) : DecidableEq (OtherUsers s i) :=
  inferInstanceAs (DecidableEq {j : Fin s // j ≠ i})

/-- Constructor for `OtherUsers s i`. -/
@[expose] def OtherUsers.mk {s : ℕ} {i : Fin s} (j : Fin s) (hj : j ≠ i) : OtherUsers s i :=
  ⟨j, hj⟩

/-- Unfolding formula for `OtherUsers.mk`. -/
lemma otherUsers_mk_def {s : ℕ} {i : Fin s} (j : Fin s) (hj : j ≠ i) :
    OtherUsers.mk j hj = (⟨j, hj⟩ : {k : Fin s // k ≠ i}) := by
  rfl

/-- Underlying `Fin s` index of an element of `OtherUsers s i`. -/
@[expose] def OtherUsers.val {s : ℕ} {i : Fin s} (j : OtherUsers s i) : Fin s :=
  j.1

/-- Unfolding formula for `OtherUsers.val`. -/
lemma otherUsers_val_def {s : ℕ} {i : Fin s} (j : OtherUsers s i) :
    OtherUsers.val j = j.1 := by
  rfl

/-- Extensionality for `OtherUsers s i`. -/
@[ext]
lemma OtherUsers.ext {s : ℕ} {i : Fin s} {a b : OtherUsers s i} (h : a.val = b.val) : a = b :=
  Subtype.ext h

/-- Inequality property of `OtherUsers.val`. -/
lemma OtherUsers.ne {s : ℕ} {i : Fin s} (j : OtherUsers s i) : j.val ≠ i :=
  j.2

/-- Simplification of `(OtherUsers.mk j hj).val`. -/
@[simp, grind =]
lemma OtherUsers.val_mk {s : ℕ} {i : Fin s} (j : Fin s) (hj : j ≠ i) :
    (OtherUsers.mk j hj).val = j := by
  rfl

/-- Simplification of `OtherUsers.mk j.val h`. -/
@[simp, grind =]
lemma OtherUsers.mk_val {s : ℕ} {i : Fin s} (j : OtherUsers s i) (h : j.val ≠ i) :
    OtherUsers.mk j.val h = j :=
  OtherUsers.ext rfl

/-- Equivalence splitting a vector `Fin s → 𝒳` at user `i` into `(x_i, x_{-i})`. -/
@[expose] def splitUserEquiv {𝒳 : Type*} {s : ℕ} (i : Fin s) :
    (Fin s → 𝒳) ≃ 𝒳 × (OtherUsers s i → 𝒳) where
  toFun x := (x i, fun j ↦ x j.val)
  invFun p j := if h : j = i then p.1 else p.2 (OtherUsers.mk j h)
  left_inv x := by
    ext j
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.ne]

/-- Unfolding formula for `splitUserEquiv`. -/
lemma splitUserEquiv_def {𝒳 : Type*} {s : ℕ} (i : Fin s) :
    splitUserEquiv (𝒳 := 𝒳) i =
      { toFun := fun x ↦ (x i, fun j ↦ x j.val)
        invFun := fun p j ↦ if h : j = i then p.1 else p.2 (OtherUsers.mk j h)
        left_inv := fun x ↦ by
          ext j
          dsimp only
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun p ↦ by
          ext
          · simp
          · rename_i j
            simp [j.ne] } := by
  rfl

/-- First component of `splitUserEquiv i x`. -/
@[simp, grind =]
lemma splitUserEquiv_apply_fst {𝒳 : Type*} {s : ℕ} (i : Fin s) (x : Fin s → 𝒳) :
    (splitUserEquiv i x).1 = x i := by
  rfl

/-- Second component of `splitUserEquiv i x` at `j : OtherUsers s i`. -/
@[simp, grind =]
lemma splitUserEquiv_apply_snd {𝒳 : Type*} {s : ℕ} (i : Fin s) (x : Fin s → 𝒳)
    (j : OtherUsers s i) :
    (splitUserEquiv i x).2 j = x j.val := by
  rfl

/-- Inverse of `splitUserEquiv i` evaluated at `i`. -/
@[simp, grind =]
lemma splitUserEquiv_symm_apply_self {𝒳 : Type*} {s : ℕ} (i : Fin s)
    (xi : 𝒳) (xc : OtherUsers s i → 𝒳) :
    (splitUserEquiv i).symm (xi, xc) i = xi := by
  simp [splitUserEquiv]

/-- Inverse of `splitUserEquiv i` evaluated at `j ≠ i`. -/
@[simp, grind =]
lemma splitUserEquiv_symm_apply_ne {𝒳 : Type*} {s : ℕ} (i : Fin s)
    (xi : 𝒳) (xc : OtherUsers s i → 𝒳) {j : Fin s} (hj : j ≠ i) :
    (splitUserEquiv i).symm (xi, xc) j = xc (OtherUsers.mk j hj) := by
  simp [splitUserEquiv, hj]

/-- Equivalence splitting `Fin s → 𝒳` into `𝒳 × (OtherUsers s i → 𝒳)` agrees on updates. -/
lemma splitUserEquiv_symm_fst_snd {𝒳 : Type*} {s : ℕ} (i : Fin s) (x : Fin s → 𝒳) :
    (splitUserEquiv i).symm (x i, (splitUserEquiv i x).2) = x :=
  (splitUserEquiv i).left_inv x

/-- Joint real-valued probability $\Pr[X_t = x_t, Z = z]$ where $Z = \mathrm{franAgedSnapshot}$. -/
noncomputable def jointAgedProb {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (x_t z : Fin s → 𝒳) : ℝ :=
  (π.map (fun X ↦ (X t, franAgedSnapshot t A hA X)) (x_t, z)).toReal

/-- Unfolding formula for `jointAgedProb`. -/
lemma jointAgedProb_def {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) :
    jointAgedProb π t A hA =
      fun x_t z ↦ (π.map (fun X ↦ (X t, franAgedSnapshot t A hA X)) (x_t, z)).toReal := by
  rfl

/-- Evaluation formula for `jointAgedProb`. -/
@[simp, grind =]
lemma jointAgedProb_apply {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (x_t z : Fin s → 𝒳) :
    jointAgedProb π t A hA x_t z =
      (π.map (fun X ↦ (X t, franAgedSnapshot t A hA X)) (x_t, z)).toReal := by
  rfl

/-- Nonnegativity of `jointAgedProb`. -/
lemma jointAgedProb_nonneg {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (x_t z : Fin s → 𝒳) :
    0 ≤ jointAgedProb π t A hA x_t z :=
  ENNReal.toReal_nonneg

/-- Real-valued time-$t$ slice marginal $\Pr[X_t = x_t]$. -/
noncomputable def sliceMarginalReal {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (x_t : Fin s → 𝒳) : ℝ :=
  (sliceMarginal π t x_t).toReal

/-- Unfolding formula for `sliceMarginalReal`. -/
lemma sliceMarginalReal_def {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) :
    sliceMarginalReal π t = fun x_t ↦ (sliceMarginal π t x_t).toReal := by
  rfl

/-- Evaluation formula for `sliceMarginalReal`. -/
@[simp, grind =]
lemma sliceMarginalReal_apply {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (x_t : Fin s → 𝒳) :
    sliceMarginalReal π t x_t = (sliceMarginal π t x_t).toReal := by
  rfl

/-- Nonnegativity of `sliceMarginalReal`. -/
lemma sliceMarginalReal_nonneg {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (x_t : Fin s → 𝒳) :
    0 ≤ sliceMarginalReal π t x_t :=
  ENNReal.toReal_nonneg

/-- Positivity of `sliceMarginalReal` from nonzero `sliceMarginal`. -/
lemma sliceMarginalReal_pos_of_ne_zero {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) {x_t : Fin s → 𝒳} (hx : sliceMarginal π t x_t ≠ 0) :
    0 < sliceMarginalReal π t x_t :=
  ENNReal.toReal_pos hx ((sliceMarginal π t).apply_ne_top x_t)

/-- Finite-sum characterization of `jointAgedProb`. -/
lemma jointAgedProb_eq_sum {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (x_t z : Fin s → 𝒳) :
    jointAgedProb π t A hA x_t z =
      ∑ X : Fin T → Fin s → 𝒳,
        if (x_t, z) = (X t, franAgedSnapshot t A hA X) then (π X).toReal else 0 := by
  rw [jointAgedProb_apply, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun X _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  split_ifs <;> simp

/-- Summing `jointAgedProb` over `z` recovers `sliceMarginalReal`. -/
lemma sum_jointAgedProb_eq_sliceMarginalReal {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (x_t : Fin s → 𝒳) :
    ∑ z : Fin s → 𝒳, jointAgedProb π t A hA x_t z = sliceMarginalReal π t x_t := by
  classical
  simp_rw [jointAgedProb_eq_sum]
  rw [Finset.sum_comm, sliceMarginalReal_apply, sliceMarginal_apply_sum,
    ENNReal.toReal_sum (fun X _ ↦ by
      by_cases hX : X t = x_t
      · simp [hX, PMF.apply_ne_top]
      · simp [hX])]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hX : X t = x_t
  · rw [Set.indicator_of_mem hX]
    refine (Finset.sum_eq_single (franAgedSnapshot t A hA X) (fun z _ hz ↦ ?_) (by simp)).trans
      (by simp [hX.symm])
    rw [ite_eq_right_iff]
    intro h
    exact False.elim (hz (Prod.ext_iff.mp h).2)
  · rw [Set.indicator_of_notMem hX, ENNReal.toReal_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h
    exact False.elim (hX (Prod.ext_iff.mp h).1.symm)

/-- Total sum of `sliceMarginalReal` over `x_t` is `1`. -/
lemma sum_sliceMarginalReal_eq_one {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) :
    ∑ x_t : Fin s → 𝒳, sliceMarginalReal π t x_t = 1 := by
  have hsum1 : (∑ x_t : Fin s → 𝒳, sliceMarginal π t x_t) = 1 := by
    have h := (sliceMarginal π t).tsum_coe
    rwa [tsum_fintype] at h
  simp only [sliceMarginalReal_apply]
  rw [← ENNReal.toReal_sum (fun x _ ↦ (sliceMarginal π t).apply_ne_top x), hsum1,
    ENNReal.toReal_one]

/-- Total sum of `jointAgedProb` over `(x_t, z)` is `1`. -/
lemma sum_jointAgedProb_eq_one {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) :
    ∑ x_t : Fin s → 𝒳, ∑ z : Fin s → 𝒳, jointAgedProb π t A hA x_t z = 1 := by
  simp_rw [sum_jointAgedProb_eq_sliceMarginalReal, sum_sliceMarginalReal_eq_one]

/-- Real conditional aged snapshot probability $\Pr[Z = z \mid X_t = x_t]$ equals
`jointAgedProb / sliceMarginalReal`. -/
lemma condAgedMap_toReal_eq {𝒳 : Type*} [Finite 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) (z : Fin s → 𝒳) :
    (((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)) z).toReal =
      jointAgedProb π t A hA x_t z / sliceMarginalReal π t x_t := by
  classical
  let _ := Fintype.ofFinite 𝒳
  have hm_top : sliceMarginal π t x_t ≠ ⊤ := (sliceMarginal π t).apply_ne_top x_t
  rw [PMF.map_apply, tsum_fintype, jointAgedProb_apply, PMF.map_apply, tsum_fintype,
    sliceMarginalReal_apply, ← ENNReal.toReal_div]
  congr 1
  rw [ENNReal.sum_div]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases hXt : X t = x_t
  · by_cases hZ : z = franAgedSnapshot t A hA X
    · simp [hXt, hZ]
    · simp [hZ]
  · simp [hXt, Ne.symm hXt]

/-- Marginal $\Pr[X_t(i) = x_i]$ summed over other users `x_{-i}`. -/
noncomputable def probX_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (i : Fin s) (x_i : 𝒳) : ℝ :=
  ∑ x_c : OtherUsers s i → 𝒳, sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))

/-- Unfolding formula for `probX_i`. -/
lemma probX_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (i : Fin s) :
    probX_i π t i =
      fun x_i ↦ ∑ x_c : OtherUsers s i → 𝒳,
        sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) := by
  rfl

/-- Evaluation formula for `probX_i`. -/
@[simp, grind =]
lemma probX_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (i : Fin s) (x_i : 𝒳) :
    probX_i π t i x_i =
      ∑ x_c : OtherUsers s i → 𝒳, sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) := by
  rfl

/-- Marginal $\Pr[X_t(-i) = x_{-i}]$ summed over user `i`. -/
noncomputable def probX_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (i : Fin s) (x_c : OtherUsers s i → 𝒳) : ℝ :=
  ∑ x_i : 𝒳, sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c))

/-- Unfolding formula for `probX_compl`. -/
lemma probX_compl_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (i : Fin s) :
    probX_compl π t i =
      fun x_c ↦ ∑ x_i : 𝒳, sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) := by
  rfl

/-- Evaluation formula for `probX_compl`. -/
@[simp, grind =]
lemma probX_compl_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (i : Fin s) (x_c : OtherUsers s i → 𝒳) :
    probX_compl π t i x_c =
      ∑ x_i : 𝒳, sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) := by
  rfl

/-- Joint marginal $\Pr[X_t = x_t, Z(i) = z_i]$. -/
noncomputable def probX_tZ_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (z_i : 𝒳) : ℝ :=
  ∑ z_c : OtherUsers s i → 𝒳, jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c))

/-- Unfolding formula for `probX_tZ_i`. -/
lemma probX_tZ_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    probX_tZ_i π t A hA i =
      fun x_t z_i ↦ ∑ z_c : OtherUsers s i → 𝒳,
        jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) := by
  rfl

/-- Evaluation formula for `probX_tZ_i`. -/
@[simp, grind =]
lemma probX_tZ_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (z_i : 𝒳) :
    probX_tZ_i π t A hA i x_t z_i =
      ∑ z_c : OtherUsers s i → 𝒳,
        jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) := by
  rfl

/-- Joint marginal $\Pr[X_t = x_t, Z(-i) = z_{-i}]$. -/
noncomputable def probX_tZ_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (z_c : OtherUsers s i → 𝒳) : ℝ :=
  ∑ z_i : 𝒳, jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c))

/-- Unfolding formula for `probX_tZ_compl`. -/
lemma probX_tZ_compl_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    probX_tZ_compl π t A hA i =
      fun x_t z_c ↦ ∑ z_i : 𝒳,
        jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) := by
  rfl

/-- Evaluation formula for `probX_tZ_compl`. -/
@[simp, grind =]
lemma probX_tZ_compl_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (z_c : OtherUsers s i → 𝒳) :
    probX_tZ_compl π t A hA i x_t z_c =
      ∑ z_i : 𝒳, jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) := by
  rfl

/-- Joint marginal $\Pr[X_t(i) = x_i, Z(i) = z_i]$. -/
noncomputable def probX_iZ_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_i z_i : 𝒳) : ℝ :=
  ∑ x_c : OtherUsers s i → 𝒳, probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_i

/-- Unfolding formula for `probX_iZ_i`. -/
lemma probX_iZ_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    probX_iZ_i π t A hA i =
      fun x_i z_i ↦ ∑ x_c : OtherUsers s i → 𝒳,
        probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_i := by
  rfl

/-- Evaluation formula for `probX_iZ_i`. -/
@[simp, grind =]
lemma probX_iZ_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_i z_i : 𝒳) :
    probX_iZ_i π t A hA i x_i z_i =
      ∑ x_c : OtherUsers s i → 𝒳,
        probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_i := by
  rfl

/-- Joint marginal $\Pr[X_t(-i) = x_{-i}, Z(-i) = z_{-i}]$. -/
noncomputable def probX_complZ_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c z_c : OtherUsers s i → 𝒳) : ℝ :=
  ∑ x_i : 𝒳, probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_c

/-- Unfolding formula for `probX_complZ_compl`. -/
lemma probX_complZ_compl_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    probX_complZ_compl π t A hA i =
      fun x_c z_c ↦ ∑ x_i : 𝒳,
        probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_c := by
  rfl

/-- Evaluation formula for `probX_complZ_compl`. -/
@[simp, grind =]
lemma probX_complZ_compl_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c z_c : OtherUsers s i → 𝒳) :
    probX_complZ_compl π t A hA i x_c z_c =
      ∑ x_i : 𝒳, probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_c := by
  rfl

/-- Conditional probability $\Pr[Z(i) = z_i \mid X_t(i) = x_i]$. -/
noncomputable def condZ_iGivenX_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_i z_i : 𝒳) : ℝ :=
  probX_iZ_i π t A hA i x_i z_i / probX_i π t i x_i

/-- Unfolding formula for `condZ_iGivenX_i`. -/
lemma condZ_iGivenX_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    condZ_iGivenX_i π t A hA i =
      fun x_i z_i ↦ probX_iZ_i π t A hA i x_i z_i / probX_i π t i x_i := by
  rfl

/-- Evaluation formula for `condZ_iGivenX_i`. -/
@[simp, grind =]
lemma condZ_iGivenX_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_i z_i : 𝒳) :
    condZ_iGivenX_i π t A hA i x_i z_i =
      probX_iZ_i π t A hA i x_i z_i / probX_i π t i x_i := by
  rfl

/-- Conditional probability $\Pr[Z(-i) = z_{-i} \mid X_t(-i) = x_{-i}]$. -/
noncomputable def condZ_complGivenX_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c z_c : OtherUsers s i → 𝒳) : ℝ :=
  probX_complZ_compl π t A hA i x_c z_c / probX_compl π t i x_c

/-- Unfolding formula for `condZ_complGivenX_compl`. -/
lemma condZ_complGivenX_compl_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    condZ_complGivenX_compl π t A hA i =
      fun x_c z_c ↦ probX_complZ_compl π t A hA i x_c z_c / probX_compl π t i x_c := by
  rfl

/-- Evaluation formula for `condZ_complGivenX_compl`. -/
@[simp, grind =]
lemma condZ_complGivenX_compl_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c z_c : OtherUsers s i → 𝒳) :
    condZ_complGivenX_compl π t A hA i x_c z_c =
      probX_complZ_compl π t A hA i x_c z_c / probX_compl π t i x_c := by
  rfl

/-- Conditional probability $\Pr[X_t(i) = x_i \mid X_t(-i) = x_{-i}]$. -/
noncomputable def condX_iGivenX_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s)
    (x_i : 𝒳) (x_c : OtherUsers s i → 𝒳) : ℝ :=
  sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) / probX_compl π t i x_c

/-- Unfolding formula for `condX_iGivenX_compl`. -/
lemma condX_iGivenX_compl_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s) :
    condX_iGivenX_compl π t i =
      fun x_i x_c ↦ sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) /
        probX_compl π t i x_c := by
  rfl

/-- Evaluation formula for `condX_iGivenX_compl`. -/
@[simp, grind =]
lemma condX_iGivenX_compl_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s)
    (x_i : 𝒳) (x_c : OtherUsers s i → 𝒳) :
    condX_iGivenX_compl π t i x_i x_c =
      sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) / probX_compl π t i x_c := by
  rfl

/-- Conditional probability $\Pr[X_t(i) = x_i \mid X_t(-i) = x_{-i}, Z(-i) = z_{-i}]$. -/
noncomputable def condX_iGivenX_complZ_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_i : 𝒳) (x_c z_c : OtherUsers s i → 𝒳) : ℝ :=
  probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_c /
    probX_complZ_compl π t A hA i x_c z_c

/-- Unfolding formula for `condX_iGivenX_complZ_compl`. -/
lemma condX_iGivenX_complZ_compl_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    condX_iGivenX_complZ_compl π t A hA i =
      fun x_i x_c z_c ↦
        probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_c /
          probX_complZ_compl π t A hA i x_c z_c := by
  rfl

/-- Evaluation formula for `condX_iGivenX_complZ_compl`. -/
@[simp, grind =]
lemma condX_iGivenX_complZ_compl_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_i : 𝒳) (x_c z_c : OtherUsers s i → 𝒳) :
    condX_iGivenX_complZ_compl π t A hA i x_i x_c z_c =
      probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_c /
        probX_complZ_compl π t A hA i x_c z_c := by
  rfl

/-- Conditional probability $\Pr[X_t(-i) = x_{-i} \mid X_t(i) = x_i]$. -/
noncomputable def condX_complGivenX_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s)
    (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) : ℝ :=
  sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) / probX_i π t i x_i

/-- Unfolding formula for `condX_complGivenX_i`. -/
lemma condX_complGivenX_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s) :
    condX_complGivenX_i π t i =
      fun x_c x_i ↦ sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) /
        probX_i π t i x_i := by
  rfl

/-- Evaluation formula for `condX_complGivenX_i`. -/
@[simp, grind =]
lemma condX_complGivenX_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s)
    (x_c : OtherUsers s i → 𝒳) (x_i : 𝒳) :
    condX_complGivenX_i π t i x_c x_i =
      sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, x_c)) / probX_i π t i x_i := by
  rfl

/-- Conditional probability $\Pr[X_t(-i) = x_{-i} \mid X_t(i) = x_i, Z(i) = z_i]$. -/
noncomputable def condX_complGivenX_iZ_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i z_i : 𝒳) : ℝ :=
  probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_i / probX_iZ_i π t A hA i x_i z_i

/-- Unfolding formula for `condX_complGivenX_iZ_i`. -/
lemma condX_complGivenX_iZ_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    condX_complGivenX_iZ_i π t A hA i =
      fun x_c x_i z_i ↦ probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_i /
        probX_iZ_i π t A hA i x_i z_i := by
  rfl

/-- Evaluation formula for `condX_complGivenX_iZ_i`. -/
@[simp, grind =]
lemma condX_complGivenX_iZ_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c : OtherUsers s i → 𝒳) (x_i z_i : 𝒳) :
    condX_complGivenX_iZ_i π t A hA i x_c x_i z_i =
      probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_i, x_c)) z_i /
        probX_iZ_i π t A hA i x_i z_i := by
  rfl

/-- Conditional probability $\Pr[Z(-i) = z_{-i} \mid X_t = x_t]$. -/
noncomputable def condZ_complGivenX_t {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_c : OtherUsers s i → 𝒳) : ℝ :=
  probX_tZ_compl π t A hA i x_t z_c / sliceMarginalReal π t x_t

/-- Unfolding formula for `condZ_complGivenX_t`. -/
lemma condZ_complGivenX_t_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    condZ_complGivenX_t π t A hA i =
      fun x_t z_c ↦ probX_tZ_compl π t A hA i x_t z_c / sliceMarginalReal π t x_t := by
  rfl

/-- Evaluation formula for `condZ_complGivenX_t`. -/
@[simp, grind =]
lemma condZ_complGivenX_t_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_c : OtherUsers s i → 𝒳) :
    condZ_complGivenX_t π t A hA i x_t z_c =
      probX_tZ_compl π t A hA i x_t z_c / sliceMarginalReal π t x_t := by
  rfl

/-- Conditional probability $\Pr[Z(-i) = z_{-i} \mid X_t = x_t, Z(i) = z_i]$. -/
noncomputable def condZ_complGivenX_tZ_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_i : 𝒳) (z_c : OtherUsers s i → 𝒳) : ℝ :=
  jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) / probX_tZ_i π t A hA i x_t z_i

/-- Unfolding formula for `condZ_complGivenX_tZ_i`. -/
lemma condZ_complGivenX_tZ_i_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) :
    condZ_complGivenX_tZ_i π t A hA i =
      fun x_t z_i z_c ↦
        jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) /
          probX_tZ_i π t A hA i x_t z_i := by
  rfl

/-- Evaluation formula for `condZ_complGivenX_tZ_i`. -/
@[simp, grind =]
lemma condZ_complGivenX_tZ_i_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_i : 𝒳) (z_c : OtherUsers s i → 𝒳) :
    condZ_complGivenX_tZ_i π t A hA i x_t z_i z_c =
      jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, z_c)) /
        probX_tZ_i π t A hA i x_t z_i := by
  rfl

/-- Appendix C ratio $R_1 = \frac{\Pr[x_i \mid x_{-i}, z_{-i}]}{\Pr[x_i \mid x_{-i}]}$. -/
noncomputable def ratioR1 {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t z : Fin s → 𝒳) : ℝ :=
  condX_iGivenX_complZ_compl π t A hA i (x_t i) (splitUserEquiv i x_t).2
      (splitUserEquiv i z).2 /
    condX_iGivenX_compl π t i (x_t i) (splitUserEquiv i x_t).2

/-- Unfolding formula for `ratioR1`. -/
lemma ratioR1_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    ratioR1 π t A hA i =
      fun x_t z ↦
        condX_iGivenX_complZ_compl π t A hA i (x_t i) (splitUserEquiv i x_t).2
            (splitUserEquiv i z).2 /
          condX_iGivenX_compl π t i (x_t i) (splitUserEquiv i x_t).2 := by
  rfl

/-- Evaluation formula for `ratioR1`. -/
@[simp, grind =]
lemma ratioR1_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    ratioR1 π t A hA i x_t z =
      condX_iGivenX_complZ_compl π t A hA i (x_t i) (splitUserEquiv i x_t).2
          (splitUserEquiv i z).2 /
        condX_iGivenX_compl π t i (x_t i) (splitUserEquiv i x_t).2 := by
  rfl

/-- Appendix C ratio $R_2 = \frac{\Pr[x_{-i} \mid x_i, z_i]}{\Pr[x_{-i} \mid x_i]}$. -/
noncomputable def ratioR2 {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t z : Fin s → 𝒳) : ℝ :=
  condX_complGivenX_iZ_i π t A hA i (splitUserEquiv i x_t).2 (x_t i) (z i) /
    condX_complGivenX_i π t i (splitUserEquiv i x_t).2 (x_t i)

/-- Unfolding formula for `ratioR2`. -/
lemma ratioR2_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    ratioR2 π t A hA i =
      fun x_t z ↦
        condX_complGivenX_iZ_i π t A hA i (splitUserEquiv i x_t).2 (x_t i) (z i) /
          condX_complGivenX_i π t i (splitUserEquiv i x_t).2 (x_t i) := by
  rfl

/-- Evaluation formula for `ratioR2`. -/
@[simp, grind =]
lemma ratioR2_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    ratioR2 π t A hA i x_t z =
      condX_complGivenX_iZ_i π t A hA i (splitUserEquiv i x_t).2 (x_t i) (z i) /
        condX_complGivenX_i π t i (splitUserEquiv i x_t).2 (x_t i) := by
  rfl

/-- Appendix C ratio $R_3 = \frac{\Pr[z_{-i} \mid x_i, x_{-i}, z_i]}{\Pr[z_{-i} \mid x_i,
x_{-i}]}$. -/
noncomputable def ratioR3 {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t z : Fin s → 𝒳) : ℝ :=
  condZ_complGivenX_tZ_i π t A hA i x_t (z i) (splitUserEquiv i z).2 /
    condZ_complGivenX_t π t A hA i x_t (splitUserEquiv i z).2

/-- Unfolding formula for `ratioR3`. -/
lemma ratioR3_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) :
    ratioR3 π t A hA i =
      fun x_t z ↦
        condZ_complGivenX_tZ_i π t A hA i x_t (z i) (splitUserEquiv i z).2 /
          condZ_complGivenX_t π t A hA i x_t (splitUserEquiv i z).2 := by
  rfl

/-- Evaluation formula for `ratioR3`. -/
@[simp, grind =]
lemma ratioR3_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    ratioR3 π t A hA i x_t z =
      condZ_complGivenX_tZ_i π t A hA i x_t (z i) (splitUserEquiv i z).2 /
        condZ_complGivenX_t π t A hA i x_t (splitUserEquiv i z).2 := by
  rfl

lemma ratioR1_nonneg {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    0 ≤ ratioR1 π t A hA i x_t z := by
  rw [ratioR1_apply, condX_iGivenX_complZ_compl_apply, condX_iGivenX_compl_apply]
  refine div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _))
    (div_nonneg (sliceMarginalReal_nonneg _ _ _) (Finset.sum_nonneg fun _ _ ↦
      sliceMarginalReal_nonneg _ _ _))

lemma ratioR2_nonneg {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    0 ≤ ratioR2 π t A hA i x_t z := by
  rw [ratioR2_apply, condX_complGivenX_iZ_i_apply, condX_complGivenX_i_apply]
  refine div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _))
    (div_nonneg (sliceMarginalReal_nonneg _ _ _) (Finset.sum_nonneg fun _ _ ↦
      sliceMarginalReal_nonneg _ _ _))

lemma ratioR3_nonneg {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    0 ≤ ratioR3 π t A hA i x_t z := by
  rw [ratioR3_apply, condZ_complGivenX_tZ_i_apply, condZ_complGivenX_t_apply]
  refine div_nonneg (div_nonneg (jointAgedProb_nonneg _ _ _ _ _ _)
    (Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _)
      (sliceMarginalReal_nonneg _ _ _))

private lemma le_probX_tZ_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    jointAgedProb π t A hA x_t z ≤ probX_tZ_i π t A hA i x_t (z i) := by
  rw [probX_tZ_i_apply]
  have hmem := Finset.single_le_sum
    (f := fun z_c ↦ jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z i, z_c)))
    (fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _) (Finset.mem_univ (splitUserEquiv i z).2)
  simpa [splitUserEquiv_symm_fst_snd] using hmem

private lemma le_probX_tZ_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    jointAgedProb π t A hA x_t z ≤ probX_tZ_compl π t A hA i x_t (splitUserEquiv i z).2 := by
  rw [probX_tZ_compl_apply]
  have hmem := Finset.single_le_sum
    (f := fun z_i ↦
      jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i, (splitUserEquiv i z).2)))
    (fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _) (Finset.mem_univ (z i))
  simpa [splitUserEquiv_symm_fst_snd] using hmem

private lemma probX_tZ_i_le_sliceMarginalReal {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_i : 𝒳) :
    probX_tZ_i π t A hA i x_t z_i ≤ sliceMarginalReal π t x_t := by
  rw [probX_tZ_i_apply, ← sum_jointAgedProb_eq_sliceMarginalReal π t A hA x_t,
    ← Equiv.sum_comp (splitUserEquiv i).symm]
  simp only [Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (f := fun z_i' : 𝒳 ↦ ∑ z_c' : OtherUsers s i → 𝒳,
      jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z_i', z_c')))
    (fun z_i' _ ↦ Finset.sum_nonneg fun z_c' _ ↦
      jointAgedProb_nonneg π t A hA x_t ((splitUserEquiv i).symm (z_i', z_c')))
    (Finset.mem_univ z_i)

private lemma probX_tZ_i_le_probX_iZ_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_i : 𝒳) :
    probX_tZ_i π t A hA i x_t z_i ≤ probX_iZ_i π t A hA i (x_t i) z_i := by
  rw [probX_iZ_i_apply]
  have hmem := Finset.single_le_sum
    (f := fun x_c ↦ probX_tZ_i π t A hA i ((splitUserEquiv i).symm (x_t i, x_c)) z_i)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _)
    (Finset.mem_univ (splitUserEquiv i x_t).2)
  simpa [splitUserEquiv_symm_fst_snd] using hmem

private lemma probX_tZ_compl_le_probX_complZ_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (z_c : OtherUsers s i → 𝒳) :
    probX_tZ_compl π t A hA i x_t z_c ≤
      probX_complZ_compl π t A hA i (splitUserEquiv i x_t).2 z_c := by
  rw [probX_complZ_compl_apply]
  have hmem := Finset.single_le_sum
    (f := fun x_i ↦
      probX_tZ_compl π t A hA i ((splitUserEquiv i).symm (x_i, (splitUserEquiv i x_t).2)) z_c)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _)
    (Finset.mem_univ (x_t i))
  simpa [splitUserEquiv_symm_fst_snd] using hmem

private lemma sliceMarginalReal_le_probX_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s) (x_t : Fin s → 𝒳) :
    sliceMarginalReal π t x_t ≤ probX_i π t i (x_t i) := by
  rw [probX_i_apply]
  have hmem := Finset.single_le_sum
    (f := fun x_c ↦ sliceMarginalReal π t ((splitUserEquiv i).symm (x_t i, x_c)))
    (fun _ _ ↦ sliceMarginalReal_nonneg _ _ _) (Finset.mem_univ (splitUserEquiv i x_t).2)
  simpa [splitUserEquiv_symm_fst_snd] using hmem

private lemma sliceMarginalReal_le_probX_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (i : Fin s) (x_t : Fin s → 𝒳) :
    sliceMarginalReal π t x_t ≤ probX_compl π t i (splitUserEquiv i x_t).2 := by
  rw [probX_compl_apply]
  have hmem := Finset.single_le_sum
    (f := fun x_i ↦ sliceMarginalReal π t ((splitUserEquiv i).symm (x_i, (splitUserEquiv i x_t).2)))
    (fun _ _ ↦ sliceMarginalReal_nonneg _ _ _) (Finset.mem_univ (x_t i))
  simpa [splitUserEquiv_symm_fst_snd] using hmem

private lemma probX_iZ_i_le_probX_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_i z_i : 𝒳) :
    probX_iZ_i π t A hA i x_i z_i ≤ probX_i π t i x_i := by
  rw [probX_iZ_i_apply, probX_i_apply]
  exact Finset.sum_le_sum fun x_c _ ↦ probX_tZ_i_le_sliceMarginalReal π t A hA i _ z_i

private lemma probX_complZ_compl_le_probX_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_c z_c : OtherUsers s i → 𝒳) :
    probX_complZ_compl π t A hA i x_c z_c ≤ probX_compl π t i x_c := by
  rw [probX_complZ_compl_apply, probX_compl_apply]
  refine Finset.sum_le_sum fun x_i _ ↦ ?_
  rw [probX_tZ_compl_apply, ← sum_jointAgedProb_eq_sliceMarginalReal π t A hA,
    ← Equiv.sum_comp (splitUserEquiv i).symm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.single_le_sum
    (f := fun z_c' : OtherUsers s i → 𝒳 ↦ ∑ z_i' : 𝒳,
      jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
        ((splitUserEquiv i).symm (z_i', z_c')))
    (fun z_c' _ ↦ Finset.sum_nonneg fun z_i' _ ↦
      jointAgedProb_nonneg π t A hA ((splitUserEquiv i).symm (x_i, x_c))
        ((splitUserEquiv i).symm (z_i', z_c')))
    (Finset.mem_univ z_c)

/-- **Exact Appendix C Bayes-chain factorization**: for any `x_t` with `sliceMarginal π t x_t ≠ 0`
and any aged snapshot `z`, the conditional aged probability equals
`Pr[z_{-i}|x_{-i}] · Pr[z_i|x_i] · R₁ · R₂ · R₃`. -/
theorem condAged_factorization_r1_r2_r3 {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) (z : Fin s → 𝒳) :
    (((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)) z).toReal =
      condZ_complGivenX_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 *
        condZ_iGivenX_i π t A hA i (x_t i) (z i) *
        ratioR1 π t A hA i x_t z * ratioR2 π t A hA i x_t z * ratioR3 π t A hA i x_t z := by
  rw [condAgedMap_toReal_eq]
  rcases eq_or_lt_of_le (jointAgedProb_nonneg π t A hA x_t z) with h0 | hpos
  · have hz_symm :
        jointAgedProb π t A hA x_t ((splitUserEquiv i).symm (z i, (splitUserEquiv i z).2)) =
          0 := by
      simpa [splitUserEquiv_symm_fst_snd] using h0.symm
    rw [h0.symm, zero_div, ratioR3_apply, condZ_complGivenX_tZ_i_apply, hz_symm, zero_div,
      zero_div, mul_zero]
  · have hm : 0 < sliceMarginalReal π t x_t := sliceMarginalReal_pos_of_ne_zero π t hx
    have h1 : 0 < probX_tZ_i π t A hA i x_t (z i) := hpos.trans_le (le_probX_tZ_i _ _ _ _ _ _ _)
    have h2 : 0 < probX_tZ_compl π t A hA i x_t (splitUserEquiv i z).2 :=
      hpos.trans_le (le_probX_tZ_compl _ _ _ _ _ _ _)
    have h3 : 0 < probX_iZ_i π t A hA i (x_t i) (z i) :=
      h1.trans_le (probX_tZ_i_le_probX_iZ_i _ _ _ _ _ _ _)
    have h4 : 0 < probX_complZ_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 :=
      h2.trans_le (probX_tZ_compl_le_probX_complZ_compl _ _ _ _ _ _ _)
    have h5 : 0 < probX_i π t i (x_t i) := hm.trans_le (sliceMarginalReal_le_probX_i _ _ _ _)
    have h6 : 0 < probX_compl π t i (splitUserEquiv i x_t).2 :=
      hm.trans_le (sliceMarginalReal_le_probX_compl _ _ _ _)
    have h7 : 0 < sliceMarginalReal π t
        ((splitUserEquiv i).symm (x_t i, (splitUserEquiv i x_t).2)) := by
      simpa [splitUserEquiv_symm_fst_snd] using hm
    simp only [condZ_complGivenX_compl_apply, condZ_iGivenX_i_apply, ratioR1_apply, ratioR2_apply,
      ratioR3_apply, condX_iGivenX_complZ_compl_apply, condX_iGivenX_compl_apply,
      condX_complGivenX_iZ_i_apply, condX_complGivenX_i_apply, condZ_complGivenX_tZ_i_apply,
      condZ_complGivenX_t_apply]
    simp only [splitUserEquiv_symm_fst_snd]
    have h1' := h1.ne'
    have h2' := h2.ne'
    have h3' := h3.ne'
    have h4' := h4.ne'
    have h5' := h5.ne'
    have h6' := h6.ne'
    have hm' := hm.ne'
    field_simp

lemma isProbDist_condZ_iGivenX_i {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    {x_i : 𝒳} (hx : 0 < probX_i π t i x_i) :
    IsProbDist (condZ_iGivenX_i π t A hA i x_i) := by
  refine isProbDist_iff.mpr ⟨fun z_i ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _) hx.le, ?_⟩
  simp only [condZ_iGivenX_i_apply, ← Finset.sum_div, probX_iZ_i_apply, probX_tZ_i_apply]
  have hsum : (∑ z_i : 𝒳, ∑ x_c : OtherUsers s i → 𝒳, ∑ z_c : OtherUsers s i → 𝒳,
      jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
        ((splitUserEquiv i).symm (z_i, z_c))) = probX_i π t i x_i := by
    rw [Finset.sum_comm, probX_i_apply]
    refine Finset.sum_congr rfl fun x_c _ ↦ ?_
    rw [← sum_jointAgedProb_eq_sliceMarginalReal π t A hA,
      ← Equiv.sum_comp (splitUserEquiv i).symm, Fintype.sum_prod_type]
  rw [hsum, div_self hx.ne']

lemma isProbDist_condZ_complGivenX_compl {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s)
    {x_c : OtherUsers s i → 𝒳} (hx : 0 < probX_compl π t i x_c) :
    IsProbDist (condZ_complGivenX_compl π t A hA i x_c) := by
  refine isProbDist_iff.mpr ⟨fun z_c ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ jointAgedProb_nonneg _ _ _ _ _ _) hx.le, ?_⟩
  simp only [condZ_complGivenX_compl_apply, ← Finset.sum_div, probX_complZ_compl_apply,
    probX_tZ_compl_apply]
  have hsum : (∑ z_c : OtherUsers s i → 𝒳, ∑ x_i : 𝒳, ∑ z_i : 𝒳,
      jointAgedProb π t A hA ((splitUserEquiv i).symm (x_i, x_c))
        ((splitUserEquiv i).symm (z_i, z_c))) = probX_compl π t i x_c := by
    rw [Finset.sum_comm, probX_compl_apply]
    refine Finset.sum_congr rfl fun x_i _ ↦ ?_
    rw [← sum_jointAgedProb_eq_sliceMarginalReal π t A hA,
      ← Equiv.sum_comp (splitUserEquiv i).symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsum, div_self hx.ne']

lemma condZ_prod_nonneg {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1) (i : Fin s) (x_t z : Fin s → 𝒳) :
    0 ≤ condZ_complGivenX_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 *
      condZ_iGivenX_i π t A hA i (x_t i) (z i) := by
  refine mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    jointAgedProb_nonneg _ _ _ _ _ _) (Finset.sum_nonneg fun _ _ ↦ sliceMarginalReal_nonneg _ _ _))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      jointAgedProb_nonneg _ _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ sliceMarginalReal_nonneg _ _ _))

lemma jointAgedProb_eq_zero_of_condZ_prod_eq_zero {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (A : Fin s → ℕ) (hA : ∀ j, A j ≤ t.1)
    (i : Fin s) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) (z : Fin s → 𝒳)
    (hz : condZ_complGivenX_compl π t A hA i (splitUserEquiv i x_t).2 (splitUserEquiv i z).2 *
      condZ_iGivenX_i π t A hA i (x_t i) (z i) = 0) :
    jointAgedProb π t A hA x_t z = 0 := by
  have hm := sliceMarginalReal_pos_of_ne_zero π t hx
  have h1 := hm.trans_le (sliceMarginalReal_le_probX_compl π t i x_t)
  have h2 := hm.trans_le (sliceMarginalReal_le_probX_i π t i x_t)
  rcases mul_eq_zero.mp hz with hc | hi
  · rw [condZ_complGivenX_compl_apply, div_eq_zero_iff] at hc
    rcases hc with hnum | hden
    · have hle := (le_probX_tZ_compl π t A hA i x_t z).trans
        (probX_tZ_compl_le_probX_complZ_compl π t A hA i x_t (splitUserEquiv i z).2)
      exact le_antisymm (hle.trans_eq hnum) (jointAgedProb_nonneg _ _ _ _ _ _)
    · exact absurd hden h1.ne'
  · rw [condZ_iGivenX_i_apply, div_eq_zero_iff] at hi
    rcases hi with hnum | hden
    · have hle := (le_probX_tZ_i π t A hA i x_t z).trans
        (probX_tZ_i_le_probX_iZ_i π t A hA i x_t (z i))
      exact le_antisymm (hle.trans_eq hnum) (jointAgedProb_nonneg _ _ _ _ _ _)
    · exact absurd hden h2.ne'

end UserSplit

end Papers.arxiv_2511_18025

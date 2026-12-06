/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuji Nakatsukasa and Lloyd N. Trefethen,
   "Applications of AAA rational approximation", arXiv:2510.16237 (v1),
   https://arxiv.org/abs/2510.16237 (DOI: https://doi.org/10.1017/S0962492925100263). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# The Zolotarev Sign and Ratio Problems

Formalization of Sections 20–21 (the Zolotarev sign and ratio problems, `p.tex:4206–4650`):
the Zolotarev sign and ratio problems on canonical polynomial quotients `(p, q) : ℂ[X] × ℂ[X]`,
the repaired Istace–Thiran / Achieser Möbius equivalence (Theorem 21.1) in both the symmetric
and Istace–Thiran normalizations, and the exact two-circle / two-disk benchmark with optimality
(under standard Lean axioms) for all `n : ℕ` via `TauCeti.rouche`.

Poles in `F` are permitted in the ratio problem via `ratNorm p q z : ℝ≥0∞` (taking `⊤` at poles in
`F`, e.g. `((z + 3/4)/(z - 3/4))^n` at `3/4 ∈ closedBall (5/4) 1`), matching real `sSup`/`sInf`
whenever `q` is pole-free. See `README.md#formalization-notes` regarding the typo
`(r* - σ_n)/(r* + σ_n)` and normalization mismatch in Theorem 21.1 (`p.tex:4525–4553`).
-/

public section

open Polynomial Complex Metric Set
open scoped ENNReal

namespace Papers.arxiv_2510_16237.Zolotarev

/-! ### Section 1: Rational functions and Zolotarev problem definitions -/

/-- Target sign function `sign_{E,F}` taking `-1` on `E`, `+1` on `F` (when disjoint), else `0`. -/
@[nolint defsWithUnderscore]
noncomputable def signEF (E F : Set ℂ) (z : ℂ) : ℂ := by
  classical exact if z ∈ E then -1 else if z ∈ F then 1 else 0

@[simp] lemma signEF_of_mem_left {E F : Set ℂ} {z : ℂ} (hz : z ∈ E) : signEF E F z = -1 := by
  classical simp [signEF, hz]

@[simp] lemma signEF_of_mem_right {E F : Set ℂ} (hEF : Disjoint E F) {z : ℂ} (hz : z ∈ F) :
    signEF E F z = 1 := by classical simp [signEF, Set.disjoint_right.mp hEF hz, hz]

/-- Pointwise evaluation `p(z) / q(z)` of a complex rational function `(p, q)`. -/
@[nolint defsWithUnderscore]
noncomputable def evalRat (p q : ℂ[X]) (z : ℂ) : ℂ := p.eval z / q.eval z

@[simp] lemma evalRat_apply (p q : ℂ[X]) (z : ℂ) : evalRat p q z = p.eval z / q.eval z := by
  rw [evalRat]

/-- Extended modulus `|p(z)| / |q(z)| ∈ ℝ≥0∞`; equals `⊤` at a pole (`q(z) = 0`, `p(z) ≠ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def ratNorm (p q : ℂ[X]) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖p.eval z‖ / ENNReal.ofReal ‖q.eval z‖

lemma ratNorm_eq (p q : ℂ[X]) (z : ℂ) :
    ratNorm p q z = ENNReal.ofReal ‖p.eval z‖ / ENNReal.ofReal ‖q.eval z‖ := by
  unfold ratNorm; rfl

lemma ratNorm_eq_of_ne_zero {p q : ℂ[X]} {z : ℂ} (hq : q.eval z ≠ 0) :
    ratNorm p q z = ENNReal.ofReal ‖evalRat p q z‖ := by
  rw [ratNorm, evalRat, norm_div, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hq)]

lemma ratNorm_eq_top_of_pole {p q : ℂ[X]} {z : ℂ} (hp : p.eval z ≠ 0) (hq : q.eval z = 0) :
    ratNorm p q z = ⊤ := by
  rw [ratNorm, hq, norm_zero, ENNReal.ofReal_zero,
    ENNReal.div_zero (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hp)).ne']

lemma ratNorm_le_ofReal_iff {p q : ℂ[X]} {z : ℂ} {c : ℝ}
    (hcop : p.eval z ≠ 0 ∨ q.eval z ≠ 0) (hc : 0 ≤ c) :
    ratNorm p q z ≤ ENNReal.ofReal c ↔ ‖p.eval z‖ ≤ c * ‖q.eval z‖ := by
  by_cases hq : q.eval z = 0
  · have hp := hcop.resolve_right (not_not.mpr hq)
    rw [ratNorm_eq_top_of_pole hp hq, hq, norm_zero, mul_zero]; simp [hp]
  · rw [ratNorm_eq_of_ne_zero hq, ENNReal.ofReal_le_ofReal_iff hc, evalRat, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hq)]

lemma ofReal_le_ratNorm_iff {p q : ℂ[X]} {z : ℂ} {c : ℝ} (hcop : p.eval z ≠ 0 ∨ q.eval z ≠ 0) :
    ENNReal.ofReal c ≤ ratNorm p q z ↔ c * ‖q.eval z‖ ≤ ‖p.eval z‖ := by
  by_cases hq : q.eval z = 0
  · rw [ratNorm_eq_top_of_pole (hcop.resolve_right (not_not.mpr hq)) hq, hq, norm_zero, mul_zero]
    simp
  · rw [ratNorm_eq_of_ne_zero hq, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), evalRat, norm_div,
      le_div_iff₀ (norm_pos_iff.mpr hq)]

/-- Admissibility for the degree-`≤ n` Zolotarev sign problem on `(E, F)`. -/
@[nolint defsWithUnderscore]
def IsSignAdmissible (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) : Prop :=
  p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧ ∀ z ∈ E ∪ F, q.eval z ≠ 0

lemma isSignAdmissible_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) :
    IsSignAdmissible n E F p q ↔
      p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧ ∀ z ∈ E ∪ F, q.eval z ≠ 0 := by
  unfold IsSignAdmissible; rfl

/-- Supremum approximation error `‖p / q - sign_{E,F}‖_{E ∪ F}` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def signError (E F : Set ℂ) (p q : ℂ[X]) : ℝ≥0∞ :=
  ⨆ z ∈ E ∪ F, ENNReal.ofReal ‖evalRat p q z - signEF E F z‖

lemma signError_eq (E F : Set ℂ) (p q : ℂ[X]) :
    signError E F p q = ⨆ z ∈ E ∪ F, ENNReal.ofReal ‖evalRat p q z - signEF E F z‖ := by
  unfold signError; rfl

lemma signError_le_ofReal_iff {E F : Set ℂ} {p q : ℂ[X]} {τ : ℝ} (hτ : 0 ≤ τ) :
    signError E F p q ≤ ENNReal.ofReal τ ↔ ∀ z ∈ E ∪ F, ‖evalRat p q z - signEF E F z‖ ≤ τ := by
  simp only [signError, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hτ]

/-- `(p, q)` with error `τ` solves the degree-`≤ n` Zolotarev sign problem (Eq. (65)). -/
@[nolint defsWithUnderscore]
def IsZolotarevSignSolution (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (τ : ℝ) : Prop :=
  IsSignAdmissible n E F p q ∧ signError E F p q = ENNReal.ofReal τ ∧
    ∀ u v : ℂ[X], IsSignAdmissible n E F u v → ENNReal.ofReal τ ≤ signError E F u v

lemma isZolotarevSignSolution_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (τ : ℝ) :
    IsZolotarevSignSolution n E F p q τ ↔
      IsSignAdmissible n E F p q ∧ signError E F p q = ENNReal.ofReal τ ∧
        ∀ u v : ℂ[X], IsSignAdmissible n E F u v → ENNReal.ofReal τ ≤ signError E F u v := by
  unfold IsZolotarevSignSolution; rfl

/-- Supremum of `ratNorm p q` over `E`. -/
@[nolint defsWithUnderscore]
noncomputable def supRatNorm (E : Set ℂ) (p q : ℂ[X]) : ℝ≥0∞ := ⨆ z ∈ E, ratNorm p q z

lemma supRatNorm_eq (E : Set ℂ) (p q : ℂ[X]) :
    supRatNorm E p q = ⨆ z ∈ E, ratNorm p q z := by
  unfold supRatNorm; rfl

/-- Infimum of `ratNorm p q` over `F`. -/
@[nolint defsWithUnderscore]
noncomputable def infRatNorm (F : Set ℂ) (p q : ℂ[X]) : ℝ≥0∞ := ⨅ z ∈ F, ratNorm p q z

lemma infRatNorm_eq (F : Set ℂ) (p q : ℂ[X]) :
    infRatNorm F p q = ⨅ z ∈ F, ratNorm p q z := by
  unfold infRatNorm; rfl

/-- Zolotarev ratio `sup_{z ∈ E} |r(z)| / inf_{z ∈ F} |r(z)|` (Eq. (69)). -/
@[nolint defsWithUnderscore]
noncomputable def zolotarevRatio (E F : Set ℂ) (p q : ℂ[X]) : ℝ≥0∞ :=
  supRatNorm E p q / infRatNorm F p q

lemma zolotarevRatio_eq (E F : Set ℂ) (p q : ℂ[X]) :
    zolotarevRatio E F p q = supRatNorm E p q / infRatNorm F p q := by
  unfold zolotarevRatio; rfl

/-- Admissibility for the degree-`≤ n` Zolotarev ratio problem on `(E, F)`. -/
@[nolint defsWithUnderscore]
def IsRatioAdmissible (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) : Prop :=
  p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ (∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ q.eval z ≠ 0) ∧
    supRatNorm E p q < ⊤ ∧ 0 < infRatNorm F p q

lemma isRatioAdmissible_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) :
    IsRatioAdmissible n E F p q ↔
      p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ (∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ q.eval z ≠ 0) ∧
        supRatNorm E p q < ⊤ ∧ 0 < infRatNorm F p q := by
  unfold IsRatioAdmissible; rfl

/-- Symmetric normalization `inf_{z ∈ F} |r(z)| = (sup_{z ∈ E} |r(z)|)⁻¹` (Eq. (71)). -/
@[nolint defsWithUnderscore]
def IsSymmetricNormalized (E F : Set ℂ) (p q : ℂ[X]) : Prop :=
  infRatNorm F p q = (supRatNorm E p q)⁻¹

lemma isSymmetricNormalized_iff (E F : Set ℂ) (p q : ℂ[X]) :
    IsSymmetricNormalized E F p q ↔ infRatNorm F p q = (supRatNorm E p q)⁻¹ := by
  unfold IsSymmetricNormalized; rfl

/-- Istace–Thiran normalization `inf_{z ∈ F} |r(z)| = 1`. -/
@[nolint defsWithUnderscore]
def IsIstaceThiranNormalized (F : Set ℂ) (p q : ℂ[X]) : Prop := infRatNorm F p q = 1

/-- `(p, q)` with ratio `σ` solves the degree-`≤ n` Zolotarev ratio problem (Eq. (70)). -/
@[nolint defsWithUnderscore]
def IsZolotarevRatioSolution (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (σ : ℝ) : Prop :=
  IsRatioAdmissible n E F p q ∧ zolotarevRatio E F p q = ENNReal.ofReal σ ∧
    ∀ u v : ℂ[X], IsRatioAdmissible n E F u v → ENNReal.ofReal σ ≤ zolotarevRatio E F u v

/-- Symmetric-normalized Zolotarev ratio solution (Eq. (71)). -/
@[nolint defsWithUnderscore]
def IsSymmetricRatioSolution (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (σ : ℝ) : Prop :=
  IsZolotarevRatioSolution n E F p q σ ∧ IsSymmetricNormalized E F p q

lemma isSymmetricRatioSolution_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (σ : ℝ) :
    IsSymmetricRatioSolution n E F p q σ ↔
      (IsRatioAdmissible n E F p q ∧ zolotarevRatio E F p q = ENNReal.ofReal σ ∧
        ∀ u v : ℂ[X], IsRatioAdmissible n E F u v →
          ENNReal.ofReal σ ≤ zolotarevRatio E F u v) ∧
      IsSymmetricNormalized E F p q := by
  unfold IsSymmetricRatioSolution IsZolotarevRatioSolution; rfl

/-- Istace–Thiran-normalized Zolotarev ratio solution (`inf_F |r| = 1`). -/
@[nolint defsWithUnderscore]
def IsIstaceThiranRatioSolution (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (σ : ℝ) : Prop :=
  IsZolotarevRatioSolution n E F p q σ ∧ IsIstaceThiranNormalized F p q

lemma isIstaceThiranRatioSolution_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (σ : ℝ) :
    IsIstaceThiranRatioSolution n E F p q σ ↔
      (IsRatioAdmissible n E F p q ∧ zolotarevRatio E F p q = ENNReal.ofReal σ ∧
        ∀ u v : ℂ[X], IsRatioAdmissible n E F u v →
          ENNReal.ofReal σ ≤ zolotarevRatio E F u v) ∧
      infRatNorm F p q = 1 := by
  unfold IsIstaceThiranRatioSolution IsZolotarevRatioSolution IsIstaceThiranNormalized; rfl

private lemma biSup_ofReal_toReal_eq_sSup {S : Set ℂ} {f : ℂ → ℝ} (hS : S.Nonempty)
    (hf : ∀ z ∈ S, 0 ≤ f z) (hfin : (⨆ z ∈ S, ENNReal.ofReal (f z)) < ⊤) :
    (⨆ z ∈ S, ENNReal.ofReal (f z)).toReal = sSup (f '' S) := by
  have hle_t : ∀ z ∈ S, f z ≤ (⨆ w ∈ S, ENNReal.ofReal (f w)).toReal := fun z hz ↦ by
    have h := le_biSup (fun w ↦ ENNReal.ofReal (f w)) hz
    rwa [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  have hbdd : BddAbove (f '' S) := ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hle_t z hz⟩
  refine le_antisymm ?_ (csSup_le (hS.image f) (by rintro _ ⟨z, hz, rfl⟩; exact hle_t z hz))
  have hle : (⨆ z ∈ S, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal (sSup (f '' S)) :=
    iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨z, hz, rfl⟩)
  obtain ⟨z, hz⟩ := hS
  rwa [← ENNReal.ofReal_toReal hfin.ne,
    ENNReal.ofReal_le_ofReal_iff ((hf z hz).trans (le_csSup hbdd ⟨z, hz, rfl⟩))] at hle

/-- Bridge between `signError` and real `sSup` on `E ∪ F`. -/
theorem signError_toReal_eq_sSup {E F : Set ℂ} {p q : ℂ[X]} (hne : (E ∪ F).Nonempty)
    (hfin : signError E F p q < ⊤) :
    (signError E F p q).toReal = sSup ((fun z ↦ ‖evalRat p q z - signEF E F z‖) '' (E ∪ F)) :=
  biSup_ofReal_toReal_eq_sSup hne (fun _ _ ↦ norm_nonneg _) hfin

/-- Bridge between `supRatNorm` and real `sSup` when `q` is pole-free on `E`. -/
theorem supRatNorm_toReal_eq_sSup {E : Set ℂ} {p q : ℂ[X]} (hE : E.Nonempty)
    (hfin : supRatNorm E p q < ⊤) (hq : ∀ z ∈ E, q.eval z ≠ 0) :
    (supRatNorm E p q).toReal = sSup ((fun z ↦ ‖evalRat p q z‖) '' E) := by
  have heq : supRatNorm E p q = ⨆ z ∈ E, ENNReal.ofReal ‖evalRat p q z‖ :=
    iSup_congr fun z ↦ iSup_congr fun hz ↦ ratNorm_eq_of_ne_zero (hq z hz)
  rw [heq] at hfin ⊢; exact biSup_ofReal_toReal_eq_sSup hE (fun _ _ ↦ norm_nonneg _) hfin

/-- Bridge between `infRatNorm` and real `sInf` when `q` is pole-free on `F`. -/
theorem infRatNorm_toReal_eq_sInf {F : Set ℂ} {p q : ℂ[X]} (hF : F.Nonempty)
    (hq : ∀ z ∈ F, q.eval z ≠ 0) :
    (infRatNorm F p q).toReal = sInf ((fun z ↦ ‖evalRat p q z‖) '' F) := by
  have hbdd : BddBelow ((fun z ↦ ‖evalRat p q z‖) '' F) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨z₀, hz₀⟩ := hF
  have hfin : infRatNorm F p q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (by rw [← ratNorm_eq_of_ne_zero (hq z₀ hz₀)]; exact biInf_le (fun w ↦ ratNorm p q w) hz₀)
  refine le_antisymm (le_csInf ⟨_, z₀, hz₀, rfl⟩ ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hle : infRatNorm F p q ≤ ENNReal.ofReal ‖evalRat p q z‖ :=
      (biInf_le (fun w ↦ ratNorm p q w) hz).trans_eq (ratNorm_eq_of_ne_zero (hq z hz))
    rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hle
  · have hle : ENNReal.ofReal (sInf ((fun z ↦ ‖evalRat p q z‖) '' F)) ≤ infRatNorm F p q :=
      le_iInf₂ fun z hz ↦ (ratNorm_eq_of_ne_zero (hq z hz)) ▸
        ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨z, hz, rfl⟩)
    rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle

/-! ### Section 2: Parameter bijection (Eq. (73)) -/

/-- Auxiliary Möbius parameter `γ(σ) = (1 - σ) / (1 + σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def zolotarevGamma (σ : ℝ) : ℝ := (1 - σ) / (1 + σ)

lemma zolotarevGamma_eq (σ : ℝ) : zolotarevGamma σ = (1 - σ) / (1 + σ) := by
  unfold zolotarevGamma; rfl

/-- Sign-problem minimax error `τ(σ) = 2 √σ / (1 + σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def zolotarevTau (σ : ℝ) : ℝ := 2 * Real.sqrt σ / (1 + σ)

lemma zolotarevTau_eq (σ : ℝ) : zolotarevTau σ = 2 * Real.sqrt σ / (1 + σ) := by
  unfold zolotarevTau; rfl

/-- Zolotarev number `σ(τ) = (τ / (1 + √(1 - τ²)))²`. -/
@[nolint defsWithUnderscore]
noncomputable def zolotarevSigma (τ : ℝ) : ℝ := (τ / (1 + Real.sqrt (1 - τ ^ 2))) ^ 2

lemma zolotarevGamma_pos {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 1) : 0 < zolotarevGamma σ :=
  div_pos (by linarith [hσ.2]) (by linarith [hσ.1])

/-- Pythagorean identity `γ(σ)² + τ(σ)² = 1` for `σ ≥ 0`. -/
theorem zolotarevGamma_sq_add_tau_sq {σ : ℝ} (hσ : 0 ≤ σ) :
    zolotarevGamma σ ^ 2 + zolotarevTau σ ^ 2 = 1 := by
  have h1 : 1 + σ ≠ 0 := by linarith
  rw [zolotarevGamma, zolotarevTau]; field_simp; nlinarith [Real.sq_sqrt hσ]

/-- `zolotarevTau` maps `(0, 1)` into `(0, 1)`. -/
theorem zolotarevTau_mem_Ioo {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 1) : zolotarevTau σ ∈ Set.Ioo 0 1 := by
  refine ⟨div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hσ.1)) (by linarith [hσ.1]), ?_⟩
  rw [zolotarevTau, div_lt_one (by linarith [hσ.1])]
  have hne : Real.sqrt σ ≠ 1 := fun h ↦ by
    have := congrArg (· ^ 2) h; rw [Real.sq_sqrt hσ.1.le, one_pow] at this; linarith [hσ.2]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), Real.sq_sqrt hσ.1.le]

/-- `zolotarevSigma` maps `(0, 1)` into `(0, 1)`. -/
theorem zolotarevSigma_mem_Ioo {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : zolotarevSigma τ ∈ Set.Ioo 0 1 := by
  have hden : 0 < 1 + Real.sqrt (1 - τ ^ 2) := by linarith [Real.sqrt_nonneg (1 - τ ^ 2)]
  have hq_pos : 0 < τ / (1 + Real.sqrt (1 - τ ^ 2)) := div_pos hτ.1 hden
  have hq_lt : τ / (1 + Real.sqrt (1 - τ ^ 2)) < 1 := (div_lt_one hden).mpr (by
    linarith [hτ.2, Real.sqrt_pos.mpr (by nlinarith [hτ.1, hτ.2] : 0 < 1 - τ ^ 2)])
  rw [zolotarevSigma]; exact ⟨sq_pos_of_pos hq_pos, by nlinarith⟩

/-- Left inverse identity `σ(τ(σ)) = σ` on `[0, 1]` (Eq. (73)). -/
theorem zolotarevSigma_zolotarevTau {σ : ℝ} (hσ : σ ∈ Set.Icc 0 1) :
    zolotarevSigma (zolotarevTau σ) = σ := by
  have hγ : 0 ≤ zolotarevGamma σ := div_nonneg (by linarith [hσ.2]) (by linarith [hσ.1])
  have h1 : 1 + σ ≠ 0 := by linarith [hσ.1]
  rw [zolotarevSigma, show 1 - zolotarevTau σ ^ 2 = zolotarevGamma σ ^ 2 by
    linarith [zolotarevGamma_sq_add_tau_sq hσ.1], Real.sqrt_sq hγ, zolotarevTau, zolotarevGamma,
    show 2 * Real.sqrt σ / (1 + σ) / (1 + (1 - σ) / (1 + σ)) = Real.sqrt σ by field_simp; ring,
    Real.sq_sqrt hσ.1]

/-- Right inverse identity `τ(σ(τ)) = τ` on `[0, 1]` (Eq. (73)). -/
theorem zolotarevTau_zolotarevSigma {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    zolotarevTau (zolotarevSigma τ) = τ := by
  have hrad : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  have hden : 0 < 1 + Real.sqrt (1 - τ ^ 2) := by linarith [Real.sqrt_nonneg (1 - τ ^ 2)]
  rw [zolotarevTau, zolotarevSigma, Real.sqrt_sq (div_nonneg hτ.1 hden.le)]
  have hden_ne : 1 + Real.sqrt (1 - τ ^ 2) ≠ 0 := hden.ne'
  have hsum_ne : 1 + (τ / (1 + Real.sqrt (1 - τ ^ 2))) ^ 2 ≠ 0 := by positivity
  field_simp; linear_combination -τ * Real.sq_sqrt hrad

/-- Strict monotonicity of `zolotarevTau` on `[0, 1]`. -/
theorem zolotarevTau_strictMonoOn : StrictMonoOn zolotarevTau (Set.Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [zolotarevTau, zolotarevTau, div_lt_div_iff₀ (by linarith [hs₁.1]) (by linarith [hs₂.1])]
  have h1 : Real.sqrt s₁ < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hs₁.1 (hlt.trans_le hs₂.2)
  have h2 : Real.sqrt s₂ ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hs₂.2
  nlinarith [mul_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hs₁.1 hlt))
    (sub_pos.mpr (show Real.sqrt s₁ * Real.sqrt s₂ < 1 by nlinarith [Real.sqrt_nonneg s₁])),
    Real.sq_sqrt hs₁.1, Real.sq_sqrt hs₂.1]

/-- Strict monotonicity of `zolotarevSigma` on `[0, 1]`. -/
theorem zolotarevSigma_strictMonoOn : StrictMonoOn zolotarevSigma (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hmem : ∀ {t : ℝ}, t ∈ Set.Icc 0 1 → zolotarevSigma t ∈ Set.Icc 0 1 := fun {t} ht ↦ by
    have hden : 0 < 1 + Real.sqrt (1 - t ^ 2) := by linarith [Real.sqrt_nonneg (1 - t ^ 2)]
    have hq1 : t / (1 + Real.sqrt (1 - t ^ 2)) ≤ 1 :=
      (div_le_one hden).mpr (by linarith [ht.2, Real.sqrt_nonneg (1 - t ^ 2)])
    rw [zolotarevSigma]; exact ⟨sq_nonneg _, by nlinarith [div_nonneg ht.1 hden.le]⟩
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · have := congrArg zolotarevTau heq
    rw [zolotarevTau_zolotarevSigma ht₂, zolotarevTau_zolotarevSigma ht₁] at this; linarith
  · have := zolotarevTau_strictMonoOn (hmem ht₂) (hmem ht₁) hgt
    rw [zolotarevTau_zolotarevSigma ht₂, zolotarevTau_zolotarevSigma ht₁] at this; linarith

/-! ### Section 3: Möbius polynomial transforms and circle-to-disk identities -/

/-- Numerator of the symmetric ratio-to-sign map `r̂ = γ (r* - 1) / (r* + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def symRatioToSignNum (σ : ℝ) (p q : ℂ[X]) : ℂ[X] :=
  C (zolotarevGamma σ : ℂ) * (p - q)

lemma symRatioToSignNum_eq (σ : ℝ) (p q : ℂ[X]) :
    symRatioToSignNum σ p q = C (zolotarevGamma σ : ℂ) * (p - q) := by
  unfold symRatioToSignNum; rfl

/-- Denominator of the symmetric ratio-to-sign map `r̂ = γ (r* - 1) / (r* + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def symRatioToSignDen (p q : ℂ[X]) : ℂ[X] := p + q

lemma symRatioToSignDen_eq (p q : ℂ[X]) : symRatioToSignDen p q = p + q := by
  unfold symRatioToSignDen; rfl

/-- Numerator of the inverse symmetric sign-to-ratio map `r* = (γ + r̂) / (γ - r̂)`. -/
@[nolint defsWithUnderscore]
noncomputable def symSignToRatioNum (σ : ℝ) (p q : ℂ[X]) : ℂ[X] := C (zolotarevGamma σ : ℂ) * q + p

/-- Denominator of the inverse symmetric sign-to-ratio map `r* = (γ + r̂) / (γ - r̂)`. -/
@[nolint defsWithUnderscore]
noncomputable def symSignToRatioDen (σ : ℝ) (p q : ℂ[X]) : ℂ[X] := C (zolotarevGamma σ : ℂ) * q - p

/-- Numerator of the repaired Istace–Thiran map `r̂ = γ (r* - √σ) / (r* + √σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def itRatioToSignNum (σ : ℝ) (p q : ℂ[X]) : ℂ[X] :=
  symRatioToSignNum σ p (C (Real.sqrt σ : ℂ) * q)

/-- Denominator of the repaired Istace–Thiran map `r̂ = γ (r* - √σ) / (r* + √σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def itRatioToSignDen (σ : ℝ) (p q : ℂ[X]) : ℂ[X] :=
  symRatioToSignDen p (C (Real.sqrt σ : ℂ) * q)

/-- Numerator of the inverse Istace–Thiran map `r* = √σ (γ + r̂) / (γ - r̂)`. -/
@[nolint defsWithUnderscore]
noncomputable def itSignToRatioNum (σ : ℝ) (p q : ℂ[X]) : ℂ[X] :=
  C (Real.sqrt σ : ℂ) * symSignToRatioNum σ p q

lemma itSignToRatioNum_eq (σ : ℝ) (p q : ℂ[X]) :
    itSignToRatioNum σ p q = C (Real.sqrt σ : ℂ) * (C (zolotarevGamma σ : ℂ) * q + p) := by
  unfold itSignToRatioNum symSignToRatioNum; rfl

/-- Denominator of the inverse Istace–Thiran map `r* = √σ (γ + r̂) / (γ - r̂)`. -/
@[nolint defsWithUnderscore]
noncomputable def itSignToRatioDen (σ : ℝ) (p q : ℂ[X]) : ℂ[X] := symSignToRatioDen σ p q

lemma itSignToRatioDen_eq (σ : ℝ) (p q : ℂ[X]) :
    itSignToRatioDen σ p q = C (zolotarevGamma σ : ℂ) * q - p := by
  unfold itSignToRatioDen symSignToRatioDen; rfl

private lemma natDegree_C_mul_le (c : ℂ) (p : ℂ[X]) : (C c * p).natDegree ≤ p.natDegree :=
  natDegree_mul_le.trans (by simp)

/-- All four Möbius transforms preserve polynomial degree `≤ n`. -/
theorem mobius_transforms_natDegree_le {n : ℕ} {p q : ℂ[X]} (σ : ℝ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (symRatioToSignNum σ p q).natDegree ≤ n ∧ (symRatioToSignDen p q).natDegree ≤ n ∧
    (symSignToRatioNum σ p q).natDegree ≤ n ∧ (symSignToRatioDen σ p q).natDegree ≤ n ∧
    (itRatioToSignNum σ p q).natDegree ≤ n ∧ (itRatioToSignDen σ p q).natDegree ≤ n ∧
    (itSignToRatioNum σ p q).natDegree ≤ n ∧ (itSignToRatioDen σ p q).natDegree ≤ n := by
  have hsub : ∀ {a b : ℂ[X]}, a.natDegree ≤ n → b.natDegree ≤ n → (a - b).natDegree ≤ n :=
    fun ha hb ↦ (natDegree_sub_le_of_le ha hb).trans_eq (max_self n)
  have hadd : ∀ {a b : ℂ[X]}, a.natDegree ≤ n → b.natDegree ≤ n → (a + b).natDegree ≤ n :=
    fun {a b} ha hb ↦ (natDegree_add_le a b).trans (max_le ha hb)
  have hγq := (natDegree_C_mul_le (zolotarevGamma σ : ℂ) q).trans hq
  have hsq := (natDegree_C_mul_le (Real.sqrt σ : ℂ) q).trans hq
  exact ⟨(natDegree_C_mul_le _ _).trans (hsub hp hq), hadd hp hq, hadd hγq hp, hsub hγq hp,
    (natDegree_C_mul_le _ _).trans (hsub hp hsq), hadd hp hsq,
    (natDegree_C_mul_le _ _).trans (hadd hγq hp), hsub hγq hp⟩

/-- Pointwise evaluation formulas for the symmetric and Istace–Thiran Möbius transforms. -/
theorem evalRat_mobius_transforms {σ : ℝ} {p q : ℂ[X]} {z : ℂ} (hq : q.eval z ≠ 0) :
    evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z =
      (zolotarevGamma σ : ℂ) * (evalRat p q z - 1) / (evalRat p q z + 1) ∧
    evalRat (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) z =
      ((zolotarevGamma σ : ℂ) + evalRat p q z) / ((zolotarevGamma σ : ℂ) - evalRat p q z) ∧
    evalRat (itRatioToSignNum σ p q) (itRatioToSignDen σ p q) z =
      (zolotarevGamma σ : ℂ) * (evalRat p q z - (Real.sqrt σ : ℂ)) /
        (evalRat p q z + (Real.sqrt σ : ℂ)) ∧
    evalRat (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) z =
      (Real.sqrt σ : ℂ) * (((zolotarevGamma σ : ℂ) + evalRat p q z) /
        ((zolotarevGamma σ : ℂ) - evalRat p q z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [evalRat, symRatioToSignNum, symRatioToSignDen, symSignToRatioNum,
      symSignToRatioDen, itRatioToSignNum, itRatioToSignDen, itSignToRatioNum, itSignToRatioDen,
      eval_mul, eval_C, eval_sub, eval_add] <;> field_simp

private lemma sym_mobius_round_trip (σ : ℝ) (p q : ℂ[X]) :
    (symSignToRatioNum σ (symRatioToSignNum σ p q) (symRatioToSignDen p q) =
        C (2 * zolotarevGamma σ : ℂ) * p ∧
      symSignToRatioDen σ (symRatioToSignNum σ p q) (symRatioToSignDen p q) =
        C (2 * zolotarevGamma σ : ℂ) * q) ∧
    (symRatioToSignNum σ (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) =
        C (2 * zolotarevGamma σ : ℂ) * p ∧
      symRatioToSignDen (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) =
        C (2 * zolotarevGamma σ : ℂ) * q) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [symSignToRatioNum, symSignToRatioDen, symRatioToSignNum, symRatioToSignDen,
      map_mul, map_ofNat] <;> ring

/-- Exact quadratic circle-to-disk identity for `-1`. -/
theorem norm_sq_symRatioToSign_add_sub_tau_sq {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℂ) :
    ‖(zolotarevGamma σ : ℂ) * (a - b) + (a + b)‖ ^ 2 - (zolotarevTau σ) ^ 2 * ‖a + b‖ ^ 2 =
      4 * (1 - σ) / (1 + σ) ^ 2 * (‖a‖ ^ 2 - σ * ‖b‖ ^ 2) := by
  have h1 : 1 + σ ≠ 0 := by linarith
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, zolotarevGamma, zolotarevTau,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp; nlinarith [Real.sq_sqrt hσ]

/-- Exact quadratic circle-to-disk identity for `+1`. -/
theorem norm_sq_symRatioToSign_sub_sub_tau_sq {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℂ) :
    ‖(zolotarevGamma σ : ℂ) * (a - b) - (a + b)‖ ^ 2 - (zolotarevTau σ) ^ 2 * ‖a + b‖ ^ 2 =
      4 * (1 - σ) / (1 + σ) ^ 2 * (‖b‖ ^ 2 - σ * ‖a‖ ^ 2) := by
  rw [show (zolotarevGamma σ : ℂ) * (a - b) - (a + b) =
    -((zolotarevGamma σ : ℂ) * (b - a) + (b + a)) by ring, norm_neg, add_comm a b]
  exact norm_sq_symRatioToSign_add_sub_tau_sq hσ b a

private lemma symRatioToSign_norm_add_iff {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 1) (a b : ℂ) :
    (‖(zolotarevGamma σ : ℂ) * (a - b) + (a + b)‖ ≤ zolotarevTau σ * ‖a + b‖ ↔
      ‖a‖ ≤ Real.sqrt σ * ‖b‖) ∧
    (‖(zolotarevGamma σ : ℂ) * (a - b) + (a + b)‖ = zolotarevTau σ * ‖a + b‖ ↔
      ‖a‖ = Real.sqrt σ * ‖b‖) := by
  have hτ : 0 ≤ zolotarevTau σ := (zolotarevTau_mem_Ioo hσ).1.le
  have hc : 0 < 4 * (1 - σ) / (1 + σ) ^ 2 :=
    div_pos (by linarith [hσ.2]) (sq_pos_of_pos (by linarith [hσ.1]))
  have hid := norm_sq_symRatioToSign_add_sub_tau_sq hσ.1.le a b
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _)),
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _)),
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, mul_pow, Real.sq_sqrt hσ.1.le]
  refine ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, ?_⟩
  rw [← sub_eq_zero, ← sub_eq_zero (b := σ * ‖b‖ ^ 2), hid, mul_eq_zero, or_iff_right hc.ne']

/-- Pointwise circle-to-disk equivalences (inequality and exact equality) near `-1` and `+1`. -/
theorem norm_symRatioToSign_iff {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 1) {p q : ℂ[X]} {z : ℂ}
    (hden : (symRatioToSignDen p q).eval z ≠ 0) :
    (‖evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z - (-1)‖ ≤ zolotarevTau σ ↔
      ‖p.eval z‖ ≤ Real.sqrt σ * ‖q.eval z‖) ∧
    (‖evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z - (-1)‖ = zolotarevTau σ ↔
      ‖p.eval z‖ = Real.sqrt σ * ‖q.eval z‖) ∧
    (‖evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z - 1‖ ≤ zolotarevTau σ ↔
      ‖q.eval z‖ ≤ Real.sqrt σ * ‖p.eval z‖) ∧
    (‖evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z - 1‖ = zolotarevTau σ ↔
      ‖q.eval z‖ = Real.sqrt σ * ‖p.eval z‖) := by
  have hden' : p.eval z + q.eval z ≠ 0 := by simpa [symRatioToSignDen] using hden
  have hpos : 0 < ‖(symRatioToSignDen p q).eval z‖ := norm_pos_iff.mpr hden
  have hf1 : evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z - (-1) =
      ((zolotarevGamma σ : ℂ) * (p.eval z - q.eval z) + (p.eval z + q.eval z)) /
        (symRatioToSignDen p q).eval z := by
    simp only [evalRat, symRatioToSignNum, symRatioToSignDen, eval_mul, eval_C, eval_sub,
      eval_add]; field_simp [hden']; ring
  have hf2 : evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z - 1 =
      -((zolotarevGamma σ : ℂ) * (q.eval z - p.eval z) + (q.eval z + p.eval z)) /
        (symRatioToSignDen p q).eval z := by
    simp only [evalRat, symRatioToSignNum, symRatioToSignDen, eval_mul, eval_C, eval_sub,
      eval_add]; field_simp [hden']; ring
  have h1 := symRatioToSign_norm_add_iff hσ (p.eval z) (q.eval z)
  have h2 := symRatioToSign_norm_add_iff hσ (q.eval z) (p.eval z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf1, norm_div, div_le_iff₀ hpos]; simpa only [symRatioToSignDen, eval_add] using h1.1
  · rw [hf1, norm_div, div_eq_iff hpos.ne']; simpa only [symRatioToSignDen, eval_add] using h1.2
  · rw [hf2, norm_div, norm_neg, div_le_iff₀ hpos]
    simpa only [symRatioToSignDen, eval_add, add_comm (p.eval z)] using h2.1
  · rw [hf2, norm_div, norm_neg, div_eq_iff hpos.ne']
    simpa only [symRatioToSignDen, eval_add, add_comm (p.eval z)] using h2.2

/-! ### Section 4: Repaired equivalence theorem (Theorem 21.1) — both normalizations -/

private lemma sup_inf_scale_den {c : ℝ} (hc : 0 < c) (E F : Set ℂ) (u v : ℂ[X]) :
    supRatNorm E u (C (c : ℂ) * v) = supRatNorm E u v / ENNReal.ofReal c ∧
    infRatNorm F u (C (c : ℂ) * v) = infRatNorm F u v / ENNReal.ofReal c := by
  have hrat : ∀ z : ℂ, ratNorm u (C (c : ℂ) * v) z = ratNorm u v z / ENNReal.ofReal c := fun z ↦ by
    simp only [ratNorm, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, ENNReal.ofReal_mul hc.le, ENNReal.div_eq_inv_mul]
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top)]
    ring
  refine ⟨by simp only [supRatNorm, hrat, ENNReal.iSup_div], ?_⟩
  simp only [infRatNorm, hrat, ENNReal.div_eq_inv_mul]
  rw [ENNReal.mul_iInf (fun h ↦ absurd h (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'))]
  refine iInf_congr fun z ↦ ?_
  by_cases hz : z ∈ F <;> simp [hz, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]

private lemma isSymmetricRatioSolution_mul_C {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {σ c : ℝ}
    (hc : 0 < c) :
    IsSymmetricRatioSolution n E F (C (c : ℂ) * p) (C (c : ℂ) * q) σ ↔
      IsSymmetricRatioSolution n E F p q σ := by
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrat : ∀ z : ℂ, ratNorm (C (c : ℂ) * p) (C (c : ℂ) * q) z = ratNorm p q z := fun z ↦ by
    simp only [ratNorm, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, ENNReal.ofReal_mul hc.le]
    exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  have hcop : (∀ z ∈ E ∪ F, (C (c : ℂ) * p).eval z ≠ 0 ∨ (C (c : ℂ) * q).eval z ≠ 0) ↔
      (∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ q.eval z ≠ 0) :=
    forall₂_congr fun z _ ↦ by simp [eval_mul, eval_C, hc_ne]
  simp only [IsSymmetricRatioSolution, IsZolotarevRatioSolution, IsRatioAdmissible,
    IsSymmetricNormalized, zolotarevRatio, supRatNorm, infRatNorm, hrat, natDegree_C_mul hc_ne,
    hcop]

private lemma exists_sep_scale {E F : Set ℂ} {u v : ℂ[X]} {s : ℝ} (hs : 0 < s)
    (hsup_lt : supRatNorm E u v < ⊤) (hinf_pos : 0 < infRatNorm F u v)
    (hlt : zolotarevRatio E F u v < ENNReal.ofReal s) :
    ∃ c : ℝ, 0 < c ∧ supRatNorm E u v < ENNReal.ofReal (c * Real.sqrt s) ∧
      ENNReal.ofReal (c / Real.sqrt s) < infRatNorm F u v := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  by_cases htop : infRatNorm F u v = ⊤
  · set M := (supRatNorm E u v).toReal
    refine ⟨(M + 1) / Real.sqrt s, by positivity, ?_, htop ▸ ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_toReal hsup_lt.ne, div_mul_cancel₀ _ hsq.ne',
      ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := supRatNorm E u v)])]
    linarith
  · set M := (supRatNorm E u v).toReal; set m := (infRatNorm F u v).toReal
    have hm : 0 < m := ENNReal.toReal_pos hinf_pos.ne' htop
    rw [zolotarevRatio, ← ENNReal.ofReal_toReal hsup_lt.ne, ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_div_of_pos hm, ENNReal.ofReal_lt_ofReal_iff hs, div_lt_iff₀ hm] at hlt
    have hsep : M / Real.sqrt s < m * Real.sqrt s := by
      rw [div_lt_iff₀ hsq, mul_assoc, Real.mul_self_sqrt hs.le]; linarith
    have hc : 0 < (M / Real.sqrt s + m * Real.sqrt s) / 2 := by
      linarith [div_nonneg (ENNReal.toReal_nonneg (a := supRatNorm E u v)) hsq.le]
    refine ⟨_, hc, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hsup_lt.ne, ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hsq),
        ← div_lt_iff₀ hsq]; linarith
    · rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hm, div_lt_iff₀ hsq]; linarith

private lemma add_ne_zero_of_norm_le_sqrt_mul {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 1) {a b : ℂ}
    (hcop : a ≠ 0 ∨ b ≠ 0) (hle : ‖a‖ ≤ Real.sqrt σ * ‖b‖) : a + b ≠ 0 := by
  have hb : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, norm_zero, mul_zero] at hle
    exact hcop.elim (fun ha ↦ absurd (le_antisymm hle (norm_nonneg a)) (norm_pos_iff.mpr ha).ne')
      (· hb0)
  have hlt : ‖a‖ < ‖b‖ := hle.trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hb) (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hσ.1.le hσ.2))
  intro hsum; rw [eq_neg_of_add_eq_zero_left hsum, norm_neg] at hlt; exact lt_irrefl _ hlt

private lemma symRatioToSign_admissible_and_bound {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {σ : ℝ}
    (hE : E.Nonempty) (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hcop : ∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ q.eval z ≠ 0)
    (hsup : supRatNorm E p q ≤ ENNReal.ofReal (Real.sqrt σ))
    (hinf : ENNReal.ofReal (Real.sqrt σ)⁻¹ ≤ infRatNorm F p q) :
    IsSignAdmissible n E F (symRatioToSignNum σ p q) (symRatioToSignDen p q) ∧
      signError E F (symRatioToSignNum σ p q) (symRatioToSignDen p q) ≤
        ENNReal.ofReal (zolotarevTau σ) := by
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ.1
  have hE_le : ∀ z ∈ E, ‖p.eval z‖ ≤ Real.sqrt σ * ‖q.eval z‖ := fun z hz ↦
    (ratNorm_le_ofReal_iff (hcop z (.inl hz)) hsq.le).mp
      ((le_biSup (fun w ↦ ratNorm p q w) hz).trans hsup)
  have hF_le : ∀ z ∈ F, ‖q.eval z‖ ≤ Real.sqrt σ * ‖p.eval z‖ := fun z hz ↦
    (inv_mul_le_iff₀ hsq).mp ((ofReal_le_ratNorm_iff (hcop z (.inr hz))).mp
      (hinf.trans (biInf_le (fun w ↦ ratNorm p q w) hz)))
  have hden : ∀ z ∈ E ∪ F, (symRatioToSignDen p q).eval z ≠ 0 := by
    rintro z (hzE | hzF)
    · simpa [symRatioToSignDen] using
        add_ne_zero_of_norm_le_sqrt_mul hσ (hcop z (.inl hzE)) (hE_le z hzE)
    · simpa [symRatioToSignDen, add_comm] using
        add_ne_zero_of_norm_le_sqrt_mul hσ (hcop z (.inr hzF)).symm (hF_le z hzF)
  have hdeg := mobius_transforms_natDegree_le σ hp hq
  refine ⟨⟨hdeg.1, hdeg.2.1, fun h0 ↦ hE.elim fun z hz ↦ hden z (.inl hz) (by simp [h0]), hden⟩,
    (signError_le_ofReal_iff (zolotarevTau_mem_Ioo hσ).1.le).mpr ?_⟩
  rintro z (hzE | hzF)
  · rw [signEF_of_mem_left hzE, (norm_symRatioToSign_iff hσ (hden z (.inl hzE))).1]
    exact hE_le z hzE
  · rw [signEF_of_mem_right hEF hzF, (norm_symRatioToSign_iff hσ (hden z (.inr hzF))).2.2.1]
    exact hF_le z hzF

private lemma symSignToRatio_admissible_and_bounds {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {σ : ℝ}
    (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1) (hadm : IsSignAdmissible n E F p q)
    (herr : signError E F p q ≤ ENNReal.ofReal (zolotarevTau σ)) :
    IsRatioAdmissible n E F (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) ∧
      supRatNorm E (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) ≤
        ENNReal.ofReal (Real.sqrt σ) ∧
      ENNReal.ofReal (Real.sqrt σ)⁻¹ ≤
        infRatNorm F (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) := by
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ.1
  have h2γ : (2 * zolotarevGamma σ : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos (zolotarevGamma_pos hσ)).ne'
  obtain ⟨hp, hq, _, hqnz⟩ := hadm
  have hrt := (sym_mobius_round_trip σ p q).2
  have hden_rt : ∀ z ∈ E ∪ F,
      (symRatioToSignDen (symSignToRatioNum σ p q) (symSignToRatioDen σ p q)).eval z ≠ 0 :=
    fun z hz ↦ by rw [hrt.2, eval_mul, eval_C]; exact mul_ne_zero h2γ (hqnz z hz)
  have hcop : ∀ z ∈ E ∪ F,
      (symSignToRatioNum σ p q).eval z ≠ 0 ∨ (symSignToRatioDen σ p q).eval z ≠ 0 := fun z hz ↦ by
    by_contra h; push Not at h
    exact hden_rt z hz (by simp only [symRatioToSignDen, eval_add, h.1, h.2, add_zero])
  have heval_rt : ∀ z : ℂ,
      evalRat (symRatioToSignNum σ (symSignToRatioNum σ p q) (symSignToRatioDen σ p q))
        (symRatioToSignDen (symSignToRatioNum σ p q) (symSignToRatioDen σ p q)) z =
      evalRat p q z := fun z ↦ by
    simp only [evalRat, hrt.1, hrt.2, eval_mul, eval_C]; exact mul_div_mul_left _ _ h2γ
  have herr' := (signError_le_ofReal_iff (zolotarevTau_mem_Ioo hσ).1.le).mp herr
  have hsup : supRatNorm E (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) ≤
      ENNReal.ofReal (Real.sqrt σ) := iSup₂_le fun z hzE ↦ by
    rw [ratNorm_le_ofReal_iff (hcop z (.inl hzE)) hsq.le,
      ← (norm_symRatioToSign_iff hσ (hden_rt z (.inl hzE))).1, heval_rt z,
      ← signEF_of_mem_left (F := F) hzE]
    exact herr' z (.inl hzE)
  have hinf : ENNReal.ofReal (Real.sqrt σ)⁻¹ ≤
      infRatNorm F (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) := le_iInf₂ fun z hzF ↦ by
    rw [ofReal_le_ratNorm_iff (hcop z (.inr hzF)), inv_mul_le_iff₀ hsq,
      ← (norm_symRatioToSign_iff hσ (hden_rt z (.inr hzF))).2.2.1, heval_rt z,
      ← signEF_of_mem_right hEF hzF]
    exact herr' z (.inr hzF)
  have hdeg := mobius_transforms_natDegree_le σ hp hq
  exact ⟨⟨hdeg.2.2.1, hdeg.2.2.2.1, hcop, hsup.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hsq)).trans_le hinf⟩, hsup, hinf⟩

private lemma sign_optimal_of_ratio_optimal {n : ℕ} {E F : Set ℂ} {σ : ℝ}
    (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1)
    (hopt : ∀ u v : ℂ[X], IsRatioAdmissible n E F u v → ENNReal.ofReal σ ≤ zolotarevRatio E F u v) :
    ∀ u v : ℂ[X], IsSignAdmissible n E F u v →
      ENNReal.ofReal (zolotarevTau σ) ≤ signError E F u v := by
  intro u v hadm; by_contra hlt; push Not at hlt
  have hτ_mem := zolotarevTau_mem_Ioo hσ
  have hfin : signError E F u v ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  set τ' := ((signError E F u v).toReal + zolotarevTau σ) / 2
  have herr_lt : (signError E F u v).toReal < zolotarevTau σ := by
    rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hτ_mem.1] at hlt
  have hτ'_pos : 0 < τ' := by
    dsimp [τ']; linarith [ENNReal.toReal_nonneg (a := signError E F u v), hτ_mem.1]
  have hτ'_lt : τ' < zolotarevTau σ := by dsimp [τ']; linarith
  have hσ'_mem := zolotarevSigma_mem_Ioo ⟨hτ'_pos, hτ'_lt.trans hτ_mem.2⟩
  have hσ'_lt : zolotarevSigma τ' < σ := by
    have := zolotarevSigma_strictMonoOn ⟨hτ'_pos.le, (hτ'_lt.trans hτ_mem.2).le⟩
      ⟨hτ_mem.1.le, hτ_mem.2.le⟩ hτ'_lt
    rwa [zolotarevSigma_zolotarevTau ⟨hσ.1.le, hσ.2.le⟩] at this
  obtain ⟨hcomp, hsup, hinf⟩ := symSignToRatio_admissible_and_bounds hEF hσ'_mem hadm (by
    rw [zolotarevTau_zolotarevSigma ⟨hτ'_pos.le, (hτ'_lt.trans hτ_mem.2).le⟩,
      ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (by dsimp [τ']; linarith))
  have hle_σ := (hopt _ _ hcomp).trans ((ENNReal.div_le_div hsup hinf).trans_eq (by
    rw [← ENNReal.ofReal_div_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hσ'_mem.1)),
      div_inv_eq_mul, Real.mul_self_sqrt hσ'_mem.1.le]))
  rw [ENNReal.ofReal_le_ofReal_iff hσ'_mem.1.le] at hle_σ; linarith

private lemma ratio_optimal_of_sign_optimal {n : ℕ} {E F : Set ℂ} {σ : ℝ}
    (hE : E.Nonempty) (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1)
    (hopt : ∀ u v : ℂ[X], IsSignAdmissible n E F u v →
      ENNReal.ofReal (zolotarevTau σ) ≤ signError E F u v) :
    ∀ u v : ℂ[X], IsRatioAdmissible n E F u v → ENNReal.ofReal σ ≤ zolotarevRatio E F u v := by
  intro u v hadm; by_contra hlt; push Not at hlt
  have hfin : zolotarevRatio E F u v ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  set σ' := ((zolotarevRatio E F u v).toReal + σ) / 2
  have hrat_lt : (zolotarevRatio E F u v).toReal < σ := by
    rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hσ.1] at hlt
  have hσ'_pos : 0 < σ' := by
    dsimp [σ']; linarith [ENNReal.toReal_nonneg (a := zolotarevRatio E F u v), hσ.1]
  have hσ'_lt : σ' < σ := by dsimp [σ']; linarith
  have hlt' : zolotarevRatio E F u v < ENNReal.ofReal σ' := by
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hσ'_pos]; dsimp [σ']; linarith
  obtain ⟨c, hc, hM_lt, hm_gt⟩ := exists_sep_scale hσ'_pos hadm.2.2.2.1 hadm.2.2.2.2 hlt'
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hsup : supRatNorm E u (C (c : ℂ) * v) ≤ ENNReal.ofReal (Real.sqrt σ') := by
    rw [(sup_inf_scale_den hc E F u v).1,
      ENNReal.div_le_iff_le_mul (Or.inl hc_ne) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]; exact hM_lt.le
  have hinf : ENNReal.ofReal (Real.sqrt σ')⁻¹ ≤ infRatNorm F u (C (c : ℂ) * v) := by
    rw [(sup_inf_scale_den hc E F u v).2,
      ENNReal.le_div_iff_mul_le (Or.inl hc_ne) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]; exact hm_gt.le
  have hcop' : ∀ z ∈ E ∪ F, u.eval z ≠ 0 ∨ (C (c : ℂ) * v).eval z ≠ 0 := fun z hz ↦
    (hadm.2.2.1 z hz).imp id fun hv ↦ by
      rw [eval_mul, eval_C]; exact mul_ne_zero (by exact_mod_cast hc.ne') hv
  have hσ'_mem : σ' ∈ Set.Ioo 0 1 := ⟨hσ'_pos, hσ'_lt.trans hσ.2⟩
  obtain ⟨hsign_adm, hsign_err⟩ := symRatioToSign_admissible_and_bound hE hEF hσ'_mem
    hadm.1 ((natDegree_C_mul_le _ _).trans hadm.2.1) hcop' hsup hinf
  have hle_τ := (hopt _ _ hsign_adm).trans hsign_err
  rw [ENNReal.ofReal_le_ofReal_iff (zolotarevTau_mem_Ioo hσ'_mem).1.le] at hle_τ
  linarith [zolotarevTau_strictMonoOn ⟨hσ'_mem.1.le, hσ'_mem.2.le⟩ ⟨hσ.1.le, hσ.2.le⟩ hσ'_lt]

/-- Symmetric normalization plus ratio `σ` forces `sup_E |r*| = √σ` and `inf_F |r*| = (√σ)⁻¹`. -/
theorem symNormalized_sup_inf_eq {E F : Set ℂ} {p q : ℂ[X]} {σ : ℝ} (hσ : 0 < σ)
    (hrat : zolotarevRatio E F p q = ENNReal.ofReal σ) (hnorm : IsSymmetricNormalized E F p q) :
    supRatNorm E p q = ENNReal.ofReal (Real.sqrt σ) ∧
      infRatNorm F p q = ENNReal.ofReal (Real.sqrt σ)⁻¹ := by
  have hmul : supRatNorm E p q * supRatNorm E p q = ENNReal.ofReal σ := by
    rwa [zolotarevRatio, hnorm, ENNReal.div_eq_inv_mul, inv_inv] at hrat
  have hfin : supRatNorm E p q ≠ ⊤ := fun htop ↦
    ENNReal.top_ne_ofReal (by rwa [htop, ENNReal.top_mul_top] at hmul)
  have hsup : supRatNorm E p q = ENNReal.ofReal (Real.sqrt σ) := by
    have hsq := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ.le, ← sq] at hsq
    rw [← ENNReal.ofReal_toReal hfin, ← Real.sqrt_sq ENNReal.toReal_nonneg, hsq]
  exact ⟨hsup, by rw [hnorm, hsup, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr hσ)]⟩

/-- **Repaired Theorem 21.1 (symmetric normalization, Eq. (71), ratio → sign)**:
`r̂ = γ (r* - 1) / (r* + 1)` with extremal sets `M₁ = {z ∈ E | |r*| = √σ}`,
`M₂ = {z ∈ F | |r*| = (√σ)⁻¹}`. -/
theorem symRatioToSign_isZolotarevSignSolution {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {σ : ℝ}
    (hE : E.Nonempty) (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1)
    (hsol : IsSymmetricRatioSolution n E F p q σ) :
    IsZolotarevSignSolution n E F (symRatioToSignNum σ p q) (symRatioToSignDen p q)
        (zolotarevTau σ) ∧
      {z ∈ E ∪ F | ‖evalRat (symRatioToSignNum σ p q) (symRatioToSignDen p q) z -
          signEF E F z‖ = zolotarevTau σ} =
        {z ∈ E | q.eval z ≠ 0 ∧ ‖evalRat p q z‖ = Real.sqrt σ} ∪
          {z ∈ F | q.eval z ≠ 0 ∧ ‖evalRat p q z‖ = (Real.sqrt σ)⁻¹} := by
  obtain ⟨⟨hadm, hrat, hopt⟩, hnorm⟩ := hsol
  obtain ⟨hsup_eq, hinf_eq⟩ := symNormalized_sup_inf_eq hσ.1 hrat hnorm
  obtain ⟨hsign_adm, hsign_le⟩ := symRatioToSign_admissible_and_bound hE hEF hσ
    hadm.1 hadm.2.1 hadm.2.2.1 hsup_eq.le hinf_eq.ge
  have hsign_opt := sign_optimal_of_ratio_optimal hEF hσ hopt
  refine ⟨⟨hsign_adm, le_antisymm hsign_le (hsign_opt _ _ hsign_adm), hsign_opt⟩, ?_⟩
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ.1
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨hzE | hzF, heq⟩
    · left
      rw [signEF_of_mem_left hzE,
        (norm_symRatioToSign_iff hσ (hsign_adm.2.2.2 z (.inl hzE))).2.1] at heq
      have hq : q.eval z ≠ 0 := fun hq0 ↦ by
        rw [hq0, norm_zero, mul_zero, norm_eq_zero] at heq
        exact (hadm.2.2.1 z (.inl hzE)).elim (· heq) (· hq0)
      exact ⟨hzE, hq, by
        rw [evalRat, norm_div, heq, mul_div_cancel_right₀ _ (norm_pos_iff.mpr hq).ne']⟩
    · right
      rw [signEF_of_mem_right hEF hzF,
        (norm_symRatioToSign_iff hσ (hsign_adm.2.2.2 z (.inr hzF))).2.2.2] at heq
      have hp : p.eval z ≠ 0 := fun hp0 ↦ by
        rw [hp0, norm_zero, mul_zero, norm_eq_zero] at heq
        exact (hadm.2.2.1 z (.inr hzF)).elim (· hp0) (· heq)
      have hq : q.eval z ≠ 0 := fun hq0 ↦
        (mul_pos hsq (norm_pos_iff.mpr hp)).ne (by rwa [hq0, norm_zero] at heq)
      exact ⟨hzF, hq, by
        rw [evalRat, norm_div, heq]; field_simp [(norm_pos_iff.mpr hp).ne', hsq.ne']⟩
  · rintro (⟨hzE, hq, hval⟩ | ⟨hzF, hq, hval⟩)
    · refine ⟨.inl hzE, ?_⟩
      rw [signEF_of_mem_left hzE, (norm_symRatioToSign_iff hσ (hsign_adm.2.2.2 z (.inl hzE))).2.1]
      rwa [evalRat, norm_div, div_eq_iff (norm_pos_iff.mpr hq).ne'] at hval
    · refine ⟨.inr hzF, ?_⟩
      rw [signEF_of_mem_right hEF hzF,
        (norm_symRatioToSign_iff hσ (hsign_adm.2.2.2 z (.inr hzF))).2.2.2]
      rw [evalRat, norm_div, div_eq_iff (norm_pos_iff.mpr hq).ne'] at hval
      rw [hval, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]

/-- **Repaired Theorem 21.1 (symmetric normalization, Eq. (71), sign → ratio)**:
`r* = (γ + r̂) / (γ - r̂)` with `sup_E |r*| = √σ`, `inf_F |r*| = (√σ)⁻¹`, and `M = M₁ ∪ M₂`. -/
theorem symSignToRatio_isSymmetricRatioSolution {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {τ : ℝ}
    (hE : E.Nonempty) (hEF : Disjoint E F) (hτ : τ ∈ Set.Ioo 0 1)
    (hsol : IsZolotarevSignSolution n E F p q τ) :
    let σ := zolotarevSigma τ
    IsSymmetricRatioSolution n E F (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) σ ∧
      supRatNorm E (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) =
        ENNReal.ofReal (Real.sqrt σ) ∧
      infRatNorm F (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) =
        ENNReal.ofReal (Real.sqrt σ)⁻¹ ∧
      {z ∈ E ∪ F | ‖evalRat p q z - signEF E F z‖ = τ} =
        {z ∈ E | (symSignToRatioDen σ p q).eval z ≠ 0 ∧
            ‖evalRat (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) z‖ = Real.sqrt σ} ∪
          {z ∈ F | (symSignToRatioDen σ p q).eval z ≠ 0 ∧
            ‖evalRat (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) z‖ =
              (Real.sqrt σ)⁻¹} := by
  intro σ
  have hσ : σ ∈ Set.Ioo 0 1 := zolotarevSigma_mem_Ioo hτ
  have hτ_eq : zolotarevTau σ = τ := zolotarevTau_zolotarevSigma ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨hadm, herr, hopt⟩ := hsol; rw [← hτ_eq] at herr hopt
  obtain ⟨hrat_adm, hsup_le, hinf_ge⟩ := symSignToRatio_admissible_and_bounds hEF hσ hadm herr.le
  have hrat_opt := ratio_optimal_of_sign_optimal hE hEF hσ hopt
  have hge := hrat_opt _ _ hrat_adm
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ.1
  have hdiv_σ : ENNReal.ofReal (Real.sqrt σ) / ENNReal.ofReal (Real.sqrt σ)⁻¹ =
      ENNReal.ofReal σ := by
    rw [← ENNReal.ofReal_div_of_pos (inv_pos.mpr hsq), div_inv_eq_mul, Real.mul_self_sqrt hσ.1.le]
  have hsup_eq : supRatNorm E (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) =
      ENNReal.ofReal (Real.sqrt σ) :=
    le_antisymm hsup_le (le_of_not_gt fun hlt ↦ not_lt_of_ge hge (by
      rw [zolotarevRatio, ← hdiv_σ]
      refine (ENNReal.div_le_div_left hinf_ge _).trans_lt ?_
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_comm, mul_comm _ (ENNReal.ofReal _)]
      exact ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (inv_pos.mpr hsq)).ne') hlt))
  have hinf_eq : infRatNorm F (symSignToRatioNum σ p q) (symSignToRatioDen σ p q) =
      ENNReal.ofReal (Real.sqrt σ)⁻¹ :=
    le_antisymm (le_of_not_gt fun hlt ↦ not_lt_of_ge hge (by
      rw [zolotarevRatio, hsup_eq, ← hdiv_σ, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hsq).ne'
        ENNReal.ofReal_ne_top (ENNReal.inv_strictAnti hlt))) hinf_ge
  have hsym_sol : IsSymmetricRatioSolution n E F (symSignToRatioNum σ p q)
      (symSignToRatioDen σ p q) σ :=
    ⟨⟨hrat_adm, by rw [zolotarevRatio, hsup_eq, hinf_eq, hdiv_σ], hrat_opt⟩,
      by rw [IsSymmetricNormalized, hinf_eq, hsup_eq, ENNReal.ofReal_inv_of_pos hsq]⟩
  have hsets := (symRatioToSign_isZolotarevSignSolution hE hEF hσ hsym_sol).2
  have h2γ : (2 * zolotarevGamma σ : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos (zolotarevGamma_pos hσ)).ne'
  have hrt := (sym_mobius_round_trip σ p q).2
  refine ⟨hsym_sol, hsup_eq, hinf_eq, ?_⟩
  rw [← hτ_eq, ← hsets]; ext z
  simp only [Set.mem_ofPred_eq, evalRat, hrt.1, hrt.2, eval_mul, eval_C, mul_div_mul_left _ _ h2γ]

/-- Combined iff characterization of Theorem 21.1 in symmetric normalization. -/
theorem isSymmetricRatioSolution_iff_isZolotarevSignSolution {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]}
    {σ : ℝ} (hE : E.Nonempty) (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1) :
    IsSymmetricRatioSolution n E F p q σ ↔
      IsZolotarevSignSolution n E F (symRatioToSignNum σ p q) (symRatioToSignDen p q)
        (zolotarevTau σ) := by
  refine ⟨fun h ↦ (symRatioToSign_isZolotarevSignSolution hE hEF hσ h).1, fun hsign ↦ ?_⟩
  have hback := (symSignToRatio_isSymmetricRatioSolution hE hEF (zolotarevTau_mem_Ioo hσ) hsign).1
  rw [zolotarevSigma_zolotarevTau ⟨hσ.1.le, hσ.2.le⟩,
    (sym_mobius_round_trip σ p q).1.1, (sym_mobius_round_trip σ p q).1.2] at hback
  exact (isSymmetricRatioSolution_mul_C (mul_pos two_pos (zolotarevGamma_pos hσ))).mp
    (by push_cast; exact hback)

private lemma isIstaceThiran_iff_scaled_sym {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {σ : ℝ}
    (hσ : 0 < σ) :
    IsIstaceThiranRatioSolution n E F p q σ ↔
      IsSymmetricRatioSolution n E F p (C (Real.sqrt σ : ℂ) * q) σ := by
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hsq_ne : (Real.sqrt σ : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  obtain ⟨hsup_s, hinf_s⟩ := sup_inf_scale_den hsq E F p q
  have hne : ENNReal.ofReal (Real.sqrt σ) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq).ne'
  have hrat_s : zolotarevRatio E F p (C (Real.sqrt σ : ℂ) * q) = zolotarevRatio E F p q := by
    rw [zolotarevRatio, zolotarevRatio, hsup_s, hinf_s, ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hne)), inv_inv]
    rw [show ENNReal.ofReal (Real.sqrt σ) * (infRatNorm F p q)⁻¹ *
          ((ENNReal.ofReal (Real.sqrt σ))⁻¹ * supRatNorm E p q) =
        (ENNReal.ofReal (Real.sqrt σ) * (ENNReal.ofReal (Real.sqrt σ))⁻¹) *
          ((infRatNorm F p q)⁻¹ * supRatNorm E p q) by ring,
      ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_mul]
  have hadm_iff : IsRatioAdmissible n E F p q ↔
      IsRatioAdmissible n E F p (C (Real.sqrt σ : ℂ) * q) := by
    simp only [IsRatioAdmissible, natDegree_C_mul hsq_ne, hsup_s, hinf_s]
    have hcop : (∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ q.eval z ≠ 0) ↔
        (∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ (C (Real.sqrt σ : ℂ) * q).eval z ≠ 0) :=
      forall₂_congr fun z _ ↦ or_congr_right (by simp [eval_mul, eval_C, hsq_ne])
    rw [hcop]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr ⟨fun h ↦ ENNReal.div_lt_top h.ne hne,
        fun h ↦ lt_of_le_of_ne le_top fun ht ↦ lt_irrefl _
          (by rwa [ht, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h)⟩
        ⟨fun h ↦ ENNReal.div_pos h.ne' ENNReal.ofReal_ne_top,
        fun h ↦ pos_iff_ne_zero.mpr fun h0 ↦ lt_irrefl _ (by rwa [h0, ENNReal.zero_div] at h)⟩
  refine ⟨fun ⟨⟨hadm, hrat, hopt⟩, hnorm⟩ ↦ ⟨⟨hadm_iff.mp hadm, by rwa [hrat_s], hopt⟩, ?_⟩,
    fun ⟨⟨hadm, hrat, hopt⟩, hnorm⟩ ↦ ⟨⟨hadm_iff.mpr hadm, by rwa [← hrat_s], hopt⟩, ?_⟩⟩
  · have hsup_eq : supRatNorm E p q = ENNReal.ofReal σ := by
      rwa [zolotarevRatio, hnorm, div_one] at hrat
    rw [IsSymmetricNormalized, hinf_s, hsup_s, hnorm, hsup_eq, one_div,
      ← ENNReal.ofReal_div_of_pos hsq, Real.div_sqrt]
  · obtain ⟨_, hinf_eq⟩ := symNormalized_sup_inf_eq hσ hrat hnorm
    rw [hinf_s, ENNReal.ofReal_inv_of_pos hsq, ENNReal.div_eq_inv_mul] at hinf_eq
    have := congrArg (ENNReal.ofReal (Real.sqrt σ) * ·) hinf_eq
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_mul] at this

/-- **Repaired Theorem 21.1 (Istace–Thiran normalization `inf_F |r*| = 1`, ratio → sign)**:
`r̂ = γ (r* - √σ) / (r* + √σ)` (fixing `σ → √σ` at `p.tex:4532`) with extremal sets
`M₁ = {z ∈ E | |r*| = σ}`, `M₂ = {z ∈ F | |r*| = 1}`. -/
theorem itRatioToSign_isZolotarevSignSolution {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {σ : ℝ}
    (hE : E.Nonempty) (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1)
    (hsol : IsIstaceThiranRatioSolution n E F p q σ) :
    IsZolotarevSignSolution n E F (itRatioToSignNum σ p q) (itRatioToSignDen σ p q)
        (zolotarevTau σ) ∧
      {z ∈ E ∪ F | ‖evalRat (itRatioToSignNum σ p q) (itRatioToSignDen σ p q) z -
          signEF E F z‖ = zolotarevTau σ} =
        {z ∈ E | q.eval z ≠ 0 ∧ ‖evalRat p q z‖ = σ} ∪
          {z ∈ F | q.eval z ≠ 0 ∧ ‖evalRat p q z‖ = 1} := by
  have hres := symRatioToSign_isZolotarevSignSolution hE hEF hσ
    ((isIstaceThiran_iff_scaled_sym hσ.1).mp hsol)
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ.1
  have hsq_ne : (Real.sqrt σ : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  refine ⟨hres.1, ?_⟩
  rw [itRatioToSignNum, itRatioToSignDen, hres.2]; ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq, evalRat, eval_mul, eval_C, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq, mul_ne_zero_iff, eq_true hsq_ne, true_and]
  exact or_congr
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      rw [div_mul_eq_div_div, div_right_comm, div_eq_iff hsq.ne', Real.mul_self_sqrt hσ.1.le])
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      rw [div_mul_eq_div_div, div_right_comm, div_eq_iff hsq.ne', inv_mul_cancel₀ hsq.ne'])

/-- **Repaired Theorem 21.1 (Istace–Thiran normalization `inf_F |r*| = 1`, sign → ratio)**:
`r* = √σ (γ + r̂) / (γ - r̂)` with `sup_E |r*| = σ`, `inf_F |r*| = 1`, and `M = M₁ ∪ M₂`. -/
theorem itSignToRatio_isIstaceThiranRatioSolution {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]} {τ : ℝ}
    (hE : E.Nonempty) (hEF : Disjoint E F) (hτ : τ ∈ Set.Ioo 0 1)
    (hsol : IsZolotarevSignSolution n E F p q τ) :
    let σ := zolotarevSigma τ
    IsIstaceThiranRatioSolution n E F (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) σ ∧
      supRatNorm E (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) = ENNReal.ofReal σ ∧
      infRatNorm F (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) = 1 ∧
      {z ∈ E ∪ F | ‖evalRat p q z - signEF E F z‖ = τ} =
        {z ∈ E | (itSignToRatioDen σ p q).eval z ≠ 0 ∧
            ‖evalRat (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) z‖ = σ} ∪
          {z ∈ F | (itSignToRatioDen σ p q).eval z ≠ 0 ∧
            ‖evalRat (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) z‖ = 1} := by
  intro σ
  have hσ : σ ∈ Set.Ioo 0 1 := zolotarevSigma_mem_Ioo hτ
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ.1
  obtain ⟨hsym, _, _, hsets_sym⟩ := symSignToRatio_isSymmetricRatioSolution hE hEF hτ hsol
  have hit_sol : IsIstaceThiranRatioSolution n E F (itSignToRatioNum σ p q)
      (itSignToRatioDen σ p q) σ :=
    (isIstaceThiran_iff_scaled_sym hσ.1).mpr ((isSymmetricRatioSolution_mul_C hsq).mpr hsym)
  have hsup_it : supRatNorm E (itSignToRatioNum σ p q) (itSignToRatioDen σ p q) =
      ENNReal.ofReal σ := by have h := hit_sol.1.2.1; rwa [zolotarevRatio, hit_sol.2, div_one] at h
  refine ⟨hit_sol, hsup_it, hit_sol.2, ?_⟩
  rw [hsets_sym]; ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq, evalRat, itSignToRatioNum, itSignToRatioDen,
    eval_mul, eval_C, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
  exact or_congr
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ by rw [h, Real.mul_self_sqrt hσ.1.le],
        fun h ↦ mul_left_cancel₀ hsq.ne' (by rw [h, Real.mul_self_sqrt hσ.1.le])⟩)
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ by rw [h, mul_inv_cancel₀ hsq.ne'],
        fun h ↦ mul_left_cancel₀ hsq.ne' (by rw [h, mul_inv_cancel₀ hsq.ne'])⟩)

/-- Combined iff characterization of Theorem 21.1 in Istace–Thiran normalization. -/
theorem isIstaceThiranRatioSolution_iff_isZolotarevSignSolution {n : ℕ} {E F : Set ℂ} {p q : ℂ[X]}
    {σ : ℝ} (hE : E.Nonempty) (hEF : Disjoint E F) (hσ : σ ∈ Set.Ioo 0 1) :
    IsIstaceThiranRatioSolution n E F p q σ ↔
      IsZolotarevSignSolution n E F (itRatioToSignNum σ p q) (itRatioToSignDen σ p q)
        (zolotarevTau σ) :=
  (isIstaceThiran_iff_scaled_sym hσ.1).trans
    (isSymmetricRatioSolution_iff_isZolotarevSignSolution hE hEF hσ)

/-! ### Section 5: Exact two-circle and two-disk Zolotarev benchmark (Eq. (75)) -/

/-- Left circle `|z + 5/4| = 1` of the symmetric two-disk benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def twoCircleE : Set ℂ := Metric.sphere (-5 / 4 : ℂ) 1

lemma mem_twoCircleE_iff (z : ℂ) : z ∈ twoCircleE ↔ ‖z - (-5 / 4 : ℂ)‖ = 1 := by
  unfold twoCircleE; rw [Metric.mem_sphere, dist_eq_norm]

/-- Right circle `|z - 5/4| = 1` of the symmetric two-disk benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def twoCircleF : Set ℂ := Metric.sphere (5 / 4 : ℂ) 1

lemma mem_twoCircleF_iff (z : ℂ) : z ∈ twoCircleF ↔ ‖z - (5 / 4 : ℂ)‖ = 1 := by
  unfold twoCircleF; rw [Metric.mem_sphere, dist_eq_norm]

/-- Left closed disk `|z + 5/4| ≤ 1` of the symmetric two-disk benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def twoDiskE : Set ℂ := Metric.closedBall (-5 / 4 : ℂ) 1

lemma mem_twoDiskE_iff (z : ℂ) : z ∈ twoDiskE ↔ ‖z - (-5 / 4 : ℂ)‖ ≤ 1 := by
  unfold twoDiskE; rw [Metric.mem_closedBall, dist_eq_norm]

/-- Right closed disk `|z - 5/4| ≤ 1` of the symmetric two-disk benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def twoDiskF : Set ℂ := Metric.closedBall (5 / 4 : ℂ) 1

/-- Numerator `(z + 3/4)^n` of the exact degree-`n` two-disk Zolotarev ratio solution. -/
@[nolint defsWithUnderscore]
noncomputable def twoDiskNum (n : ℕ) : ℂ[X] := (X + C (3 / 4 : ℂ)) ^ n

lemma twoDiskNum_eq (n : ℕ) : twoDiskNum n = (X + C (3 / 4 : ℂ)) ^ n := by
  unfold twoDiskNum; rfl

/-- Denominator `(z - 3/4)^n` of the exact degree-`n` two-disk Zolotarev ratio solution. -/
@[nolint defsWithUnderscore]
noncomputable def twoDiskDen (n : ℕ) : ℂ[X] := (X - C (3 / 4 : ℂ)) ^ n

lemma twoDiskDen_eq (n : ℕ) : twoDiskDen n = (X - C (3 / 4 : ℂ)) ^ n := by
  unfold twoDiskDen; rfl

lemma twoDisk_disjoint : Disjoint twoDiskE twoDiskF := by
  rw [Set.disjoint_left]; intro z hzE hzF
  rw [twoDiskE, Metric.mem_closedBall, dist_eq_norm] at hzE
  rw [twoDiskF, Metric.mem_closedBall, dist_eq_norm] at hzF
  have htri : ‖(5 / 4 : ℂ) - (-5 / 4 : ℂ)‖ ≤ ‖z - (-5 / 4 : ℂ)‖ + ‖z - (5 / 4 : ℂ)‖ := by
    rw [show (5 / 4 : ℂ) - (-5 / 4 : ℂ) = (z - (-5 / 4 : ℂ)) - (z - (5 / 4 : ℂ)) by ring]
    exact norm_sub_le _ _
  have hval : ‖(5 / 4 : ℂ) - (-5 / 4 : ℂ)‖ = 5 / 2 := by
    rw [show (5 / 4 : ℂ) - (-5 / 4 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  linarith

lemma twoCircle_disjoint : Disjoint twoCircleE twoCircleF :=
  twoDisk_disjoint.mono Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall

lemma twoCircleE_nonempty : twoCircleE.Nonempty :=
  ⟨-1 / 4, by rw [twoCircleE, Metric.mem_sphere, dist_eq_norm,
    show (-1 / 4 : ℂ) - (-5 / 4 : ℂ) = 1 by ring, norm_one]⟩

lemma twoCircleF_nonempty : twoCircleF.Nonempty :=
  ⟨1 / 4, by rw [twoCircleF, Metric.mem_sphere, dist_eq_norm,
    show (1 / 4 : ℂ) - (5 / 4 : ℂ) = -1 by ring, norm_neg, norm_one]⟩

private lemma twoDisk_apollonius (z : ℂ) :
    ‖z - (3 / 4 : ℂ)‖ ^ 2 - 4 * ‖z + (3 / 4 : ℂ)‖ ^ 2 = 3 * (1 - ‖z - (-5 / 4 : ℂ)‖ ^ 2) ∧
    ‖z + (3 / 4 : ℂ)‖ ^ 2 - 4 * ‖z - (3 / 4 : ℂ)‖ ^ 2 = 3 * (1 - ‖z - (5 / 4 : ℂ)‖ ^ 2) := by
  constructor <;>
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat] <;> ring

private lemma sub_three_fourths_ne_zero_of_circleF {z : ℂ} (hz : z ∈ twoCircleF) :
    z - (3 / 4 : ℂ) ≠ 0 := fun h0 ↦ by
  rw [twoCircleF, Metric.mem_sphere, dist_eq_norm, sub_eq_zero.mp h0,
    show (3 / 4 : ℂ) - (5 / 4 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at hz; norm_num at hz

/-- Exact Apollonius modulus bounds for `(z + 3/4) / (z - 3/4)` on the two circles and disks. -/
theorem norm_twoDisk_mobius_bounds :
    (∀ z ∈ twoCircleE, ‖(z + 3 / 4) / (z - 3 / 4)‖ = 1 / 2) ∧
    (∀ z ∈ twoCircleF, ‖(z + 3 / 4) / (z - 3 / 4)‖ = 2) ∧
    (∀ z ∈ twoDiskE, z - (3 / 4 : ℂ) ≠ 0 ∧ ‖(z + 3 / 4) / (z - 3 / 4)‖ ≤ 1 / 2) ∧
    (∀ z ∈ twoDiskF, z + (3 / 4 : ℂ) ≠ 0 ∧ 2 * ‖z - (3 / 4 : ℂ)‖ ≤ ‖z + (3 / 4 : ℂ)‖) := by
  have hdenE : ∀ z ∈ twoDiskE, z - (3 / 4 : ℂ) ≠ 0 := fun z hz h0 ↦ by
    rw [twoDiskE, Metric.mem_closedBall, dist_eq_norm, sub_eq_zero.mp h0,
      show (3 / 4 : ℂ) - (-5 / 4 : ℂ) = 2 by ring, Complex.norm_ofNat] at hz; norm_num at hz
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ⟨hdenE z hz, ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hd := hdenE z (Metric.sphere_subset_closedBall hz)
    rw [twoCircleE, Metric.mem_sphere, dist_eq_norm] at hz
    rw [norm_div, div_eq_iff (norm_pos_iff.mpr hd).ne']
    nlinarith [(twoDisk_apollonius z).1, hz, norm_nonneg (z + 3 / 4), norm_nonneg (z - 3 / 4)]
  · have hd := sub_three_fourths_ne_zero_of_circleF hz
    rw [twoCircleF, Metric.mem_sphere, dist_eq_norm] at hz
    rw [norm_div, div_eq_iff (norm_pos_iff.mpr hd).ne']
    nlinarith [(twoDisk_apollonius z).2, hz, norm_nonneg (z + 3 / 4), norm_nonneg (z - 3 / 4)]
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hdenE z hz))]
    rw [twoDiskE, Metric.mem_closedBall, dist_eq_norm] at hz
    nlinarith [(twoDisk_apollonius z).1, norm_nonneg (z + 3 / 4), norm_nonneg (z - 3 / 4),
      norm_nonneg (z - (-5 / 4 : ℂ))]
  · intro h0
    rw [twoDiskF, Metric.mem_closedBall, dist_eq_norm, eq_neg_of_add_eq_zero_left h0,
      show -(3 / 4 : ℂ) - (5 / 4 : ℂ) = -2 by ring, norm_neg, Complex.norm_ofNat] at hz
    norm_num at hz
  · rw [twoDiskF, Metric.mem_closedBall, dist_eq_norm] at hz
    nlinarith [(twoDisk_apollonius z).2, norm_nonneg (z + 3 / 4), norm_nonneg (z - 3 / 4),
      norm_nonneg (z - (5 / 4 : ℂ))]

private lemma twoDisk_degrees_and_coprime (n : ℕ) :
    (twoDiskNum n).natDegree ≤ n ∧ (twoDiskDen n).natDegree ≤ n ∧
      ∀ z : ℂ, (twoDiskNum n).eval z ≠ 0 ∨ (twoDiskDen n).eval z ≠ 0 := by
  refine ⟨natDegree_pow_le.trans ((Nat.mul_le_mul_left n
      ((natDegree_add_le X (C (3 / 4 : ℂ))).trans (by simp))).trans_eq (mul_one n)),
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (natDegree_X_sub_C_le _)).trans_eq
      (mul_one n)), fun z ↦ by
    by_contra h; push Not at h
    have h1 : z + 3 / 4 = 0 := eq_zero_of_pow_eq_zero
      (by simpa only [twoDiskNum, eval_pow, eval_add, eval_X, eval_C] using h.1)
    have h2 : z - 3 / 4 = 0 := eq_zero_of_pow_eq_zero
      (by simpa only [twoDiskDen, eval_pow, eval_sub, eval_X, eval_C] using h.2)
    have : (z + 3 / 4) - (z - 3 / 4) = 0 := by rw [h1, h2, sub_zero]
    norm_num at this⟩

/-- Exact supremum (`2⁻¹ ^ n`) on `twoCircleE`/`twoDiskE` and infimum (`2 ^ n`) on
`twoCircleF`/`twoDiskF`. -/
theorem sup_inf_twoDisk (n : ℕ) :
    supRatNorm twoCircleE (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2⁻¹ ^ n) ∧
    supRatNorm twoDiskE (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2⁻¹ ^ n) ∧
    infRatNorm twoCircleF (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2 ^ n) ∧
    infRatNorm twoDiskF (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2 ^ n) := by
  have hb := norm_twoDisk_mobius_bounds
  have hev : ∀ z : ℂ, z - (3 / 4 : ℂ) ≠ 0 →
      ratNorm (twoDiskNum n) (twoDiskDen n) z = ENNReal.ofReal (‖(z + 3 / 4) / (z - 3 / 4)‖ ^ n) :=
    fun z hz ↦ by
      rw [ratNorm_eq_of_ne_zero (by simp [twoDiskDen, pow_ne_zero n hz]), evalRat]
      simp [twoDiskNum, twoDiskDen, ← div_pow]
  have hCE : supRatNorm twoCircleE (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2⁻¹ ^ n) :=
    le_antisymm (iSup₂_le fun z hz ↦ by
      rw [hev z (hb.2.2.1 z (Metric.sphere_subset_closedBall hz)).1, hb.1 z hz, one_div])
      (twoCircleE_nonempty.elim fun z hz ↦ by
        rw [← one_div, ← hb.1 z hz, ← hev z (hb.2.2.1 z (Metric.sphere_subset_closedBall hz)).1]
        exact le_biSup (fun w ↦ ratNorm (twoDiskNum n) (twoDiskDen n) w) hz)
  have hDE : supRatNorm twoDiskE (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2⁻¹ ^ n) :=
    le_antisymm (iSup₂_le fun z hz ↦ by
      rw [hev z (hb.2.2.1 z hz).1]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (by simpa using (hb.2.2.1 z hz).2) n))
      (hCE ▸ iSup₂_mono' fun z hz ↦ ⟨z, Metric.sphere_subset_closedBall hz, le_rfl⟩)
  have hCF : infRatNorm twoCircleF (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2 ^ n) :=
    le_antisymm (twoCircleF_nonempty.elim fun z hz ↦ by
      rw [← hb.2.1 z hz, ← hev z (sub_three_fourths_ne_zero_of_circleF hz)]
      exact biInf_le (fun w ↦ ratNorm (twoDiskNum n) (twoDiskDen n) w) hz)
      (le_iInf₂ fun z hz ↦ by rw [hev z (sub_three_fourths_ne_zero_of_circleF hz), hb.2.1 z hz])
  have hDF : infRatNorm twoDiskF (twoDiskNum n) (twoDiskDen n) = ENNReal.ofReal (2 ^ n) :=
    le_antisymm (hCF ▸ le_iInf₂ fun z hz ↦
      biInf_le (fun w ↦ ratNorm (twoDiskNum n) (twoDiskDen n) w)
        (Metric.sphere_subset_closedBall hz)) (le_iInf₂ fun z hz ↦ by
      rw [ofReal_le_ratNorm_iff ((twoDisk_degrees_and_coprime n).2.2 z)]
      simp only [twoDiskNum, twoDiskDen, eval_pow, eval_add, eval_sub, eval_X, eval_C, norm_pow,
        ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hb.2.2.2 z hz).2 n)
  exact ⟨hCE, hDE, hCF, hDF⟩

private lemma rouche_poly_le_sum {F H : ℂ[X]} {c a : ℂ} {n : ℕ}
    (hF : F ≠ 0) (hH : H ≠ 0) (ha : a ∈ ball c 1) (hdvd : (X - C a) ^ n ∣ F)
    (hs : ∀ z ∈ sphere c 1, ‖F.eval z - H.eval z‖ < ‖F.eval z‖)
    [DecidablePred (· ∈ ball c 1)] :
    n ≤ ∑ z ∈ H.roots.toFinset.filter (· ∈ ball c 1), H.roots.count z := by
  have hrouche := TauCeti.rouche
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) F).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) H).mono (Set.subset_univ _)) hs
  have hord : ∀ z : ℂ, analyticOrderNatAt (fun w ↦ H.eval w) z = H.roots.count z := fun z ↦ by
    rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hH z, ENat.toNat_natCast,
      Polynomial.count_roots]
  have hsum : (∑ᶠ z ∈ ball c 1, analyticOrderNatAt (fun w ↦ H.eval w) z) =
      ∑ z ∈ H.roots.toFinset.filter (· ∈ ball c 1), H.roots.count z := by
    rw [finsum_mem_congr rfl fun z _ ↦ hord z]
    refine finsum_mem_eq_sum_of_subset _ ?_ (fun z hz ↦ (Finset.mem_filter.mp hz).2)
    rintro z ⟨hzs, hsupp⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hsupp)), hzs⟩)
  rw [← hsum, ← hrouche]
  refine le_trans ?_ (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) F).mono
    (Set.subset_univ _)).meromorphicOn.analyticOrderNatAt_le_finsum_ball ha)
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hF, ENat.toNat_natCast,
    Polynomial.le_rootMultiplicity_iff hF]; exact hdvd

private lemma exists_unimodular_root_between_circles {A B : ℂ[X]}
    (hE : ∀ z ∈ twoCircleE, ‖B.eval z‖ < ‖A.eval z‖)
    (hF : ∀ z ∈ twoCircleF, ‖A.eval z‖ < ‖B.eval z‖) :
    ∃ t₀ : ℝ, ∃ lam : ℂ, -1 / 4 < t₀ ∧ t₀ < 1 / 4 ∧ ‖lam‖ = 1 ∧
      A.eval (t₀ : ℂ) = lam * B.eval (t₀ : ℂ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖A.eval (t : ℂ)‖ - ‖B.eval (t : ℂ)‖)
      (Set.Icc (-1 / 4) (1 / 4)) :=
    ((((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) A).continuousOn.comp
        Complex.continuous_ofReal.continuousOn (Set.mapsTo_univ _ _)).norm).sub
     (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B).continuousOn.comp
        Complex.continuous_ofReal.continuousOn (Set.mapsTo_univ _ _)).norm)).mono
      (Set.subset_univ _)
  have hneg : ‖A.eval ((1 / 4 : ℝ) : ℂ)‖ - ‖B.eval ((1 / 4 : ℝ) : ℂ)‖ < 0 :=
    sub_neg.mpr (hF _ (by rw [twoCircleF, Metric.mem_sphere, dist_eq_norm,
      show ((1 / 4 : ℝ) : ℂ) - (5 / 4 : ℂ) = -1 by push_cast; ring, norm_neg, norm_one]))
  have hpos : 0 < ‖A.eval ((-1 / 4 : ℝ) : ℂ)‖ - ‖B.eval ((-1 / 4 : ℝ) : ℂ)‖ :=
    sub_pos.mpr (hE _ (by rw [twoCircleE, Metric.mem_sphere, dist_eq_norm,
      show ((-1 / 4 : ℝ) : ℂ) - (-5 / 4 : ℂ) = 1 by push_cast; ring, norm_one]))
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hcont ⟨hneg.le, hpos.le⟩
  have hnorm_eq : ‖A.eval (t₀ : ℂ)‖ = ‖B.eval (t₀ : ℂ)‖ := sub_eq_zero.mp ht₀_eq
  have ht₀_gt : -1 / 4 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by rw [← h] at ht₀_eq; linarith
  have ht₀_lt : t₀ < 1 / 4 := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by rw [h] at ht₀_eq; linarith
  by_cases hB0 : B.eval (t₀ : ℂ) = 0
  · rw [hB0, norm_zero, norm_eq_zero] at hnorm_eq
    exact ⟨t₀, 1, ht₀_gt, ht₀_lt, norm_one, by rw [hnorm_eq, hB0, mul_zero]⟩
  · exact ⟨t₀, A.eval (t₀ : ℂ) / B.eval (t₀ : ℂ), ht₀_gt, ht₀_lt,
      by rw [norm_div, hnorm_eq, div_self (norm_pos_iff.mpr hB0).ne'],
      (div_mul_cancel₀ _ hB0).symm⟩

private lemma twoCircle_strict_dominance {n : ℕ} {u v : ℂ[X]} {c : ℝ} (hc : 0 < c)
    (hcop : ∀ z ∈ twoCircleE ∪ twoCircleF, u.eval z ≠ 0 ∨ v.eval z ≠ 0)
    (hM_lt : supRatNorm twoCircleE u v < ENNReal.ofReal (c * 2⁻¹ ^ n))
    (hm_gt : ENNReal.ofReal (c * 2 ^ n) < infRatNorm twoCircleF u v) :
    (∀ z ∈ twoCircleE,
      ‖(twoDiskDen n * u).eval z‖ < ‖(twoDiskNum n * (C (c : ℂ) * v)).eval z‖) ∧
    (∀ z ∈ twoCircleF,
      ‖(twoDiskNum n * (C (c : ℂ) * v)).eval z‖ < ‖(twoDiskDen n * u).eval z‖) := by
  have hb := norm_twoDisk_mobius_bounds
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz_den := (hb.2.2.1 z (Metric.sphere_subset_closedBall hz)).1
    have hle_M := (le_biSup (fun w ↦ ratNorm u v w) hz).trans_lt hM_lt
    have hvz : v.eval z ≠ 0 := fun hv0 ↦ not_top_lt (by
      have hu := (hcop z (.inl hz)).resolve_right (not_not.mpr hv0)
      rwa [ratNorm_eq_top_of_pole hu hv0] at hle_M)
    rw [ratNorm_eq_of_ne_zero hvz, ENNReal.ofReal_lt_ofReal_iff (by positivity),
      evalRat, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hvz)] at hle_M
    have hmob := hb.1 z hz; rw [norm_div, div_eq_iff (norm_pos_iff.mpr hz_den).ne'] at hmob
    simp only [twoDiskNum, twoDiskDen, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C,
      norm_mul, norm_pow, hmob, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
      one_div]
    nlinarith [mul_lt_mul_of_pos_left hle_M (pow_pos (norm_pos_iff.mpr hz_den) n)]
  · have hz_den := sub_three_fourths_ne_zero_of_circleF hz
    have hge_m := hm_gt.trans_le (biInf_le (fun w ↦ ratNorm u v w) hz)
    have hmob := hb.2.1 z hz; rw [norm_div, div_eq_iff (norm_pos_iff.mpr hz_den).ne'] at hmob
    simp only [twoDiskNum, twoDiskDen, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_C,
      norm_mul, norm_pow, hmob, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
    have hpow_den : 0 < ‖z - (3 / 4 : ℂ)‖ ^ n := pow_pos (norm_pos_iff.mpr hz_den) n
    by_cases hvz : v.eval z = 0
    · rw [hvz, norm_zero, mul_zero, mul_zero]
      exact mul_pos hpow_den (norm_pos_iff.mpr ((hcop z (.inr hz)).resolve_right (not_not.mpr hvz)))
    · have huz : u.eval z ≠ 0 := fun hu0 ↦ not_lt_zero (by
        rwa [ratNorm_eq_of_ne_zero hvz, evalRat, hu0, zero_div, norm_zero, ENNReal.ofReal_zero]
          at hge_m)
      rw [ratNorm_eq_of_ne_zero hvz,
        ENNReal.ofReal_lt_ofReal_iff (by rw [evalRat, norm_div]; positivity),
        evalRat, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hvz)] at hge_m
      nlinarith [mul_lt_mul_of_pos_left hge_m hpow_den]

/-- **Exact two-circle Zolotarev lower bound for all `n : ℕ`** (Starke / Gonchar):
every ratio-admissible degree-`≤ n` rational function on `(twoCircleE, twoCircleF)` has ratio at
least `2⁻¹ ^ (2 * n)`, proved under standard Lean axioms via `TauCeti.rouche`, IVT, and
`Polynomial.card_roots'`. -/
theorem twoCircle_ratio_lower_bound (n : ℕ) {u v : ℂ[X]}
    (hadm : IsRatioAdmissible n twoCircleE twoCircleF u v) :
    ENNReal.ofReal (2⁻¹ ^ (2 * n)) ≤ zolotarevRatio twoCircleE twoCircleF u v := by
  by_contra hlt; push Not at hlt
  obtain ⟨hu_deg, hv_deg, hcop, hsup_lt, hinf_pos⟩ := hadm
  obtain ⟨c, hc_pos, hM_lt, hm_gt⟩ :=
    exists_sep_scale (by positivity : (0 : ℝ) < 2⁻¹ ^ (2 * n)) hsup_lt hinf_pos hlt
  have hsq : Real.sqrt (2⁻¹ ^ (2 * n)) = 2⁻¹ ^ n := by
    rw [show (2 : ℝ)⁻¹ ^ (2 * n) = (2⁻¹ ^ n) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  rw [hsq] at hM_lt hm_gt; rw [div_eq_mul_inv, inv_pow, inv_inv] at hm_gt
  set A : ℂ[X] := twoDiskNum n * (C (c : ℂ) * v); set B : ℂ[X] := twoDiskDen n * u
  obtain ⟨hE_strict, hF_strict⟩ :
      (∀ z ∈ twoCircleE, ‖B.eval z‖ < ‖A.eval z‖) ∧ (∀ z ∈ twoCircleF, ‖A.eval z‖ < ‖B.eval z‖) :=
    twoCircle_strict_dominance hc_pos hcop hM_lt hm_gt
  obtain ⟨t₀, lam, ht₀_gt, ht₀_lt, hlam_norm, hlam_eq⟩ :=
    exists_unimodular_root_between_circles hE_strict hF_strict
  set H : ℂ[X] := A - C lam * B
  have hH_ne : H ≠ 0 := fun h0 ↦ twoCircleE_nonempty.elim fun z hz ↦ by
    have hn := congrArg norm (sub_eq_zero.mp (by simpa [H] using congrArg (Polynomial.eval z) h0))
    rw [norm_mul, hlam_norm, one_mul] at hn; linarith [hE_strict z hz]
  have hH_deg : H.natDegree ≤ 2 * n := by
    have hdeg := twoDisk_degrees_and_coprime n
    exact (natDegree_sub_le_of_le
      (natDegree_mul_le.trans ((add_le_add hdeg.1 ((natDegree_C_mul_le _ _).trans hv_deg)).trans_eq
        (two_mul n).symm))
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
        ((add_le_add hdeg.2.1 hu_deg).trans_eq (two_mul n).symm)))).trans_eq (max_self _)
  have hA_ne : A ≠ 0 := fun h0 ↦ twoCircleE_nonempty.elim fun z hz ↦
    not_lt_of_ge (norm_nonneg _) (by simpa only [h0, eval_zero, norm_zero] using hE_strict z hz)
  have hB_ne : -(C lam * B) ≠ 0 := fun h0 ↦ twoCircleF_nonempty.elim fun z hz ↦ by
    have hv := congrArg (fun p : ℂ[X] ↦ ‖p.eval z‖) h0
    simp only [eval_neg, eval_mul, eval_C, eval_zero, norm_neg, norm_mul, hlam_norm, one_mul,
      norm_zero] at hv; linarith [hF_strict z hz, norm_nonneg (A.eval z)]
  classical
  have hcnt_E : n ≤ ∑ z ∈ H.roots.toFinset.filter (· ∈ ball (-5 / 4 : ℂ) 1), H.roots.count z :=
    rouche_poly_le_sum hA_ne hH_ne
      (by rw [Metric.mem_ball, dist_eq_norm,
        show (-3 / 4 : ℂ) - (-5 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]; norm_num)
      (dvd_mul_of_dvd_left (by
        rw [twoDiskNum, show (X - C (-3 / 4 : ℂ)) = X + C (3 / 4 : ℂ) by
          rw [show (-3 / 4 : ℂ) = -(3 / 4 : ℂ) by ring, map_neg, sub_neg_eq_add]]) _)
      (fun z hz ↦ by
        rw [show A.eval z - H.eval z = lam * B.eval z by
          simp only [H, eval_sub, eval_mul, eval_C]; ring,
          norm_mul, hlam_norm, one_mul]; exact hE_strict z hz)
  have hcnt_F : n ≤ ∑ z ∈ H.roots.toFinset.filter (· ∈ ball (5 / 4 : ℂ) 1), H.roots.count z :=
    rouche_poly_le_sum hB_ne hH_ne
      (by rw [Metric.mem_ball, dist_eq_norm,
        show (3 / 4 : ℂ) - (5 / 4 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]; norm_num)
      (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dvd_rfl u) _))
      (fun z hz ↦ by
        rw [show (-(C lam * B)).eval z - H.eval z = -A.eval z by
          simp only [H, eval_neg, eval_sub, eval_mul, eval_C]; ring, norm_neg]
        simp only [eval_neg, eval_mul, eval_C, norm_neg, norm_mul, hlam_norm, one_mul]
        exact hF_strict z hz)
  have ht₀_mem : (t₀ : ℂ) ∈ H.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH_ne).mpr (by
      simp only [Polynomial.IsRoot, H, eval_sub, eval_mul, eval_C]; exact sub_eq_zero.mpr hlam_eq))
  have ht₀_cnt : 1 ≤ H.roots.count (t₀ : ℂ) :=
    Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ht₀_mem))
  have ht₀_not_E : (t₀ : ℂ) ∉ ball (-5 / 4 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt,
      show (t₀ : ℂ) - (-5 / 4 : ℂ) = ((t₀ + 5 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have ht₀_not_F : (t₀ : ℂ) ∉ ball (5 / 4 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt,
      show (t₀ : ℂ) - (5 / 4 : ℂ) = ((t₀ - 5 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  set S₁ := H.roots.toFinset.filter (· ∈ ball (-5 / 4 : ℂ) 1)
  set S₂ := H.roots.toFinset.filter (· ∈ ball (5 / 4 : ℂ) 1)
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun z _ h1 h2 ↦
    Set.disjoint_left.mp (twoDisk_disjoint.mono Metric.ball_subset_closedBall
      Metric.ball_subset_closedBall) h1 h2
  have hdisj3 : Disjoint (S₁ ∪ S₂) {(t₀ : ℂ)} := Finset.disjoint_singleton_right.mpr fun h ↦
    (Finset.mem_union.mp h).elim (fun h1 ↦ ht₀_not_E (Finset.mem_filter.mp h1).2)
      (fun h2 ↦ ht₀_not_F (Finset.mem_filter.mp h2).2)
  have hsum_le : (∑ z ∈ S₁, H.roots.count z) + (∑ z ∈ S₂, H.roots.count z) +
      H.roots.count (t₀ : ℂ) ≤ H.roots.card := by
    rw [← Finset.sum_union hdisj12, ← Finset.sum_singleton (f := fun z ↦ H.roots.count z) (t₀ : ℂ),
      ← Finset.sum_union hdisj3, ← Multiset.toFinset_sum_count_eq H.roots]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.singleton_subset_iff.mpr ht₀_mem))
  have hcard_le : H.roots.card ≤ 2 * n := (Polynomial.card_roots' H).trans hH_deg
  omega

/-- **Exact two-circle Zolotarev ratio solution for all `n : ℕ`** (Eq. (75)). -/
theorem twoCircle_isSymmetricRatioSolution (n : ℕ) :
    IsSymmetricRatioSolution n twoCircleE twoCircleF (twoDiskNum n) (twoDiskDen n)
      (2⁻¹ ^ (2 * n)) := by
  obtain ⟨hsup, _, hinf, _⟩ := sup_inf_twoDisk n; have hdeg := twoDisk_degrees_and_coprime n
  exact ⟨⟨⟨hdeg.1, hdeg.2.1, fun z _ ↦ hdeg.2.2 z, hsup.le.trans_lt ENNReal.ofReal_lt_top,
    hinf ▸ ENNReal.ofReal_pos.mpr (by positivity)⟩,
    by rw [zolotarevRatio, hsup, hinf,
      ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
      div_eq_mul_inv, ← inv_pow, ← pow_add, two_mul],
    fun _ _ h ↦ twoCircle_ratio_lower_bound n h⟩,
    by rw [IsSymmetricNormalized, hinf, hsup,
      ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2⁻¹ ^ n), inv_pow, inv_inv]⟩

/-- **Exact two-disk Zolotarev ratio solution for all `n : ℕ`** (Eq. (75)). -/
theorem twoDisk_isSymmetricRatioSolution (n : ℕ) :
    IsSymmetricRatioSolution n twoDiskE twoDiskF (twoDiskNum n) (twoDiskDen n)
      (2⁻¹ ^ (2 * n)) := by
  obtain ⟨_, hsup, _, hinf⟩ := sup_inf_twoDisk n; have hdeg := twoDisk_degrees_and_coprime n
  refine ⟨⟨⟨hdeg.1, hdeg.2.1, fun z _ ↦ hdeg.2.2 z, hsup.le.trans_lt ENNReal.ofReal_lt_top,
    hinf ▸ ENNReal.ofReal_pos.mpr (by positivity)⟩,
    by rw [zolotarevRatio, hsup, hinf,
      ← ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 ^ n),
      div_eq_mul_inv, ← inv_pow, ← pow_add, two_mul], fun u v hadm ↦ ?_⟩,
    by rw [IsSymmetricNormalized, hinf, hsup,
      ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2⁻¹ ^ n), inv_pow, inv_inv]⟩
  have hsup_m : supRatNorm twoCircleE u v ≤ supRatNorm twoDiskE u v :=
    iSup₂_mono' fun z hz ↦ ⟨z, Metric.sphere_subset_closedBall hz, le_rfl⟩
  have hinf_m : infRatNorm twoDiskF u v ≤ infRatNorm twoCircleF u v :=
    le_iInf₂ fun z hz ↦ biInf_le (fun w ↦ ratNorm u v w) (Metric.sphere_subset_closedBall hz)
  exact (twoCircle_ratio_lower_bound n ⟨hadm.1, hadm.2.1, fun z hz ↦ hadm.2.2.1 z (hz.imp
    (fun h ↦ Metric.sphere_subset_closedBall h) (fun h ↦ Metric.sphere_subset_closedBall h)),
    hsup_m.trans_lt hadm.2.2.2.1, hadm.2.2.2.2.trans_le hinf_m⟩).trans
    (ENNReal.div_le_div hsup_m hinf_m)

private lemma zolotarevTau_two_inv_pow {n : ℕ} (hn : 1 ≤ n) :
    zolotarevTau (2⁻¹ ^ (2 * n)) = 2⁻¹ ^ (n - 1) / (1 + 2⁻¹ ^ (2 * n)) := by
  rw [zolotarevTau, show (2 : ℝ)⁻¹ ^ (2 * n) = (2⁻¹ ^ n) ^ 2 by rw [← pow_mul, mul_comm],
    Real.sqrt_sq (by positivity)]
  congr 1; cases n with | zero => omega | succ k => simp only [Nat.add_sub_cancel, pow_succ']; ring

/-- **Exact two-circle Zolotarev sign solution for all `n ≥ 1`** (Eq. (76)). -/
theorem twoCircle_isZolotarevSignSolution {n : ℕ} (hn : 1 ≤ n) :
    IsZolotarevSignSolution n twoCircleE twoCircleF
      (symRatioToSignNum (2⁻¹ ^ (2 * n)) (twoDiskNum n) (twoDiskDen n))
      (symRatioToSignDen (twoDiskNum n) (twoDiskDen n))
      (2⁻¹ ^ (n - 1) / (1 + 2⁻¹ ^ (2 * n))) := by
  have hσ : (2⁻¹ ^ (2 * n) : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  rw [← zolotarevTau_two_inv_pow hn]
  exact (symRatioToSign_isZolotarevSignSolution twoCircleE_nonempty twoCircle_disjoint hσ
    (twoCircle_isSymmetricRatioSolution n)).1

/-- **Exact two-disk Zolotarev sign solution for all `n ≥ 1`** (Eq. (76)). -/
theorem twoDisk_isZolotarevSignSolution {n : ℕ} (hn : 1 ≤ n) :
    IsZolotarevSignSolution n twoDiskE twoDiskF
      (symRatioToSignNum (2⁻¹ ^ (2 * n)) (twoDiskNum n) (twoDiskDen n))
      (symRatioToSignDen (twoDiskNum n) (twoDiskDen n))
      (2⁻¹ ^ (n - 1) / (1 + 2⁻¹ ^ (2 * n))) := by
  have hσ : (2⁻¹ ^ (2 * n) : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  rw [← zolotarevTau_two_inv_pow hn]
  exact (symRatioToSign_isZolotarevSignSolution
    (twoCircleE_nonempty.mono Metric.sphere_subset_closedBall) twoDisk_disjoint hσ
    (twoDisk_isSymmetricRatioSolution n)).1

/-- Real `sSup`/`sInf` symmetric-normalization values on the two boundary circles. -/
theorem twoCircle_real_sSup_sInf (n : ℕ) :
    sSup ((fun z ↦ ‖evalRat (twoDiskNum n) (twoDiskDen n) z‖) '' twoCircleE) = 2⁻¹ ^ n ∧
    sInf ((fun z ↦ ‖evalRat (twoDiskNum n) (twoDiskDen n) z‖) '' twoCircleF) = 2 ^ n := by
  have h1 := supRatNorm_toReal_eq_sSup twoCircleE_nonempty
    ((sup_inf_twoDisk n).1.le.trans_lt ENNReal.ofReal_lt_top) (fun z hz ↦ by
      simp [twoDiskDen, pow_ne_zero n
        (norm_twoDisk_mobius_bounds.2.2.1 z (Metric.sphere_subset_closedBall hz)).1])
  have h2 := infRatNorm_toReal_eq_sInf (p := twoDiskNum n) (q := twoDiskDen n) twoCircleF_nonempty
    (fun z hz ↦ by simp [twoDiskDen, pow_ne_zero n (sub_three_fourths_ne_zero_of_circleF hz)])
  rw [(sup_inf_twoDisk n).1, ENNReal.toReal_ofReal (by positivity)] at h1
  rw [(sup_inf_twoDisk n).2.2.1, ENNReal.toReal_ofReal (by positivity)] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- **Degree-30 two-disk benchmark** (Eqs. (75)–(76)):
`σ_30 = 2⁻¹ ^ 60` and `τ_30 = 2⁻¹ ^ 29 / (1 + 2⁻¹ ^ 60)` on both closed disks and circles. -/
theorem twoDisk_deg30_ratio_and_sign :
    IsSymmetricRatioSolution 30 twoDiskE twoDiskF (twoDiskNum 30) (twoDiskDen 30) (2⁻¹ ^ 60) ∧
    IsZolotarevSignSolution 30 twoDiskE twoDiskF
      (symRatioToSignNum (2⁻¹ ^ 60) (twoDiskNum 30) (twoDiskDen 30))
      (symRatioToSignDen (twoDiskNum 30) (twoDiskDen 30))
      (2⁻¹ ^ 29 / (1 + 2⁻¹ ^ 60)) ∧
    IsSymmetricRatioSolution 30 twoCircleE twoCircleF (twoDiskNum 30) (twoDiskDen 30)
      (2⁻¹ ^ 60) ∧
    IsZolotarevSignSolution 30 twoCircleE twoCircleF
      (symRatioToSignNum (2⁻¹ ^ 60) (twoDiskNum 30) (twoDiskDen 30))
      (symRatioToSignDen (twoDiskNum 30) (twoDiskDen 30))
      (2⁻¹ ^ 29 / (1 + 2⁻¹ ^ 60)) :=
  ⟨twoDisk_isSymmetricRatioSolution 30, twoDisk_isZolotarevSignSolution (by norm_num),
    twoCircle_isSymmetricRatioSolution 30, twoCircle_isZolotarevSignSolution (by norm_num)⟩

end Papers.arxiv_2510_16237.Zolotarev

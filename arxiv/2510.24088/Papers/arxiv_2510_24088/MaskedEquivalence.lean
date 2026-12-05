module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon,
   Albert No, "Information-Theoretic Discrete Diffusion", arXiv:2510.24088 (v1),
   https://arxiv.org/abs/2510.24088v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24088.AbsorbingDiffusion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Monoid

/-!
# Pointwise and Training Loss Equivalence between DSE and DCE

This module formalizes the denoising cross-entropy (DCE) loss, the time-free score-to-predictor
mapping, the pointwise equivalence between absorbing DSE and DCE losses, and the exact
finite-horizon and asymptotic time-integrated training loss equivalences
(Eq. `eq:equivalence_asymtotic`, Lemma `lemma pointwise equivalence`, Theorem
`theorem loss equivalence`, and Appendices C.2–C.3 of *Information-Theoretic Discrete Diffusion*,
`arXiv:2510.24088v1`).

## Main declarations

* `Papers.arxiv_2510_24088.pointwiseDCE`, `Papers.arxiv_2510_24088.totalDCE`,
  `Papers.arxiv_2510_24088.totalDCEProb`: pointwise and integrated DCE losses.
 * `Papers.arxiv_2510_24088.scoreFromPredictor`,
   `Papers.arxiv_2510_24088.pointwiseAbsorbingDSE`,
   `Papers.arxiv_2510_24088.pointwiseAbsorbingDSE_eq_pointwiseDSE`: time-free predictor-to-score
   map, absorbing pointwise DSE loss, and exact bridge to `pointwiseDSE (absorbingForwardRate σ)`.
 * `Papers.arxiv_2510_24088.hasDerivAt_absorbingSeqProb`: forward Kolmogorov ODE for the
   closed-form absorbing transition kernel under `absorbingForwardRate σ`.
 * `Papers.arxiv_2510_24088.pointwiseDSE_eq_pointwiseDCE`: pointwise loss equivalence.
 * `Papers.arxiv_2510_24088.intervalIntegrable_totalDCE`,
   `Papers.arxiv_2510_24088.totalDSE_eq_totalDCE`: integrability and time-integrated loss
   equivalence.
 * `Papers.arxiv_2510_24088.totalDSE_tendsto_totalDCE`: asymptotic equivalence
   `ℒ_DSE^T → ℒ_DCE^1`.

## Source correspondence

* Eq. `eq:equivalence_asymtotic` (`subsec:absorbing Discrete Diffusion`), Section 3.2
  (`subsec:I-MDCE`), Lemma `lemma pointwise equivalence`, Theorem `theorem loss equivalence`, and
  Appendices C.2–C.3 in `main.tex`.

## Formalization Notes

* See `README.md#formalization-notes` item 1 regarding `σ̄(t)` vs. `σ(t)` in Lemma
  `lemma pointwise equivalence` (`main.tex:565` vs. `main.tex:1036`).
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2510_24088

section DCELossAndEquivalence

/-- Pointwise denoising cross-entropy (DCE) loss `ℓ_DCE(x₀, x, c)`:
`∑_{i : x^i = [M]} log(1 / c(x)_{i, x₀^i})`. -/
noncomputable def pointwiseDCE {A : Type*} {L : ℕ}
    (x₀ : Fin L → A) (x : Fin L → Option A) (c : (Fin L → Option A) → Fin L → A → ℝ) : ℝ :=
  ∑ i ∈ maskedSet x, Real.log (1 / c x i (x₀ i))

theorem pointwiseDCE_def {A : Type*} {L : ℕ}
    (x₀ : Fin L → A) (x : Fin L → Option A) (c : (Fin L → Option A) → Fin L → A → ℝ) :
    pointwiseDCE x₀ x c = ∑ i ∈ maskedSet x, Real.log (1 / c x i (x₀ i)) := by
  unfold pointwiseDCE
  rfl

/-- Time-integrated DCE loss `ℒ_DCE^Λ(x₀)`:
`∫₀^Λ (1/λ) 𝔼_{p_{λ|0}(x_λ|x₀)}[ℓ_DCE(x₀, x_λ, c)] dλ`. -/
noncomputable def totalDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (Λ : ℝ) (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) : ℝ :=
  ∫ lam in (0 : ℝ)..Λ,
    if h : 0 ≤ lam ∧ lam ≤ 1 then
      (1 / lam) * ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h.1 h.2 x₀ x).toReal * pointwiseDCE x₀ x c
    else 0

/-- Clean-form time-integrated DCE loss `ℒ_DCE^Λ(x₀)` using `absorbingSeqProb` directly on `ℝ`. -/
noncomputable def totalDCEProb {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (Λ : ℝ) (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) : ℝ :=
  ∫ lam in (0 : ℝ)..Λ,
    (1 / lam) * ∑ x : Fin L → Option A, absorbingSeqProb lam x₀ x * pointwiseDCE x₀ x c

/-- For `Λ ∈ [0, 1]`, `totalDCE` agrees with `totalDCEProb`. -/
theorem totalDCE_eq_totalDCEProb {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) :
    totalDCE Λ x₀ c = totalDCEProb Λ x₀ c := by
  unfold totalDCE totalDCEProb
  refine intervalIntegral.integral_congr fun lam hlam ↦ ?_
  rw [Set.uIcc_of_le hΛ0] at hlam
  have h01 : 0 ≤ lam ∧ lam ≤ 1 := ⟨hlam.1, hlam.2.trans hΛ1⟩
  split_ifs
  congr 2
  ext x
  rw [absorbingSeqKernel_apply]

/-- Time-reparameterized score `s_t(x)_y` constructed from a time-independent conditional
predictor `c : (Fin L → Option A) → Fin L → A → ℝ` via
`s_t(x)_{x[i ↦ a]} = ((1 - λ) / λ) * c(x)_{i, a}`. -/
noncomputable def scoreFromPredictor {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (lam : ℝ) (c : (Fin L → Option A) → Fin L → A → ℝ)
    (x y : Fin L → Option A) : ℝ :=
  if h : ∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a) then
    let i := h.choose
    let a := h.choose_spec.choose
    ((1 - lam) / lam) * c x i a
  else 1

/-- Evaluating `scoreFromPredictor` at a single-coordinate unmasking `Function.update x i (some a)`
returns `((1 - lam) / lam) * c x i a`. -/
theorem scoreFromPredictor_update {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (lam : ℝ) (c : (Fin L → Option A) → Fin L → A → ℝ)
    (x : Fin L → Option A) (i : Fin L) (hi : x i = none) (a : A) :
    scoreFromPredictor lam c x (Function.update x i (some a)) = ((1 - lam) / lam) * c x i a := by
  have hex : ∃ (j : Fin L) (b : A), x j = none ∧ Function.update x i (some a) =
      Function.update x j (some b) := ⟨i, a, hi, rfl⟩
  unfold scoreFromPredictor
  split_ifs
  have hspec := hex.choose_spec.choose_spec
  set j := hex.choose
  set b := hex.choose_spec.choose
  have hij : j = i := by
    by_contra hne
    have hval : Function.update x i (some a) j = Function.update x j (some b) j :=
      congrFun hspec.2 j
    rw [Function.update_of_ne hne, Function.update_self, hspec.1] at hval
    cases hval
  have hab : b = a := by
    have hval : Function.update x i (some a) j = Function.update x j (some b) j :=
      congrFun hspec.2 j
    rw [hij, Function.update_self, Function.update_self] at hval
    exact (Option.some.inj hval).symm
  change ((1 - lam) / lam) * c x j b = ((1 - lam) / lam) * c x i a
  rw [hij, hab]

/-- Pointwise DSE loss for the absorbing DSE rate matrix `absorbingDSERate σ t`, defined on the
conditional kernel `p_{λ(t)|0}(·|x₀) = absorbingSeqKernel (lam t)`. -/
noncomputable def pointwiseAbsorbingDSE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x₀ : Fin L → A) (x : Fin L → Option A) (t : ℝ)
    (s : (Fin L → Option A) → (Fin L → Option A) → ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, absorbingDSERate σ t x y *
    (s x y -
      ((absorbingSeqKernel lam h0 h1 x₀ y).toReal /
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal) *
        Real.log (s x y) +
      klPotential ((absorbingSeqKernel lam h0 h1 x₀ y).toReal /
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal))

/-- `pointwiseAbsorbingDSE` coincides with the general CTMC `pointwiseDSE (absorbingForwardRate σ)`
evaluated at `embedClean x₀` for any transition kernel `pCond` agreeing with
`absorbingSeqKernel lam h0 h1 x₀` on `embedClean x₀`. -/
theorem pointwiseAbsorbingDSE_eq_pointwiseDSE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (pCond : (Fin L → Option A) → ℝ → PMF (Fin L → Option A))
    (x₀ : Fin L → A) (x : Fin L → Option A) (t : ℝ)
    (hpCond : pCond (embedClean x₀) t = absorbingSeqKernel lam h0 h1 x₀)
    (s : (Fin L → Option A) → (Fin L → Option A) → ℝ) :
    pointwiseAbsorbingDSE σ lam h0 h1 x₀ x t s =
      pointwiseDSE (absorbingForwardRate σ) pCond (embedClean x₀) x t s := by
  unfold pointwiseAbsorbingDSE
  rw [pointwiseDSE_def, hpCond]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [absorbingDSERate_eq_absorbingForwardRate σ t (Finset.mem_erase.mp hy).1]

/-- **Pointwise Loss Equivalence**:
If `s_t` and `c` correspond under `λ = 1 - exp(-σ̄(t))`, then for any clean `x₀` and masked `x`
compatible with `x₀` (`matchesUnmasked x x₀`),
`ℓ_DSE(x₀, x, t, s_t) = σ(t) * ((1 - λ) / λ) * ℓ_DCE(x₀, x, c)`. -/
theorem pointwiseDSE_eq_pointwiseDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ : ℝ → ℝ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (x₀ : Fin L → A) (x : Fin L → Option A) (t : ℝ)
    (hmatch : matchesUnmasked x x₀)
    (c : (Fin L → Option A) → Fin L → A → ℝ)
    (hc : ∀ i ∈ maskedSet x, ∀ a : A, 0 < c x i a)
    (hsum1 : ∀ i ∈ maskedSet x, ∑ a : A, c x i a = 1) :
    pointwiseAbsorbingDSE σ lam h0.le h1.le x₀ x t (scoreFromPredictor lam c) =
      σ t * ((1 - lam) / lam) * pointwiseDCE x₀ x c := by
  let f : (Fin L × A) → (Fin L → Option A) := fun p ↦ Function.update x p.1 (some p.2)
  let S : Finset (Fin L × A) := maskedSet x ×ˢ (Finset.univ : Finset A)
  have hf_inj : Set.InjOn f (↑S : Set (Fin L × A)) := by
    intro ⟨i, a⟩ _ ⟨j, b⟩ hj hij
    have hxj : x j = none := mem_maskedSet.mp (Finset.mem_product.mp hj).1
    have hij_idx : i = j := by
      by_contra hne
      have hv := congrFun hij j
      simp [f, Function.update_of_ne (Ne.symm hne), Function.update_self, hxj] at hv
    subst hij_idx
    have hv := congrFun hij i
    simp only [f, Function.update_self, Option.some.injEq] at hv
    exact Prod.ext rfl hv
  have hf_ne_x : ∀ i ∈ maskedSet x, ∀ a : A, f (i, a) ≠ x := by
    intro i hi a hfx
    have hxi : x i = none := mem_maskedSet.mp hi
    have hv := congrFun hfx i
    simp [f, Function.update_self, hxi] at hv
  have hsub_erase : S.image f ⊆ Finset.univ.erase x := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨i, a⟩, hia, rfl⟩
    exact Finset.mem_erase.mpr ⟨hf_ne_x i (Finset.mem_product.mp hia).1 a, Finset.mem_univ _⟩
  have hterm_zero : ∀ y ∈ Finset.univ.erase x,
      y ∉ S.image f →
      absorbingDSERate σ t x y *
        (scoreFromPredictor lam c x y -
          ((absorbingSeqKernel lam h0.le h1.le x₀ y).toReal /
            (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal) *
            Real.log (scoreFromPredictor lam c x y) +
          klPotential ((absorbingSeqKernel lam h0.le h1.le x₀ y).toReal /
            (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal)) = 0 := by
    intro y hy hnot
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hnot_ex : ¬ ∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a) := by
      rintro ⟨i, a, hxi, hyeq⟩
      apply hnot
      refine Finset.mem_image.mpr
        ⟨(i, a), Finset.mem_product.mpr ⟨mem_maskedSet.mpr hxi, Finset.mem_univ a⟩, hyeq.symm⟩
    rw [absorbingDSERate_eq_zero_of_not_update σ t x y hyx hnot_ex, zero_mul]
  unfold pointwiseAbsorbingDSE
  rw [← Finset.sum_subset hsub_erase hterm_zero,
    Finset.sum_image (fun p hp q hq h ↦ hf_inj hp hq h)]
  have hterm : ∀ i ∈ maskedSet x, ∀ a : A,
      absorbingDSERate σ t x (f (i, a)) *
        (scoreFromPredictor lam c x (f (i, a)) -
          ((absorbingSeqKernel lam h0.le h1.le x₀ (f (i, a))).toReal /
            (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal) *
            Real.log (scoreFromPredictor lam c x (f (i, a))) +
          klPotential ((absorbingSeqKernel lam h0.le h1.le x₀ (f (i, a))).toReal /
            (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal)) =
      σ t * ((1 - lam) / lam) *
        (c x i a - (if a = x₀ i then 1 else 0) * Real.log (((1 - lam) / lam) * c x i a) +
          (if a = x₀ i then Real.log ((1 - lam) / lam) - 1 else 0)) := by
    intro i hi a
    have hxi : x i = none := mem_maskedSet.mp hi
    have hrate : absorbingDSERate σ t x (f (i, a)) = σ t :=
      absorbingDSERate_update σ t x i hxi a
    have hscore : scoreFromPredictor lam c x (f (i, a)) = ((1 - lam) / lam) * c x i a :=
      scoreFromPredictor_update lam c x i hxi a
    have hratio : (absorbingSeqKernel lam h0.le h1.le x₀ (f (i, a))).toReal /
        (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal =
        if a = x₀ i then (1 - lam) / lam else 0 := by
      have hmask_f : maskedSet (f (i, a)) = (maskedSet x).erase i :=
        maskedSet_update_some x i a
      have hunmask_f : unmaskedSet (f (i, a)) = insert i (unmaskedSet x) :=
        unmaskedSet_update_some x i a
      have himem_mask : i ∈ maskedSet x := hi
      have himem_unmask : i ∉ unmaskedSet x := by
        rw [mem_unmaskedSet, hxi]
        simp
      have hcard_mask : (maskedSet (f (i, a))).card + 1 = (maskedSet x).card := by
        rw [hmask_f, Finset.card_erase_add_one himem_mask]
      have hcard_unmask : (unmaskedSet (f (i, a))).card = (unmaskedSet x).card + 1 := by
        rw [hunmask_f, Finset.card_insert_of_notMem himem_unmask]
      by_cases ha : a = x₀ i
      · subst ha
        have hmatch_f : matchesUnmasked (f (i, x₀ i)) x₀ :=
          (matchesUnmasked_eq_of_update x i hxi (x₀ i) x₀).mpr ⟨hmatch, rfl⟩
        rw [absorbingSeqKernel_apply, absorbingSeqKernel_apply,
          absorbingSeqProb_def, absorbingSeqProb_def,
          ite_eq_left_iff.mpr (fun h ↦ (h hmatch_f).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hmatch).elim),
          hcard_unmask, ← hcard_mask, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        have h1sub : 1 - lam ≠ 0 := (sub_pos.mpr h1).ne'
        have hlam : lam ≠ 0 := h0.ne'
        rw [pow_succ, pow_succ]
        field_simp
      · have hnot_match_f : ¬ matchesUnmasked (f (i, a)) x₀ := by
          intro hfmatch
          exact ha (matchesUnmasked_apply_eq hfmatch (by simp [f])).symm
        rw [absorbingSeqKernel_eq_zero_of_not_matches h0.le h1.le hnot_match_f, zero_div,
          ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)]
    rw [hrate, hscore, hratio]
    by_cases ha : a = x₀ i
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ha).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ha).elim), klPotential_def]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (ha h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (ha h).elim), klPotential_def]
      simp [mul_assoc]
  have hsum_step : (∑ p ∈ S,
      absorbingDSERate σ t x (f p) *
        (scoreFromPredictor lam c x (f p) -
          ((absorbingSeqKernel lam h0.le h1.le x₀ (f p)).toReal /
            (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal) *
            Real.log (scoreFromPredictor lam c x (f p)) +
          klPotential ((absorbingSeqKernel lam h0.le h1.le x₀ (f p)).toReal /
            (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal))) =
      σ t * ((1 - lam) / lam) * ∑ i ∈ maskedSet x,
        (1 - Real.log (((1 - lam) / lam) * c x i (x₀ i)) +
          (Real.log ((1 - lam) / lam) - 1)) := by
    rw [show S = maskedSet x ×ˢ Finset.univ from rfl, Finset.sum_product]
    have hcongr : ∑ i ∈ maskedSet x, ∑ a : A,
        absorbingDSERate σ t x (f (i, a)) *
          (scoreFromPredictor lam c x (f (i, a)) -
            ((absorbingSeqKernel lam h0.le h1.le x₀ (f (i, a))).toReal /
              (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal) *
              Real.log (scoreFromPredictor lam c x (f (i, a))) +
            klPotential ((absorbingSeqKernel lam h0.le h1.le x₀ (f (i, a))).toReal /
              (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal)) =
        ∑ i ∈ maskedSet x, σ t * ((1 - lam) / lam) *
          (1 - Real.log (((1 - lam) / lam) * c x i (x₀ i)) +
            (Real.log ((1 - lam) / lam) - 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_congr rfl fun a _ ↦ hterm i hi a, ← Finset.mul_sum]
      congr 1
      have hterm_add : ∀ a : A,
          c x i a - (if a = x₀ i then 1 else 0) * Real.log (((1 - lam) / lam) * c x i a) +
            (if a = x₀ i then Real.log ((1 - lam) / lam) - 1 else 0) =
          c x i a + ((if a = x₀ i then Real.log ((1 - lam) / lam) - 1 else 0) -
            (if a = x₀ i then 1 else 0) * Real.log (((1 - lam) / lam) * c x i a)) :=
        fun _ ↦ by ring
      simp_rw [hterm_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1 i hi]
      have h1_sum : (∑ a : A, (if a = x₀ i then (1 : ℝ) else 0) *
          Real.log (((1 - lam) / lam) * c x i a)) =
          Real.log (((1 - lam) / lam) * c x i (x₀ i)) := by
        rw [Finset.sum_eq_single (x₀ i)]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      have h2_sum : (∑ a : A, if a = x₀ i then Real.log ((1 - lam) / lam) - 1 else 0) =
          Real.log ((1 - lam) / lam) - 1 := by
        rw [Finset.sum_eq_single (x₀ i)]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [h1_sum, h2_sum]
      ring
    rw [hcongr, ← Finset.mul_sum]
  rw [hsum_step]
  congr 1
  unfold pointwiseDCE
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcoeff_pos : 0 < (1 - lam) / lam := div_pos (sub_pos.mpr h1) h0
  have hci_pos : 0 < c x i (x₀ i) := hc i hi (x₀ i)
  rw [Real.log_mul hcoeff_pos.ne' hci_pos.ne', one_div, Real.log_inv]
  ring

/-- Polynomial decomposition of `(1 / λ) 𝔼_{p_{λ|0}}[ℓ_DCE(x₀, x_λ, c)]` over proper unmasked
subsets `I ⊂ Finset.univ`, cancelling the apparent `1 / λ` singularity at `λ = 0`. -/
theorem totalDCEProb_integrand_eq_poly {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) :
    ∀ lam : ℝ, lam ≠ 0 →
      (1 / lam) * ∑ x : Fin L → Option A, absorbingSeqProb lam x₀ x * pointwiseDCE x₀ x c =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
        (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) *
          pointwiseDCE x₀ (maskOnSet x₀ I) c := by
  intro lam hlam
  let S : Finset (Fin L → Option A) :=
    (Finset.univ : Finset (Finset (Fin L))).image (maskOnSet x₀)
  have hsupp : ∀ x : Fin L → Option A, x ∉ S →
      absorbingSeqProb lam x₀ x * pointwiseDCE x₀ x c = 0 := by
    intro x hx
    have heq : absorbingSeqProb lam x₀ x = 0 := by
      apply absorbingSeqProb_eq_zero_of_ne
      intro heq
      apply hx
      rw [heq]
      exact Finset.mem_image_of_mem (maskOnSet x₀) (Finset.mem_univ (unmaskedSet x))
    rw [heq, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hsupp x hx,
    Finset.sum_image (fun I _ J _ h ↦ maskOnSet_inj x₀ h)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
  have hfull : absorbingSeqProb lam x₀ (maskOnSet x₀ Finset.univ) *
      pointwiseDCE x₀ (maskOnSet x₀ Finset.univ) c = 0 := by
    have hmask_empty : maskedSet (maskOnSet x₀ Finset.univ) = ∅ := by
      rw [maskedSet_maskOnSet, Finset.sdiff_self]
    simp [pointwiseDCE, hmask_empty]
  rw [hfull, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [absorbingSeqProb_maskOnSet]
  have hne : I ≠ Finset.univ := (Finset.mem_erase.mp hI).1
  have hlt : I.card < L := by
    have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hsub
  have hexp : L - I.card = (L - I.card - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)).symm
  rw [hexp, pow_succ]
  have hcancel : (1 / lam) * (lam ^ (L - I.card - 1) * lam * (1 - lam) ^ I.card *
      pointwiseDCE x₀ (maskOnSet x₀ I) c) =
      lam ^ (L - I.card - 1) * (1 - lam) ^ I.card * pointwiseDCE x₀ (maskOnSet x₀ I) c := by
    field_simp
  have hnat : L - I.card - 1 + 1 - 1 = L - I.card - 1 := Nat.add_sub_cancel _ 1
  rw [hcancel, hnat]

private noncomputable def dcePoly {A : Type*} {L : ℕ}
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) (lam : ℝ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
    (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) *
      pointwiseDCE x₀ (maskOnSet x₀ I) c

private lemma continuous_dcePoly {A : Type*} {L : ℕ}
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) :
    Continuous (dcePoly x₀ c) := by
  refine continuous_finsetSum _ fun I _ ↦ ?_
  exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const

/-- For `Λ ∈ [0, 1]`, the integrand of `totalDCE Λ x₀ c` is `IntervalIntegrable` on `0..Λ`
(since its apparent `1 / λ` singularity cancels to a polynomial in `λ`). -/
theorem intervalIntegrable_totalDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ) :
    IntervalIntegrable (fun lam : ℝ ↦
      if h : 0 ≤ lam ∧ lam ≤ 1 then
        (1 / lam) * ∑ x : Fin L → Option A,
          (absorbingSeqKernel lam h.1 h.2 x₀ x).toReal * pointwiseDCE x₀ x c
      else 0) volume 0 Λ := by
  refine ((continuous_dcePoly x₀ c).intervalIntegrable 0 Λ).congr_ae ?_
  have hne0 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 0 := mem_ae_iff.mpr (by simp)
  change ∀ᵐ lam ∂volume.restrict (Set.uIoc 0 Λ), dcePoly x₀ c lam = _
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hne0] with lam hlam hmem
  rw [Set.uIoc_of_le hΛ0] at hmem
  have h01 : 0 ≤ lam ∧ lam ≤ 1 := ⟨hmem.1.le, hmem.2.trans hΛ1⟩
  split_ifs
  simp_rw [absorbingSeqKernel_apply]
  exact (totalDCEProb_integrand_eq_poly x₀ c lam hlam).symm

/-- **Forward Kolmogorov ODE for the Absorbing Sequence Kernel**:
under `λ(t) = 1 - exp(-σ̄(t))` with `dσ̄/dt = σ(t)`, the closed-form probability trajectory
`τ ↦ absorbingSeqProb (1 - exp(-σ̄(τ))) x₀ x` satisfies
`d/dt p_{λ(t)|0}(x | x₀) = ∑_y absorbingForwardRate σ t x y * p_{λ(t)|0}(y | x₀)`. -/
theorem hasDerivAt_absorbingSeqProb {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ σbar : ℝ → ℝ) (t : ℝ) (hσbar_deriv : HasDerivAt σbar (σ t) t)
    (x₀ : Fin L → A) (x : Fin L → Option A) :
    HasDerivAt (fun τ ↦ absorbingSeqProb (1 - Real.exp (-σbar τ)) x₀ x)
      (∑ y : Fin L → Option A,
        absorbingForwardRate σ t x y * absorbingSeqProb (1 - Real.exp (-σbar t)) x₀ y) t := by
  let lamFn : ℝ → ℝ := fun τ ↦ 1 - Real.exp (-σbar τ)
  let lam : ℝ := lamFn t
  have hlam_deriv : HasDerivAt lamFn (σ t * (1 - lam)) t := by
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hσbar_deriv.neg.exp
    convert hsub using 1
    simp only [lam, lamFn, Pi.neg_apply]
    ring
  by_cases hmatch : matchesUnmasked x x₀
  · let m := (maskedSet x).card
    let u := (unmaskedSet x).card
    have hfun : (fun τ ↦ absorbingSeqProb (lamFn τ) x₀ x) =
        fun τ ↦ (lamFn τ) ^ m * (1 - lamFn τ) ^ u := by
      ext τ
      simp [absorbingSeqProb_def, hmatch, m, u]
    rw [hfun]
    have hpow_m : HasDerivAt (fun τ ↦ (lamFn τ) ^ m)
        ((m : ℝ) * lam ^ (m - 1) * (σ t * (1 - lam))) t := by
      simpa [Function.comp_def, lam] using (hasDerivAt_pow m lam).comp t hlam_deriv
    have h1sub_deriv : HasDerivAt (fun τ ↦ 1 - lamFn τ) (- (σ t * (1 - lam))) t := by
      simpa using hlam_deriv.const_sub 1
    have hpow_u : HasDerivAt (fun τ ↦ (1 - lamFn τ) ^ u)
        ((u : ℝ) * (1 - lam) ^ (u - 1) * (- (σ t * (1 - lam)))) t := by
      simpa [Function.comp_def, lam] using (hasDerivAt_pow u (1 - lam)).comp t h1sub_deriv
    have hprod := hpow_m.mul hpow_u
    convert hprod using 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    have hdiag : absorbingForwardRate σ t x x * absorbingSeqProb lam x₀ x =
        - (σ t) * (u : ℝ) * (lam ^ m * (1 - lam) ^ u) := by
      rw [absorbingForwardRate_diag, absorbingSeqProb_def,
        ite_eq_left_iff.mpr (fun h ↦ (h hmatch).elim)]
    let g : Fin L → (Fin L → Option A) := fun i ↦ Function.update x i (some (x₀ i))
    have hg_inj : Set.InjOn g (maskedSet x) := by
      intro i hi j hj hij
      by_contra hne
      have hv := congrFun hij j
      have hxj : x j = none := mem_maskedSet.mp hj
      simp [g, Function.update_of_ne (Ne.symm hne), Function.update_self, hxj] at hv
    have hg_sub : (maskedSet x).image g ⊆ Finset.univ.erase x := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun hgx ↦ ?_, Finset.mem_univ _⟩
      have hv := congrFun hgx i
      simp [g, Function.update_self, mem_maskedSet.mp hi] at hv
    have hoff_zero : ∀ y ∈ Finset.univ.erase x, y ∉ (maskedSet x).image g →
        absorbingForwardRate σ t x y * absorbingSeqProb lam x₀ y = 0 := by
      intro y hy hnot
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      rw [← absorbingDSERate_eq_absorbingForwardRate σ t hyx]
      by_cases hex : ∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a)
      · rcases hex with ⟨i, a, hxi, rfl⟩
        have hne_a : a ≠ x₀ i := fun ha ↦ by
          subst ha
          exact hnot (Finset.mem_image_of_mem g (mem_maskedSet.mpr hxi))
        have hnot_match : ¬ matchesUnmasked (Function.update x i (some a)) x₀ := fun hm ↦
          hne_a (matchesUnmasked_apply_eq hm (by simp)).symm
        simp [absorbingSeqProb_def, hnot_match]
      · rw [absorbingDSERate_eq_zero_of_not_update σ t x y hyx hex, zero_mul]
    have hoff : ∑ y ∈ Finset.univ.erase x,
        absorbingForwardRate σ t x y * absorbingSeqProb lam x₀ y =
        (m : ℝ) * (σ t * (lam ^ (m - 1) * (1 - lam) ^ (u + 1))) := by
      rw [← Finset.sum_subset hg_sub hoff_zero,
        Finset.sum_image (fun i hi j hj h ↦ hg_inj hi hj h)]
      have hpt : ∀ i ∈ maskedSet x,
          absorbingForwardRate σ t x (g i) * absorbingSeqProb lam x₀ (g i) =
          σ t * (lam ^ (m - 1) * (1 - lam) ^ (u + 1)) := by
        intro i hi
        have hxi : x i = none := mem_maskedSet.mp hi
        have hne_gx : g i ≠ x := fun hgx ↦ by
          have hv := congrFun hgx i
          simp [g, Function.update_self, hxi] at hv
        rw [← absorbingDSERate_eq_absorbingForwardRate σ t hne_gx,
          absorbingDSERate_update σ t x i hxi (x₀ i)]
        have hm_gi : matchesUnmasked (g i) x₀ :=
          (matchesUnmasked_eq_of_update x i hxi (x₀ i) x₀).mpr ⟨hmatch, rfl⟩
        have hcard_m : (maskedSet (g i)).card = m - 1 := by
          simp [g, maskedSet_update_some, Finset.card_erase_of_mem hi, m]
        have hcard_u : (unmaskedSet (g i)).card = u + 1 := by
          have hnot_u : i ∉ unmaskedSet x := by simp [hxi]
          simp [g, unmaskedSet_update_some, Finset.card_insert_of_notMem hnot_u, u]
        simp [absorbingSeqProb_def, hm_gi, hcard_m, hcard_u]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hdiag, hoff]
    have hu_pow : (u : ℝ) * (1 - lam) ^ (u - 1) * (1 - lam) = (u : ℝ) * (1 - lam) ^ u := by
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · rw [hu0]; simp
      · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hupos]
    have hpow_succ : (1 - lam) ^ (u + 1) = (1 - lam) * (1 - lam) ^ u := pow_succ' (1 - lam) u
    change -(σ t) * (u : ℝ) * (lam ^ m * (1 - lam) ^ u) +
        (m : ℝ) * (σ t * (lam ^ (m - 1) * (1 - lam) ^ (u + 1))) =
      (m : ℝ) * lam ^ (m - 1) * (σ t * (1 - lam)) * (1 - lam) ^ u +
        lam ^ m * ((u : ℝ) * (1 - lam) ^ (u - 1) * -(σ t * (1 - lam)))
    have hrw : lam ^ m * ((u : ℝ) * (1 - lam) ^ (u - 1) * -(σ t * (1 - lam))) =
        - (σ t) * lam ^ m * ((u : ℝ) * (1 - lam) ^ (u - 1) * (1 - lam)) := by ring
    rw [hpow_succ, hrw, hu_pow]
    ring
  · have hfun0 : (fun τ ↦ absorbingSeqProb (lamFn τ) x₀ x) = fun _ ↦ 0 := by
      ext τ; simp [absorbingSeqProb_def, hmatch]
    have hrhs0 : ∑ y : Fin L → Option A,
        absorbingForwardRate σ t x y * absorbingSeqProb lam x₀ y = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hyx : y = x
      · subst hyx
        simp [absorbingSeqProb_def, hmatch]
      · by_cases hmy : matchesUnmasked y x₀
        · have hnot_up :
              ¬ ∃ (i : Fin L) (a : A), x i = none ∧ y = Function.update x i (some a) := by
            rintro ⟨i, a, hxi, rfl⟩
            exact hmatch ((matchesUnmasked_eq_of_update x i hxi a x₀).mp hmy).1
          rw [← absorbingDSERate_eq_absorbingForwardRate σ t hyx,
            absorbingDSERate_eq_zero_of_not_update σ t x y hyx hnot_up, zero_mul]
        · simp [absorbingSeqProb_def, hmy]
    rw [hfun0, hrhs0]
    exact hasDerivAt_const t 0

/-- **Training Loss Equivalence**:
Under `λ(t) = 1 - exp(-σ̄(t))`, where `dλ/dt = σ(t) * (1 - λ(t))`, with `Λ = λ(T)`,
`∫₀^T 𝔼_{p_{λ(t)|0}(x_t|x₀)}[ℓ_DSE(x₀, x_t, t, s_t)] dt = ℒ_DCE^Λ(x₀)`. -/
theorem totalDSE_eq_totalDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ σbar : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hσbar0 : σbar 0 = 0)
    (hσbar_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt σbar (σ t) t)
    (hσ_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < σbar t ∨ t = 0)
    (hσ_cont : ContinuousOn σ (Set.Icc (0 : ℝ) T))
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ)
    (hc : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∀ a : A, 0 < c x i a)
    (hsum1 : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∑ a : A, c x i a = 1) :
    (∫ t in (0 : ℝ)..T,
      let lam := 1 - Real.exp (-σbar t)
      if h : 0 ≤ lam ∧ lam ≤ 1 then
        ∑ x : Fin L → Option A,
          (absorbingSeqKernel lam h.1 h.2 x₀ x).toReal *
            pointwiseAbsorbingDSE σ lam h.1 h.2 x₀ x t (scoreFromPredictor lam c)
      else 0) =
    totalDCE (1 - Real.exp (-σbar T)) x₀ c := by
  let lamFn : ℝ → ℝ := fun t ↦ 1 - Real.exp (-σbar t)
  have hlam_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt lamFn (σ t * (1 - lamFn t)) t := by
    intro t ht
    have hneg : HasDerivAt (fun τ ↦ -σbar τ) (-σ t) t := (hσbar_deriv t ht).neg
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-σbar τ)) (Real.exp (-σbar t) * -σ t) t := hneg.exp
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
    convert hsub using 1
    simp only [lamFn]
    ring
  have hlam_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ lamFn t := by
    intro t ht
    simp only [lamFn, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    rcases hσ_pos t ht with hpos | rfl
    · exact hpos.le
    · rw [hσbar0]
  have hlam_lt_one : ∀ t ∈ Set.Icc (0 : ℝ) T, lamFn t < 1 := by
    intro t _
    simp [lamFn, Real.exp_pos]
  have hlam0 : lamFn 0 = 0 := by simp [lamFn, hσbar0]
  have hlam_cont : ContinuousOn (fun t ↦ σ t * (1 - lamFn t)) (Set.uIcc (0 : ℝ) T) := by
    rw [Set.uIcc_of_le hT]
    refine hσ_cont.mul (continuousOn_const.sub (continuousOn_const.sub ?_))
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.neg fun t ht ↦ ?_
    exact (hσbar_deriv t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  let P : ℝ → ℝ := dcePoly x₀ c
  have hP_cont : Continuous P := continuous_dcePoly x₀ c
  have hsubst := intervalIntegral.integral_comp_mul_deriv hlam_deriv hlam_cont hP_cont
  have hne0_ae : ∀ᵐ (z : ℝ) ∂volume, z ≠ 0 :=
    mem_ae_iff.mpr (by simp)
  have hP_lhs : (∫ t in (0 : ℝ)..T, (P ∘ lamFn) t * (σ t * (1 - lamFn t))) =
      ∫ t in (0 : ℝ)..T,
        let lam := 1 - Real.exp (-σbar t)
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          ∑ x : Fin L → Option A,
            (absorbingSeqKernel lam h.1 h.2 x₀ x).toReal *
              pointwiseAbsorbingDSE σ lam h.1 h.2 x₀ x t (scoreFromPredictor lam c)
        else 0 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne0_ae] with t ht hmem
    rw [Set.uIoc_of_le hT] at hmem
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2⟩
    have hlam_pos : 0 < lamFn t := by
      simp only [lamFn, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
      rcases hσ_pos t ht_icc with hpos | rfl
      · exact hpos
      · exact False.elim (ht rfl)
    have hlam_lt : lamFn t < 1 := hlam_lt_one t ht_icc
    have h01 : 0 ≤ lamFn t ∧ lamFn t ≤ 1 := ⟨hlam_pos.le, hlam_lt.le⟩
    dsimp only [Function.comp_def]
    change P (lamFn t) * (σ t * (1 - lamFn t)) =
      if h : 0 ≤ lamFn t ∧ lamFn t ≤ 1 then
        ∑ x : Fin L → Option A,
          (absorbingSeqKernel (lamFn t) h.1 h.2 x₀ x).toReal *
            pointwiseAbsorbingDSE σ (lamFn t) h.1 h.2 x₀ x t (scoreFromPredictor (lamFn t) c)
      else 0
    split_ifs
    have hsum_dse : ∑ x : Fin L → Option A,
        (absorbingSeqKernel (lamFn t) h01.1 h01.2 x₀ x).toReal *
          pointwiseAbsorbingDSE σ (lamFn t) h01.1 h01.2 x₀ x t (scoreFromPredictor (lamFn t) c) =
        ∑ x : Fin L → Option A,
          (absorbingSeqKernel (lamFn t) h01.1 h01.2 x₀ x).toReal *
            (σ t * ((1 - lamFn t) / lamFn t) * pointwiseDCE x₀ x c) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hmatch : matchesUnmasked x x₀
      · rw [pointwiseDSE_eq_pointwiseDCE σ hlam_pos hlam_lt x₀ x t hmatch c
          (hc x) (hsum1 x)]
      · rw [absorbingSeqKernel_eq_zero_of_not_matches h01.1 h01.2 hmatch, zero_mul, zero_mul]
    rw [hsum_dse]
    have hfactor : (∑ x : Fin L → Option A,
        (absorbingSeqKernel (lamFn t) h01.1 h01.2 x₀ x).toReal *
          (σ t * ((1 - lamFn t) / lamFn t) * pointwiseDCE x₀ x c)) =
        ((1 / lamFn t) * ∑ x : Fin L → Option A,
          absorbingSeqProb (lamFn t) x₀ x * pointwiseDCE x₀ x c) *
          (σ t * (1 - lamFn t)) := by
      simp_rw [absorbingSeqKernel_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hlam_ne : lamFn t ≠ 0 := hlam_pos.ne'
      ring
    rw [hfactor, totalDCEProb_integrand_eq_poly x₀ c (lamFn t) hlam_pos.ne']
    rfl
  have hP_rhs : (∫ lam in lamFn 0..lamFn T, P lam) =
      totalDCE (1 - Real.exp (-σbar T)) x₀ c := by
    rw [hlam0, totalDCE_eq_totalDCEProb (hlam_nonneg T ⟨hT, le_rfl⟩)
      (hlam_lt_one T ⟨hT, le_rfl⟩).le]
    unfold totalDCEProb
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne0_ae] with lam hlam _
    exact (totalDCEProb_integrand_eq_poly x₀ c lam hlam).symm
  rw [← hP_lhs, hsubst, hP_rhs]

/-- **Asymptotic DSE–DCE Equivalence**:
if `σ̄(T) → +∞` as `T → ∞`, so that `Λ(T) = 1 - exp(-σ̄(T)) → 1`, then
`ℒ_DSE^T(x₀) → ℒ_DCE^1(x₀)`. -/
theorem totalDSE_tendsto_totalDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (σ σbar : ℝ → ℝ)
    (hσbar0 : σbar 0 = 0)
    (hσbar_deriv : ∀ t ≥ 0, HasDerivAt σbar (σ t) t)
    (hσ_pos : ∀ t ≥ 0, 0 < σbar t ∨ t = 0)
    (hσ_cont : ContinuousOn σ (Set.Ici 0))
    (hlim : Tendsto σbar atTop atTop)
    (x₀ : Fin L → A) (c : (Fin L → Option A) → Fin L → A → ℝ)
    (hc : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∀ a : A, 0 < c x i a)
    (hsum1 : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∑ a : A, c x i a = 1) :
    Tendsto (fun T : ℝ ↦
      ∫ t in (0 : ℝ)..T,
        let lam := 1 - Real.exp (-σbar t)
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          ∑ x : Fin L → Option A,
            (absorbingSeqKernel lam h.1 h.2 x₀ x).toReal *
              pointwiseAbsorbingDSE σ lam h.1 h.2 x₀ x t (scoreFromPredictor lam c)
        else 0) atTop (𝓝 (totalDCE 1 x₀ c)) := by
  let P : ℝ → ℝ := dcePoly x₀ c
  have hP_cont : Continuous P := continuous_dcePoly x₀ c
  have hint_cont : Continuous (fun Λ : ℝ ↦ ∫ lam in (0 : ℝ)..Λ, P lam) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hP_cont.intervalIntegrable a b) 0
  have hlam_tendsto : Tendsto (fun T : ℝ ↦ 1 - Real.exp (-σbar T)) atTop (𝓝 1) := by
    have hexp_tendsto : Tendsto (fun T : ℝ ↦ Real.exp (-σbar T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlim)
    simpa using tendsto_const_nhds.sub hexp_tendsto
  have hne0_ae : ∀ᵐ (z : ℝ) ∂volume, z ≠ 0 :=
    mem_ae_iff.mpr (by simp)
  have hP_tendsto : Tendsto (fun Λ : ℝ ↦ totalDCE Λ x₀ c) (𝓝[Set.Icc 0 1] 1)
      (𝓝 (totalDCE 1 x₀ c)) := by
    have hcongr_icc : ∀ Λ ∈ Set.Icc (0 : ℝ) 1,
        totalDCE Λ x₀ c = ∫ lam in (0 : ℝ)..Λ, P lam := by
      intro Λ hΛ
      rw [totalDCE_eq_totalDCEProb hΛ.1 hΛ.2]
      unfold totalDCEProb
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne0_ae] with lam hlam _
      exact totalDCEProb_integrand_eq_poly x₀ c lam hlam
    have hcont_at : ContinuousAt (fun Λ : ℝ ↦ ∫ lam in (0 : ℝ)..Λ, P lam) 1 :=
      hint_cont.continuousAt
    rw [hcongr_icc 1 ⟨zero_le_one, le_rfl⟩]
    exact hcont_at.continuousWithinAt.tendsto.congr'
      (eventually_nhdsWithin_of_forall fun Λ hΛ ↦ (hcongr_icc Λ hΛ).symm)
  have hlam_in : ∀ᶠ T in atTop, 1 - Real.exp (-σbar T) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    refine ⟨?_, ?_⟩
    · simp only [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
      rcases hσ_pos T hT with hpos | rfl
      · exact hpos.le
      · rw [hσbar0]
    · simp [(Real.exp_pos _).le]
  have hcomp := hP_tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_tendsto hlam_in)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  refine (totalDSE_eq_totalDCE σ σbar T hT hσbar0 ?_ ?_ ?_ x₀ c hc hsum1).symm
  · intro t ht
    rw [Set.uIcc_of_le hT] at ht
    exact hσbar_deriv t ht.1
  · intro t ht
    exact hσ_pos t ht.1
  · exact hσ_cont.mono (fun t ht ↦ ht.1)

end DCELossAndEquivalence

end Papers.arxiv_2510_24088

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnupriya Anupindi, Peter Kritzer,
   "Reduced digital nets", arXiv:2501.13659, https://arxiv.org/abs/2501.13659. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13659.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Column-Row Reduced Digital Nets and Asymmetric Reductions

This module formalizes the positive bounds in Section 3 of Anupindi and Kritzer,
*Reduced digital nets* (`arXiv:2501.13659v1`):
- Lemma 1, first claim: for generating matrices `C_j^{(m)}` derived
  from a digital `(t, s)`-sequence over `ZMod b` (`[Fact b.Prime]`, `m ≥ t`) and reduction indices
  `0 = w_0 ≤ … ≤ w_{s-1}`, the symmetric column-row-reduced matrices satisfy
  `max(0, m - w_{s-1} - t) ≤ ρ_m(C̃) ≤ max(0, m - w_{s-1})` and minimal quality parameter
  `t̃ ≤ min(m, w_{s-1} + t)`;
- Remark 4 (Section 3): generalization to asymmetric row reduction indices
  `0 = w^r_0 ≤ … ≤ w^r_{s-1}` and column reduction indices `0 = w^c_0 ≤ … ≤ w^c_{s-1}`, proving
  `max(0, m - max(w^c_{s-1} + t, w^r_{s-1})) ≤ ρ_m(C̃) ≤ max(0, m - max(w^c_{s-1}, w^r_{s-1}))`
  and `t̃ ≤ min(m, max(w^c_{s-1} + t, w^r_{s-1}))`.

See `Papers.arxiv_2501_13659.StrictNetCounterexample` for the counterexample and sharp repair
for Lemma 1's strict-net claim (`\eqref{AKeq:claim_rho_CT_strict}`).

## Main declarations

- `Papers.arxiv_2501_13659.linearIndepParam_colRowReduceMatrices_bounds`,
  `Papers.arxiv_2501_13659.minQualityParam_colRowReduceMatrices_le`:
  Lemma 1.
- `Papers.arxiv_2501_13659.linearIndepParam_asymmetricColRowReduceMatrices_bounds`,
  `Papers.arxiv_2501_13659.minQualityParam_asymmetricColRowReduceMatrices_le`:
  Remark 4 for asymmetric column-row reductions.

## Source correspondence

- `Row_red_250123_arXiv.tex`:
  Section 3, `\eqref{AKeq:def_Ci_cr_red}`, Lemma 1 (`\eqref{AKeq:claim_rho_CT}`), and Remark 4.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_13659

/-! ### 1. Lemma 1 (`\eqref{AKeq:claim_rho_CT}`): Symmetric column-row reduced digital nets -/

private def truncColsLin {R : Type*} [Semiring R] (m m' : ℕ) (hm : m' ≤ m) :
    (Fin m → R) →ₗ[R] (Fin m' → R) where
  toFun v i := v ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Lemma 1 (`\label{AKeq:claim_rho_CT}`, linear independence bounds): for `m × m` leading
submatrices of a digital `(t, s)`-sequence over `ZMod b` (`[Fact b.Prime]`, `m ≥ t`) and
reduction indices `0 = w_0 ≤ … ≤ w_{s-1}`, the symmetric column-row-reduced matrices satisfy
`max(0, m - w_{s-1} - t) ≤ ρ_m(C̃) ≤ max(0, m - w_{s-1})`. -/
theorem linearIndepParam_colRowReduceMatrices_bounds {b t m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → ℕ → ℕ → ZMod b} (hC : QMC.IsDigitalTSSequence b t s C) (_hm : t ≤ m)
    (w : Fin s → ℕ) (hw : IsReductionIndices w) :
    let wLast : Fin s := ⟨s - 1, Nat.sub_lt hC.2.one_le_dim Nat.one_pos⟩
    let Cm : Fin s → Matrix (Fin m) (Fin m) (ZMod b) := fun j ↦ QMC.subMatrix (C j) m
    max 0 (m - w wLast - t) ≤ QMC.linearIndepParam (colRowReduceMatrices w Cm) ∧
      QMC.linearIndepParam (colRowReduceMatrices w Cm) ≤ max 0 (m - w wLast) := by
  intro wLast Cm
  rw [isReductionIndices_iff] at hw
  have hs : 1 ≤ s := hC.2.one_le_dim
  by_cases hwm : m ≤ w wLast
  · have hzero : colRowReduceMatrices w Cm wLast = 0 := by
      rw [colRowReduceMatrices_apply]
      exact colRowReduceMatrix_eq_zero hwm (Cm wLast)
    have hrho0 : QMC.linearIndepParam (colRowReduceMatrices w Cm) = 0 := by
      by_contra hne
      have hd1 : 1 ≤ QMC.linearIndepParam (colRowReduceMatrices w Cm) := by omega
      have hlin := (QMC.isLinearIndepRows_iff_le_linearIndepParam hs
        (colRowReduceMatrices w Cm) 1).2 hd1
      let dv : Fin s → ℕ := Pi.single wLast 1
      have hsum : ∑ j : Fin s, dv j = 1 := by simp [dv]
      obtain ⟨_, hli⟩ := hlin dv hsum
      have h0 := hli.ne_zero ⟨wLast, ⟨0, by simp [dv]⟩⟩
      apply h0
      ext r
      rw [hzero]
      simp
    have h0_left : m - w wLast - t = 0 := by omega
    rw [hrho0, h0_left]
    simp only [Nat.zero_max, Nat.zero_le, and_self]
  · have hw_lt : w wLast < m := by omega
    have hlow : max 0 (m - w wLast - t) ≤ QMC.linearIndepParam (colRowReduceMatrices w Cm) := by
      simp only [Nat.zero_max]
      by_cases hmt : m - w wLast ≤ t
      · have h0 : m - w wLast - t = 0 := by omega
        rw [h0]
        exact Nat.zero_le _
      · let m' := m - w wLast
        have hm't : t ≤ m' := by omega
        have hm'_le : m' ≤ m := Nat.sub_le m _
        have hseq := QMC.le_linearIndepParam_subMatrix_of_isDigitalTSSequence hm't hC
        have hlin' : QMC.IsLinearIndepRows (fun j ↦ QMC.subMatrix (C j) m') (m' - t) :=
          (QMC.isLinearIndepRows_iff_le_linearIndepParam hs _ (m' - t)).2 hseq
        rw [← QMC.isLinearIndepRows_iff_le_linearIndepParam hs]
        intro dv hdv
        obtain ⟨hdv_m', hli'⟩ := hlin' dv hdv
        have hdv_m : ∀ j, dv j ≤ m := fun j ↦ (hdv_m' j).trans hm'_le
        refine ⟨hdv_m, ?_⟩
        have hcomp :
            (fun (p : (j : Fin s) × Fin (dv j)) (r : Fin m') ↦
              QMC.subMatrix (C p.1) m' ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m' p.1)⟩ r) =
            (truncColsLin m m' hm'_le) ∘
              (fun (p : (j : Fin s) × Fin (dv j)) (r : Fin m) ↦
                colRowReduceMatrices w Cm p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m p.1)⟩ r) := by
          ext p r
          have hdv_p : dv p.1 ≤ m - w wLast := hdv_m' p.1
          have hwj : w p.1 ≤ w wLast := hw.2 (by simp [wLast, Fin.le_def]; omega)
          have hmin : min m (w p.1) = w p.1 := Nat.min_eq_right (by omega)
          have hi_lt : p.2.1 < m - min m (w p.1) := by have := p.2.2; omega
          have hr_lt : r.1 < m - min m (w p.1) := by have := r.2; dsimp only [m'] at *; omega
          simp [truncColsLin, colRowReduceMatrices_apply, colRowReduceMatrix_apply,
            Cm, QMC.subMatrix_apply, hi_lt, hr_lt]
        rw [hcomp] at hli'
        exact hli'.of_comp
    have hhigh : QMC.linearIndepParam (colRowReduceMatrices w Cm) ≤ max 0 (m - w wLast) := by
      simp only [Nat.zero_max]
      by_contra hgt
      let d := QMC.linearIndepParam (colRowReduceMatrices w Cm)
      have hlin := (QMC.isLinearIndepRows_iff_le_linearIndepParam hs
        (colRowReduceMatrices w Cm) d).2 le_rfl
      let dv : Fin s → ℕ := Pi.single wLast d
      have hsum : ∑ j : Fin s, dv j = d := by simp [dv]
      obtain ⟨_, hli⟩ := hlin dv hsum
      have hi_lt : m - w wLast < dv wLast := by simp only [dv, Pi.single_eq_same]; omega
      have h0 := hli.ne_zero ⟨wLast, ⟨m - w wLast, hi_lt⟩⟩
      apply h0
      ext r
      have hmin : min m (w wLast) = w wLast := Nat.min_eq_right hw_lt.le
      simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, hmin]
    exact ⟨hlow, hhigh⟩

/-- Lemma 1 (`\label{AKeq:claim_rho_CT}`, minimal quality parameter bound): the minimal quality
parameter `t̃` of the symmetric column-row-reduced net satisfies `t̃ ≤ min(m, w_{s-1} + t)`. -/
theorem minQualityParam_colRowReduceMatrices_le {b t m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → ℕ → ℕ → ZMod b} (hC : QMC.IsDigitalTSSequence b t s C) (hm : t ≤ m)
    (w : Fin s → ℕ) (hw : IsReductionIndices w) :
    let wLast : Fin s := ⟨s - 1, Nat.sub_lt hC.2.one_le_dim Nat.one_pos⟩
    let Cm : Fin s → Matrix (Fin m) (Fin m) (ZMod b) := fun j ↦ QMC.subMatrix (C j) m
    QMC.minQualityParam b m s (QMC.digitalNetPoint b m s (colRowReduceMatrices w Cm)) ≤
      min m (w wLast + t) := by
  intro wLast Cm
  rw [QMC.minQualityParam_digitalNetPoint hC.2.one_le_dim]
  have hlow := (linearIndepParam_colRowReduceMatrices_bounds hC hm w hw).1
  dsimp only [wLast, Cm] at hlow ⊢
  simp only [Nat.zero_max] at hlow
  omega

/-! ### 2. Remark 4: Asymmetric column-row reduced digital nets -/

/-- Remark 4 (Section 3, linear independence bounds): for `m × m` leading submatrices of a digital
`(t, s)`-sequence over `ZMod b` (`[Fact b.Prime]`, `m ≥ t`), row reduction indices `wr`, and
column reduction indices `wc`, the asymmetric column-row-reduced matrices satisfy
`max(0, m - max(wc_{s-1} + t, wr_{s-1})) ≤ ρ_m(C̃) ≤ max(0, m - max(wc_{s-1}, wr_{s-1}))`. -/
theorem linearIndepParam_asymmetricColRowReduceMatrices_bounds {b t m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → ℕ → ℕ → ZMod b} (hC : QMC.IsDigitalTSSequence b t s C) (_hm : t ≤ m)
    (wr wc : Fin s → ℕ) (hwr : IsReductionIndices wr) (hwc : IsReductionIndices wc) :
    let wLast : Fin s := ⟨s - 1, Nat.sub_lt hC.2.one_le_dim Nat.one_pos⟩
    let Cm : Fin s → Matrix (Fin m) (Fin m) (ZMod b) := fun j ↦ QMC.subMatrix (C j) m
    max 0 (m - max (wc wLast + t) (wr wLast)) ≤
        QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm) ∧
      QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm) ≤
        max 0 (m - max (wc wLast) (wr wLast)) := by
  intro wLast Cm
  rw [isReductionIndices_iff] at hwr hwc
  have hs : 1 ≤ s := hC.2.one_le_dim
  by_cases hwm : m ≤ max (wc wLast) (wr wLast)
  · have hzero : asymmetricColRowReduceMatrices wr wc Cm wLast = 0 := by
      ext i r
      simp only [asymmetricColRowReduceMatrices_apply, asymmetricColRowReduceMatrix_apply,
        Matrix.zero_apply, ite_eq_right_iff, and_imp]
      intro hi hr
      omega
    have hrho0 : QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm) = 0 := by
      by_contra hne
      have hd1 : 1 ≤ QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm) := by omega
      have hlin := (QMC.isLinearIndepRows_iff_le_linearIndepParam hs
        (asymmetricColRowReduceMatrices wr wc Cm) 1).2 hd1
      let dv : Fin s → ℕ := Pi.single wLast 1
      have hsum : ∑ j : Fin s, dv j = 1 := by simp [dv]
      obtain ⟨_, hli⟩ := hlin dv hsum
      have h0 := hli.ne_zero ⟨wLast, ⟨0, by simp [dv]⟩⟩
      apply h0
      ext r
      rw [hzero]
      simp
    have h0_left : m - max (wc wLast + t) (wr wLast) = 0 := by omega
    rw [hrho0, h0_left]
    simp only [Nat.zero_max, Nat.zero_le, and_self]
  · have hw_lt : max (wc wLast) (wr wLast) < m := by omega
    have hlow : max 0 (m - max (wc wLast + t) (wr wLast)) ≤
        QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm) := by
      simp only [Nat.zero_max]
      by_cases hmt : m ≤ wc wLast + t
      · have h0 : m - max (wc wLast + t) (wr wLast) = 0 := by omega
        rw [h0]
        exact Nat.zero_le _
      · let m' := m - wc wLast
        have hm't : t ≤ m' := by omega
        have hm'_le : m' ≤ m := Nat.sub_le m _
        have hseq := QMC.le_linearIndepParam_subMatrix_of_isDigitalTSSequence hm't hC
        let d := m - max (wc wLast + t) (wr wLast)
        have hd_le_m't : d ≤ m' - t := by omega
        have hlin' : QMC.IsLinearIndepRows (fun j ↦ QMC.subMatrix (C j) m') d :=
          (QMC.isLinearIndepRows_iff_le_linearIndepParam hs _ d).2 (hd_le_m't.trans hseq)
        rw [← QMC.isLinearIndepRows_iff_le_linearIndepParam hs]
        intro dv hdv
        obtain ⟨hdv_m', hli'⟩ := hlin' dv hdv
        have hdv_m : ∀ j, dv j ≤ m := fun j ↦ (hdv_m' j).trans hm'_le
        refine ⟨hdv_m, ?_⟩
        have hcomp :
            (fun (p : (j : Fin s) × Fin (dv j)) (r : Fin m') ↦
              QMC.subMatrix (C p.1) m' ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m' p.1)⟩ r) =
            (truncColsLin m m' hm'_le) ∘
              (fun (p : (j : Fin s) × Fin (dv j)) (r : Fin m) ↦
                asymmetricColRowReduceMatrices wr wc Cm p.1
                  ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m p.1)⟩ r) := by
          ext p r
          have hp_le_d : dv p.1 ≤ d :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)).trans hdv.le
          have hwrj : wr p.1 ≤ wr wLast := hwr.2 (by simp [wLast, Fin.le_def]; omega)
          have hwcj : wc p.1 ≤ wc wLast := hwc.2 (by simp [wLast, Fin.le_def]; omega)
          have hminr : min m (wr p.1) = wr p.1 := Nat.min_eq_right (by omega)
          have hminc : min m (wc p.1) = wc p.1 := Nat.min_eq_right (by omega)
          have hi_lt : p.2.1 < m - min m (wr p.1) := by omega
          have hr_lt : r.1 < m - min m (wc p.1) := by omega
          simp [truncColsLin, asymmetricColRowReduceMatrices_apply,
            asymmetricColRowReduceMatrix_apply, Cm, QMC.subMatrix_apply, hi_lt, hr_lt]
        rw [hcomp] at hli'
        exact hli'.of_comp
    have hhigh : QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm) ≤
        max 0 (m - max (wc wLast) (wr wLast)) := by
      simp only [Nat.zero_max]
      by_contra hgt
      let d := QMC.linearIndepParam (asymmetricColRowReduceMatrices wr wc Cm)
      have hlin := (QMC.isLinearIndepRows_iff_le_linearIndepParam hs
        (asymmetricColRowReduceMatrices wr wc Cm) d).2 le_rfl
      let dv : Fin s → ℕ := Pi.single wLast d
      have hsum : ∑ j : Fin s, dv j = d := by simp [dv]
      obtain ⟨hdv_m, hli⟩ := hlin dv hsum
      have hminr : min m (wr wLast) = wr wLast := Nat.min_eq_right (by omega)
      have hminc : min m (wc wLast) = wc wLast := Nat.min_eq_right (by omega)
      rcases le_or_gt (wc wLast) (wr wLast) with hwc_wr | hwr_wc
      · have hi_lt : m - wr wLast < dv wLast := by
          simp only [dv, Pi.single_eq_same]; omega
        have h0 := hli.ne_zero ⟨wLast, ⟨m - wr wLast, hi_lt⟩⟩
        apply h0
        ext r
        simp only [asymmetricColRowReduceMatrices_apply, asymmetricColRowReduceMatrix_apply,
          hminr, hminc]
        split_ifs with h
        · exfalso; omega
        · rfl
      · let m' := m - wc wLast
        have hm'_le : m' ≤ m := Nat.sub_le m _
        let rows : Fin d → Fin m → ZMod b := fun k r ↦
          asymmetricColRowReduceMatrices wr wc Cm wLast
            ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simpa [dv] using hdv_m wLast)⟩ r
        have hrows_li : LinearIndependent (ZMod b) rows := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fintype.linearIndependent_iff] at hli
          let c : (j : Fin s) × Fin (dv j) → ZMod b := fun p ↦
            if h : p.1 = wLast then g ⟨p.2.1, by
              cases p with
              | mk j i =>
                dsimp at h
                subst h
                simpa [dv] using i.2⟩
            else 0
          have hc : ∑ p : (j : Fin s) × Fin (dv j),
              c p • (asymmetricColRowReduceMatrices wr wc Cm p.1).row
                ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m p.1)⟩ = 0 := by
            rw [Fintype.sum_sigma, Fintype.sum_eq_single wLast]
            · ext r
              have hr := congr_fun hg r
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
              convert hr using 1
              refine Finset.sum_bij (fun (i : Fin (dv wLast)) _ ↦
                  (⟨i.1, by have := i.2; simp only [dv, Pi.single_eq_same] at this; exact this⟩ :
                    Fin d)) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
              · intro k _; exact ⟨⟨k.1, by simp only [dv, Pi.single_eq_same]; exact k.2⟩,
                  Finset.mem_univ _, Fin.ext rfl⟩
              · intro i _
                simp [c, rows]
            · intro j hne
              exact Finset.sum_eq_zero fun i _ ↦ by simp [c, hne]
          intro k
          have hk := hli c hc ⟨wLast, ⟨k.1, by simp only [dv, Pi.single_eq_same]; exact k.2⟩⟩
          simpa [c] using hk
        have hproj_li : LinearIndependent (ZMod b) (truncColsLin m m' hm'_le ∘ rows) := by
          rw [Fintype.linearIndependent_iff] at hrows_li ⊢
          intro g hg
          refine hrows_li g ?_
          ext r
          by_cases hr : r.1 < m'
          · simpa [truncColsLin] using congr_fun hg ⟨r.1, hr⟩
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hzero_entry : rows k r = 0 := by
              simp only [rows, asymmetricColRowReduceMatrices_apply,
                asymmetricColRowReduceMatrix_apply, hminr, hminc]
              split_ifs with h
              · exfalso; dsimp only [m'] at hr; omega
              · rfl
            rw [hzero_entry, mul_zero]
        have hcard_le := hproj_li.fintype_card_le_finrank
        simp only [Fintype.card_fin, Module.finrank_pi] at hcard_le
        dsimp only [m', d] at hcard_le
        omega
    exact ⟨hlow, hhigh⟩

/-- Remark 4 (Section 3, minimal quality parameter bound): the minimal quality parameter `t̃` of
the asymmetric column-row-reduced net satisfies `t̃ ≤ min(m, max(wc_{s-1} + t, wr_{s-1}))`. -/
theorem minQualityParam_asymmetricColRowReduceMatrices_le {b t m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → ℕ → ℕ → ZMod b} (hC : QMC.IsDigitalTSSequence b t s C) (hm : t ≤ m)
    (wr wc : Fin s → ℕ) (hwr : IsReductionIndices wr) (hwc : IsReductionIndices wc) :
    let wLast : Fin s := ⟨s - 1, Nat.sub_lt hC.2.one_le_dim Nat.one_pos⟩
    let Cm : Fin s → Matrix (Fin m) (Fin m) (ZMod b) := fun j ↦ QMC.subMatrix (C j) m
    QMC.minQualityParam b m s
        (QMC.digitalNetPoint b m s (asymmetricColRowReduceMatrices wr wc Cm)) ≤
      min m (max (wc wLast + t) (wr wLast)) := by
  intro wLast Cm
  rw [QMC.minQualityParam_digitalNetPoint hC.2.one_le_dim]
  have hlow := (linearIndepParam_asymmetricColRowReduceMatrices_bounds hC hm wr wc hwr hwc).1
  dsimp only [wLast, Cm] at hlow ⊢
  simp only [Nat.zero_max] at hlow
  omega

end Papers.arxiv_2501_13659

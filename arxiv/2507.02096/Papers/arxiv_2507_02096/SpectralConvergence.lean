module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.SpectralDistribution
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Limiting Spectral Distribution for Nonreciprocal Block Disordered Systems

Formalization of the deterministic atomless limiting cumulative density of states and limiting
spectral probability measure $D(\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}, d\lambda)$
plus the macro-block approximation, spectral enclosure, SLLN, and eigenvalue-counting tools used in
Section 3 (`\label{sec:jacobi}`, `main.tex:397-431`) of Ammari, Barandun, Thalhammer, and Uhlmann,
*Competing edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `macroWeight`, `expectedMacroLen`, `macroMatrix`, `macroApproxCDF`: weighted $L$-block
  macro-approximations converging uniformly at rate $2/L$ to `limitingCDF`.
- `ae_tendsto_macro_avg`: strong law of large numbers for disjoint $L$-block statistics along any
  disjoint embedding `base : ℕ → ℤ`.
- `limitingCDF`, `limitingSpectralMeasure`, `cdf_limitingSpectralMeasure`,
  `continuous_cdf_limitingSpectralMeasure`, `nullSingletonClass_limitingSpectralMeasure`: the
  deterministic atomless limiting cumulative density of states and limiting spectral probability
  measure $D(\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}, d\lambda)$.

## Source correspondence

- `\label{thm:ergodic_convergence}` (deterministic limiting measure $D(\mathcal{V}^{1/2}
  \mathcal{J}^\gamma \mathcal{V}^{1/2}, d\lambda)$): `limitingCDF`, `limitingSpectralMeasure`,
  `cdf_limitingSpectralMeasure`, `continuous_cdf_limitingSpectralMeasure`,
  `nullSingletonClass_limitingSpectralMeasure` (`main.tex:398-407`).
-/

public section

noncomputable section

open scoped BigOperators Matrix ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2507_02096

/-! ### Macro-Block Approximations, Spectral Enclosure, and Strong Law -/

/-- Product probability weight $p(\tau) = \prod_{r} p(\tau_r)$ of a length-$L$ macro-block
$\tau \in \mathbb{L}_D(L)$. -/
def macroWeight {D L : ℕ} (p : Fin D → ℝ) (tau : FiniteBlockSeq D L) : ℝ :=
  ∏ r : Fin L, p (tau r)

lemma macroWeight_def {D L : ℕ} (p : Fin D → ℝ) (tau : FiniteBlockSeq D L) :
    macroWeight p tau = ∏ r : Fin L, p (tau r) := by rfl

lemma macroWeight_nonneg {D L : ℕ} {p : Fin D → ℝ} (hp : ∀ d, 0 ≤ p d)
    (tau : FiniteBlockSeq D L) : 0 ≤ macroWeight p tau :=
  Finset.prod_nonneg fun r _ ↦ hp (tau r)

lemma sum_macroWeight {D L : ℕ} {p : Fin D → ℝ} (hp_sum : ∑ d, p d = 1) :
    ∑ tau : FiniteBlockSeq D L, macroWeight p tau = 1 := by
  dsimp [macroWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (d : Fin D) ↦ p d)]
  simp [hp_sum]

/-- Expected resonator count $\mathbb{E}[N_L] = \sum_{\tau \in \mathbb{L}_D(L)} p(\tau) |\tau|$
for an $L$-block macro sequence. -/
def expectedMacroLen {D : ℕ} (blocks : Fin D → ResonatorBlock) (p : Fin D → ℝ)
    (L : ℕ) : ℝ :=
  ∑ tau : FiniteBlockSeq D L, macroWeight p tau * (totalResonators blocks tau : ℝ)

lemma expectedMacroLen_def {D : ℕ} (blocks : Fin D → ResonatorBlock) (p : Fin D → ℝ)
    (L : ℕ) :
    expectedMacroLen blocks p L =
      ∑ tau : FiniteBlockSeq D L, macroWeight p tau * (totalResonators blocks tau : ℝ) := by
  rfl

lemma le_expectedMacroLen {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) (L : ℕ) :
    (L : ℝ) ≤ expectedMacroLen blocks p L := by
  calc (L : ℝ)
      = (∑ tau : FiniteBlockSeq D L, macroWeight p tau) * (L : ℝ) := by
        rw [sum_macroWeight hp_sum, one_mul]
    _ = ∑ tau : FiniteBlockSeq D L, macroWeight p tau * (L : ℝ) := Finset.sum_mul _ _ _
    _ ≤ ∑ tau : FiniteBlockSeq D L, macroWeight p tau * (totalResonators blocks tau : ℝ) :=
        Finset.sum_le_sum fun tau _ ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (le_totalResonators blocks tau)) (macroWeight_nonneg hp_nonneg tau)

/-- Symmetrised weighted capacitance matrix $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$
associated with a finite block sequence $\tau$. -/
def macroMatrix {D L : ℕ} (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D L) :
    Matrix (Fin (totalResonators blocks tau)) (Fin (totalResonators blocks tau)) ℝ :=
  (unrollFiniteBlocks blocks tau).symmWeightedCapacitance

lemma macroMatrix_def {D L : ℕ} (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D L) :
    macroMatrix blocks tau = (unrollFiniteBlocks blocks tau).symmWeightedCapacitance := by rfl

lemma isHermitian_macroMatrix {D L : ℕ} (blocks : Fin D → ResonatorBlock)
    (tau : FiniteBlockSeq D L) : (macroMatrix blocks tau).IsHermitian :=
  (unrollFiniteBlocks blocks tau).isHermitian_symmWeightedCapacitance

/-- Weighted $L$-block macro approximation to the limiting cumulative density of states at
frequency $\lambda$. -/
def macroApproxCDF {D : ℕ} (blocks : Fin D → ResonatorBlock) (p : Fin D → ℝ)
    (L : ℕ) (lambda : ℝ) : ℝ :=
  (∑ tau : FiniteBlockSeq D L,
    macroWeight p tau * (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) /
    expectedMacroLen blocks p L

lemma macroApproxCDF_def {D : ℕ} (blocks : Fin D → ResonatorBlock) (p : Fin D → ℝ)
    (L : ℕ) (lambda : ℝ) :
    macroApproxCDF blocks p L lambda =
      (∑ tau : FiniteBlockSeq D L,
        macroWeight p tau * (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) /
        expectedMacroLen blocks p L := by
  rfl

private lemma macroApproxCDF_nonneg {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) {L : ℕ} (hL : 0 < L) (lambda : ℝ) :
    0 ≤ macroApproxCDF blocks p L lambda := by
  have hden : 0 < expectedMacroLen blocks p L :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hL) (le_expectedMacroLen blocks hp_nonneg hp_sum L)
  refine div_nonneg (Finset.sum_nonneg fun tau _ ↦ ?_) hden.le
  exact mul_nonneg (macroWeight_nonneg hp_nonneg tau) (Nat.cast_nonneg _)

private lemma macroApproxCDF_le_one {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) {L : ℕ} (hL : 0 < L) (lambda : ℝ) :
    macroApproxCDF blocks p L lambda ≤ 1 := by
  have hden : 0 < expectedMacroLen blocks p L :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hL) (le_expectedMacroLen blocks hp_nonneg hp_sum L)
  rw [macroApproxCDF, div_le_one hden]
  refine Finset.sum_le_sum fun tau _ ↦ mul_le_mul_of_nonneg_left ?_ (macroWeight_nonneg hp_nonneg _)
  rw [eigCount_def]
  exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans (by simp))

private lemma monotone_macroApproxCDF {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) {L : ℕ} (hL : 0 < L) :
    Monotone (macroApproxCDF blocks p L) := by
  have hden : 0 < expectedMacroLen blocks p L :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hL) (le_expectedMacroLen blocks hp_nonneg hp_sum L)
  intro x y hxy
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun tau _ ↦ ?_) hden.le
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (macroWeight_nonneg hp_nonneg tau)
  rw [eigCount_def, eigCount_def]
  refine Finset.card_le_card fun _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact le_trans hk hxy

private def speedEllBound {D : ℕ} (blocks : Fin D → ResonatorBlock) : ℝ :=
  1 + ∑ d : Fin D, ∑ k : Fin (blocks d).len, (blocks d).chain.speed k ^ 2 / (blocks d).chain.ell k

private def zetaSumBound {D : ℕ} (blocks : Fin D → ResonatorBlock) : ℝ :=
  1 + ∑ d : Fin D, ∑ k : Fin (blocks d).len,
    (zeta ((blocks d).chain.gamma k * (blocks d).chain.ell k) +
     zeta (-(blocks d).chain.gamma k * (blocks d).chain.ell k))

private def invSpacingBound {D : ℕ} (blocks : Fin D → ResonatorBlock) : ℝ :=
  1 + ∑ d : Fin D, ∑ k : Fin (blocks d).len, 1 / (blocks d).chain.spacing k

private def entryBound {D : ℕ} (blocks : Fin D → ResonatorBlock) : ℝ :=
  speedEllBound blocks * zetaSumBound blocks * invSpacingBound blocks

private lemma speedEllBound_pos {D : ℕ} (blocks : Fin D → ResonatorBlock) :
    0 < speedEllBound blocks :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun d _ ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) ((blocks d).chain.ell_pos k).le)

private lemma zetaSumBound_pos {D : ℕ} (blocks : Fin D → ResonatorBlock) :
    0 < zetaSumBound blocks :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _d _ ↦
    Finset.sum_nonneg fun _k _ ↦ add_nonneg (zeta_pos _).le (zeta_pos _).le)

private lemma invSpacingBound_pos {D : ℕ} (blocks : Fin D → ResonatorBlock) :
    0 < invSpacingBound blocks :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun d _ ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one ((blocks d).chain.spacing_pos k).le)

private lemma block_item_le_double_sum {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (f : ∀ d : Fin D, Fin (blocks d).len → ℝ) (hf : ∀ d k, 0 ≤ f d k)
    (d : Fin D) (k : Fin (blocks d).len) :
    f d k ≤ ∑ d', ∑ k' : Fin (blocks d').len, f d' k' :=
  (Finset.single_le_sum (fun k' _ ↦ hf d k') (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun d' ↦ ∑ k', f d' k')
      (fun d' _ ↦ Finset.sum_nonneg fun k' _ ↦ hf d' k') (Finset.mem_univ d))

private lemma unroll_speedEll_le {D L : ℕ} (blocks : Fin D → ResonatorBlock)
    (tau : FiniteBlockSeq D L) (r : Fin (totalResonators blocks tau)) :
    let c := unrollFiniteBlocks blocks tau
    c.speed r ^ 2 / c.ell r ≤ speedEllBound blocks := by
  set q := locateBlockResonator blocks tau r
  have h := block_item_le_double_sum blocks (fun d k ↦ (blocks d).chain.speed k ^ 2 /
    (blocks d).chain.ell k) (fun d k ↦ div_nonneg (sq_nonneg _) ((blocks d).chain.ell_pos k).le)
    (tau q.1) q.2
  dsimp only; rw [unrollFiniteBlocks_speed, unrollFiniteBlocks_ell, speedEllBound]; linarith

private lemma unroll_zeta_le {D L : ℕ} (blocks : Fin D → ResonatorBlock)
    (tau : FiniteBlockSeq D L) (r : Fin (totalResonators blocks tau)) :
    let c := unrollFiniteBlocks blocks tau
    zeta (c.gamma r * c.ell r) + zeta (-c.gamma r * c.ell r) ≤ zetaSumBound blocks := by
  let q := locateBlockResonator blocks tau r
  have h := block_item_le_double_sum blocks (fun d k ↦ zeta ((blocks d).chain.gamma k *
    (blocks d).chain.ell k) + zeta (-(blocks d).chain.gamma k * (blocks d).chain.ell k))
    (fun _ _ ↦ add_nonneg (zeta_pos _).le (zeta_pos _).le) (tau q.1) q.2
  dsimp only [q] at h ⊢
  rw [unrollFiniteBlocks_gamma, unrollFiniteBlocks_ell, zetaSumBound]
  linarith

private lemma unroll_invSpacing_le {D L : ℕ} (blocks : Fin D → ResonatorBlock)
    (tau : FiniteBlockSeq D L) (r : Fin (totalResonators blocks tau)) :
    let c := unrollFiniteBlocks blocks tau
    1 / c.spacing r ≤ invSpacingBound blocks := by
  set q := locateBlockResonator blocks tau r
  have h := block_item_le_double_sum blocks (fun d k ↦ 1 / (blocks d).chain.spacing k)
    (fun d k ↦ div_nonneg zero_le_one ((blocks d).chain.spacing_pos k).le) (tau q.1) q.2
  dsimp only; rw [unrollFiniteBlocks_spacing, invSpacingBound]; linarith

private lemma abs_macroMatrix_entry_le {D L : ℕ} (blocks : Fin D → ResonatorBlock)
    (tau : FiniteBlockSeq D L) (i j : Fin (totalResonators blocks tau)) :
    |macroMatrix blocks tau i j| ≤ entryBound blocks := by
  set c := unrollFiniteBlocks blocks tau
  set Bv := speedEllBound blocks
  set Bz := zetaSumBound blocks
  set Bs := invSpacingBound blocks
  have hBv := speedEllBound_pos blocks
  have hBz := zetaSumBound_pos blocks
  have hBs := invSpacingBound_pos blocks
  have hv_sqrt : ∀ r, c.speed r / Real.sqrt (c.ell r) ≤ Real.sqrt Bv := fun r ↦ by
    rw [← Real.sqrt_sq (c.speed_pos r).le, ← Real.sqrt_div (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (unroll_speedEll_le blocks tau r)
  have hvi_nn : 0 ≤ c.speed i / Real.sqrt (c.ell i) :=
    div_nonneg (c.speed_pos i).le (Real.sqrt_nonneg _)
  have hvj_nn : 0 ≤ c.speed j / Real.sqrt (c.ell j) :=
    div_nonneg (c.speed_pos j).le (Real.sqrt_nonneg _)
  have hv_mul : (c.speed i / Real.sqrt (c.ell i)) * (c.speed j / Real.sqrt (c.ell j)) ≤ Bv :=
    (mul_le_mul (hv_sqrt i) (hv_sqrt j) hvj_nn (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hBv.le)
  have hJ : |c.symmGaugeCapacitanceMatrix i j| ≤ Bz * Bs := by
    rw [c.symmGaugeCapacitanceMatrix_apply]
    by_cases hN : totalResonators blocks tau ≤ 1
    · simp only [hN, ↓reduceDIte, abs_zero]; positivity
    · simp only [hN, ↓reduceDIte]
      have hz_le : ∀ r z, z = c.gamma r * c.ell r ∨ z = -c.gamma r * c.ell r →
          zeta z ≤ Bz := fun r z hz ↦ by
        rcases hz with rfl | rfl <;>
          linarith [unroll_zeta_le blocks tau r, zeta_pos (-c.gamma r * c.ell r),
            zeta_pos (c.gamma r * c.ell r)]
      have hdiv_le : ∀ r s z, z = c.gamma r * c.ell r ∨ z = -c.gamma r * c.ell r →
          zeta z / c.spacing s ≤ Bz * Bs := fun r s z hz ↦ by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (hz_le r z hz) (unroll_invSpacing_le blocks tau s)
          (div_nonneg zero_le_one (c.spacing_pos s).le) hBz.le
      have hoff : ∀ (r : Fin (totalResonators blocks tau))
          (hr : (r : ℕ) + 1 < totalResonators blocks tau),
          c.symmOffDiag r hr ≤ Bz * Bs := fun r hr ↦ by
        rw [c.symmOffDiag_eq_sqrt_div, div_eq_mul_one_div]
        have hBz_le : 0 ≤ Bz := hBz.le
        have hsq : Real.sqrt (zeta (c.gamma r * c.ell r) *
            zeta (-c.gamma ⟨(r : ℕ) + 1, hr⟩ * c.ell ⟨(r : ℕ) + 1, hr⟩)) ≤ Bz := by
          rw [← Real.sqrt_sq hBz_le]
          exact Real.sqrt_le_sqrt (by
            rw [sq]
            exact mul_le_mul (hz_le r _ (Or.inl rfl))
              (hz_le ⟨(r : ℕ) + 1, hr⟩ _ (Or.inr rfl)) (zeta_pos _).le hBz.le)
        exact mul_le_mul hsq (unroll_invSpacing_le blocks tau r)
          (div_nonneg zero_le_one (c.spacing_pos r).le) hBz.le
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hfin : j = i := Fin.ext hij.symm; subst j
        simp only [↓reduceIte, c.gaugeCapacitanceMatrix_apply, hN, ↓reduceDIte]
        split_ifs with h0 hlast
        · rw [abs_of_nonneg (div_nonneg (zeta_pos _).le (c.spacing_pos i).le)]
          exact hdiv_le i i _ (Or.inl rfl)
        · rw [abs_of_nonneg (div_nonneg (zeta_pos _).le (c.spacing_pos _).le)]
          exact hdiv_le i _ _ (Or.inr rfl)
        · rw [abs_of_nonneg (add_nonneg (div_nonneg (zeta_pos _).le (c.spacing_pos _).le)
            (div_nonneg (zeta_pos _).le (c.spacing_pos i).le))]
          calc zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩ +
                zeta (c.gamma i * c.ell i) / c.spacing i
              = zeta (-c.gamma i * c.ell i) * (1 / c.spacing ⟨(i : ℕ) - 1, by omega⟩) +
                  zeta (c.gamma i * c.ell i) * (1 / c.spacing i) := by ring
            _ ≤ zeta (-c.gamma i * c.ell i) * Bs + zeta (c.gamma i * c.ell i) * Bs :=
                add_le_add (mul_le_mul_of_nonneg_left (unroll_invSpacing_le blocks tau _)
                  (zeta_pos _).le) (mul_le_mul_of_nonneg_left
                    (unroll_invSpacing_le blocks tau i) (zeta_pos _).le)
            _ = (zeta (c.gamma i * c.ell i) + zeta (-c.gamma i * c.ell i)) * Bs := by ring
            _ ≤ Bz * Bs := mul_le_mul_of_nonneg_right (unroll_zeta_le blocks tau i) hBs.le
      · simp only [hij, ↓reduceIte]
        by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
        · simp only [hsup, ↓reduceDIte, abs_neg, abs_of_pos (c.symmOffDiag_pos i _)]
          exact hoff i (hsup ▸ j.2)
        · simp only [hsup, ↓reduceDIte]
          by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
          · simp only [hsub, ↓reduceDIte, abs_neg, abs_of_pos (c.symmOffDiag_pos j _)]
            exact hoff j (hsub ▸ i.2)
          · simp only [hsub, ↓reduceDIte, abs_zero]; positivity
  change |c.symmWeightedCapacitance i j| ≤ Bv * Bz * Bs
  rw [c.symmWeightedCapacitance_def, c.sqrtMaterialMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, abs_mul, abs_mul, abs_of_nonneg hvi_nn, abs_of_nonneg hvj_nn]
  calc (c.speed i / Real.sqrt (c.ell i)) * |c.symmGaugeCapacitanceMatrix i j| *
        (c.speed j / Real.sqrt (c.ell j))
      = (c.speed i / Real.sqrt (c.ell i) * (c.speed j / Real.sqrt (c.ell j))) *
          |c.symmGaugeCapacitanceMatrix i j| := by ring
    _ ≤ Bv * (Bz * Bs) :=
        mul_le_mul hv_mul hJ (abs_nonneg _) hBv.le
    _ = Bv * Bz * Bs := by ring

/-- Uniform spectral radius enclosure $3 B_{\mathrm{entry}}$ for finite macro matrices. -/
def spectralBound {D : ℕ} (blocks : Fin D → ResonatorBlock) : ℝ :=
  3 * entryBound blocks

private lemma abs_eigenvalues₀_macroMatrix_le {D L : ℕ} (blocks : Fin D → ResonatorBlock)
    (tau : FiniteBlockSeq D L) (k : Fin (Fintype.card (Fin (totalResonators blocks tau)))) :
    |(isHermitian_macroMatrix blocks tau).eigenvalues₀ k| ≤ spectralBound blocks := by
  let N := totalResonators blocks tau
  let A := macroMatrix blocks tau
  let hA := isHermitian_macroMatrix blocks tau
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heq : hA.eigenvalues₀ k = hA.eigenvalues (e k) := by
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  rw [heq]
  set r := e k
  set u : Fin N → ℝ := ⇑(hA.eigenvectorBasis r)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N ↦ |u i|)
    ⟨r, Finset.mem_univ r⟩
  have hu_pos : 0 < |u i₀| := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := by
      ext j
      exact abs_eq_zero.mp (le_antisymm ((hi₀_max j (Finset.mem_univ j)).trans hle) (abs_nonneg _))
    have h1 := congrFun (hA.star_eigenvectorUnitary_mulVec r) r
    rw [show (⇑(hA.eigenvectorBasis r) : Fin N → ℝ) = u from rfl, hu0, Matrix.mulVec_zero] at h1
    simp at h1
  have hrow := congrFun (hA.mulVec_eigenvectorBasis r) i₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  let Nbd : Finset (Fin N) := Finset.filter
    (fun j : Fin N ↦ (j : ℕ) = (i₀ : ℕ) ∨ (i₀ : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i₀ : ℕ))
    Finset.univ
  have hsum_eq : ∑ j : Fin N, A i₀ j * u j = ∑ j ∈ Nbd, A i₀ j * u j := by
    refine (Finset.sum_subset (Finset.subset_univ Nbd) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, Nbd] at hj
    have hJ := (isStrictSymmJacobi_def _).mp
      (unrollFiniteBlocks blocks tau).isStrictSymmJacobi_symmWeightedCapacitance
    have hzero : A i₀ j = 0 := by
      dsimp only [A, macroMatrix]
      by_cases hlt : (i₀ : ℕ) < (j : ℕ)
      · exact hJ.2.1 i₀ j (by omega)
      · have hsymm :
            (unrollFiniteBlocks blocks tau).symmWeightedCapacitance i₀ j =
              (unrollFiniteBlocks blocks tau).symmWeightedCapacitance j i₀ :=
          (unrollFiniteBlocks blocks tau).isSymm_symmWeightedCapacitance.apply j i₀
        rw [hsymm]
        exact hJ.2.1 j i₀ (by omega)
    rw [hzero, zero_mul]
  have hcard_Nbd : Nbd.card ≤ 3 := by
    let s₁ : Finset (Fin N) := {i₀}
    let s₂ : Finset (Fin N) := if h : (i₀ : ℕ) + 1 < N then {⟨(i₀ : ℕ) + 1, h⟩} else ∅
    let s₃ : Finset (Fin N) := if h : 0 < (i₀ : ℕ) then {⟨(i₀ : ℕ) - 1, by omega⟩} else ∅
    have hsub : Nbd ⊆ (s₁ ∪ s₂) ∪ s₃ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nbd, Finset.mem_union] at hj ⊢
      rcases hj with h0 | h1 | h2
      · exact Or.inl (Or.inl (Finset.mem_singleton.mpr (Fin.ext h0)))
      · have hlt : (i₀ : ℕ) + 1 < N := h1 ▸ j.2
        exact Or.inl (Or.inr (by simp [s₂, hlt, Fin.ext_iff, h1.symm]))
      · have hpos : 0 < (i₀ : ℕ) := by omega
        exact Or.inr (by simp [s₃, hpos, Fin.ext_iff]; omega)
    have hc2 : s₂.card ≤ 1 := by dsimp [s₂]; split_ifs <;> simp
    have hc3 : s₃.card ≤ 1 := by dsimp [s₃]; split_ifs <;> simp
    calc Nbd.card ≤ ((s₁ ∪ s₂) ∪ s₃).card := Finset.card_le_card hsub
      _ ≤ (s₁ ∪ s₂).card + s₃.card := Finset.card_union_le _ _
      _ ≤ s₁.card + s₂.card + s₃.card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 1 + 1 + 1 := by simp only [s₁, Finset.card_singleton]; omega
  have hEb : 0 ≤ entryBound blocks := by
    dsimp [entryBound]
    exact mul_nonneg (mul_nonneg (speedEllBound_pos blocks).le (zetaSumBound_pos blocks).le)
      (invSpacingBound_pos blocks).le
  have hprod_le : |hA.eigenvalues r| * |u i₀| ≤ spectralBound blocks * |u i₀| := by
    calc |hA.eigenvalues r| * |u i₀|
        = |hA.eigenvalues r * u i₀| := (abs_mul _ _).symm
      _ = |∑ j ∈ Nbd, A i₀ j * u j| := by rw [← hrow, hsum_eq]
      _ ≤ ∑ j ∈ Nbd, |A i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Nbd, entryBound blocks * |u i₀| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_macroMatrix_entry_le blocks tau i₀ j)
            (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _) hEb
      _ = (Nbd.card : ℝ) * (entryBound blocks * |u i₀|) := by simp
      _ ≤ 3 * (entryBound blocks * |u i₀|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Nbd) (mul_nonneg hEb hu_pos.le)
      _ = spectralBound blocks * |u i₀| := by dsimp [spectralBound]; ring
  exact le_of_mul_le_mul_right hprod_le hu_pos

private lemma macroApproxCDF_eq_zero_of_lt {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (p : Fin D → ℝ) (L : ℕ) {lambda : ℝ} (hlam : lambda < -spectralBound blocks) :
    macroApproxCDF blocks p L lambda = 0 := by
  have hzero : ∀ tau : FiniteBlockSeq D L,
      eigCount (isHermitian_macroMatrix blocks tau) lambda = 0 := fun tau ↦ by
    rw [eigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    have hb := (abs_le.mp (abs_eigenvalues₀_macroMatrix_le blocks tau k)).1
    linarith
  simp [macroApproxCDF, hzero]

private lemma macroApproxCDF_eq_one_of_ge {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {L : ℕ} (hL : 0 < L) {lambda : ℝ} (hlam : spectralBound blocks ≤ lambda) :
    macroApproxCDF blocks p L lambda = 1 := by
  have hden : 0 < expectedMacroLen blocks p L :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hL) (le_expectedMacroLen blocks hp_nonneg hp_sum L)
  have hfull : ∀ tau : FiniteBlockSeq D L,
      eigCount (isHermitian_macroMatrix blocks tau) lambda = totalResonators blocks tau :=
    fun tau ↦ by
      have hall : Finset.filter
          (fun k ↦ (isHermitian_macroMatrix blocks tau).eigenvalues₀ k ≤ lambda) Finset.univ =
          Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro
          ((abs_le.mp (abs_eigenvalues₀_macroMatrix_le blocks tau k)).2.trans hlam)
      rw [eigCount_def, hall]
      simp
  simp only [macroApproxCDF, hfull]
  exact div_self hden.ne'

private lemma exists_delta_macroApproxCDF_jump_le {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {L : ℕ} (hL : 0 < L) (x₀ : ℝ) :
    ∃ delta > 0,
      macroApproxCDF blocks p L (x₀ + delta) - macroApproxCDF blocks p L (x₀ - delta) ≤
        1 / (L : ℝ) := by
  let Idx := Σ tau : FiniteBlockSeq D L, Fin (Fintype.card (Fin (totalResonators blocks tau)))
  let val : Idx → ℝ := fun q ↦ (isHermitian_macroMatrix blocks q.1).eigenvalues₀ q.2
  let S : Finset Idx := Finset.filter (fun q : Idx ↦ val q ≠ x₀) Finset.univ
  let delta : ℝ :=
    if hS : S.Nonempty then (1 / 2 : ℝ) * S.inf' hS (fun q ↦ |val q - x₀|) else 1
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    split_ifs with hS
    · refine mul_pos (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro q hq
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)
    · exact zero_lt_one
  have hgap : ∀ q : Idx, val q ≠ x₀ → delta < |val q - x₀| := fun q hq ↦ by
    have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    have hne : S.Nonempty := ⟨q, hmem⟩
    dsimp [delta]
    simp only [hne, ↓reduceDIte]
    have hinf_le : S.inf' hne (fun r ↦ |val r - x₀|) ≤ |val q - x₀| := Finset.inf'_le _ hmem
    have hinf_pos : 0 < S.inf' hne (fun r ↦ |val r - x₀|) := by
      rw [Finset.lt_inf'_iff]
      intro r hr
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hr).2)
    linarith
  refine ⟨delta, hdelta_pos, ?_⟩
  have hcount_diff : ∀ tau : FiniteBlockSeq D L,
      ((eigCount (isHermitian_macroMatrix blocks tau) (x₀ + delta) : ℝ) -
        (eigCount (isHermitian_macroMatrix blocks tau) (x₀ - delta) : ℝ)) ≤ 1 := fun tau ↦ by
    set hA := isHermitian_macroMatrix blocks tau
    let F_hi := Finset.filter (fun k ↦ hA.eigenvalues₀ k ≤ x₀ + delta) Finset.univ
    let F_lo := Finset.filter (fun k ↦ hA.eigenvalues₀ k ≤ x₀ - delta) Finset.univ
    have hsub_lo : F_lo ⊆ F_hi := fun _ hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_lo, F_hi] at hk ⊢
      linarith
    have hsdiff_card : (F_hi \ F_lo).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro k₁ k₂ hk₁ hk₂
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
        F_hi, F_lo] at hk₁ hk₂
      have heq_of : ∀ k, hA.eigenvalues₀ k ≤ x₀ + delta → x₀ - delta < hA.eigenvalues₀ k →
          hA.eigenvalues₀ k = x₀ := fun k h1 h2 ↦ by
        by_contra hne
        have hg := hgap ⟨tau, k⟩ hne
        dsimp [val] at hg
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hg
          linarith
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hg
          linarith
      let cτ := unrollFiniteBlocks blocks tau
      have hinj := cτ.isStrictSymmJacobi_symmWeightedCapacitance.injective_eigenvalues hA
      let e : Fin (Fintype.card (Fin (totalResonators blocks tau))) ≃
          Fin (totalResonators blocks tau) :=
        Fintype.equivOfCardEq (Fintype.card_fin _)
      have hek : hA.eigenvalues (e k₁) = hA.eigenvalues (e k₂) := by
        simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
        rw [heq_of k₁ hk₁.1 hk₁.2, heq_of k₂ hk₂.1 hk₂.2]
      exact e.injective (hinj hek)
    have hcard_eq : F_hi.card = (F_hi \ F_lo).card + F_lo.card :=
      (Finset.card_sdiff_add_card_eq_card hsub_lo).symm
    have hnat : eigCount hA (x₀ + delta) ≤ eigCount hA (x₀ - delta) + 1 := by
      rw [eigCount_def, eigCount_def]
      change F_hi.card ≤ F_lo.card + 1
      omega
    exact_mod_cast (by omega : (eigCount hA (x₀ + delta) : ℤ) - eigCount hA (x₀ - delta) ≤ 1)
  have hden_le : (L : ℝ) ≤ expectedMacroLen blocks p L :=
    le_expectedMacroLen blocks hp_nonneg hp_sum L
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hden_pos : 0 < expectedMacroLen blocks p L := lt_of_lt_of_le hLpos hden_le
  rw [macroApproxCDF, macroApproxCDF, ← sub_div, ← Finset.sum_sub_distrib]
  have hnum_le : ∑ tau : FiniteBlockSeq D L,
      (macroWeight p tau * (eigCount (isHermitian_macroMatrix blocks tau) (x₀ + delta) : ℝ) -
        macroWeight p tau *
          (eigCount (isHermitian_macroMatrix blocks tau) (x₀ - delta) : ℝ)) ≤ 1 := by
    calc ∑ tau : FiniteBlockSeq D L,
          (macroWeight p tau * (eigCount (isHermitian_macroMatrix blocks tau) (x₀ + delta) : ℝ) -
            macroWeight p tau *
              (eigCount (isHermitian_macroMatrix blocks tau) (x₀ - delta) : ℝ))
        = ∑ tau : FiniteBlockSeq D L, macroWeight p tau *
            ((eigCount (isHermitian_macroMatrix blocks tau) (x₀ + delta) : ℝ) -
              (eigCount (isHermitian_macroMatrix blocks tau) (x₀ - delta) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ tau : FiniteBlockSeq D L, macroWeight p tau * 1 :=
          Finset.sum_le_sum fun tau _ ↦
            mul_le_mul_of_nonneg_left (hcount_diff tau) (macroWeight_nonneg hp_nonneg tau)
      _ = 1 := by simp [sum_macroWeight hp_sum]
  calc (∑ tau : FiniteBlockSeq D L,
          (macroWeight p tau * (eigCount (isHermitian_macroMatrix blocks tau) (x₀ + delta) : ℝ) -
            macroWeight p tau *
              (eigCount (isHermitian_macroMatrix blocks tau) (x₀ - delta) : ℝ))) /
        expectedMacroLen blocks p L
      ≤ 1 / expectedMacroLen blocks p L := div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le hLpos hden_le

lemma ae_tendsto_macro_avg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {D L : ℕ} {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d))
    (base : ℕ → ℤ)
    (hdisj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≠ t₂ → ∀ r₁ r₂ : Fin L, base t₁ + (r₁ : ℕ) ≠ base t₂ + (r₂ : ℕ))
    (phi : FiniteBlockSeq D L → ℝ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun m : ℕ ↦ (∑ t ∈ Finset.range m, phi (fun r : Fin L ↦ chi ω (base t + (r : ℕ)))) /
        (m : ℝ))
      Filter.atTop (nhds (∑ tau : FiniteBlockSeq D L, macroWeight p tau * phi tau)) := by
  classical
  let T : ℕ → Ω → FiniteBlockSeq D L := fun t ω r ↦ chi ω (base t + (r : ℕ))
  let X : ℕ → Ω → ℝ := fun t ω ↦ phi (T t ω)
  have hT_meas : ∀ t, Measurable (T t) := fun t ↦ measurable_pi_iff.mpr fun _ ↦ hmeas _
  let emb : ℕ → (Fin L ↪ ℤ) := fun t ↦
    ⟨fun r ↦ base t + (r : ℕ), fun _ _ h ↦ Fin.ext (Nat.cast_injective (add_left_cancel h))⟩
  let S : ℕ → Finset ℤ := fun t ↦ Finset.map (emb t) Finset.univ
  have hprob_tau : ∀ (t : ℕ) (tau : FiniteBlockSeq D L),
      μ {ω | T t ω = tau} = ENNReal.ofReal (macroWeight p tau) := fun t tau ↦ by
    let sets : ℤ → Set (Fin D) := fun z ↦
      if h : ∃ r : Fin L, base t + (r : ℕ) = z then {tau h.choose} else Set.univ
    have hsets_emb : ∀ r : Fin L, sets (emb t r) = {tau r} := fun r ↦ by
      have hex : ∃ r' : Fin L, base t + (r' : ℕ) = emb t r := ⟨r, rfl⟩
      dsimp [sets]
      simp only [hex, ↓reduceDIte]
      rw [(emb t).injective hex.choose_spec]
    have hset_eq : {ω | T t ω = tau} = ⋂ z ∈ S t, (fun ω ↦ chi ω z) ⁻¹' sets z := by
      ext ω
      simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h z hz
        rcases Finset.mem_map.mp hz with ⟨r, _, rfl⟩
        rw [hsets_emb r]
        exact h r
      · intro h r
        have hr := h (emb t r) (Finset.mem_map_of_mem _ (Finset.mem_univ r))
        rw [hsets_emb r, Set.mem_singleton_iff] at hr
        exact hr
    rw [hset_eq, hindep.measure_inter_preimage_eq_mul (S t) (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_map]
    have hfactors : ∀ r : Fin L,
        μ ((fun ω ↦ chi ω (emb t r)) ⁻¹' sets (emb t r)) = ENNReal.ofReal (p (tau r)) := fun r ↦ by
      rw [hsets_emb r]
      exact hlaw (base t + (r : ℕ)) (tau r)
    simp_rw [hfactors]
    rw [← ENNReal.ofReal_prod_of_nonneg fun r _ ↦ hp_nonneg (tau r)]
    rfl
  have hident_T : ∀ t, ProbabilityTheory.IdentDistrib (T t) (T 0) μ μ := fun t ↦ by
    refine ⟨(hT_meas t).aemeasurable, (hT_meas 0).aemeasurable, ?_⟩
    refine MeasureTheory.Measure.ext fun B hB ↦ ?_
    rw [MeasureTheory.Measure.map_apply (hT_meas t) hB,
      MeasureTheory.Measure.map_apply (hT_meas 0) hB]
    have hpre : ∀ u : ℕ, T u ⁻¹' B =
        ⋃ tau ∈ Finset.filter (· ∈ B) Finset.univ, {ω | T u ω = tau} := fun u ↦ by
      ext ω; simp
    rw [hpre t, hpre 0, MeasureTheory.measure_biUnion_finset, MeasureTheory.measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun tau _ ↦ by rw [hprob_tau t tau, hprob_tau 0 tau]
    · intro tau₁ _ tau₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    · intro tau _; exact hT_meas 0 (MeasurableSet.singleton tau)
    · intro tau₁ _ tau₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    · intro tau _; exact hT_meas t (MeasurableSet.singleton tau)
  have hident_X : ∀ t, ProbabilityTheory.IdentDistrib (X t) (X 0) μ μ := fun t ↦
    (hident_T t).comp Measurable.of_discrete
  have hindep_X : Pairwise (Function.onFun (fun a b ↦ a ⟂ᵢ[μ] b) X) := by
    intro t₁ t₂ hne
    have hST : Disjoint (S t₁) (S t₂) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_map.mp hz₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨r₂, _, heq⟩
      exact hdisj hne r₁ r₂ heq.symm
    have hind_sub := hindep.indepFun_finset (S t₁) (S t₂) hST hmeas
    let psi₁ : (S t₁ → Fin D) → ℝ := fun g ↦
      phi (fun r ↦ g ⟨emb t₁ r, Finset.mem_map_of_mem (emb t₁) (Finset.mem_univ r)⟩)
    let psi₂ : (S t₂ → Fin D) → ℝ := fun g ↦
      phi (fun r ↦ g ⟨emb t₂ r, Finset.mem_map_of_mem (emb t₂) (Finset.mem_univ r)⟩)
    exact hind_sub.comp (Measurable.of_discrete (f := psi₁)) (Measurable.of_discrete (f := psi₂))
  have hX0_eq : X 0 = ∑ tau : FiniteBlockSeq D L,
      Set.indicator {ω | T 0 ω = tau} (fun _ ↦ phi tau) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (T 0 ω)]
    · simp [X]
    · intro tau _ hne
      simp [Set.indicator_of_notMem, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hint_X0 : MeasureTheory.Integrable (X 0) μ := by
    rw [hX0_eq]
    exact MeasureTheory.integrable_finsetSum' Finset.univ fun tau _ ↦
      (MeasureTheory.integrable_const (phi tau)).indicator (hT_meas 0 (MeasurableSet.singleton tau))
  have hmean_X0 : ∫ ω, X 0 ω ∂μ = ∑ tau : FiniteBlockSeq D L, macroWeight p tau * phi tau := by
    rw [hX0_eq]
    simp_rw [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun tau ω ↦ Set.indicator {ω' | T 0 ω' = tau} (fun _ ↦ phi tau) ω)
      fun tau _ ↦
        (MeasureTheory.integrable_const (phi tau)).indicator
          (hT_meas 0 (MeasurableSet.singleton tau))]
    refine Finset.sum_congr rfl fun tau _ ↦ ?_
    rw [show {ω' | T 0 ω' = tau} = T 0 ⁻¹' {tau} from rfl,
      MeasureTheory.integral_indicator_const (phi tau) (hT_meas 0 (MeasurableSet.singleton tau)),
      smul_eq_mul, MeasureTheory.measureReal_def,
      show T 0 ⁻¹' {tau} = {ω | T 0 ω = tau} from rfl, hprob_tau 0 tau,
      ENNReal.toReal_ofReal (macroWeight_nonneg hp_nonneg tau), mul_comm]
  have hslln := ProbabilityTheory.strong_law_ae_real X hint_X0 hindep_X hident_X
  rwa [hmean_X0] at hslln

lemma eigCount_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (e : m ≃ n) (lambda : ℝ) :
    eigCount (hA.submatrix e.toEmbedding) lambda = eigCount hA lambda := by
  have h := abs_eigCount_submatrix_sub_le hA e.toEmbedding lambda
  have hcard : Fintype.card n - Fintype.card m = 0 := by
    have heq : Fintype.card m = Fintype.card n := Fintype.card_congr e
    omega
  rw [hcard, Nat.cast_zero] at h
  exact Int.ofNat.inj (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

lemma symmWeightedCapacitance_interior_apply {N : ℕ} (c : ResonatorChain N)
    {q : Fin N} (hq0 : 0 < (q : ℕ)) (hq1 : (q : ℕ) + 1 < N) (q' : Fin N) :
    c.symmWeightedCapacitance q q' =
      if (q : ℕ) = (q' : ℕ) then
        (c.speed q ^ 2 / c.ell q) *
          (zeta (-c.gamma q * c.ell q) / c.spacing ⟨(q : ℕ) - 1, by omega⟩ +
            zeta (c.gamma q * c.ell q) / c.spacing q)
      else if (q : ℕ) + 1 = (q' : ℕ) then
        -(c.speed q / Real.sqrt (c.ell q)) *
          (Real.sqrt (zeta (c.gamma q * c.ell q) * zeta (-c.gamma q' * c.ell q')) /
            c.spacing q) *
          (c.speed q' / Real.sqrt (c.ell q'))
      else if (q' : ℕ) + 1 = (q : ℕ) then
        -(c.speed q' / Real.sqrt (c.ell q')) *
          (Real.sqrt (zeta (c.gamma q' * c.ell q') * zeta (-c.gamma q * c.ell q)) /
            c.spacing q') *
          (c.speed q / Real.sqrt (c.ell q))
      else 0 := by
  have hN : ¬(N ≤ 1) := by omega
  have h0 : (q : ℕ) ≠ 0 := by omega
  have hlast : (q : ℕ) ≠ N - 1 := by omega
  rw [c.symmWeightedCapacitance_def, c.sqrtMaterialMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, c.symmGaugeCapacitanceMatrix_apply]
  simp only [hN, ↓reduceDIte]
  by_cases hqq' : (q : ℕ) = (q' : ℕ)
  · have hfin : q' = q := Fin.ext hqq'.symm
    subst q'
    simp only [↓reduceIte, c.gaugeCapacitanceMatrix_apply, hN, h0, hlast, ↓reduceDIte]
    have hsq : (c.speed q / Real.sqrt (c.ell q)) * (c.speed q / Real.sqrt (c.ell q)) =
        c.speed q ^ 2 / c.ell q := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (c.ell_pos q).le, sq]
    have hmul : (c.speed q / Real.sqrt (c.ell q)) *
        (zeta (-c.gamma q * c.ell q) / c.spacing ⟨(q : ℕ) - 1, by omega⟩ +
          zeta (c.gamma q * c.ell q) / c.spacing q) *
        (c.speed q / Real.sqrt (c.ell q)) =
        ((c.speed q / Real.sqrt (c.ell q)) * (c.speed q / Real.sqrt (c.ell q))) *
          (zeta (-c.gamma q * c.ell q) / c.spacing ⟨(q : ℕ) - 1, by omega⟩ +
            zeta (c.gamma q * c.ell q) / c.spacing q) := by ring
    rw [hmul, hsq]
  · simp only [hqq', ↓reduceIte]
    by_cases hsup : (q : ℕ) + 1 = (q' : ℕ)
    · have hfin : (⟨(q : ℕ) + 1, hq1⟩ : Fin N) = q' := Fin.ext hsup
      simp only [hsup, ↓reduceDIte, ↓reduceIte]
      rw [c.symmOffDiag_eq_sqrt_div q hq1, hfin]
      ring
    · simp only [hsup, ↓reduceDIte, ↓reduceIte]
      by_cases hsub : (q' : ℕ) + 1 = (q : ℕ)
      · have hlt' : (q' : ℕ) + 1 < N := hsub ▸ q.2
        have hfin : (⟨(q' : ℕ) + 1, hlt'⟩ : Fin N) = q := Fin.ext hsub
        simp only [hsub, ↓reduceDIte, ↓reduceIte]
        rw [c.symmOffDiag_eq_sqrt_div q' hlt', hfin]
        ring
      · simp [hsub]

lemma symmWeightedCapacitance_shift_interior {N₁ N₂ : ℕ}
    (c₁ : ResonatorChain N₁) (c₂ : ResonatorChain N₂) (off : ℕ) (hoff : off + N₂ ≤ N₁)
    (hparam : ∀ q : Fin N₂, let i : Fin N₁ := ⟨off + q.1, by omega⟩
      c₁.ell i = c₂.ell q ∧ c₁.spacing i = c₂.spacing q ∧
        c₁.speed i = c₂.speed q ∧ c₁.gamma i = c₂.gamma q)
    {q : Fin N₂} (hq0 : 0 < (q : ℕ)) (hq1 : (q : ℕ) + 1 < N₂) (q' : Fin N₂) :
    c₁.symmWeightedCapacitance ⟨off + q.1, by omega⟩ ⟨off + q'.1, by omega⟩ =
      c₂.symmWeightedCapacitance q q' := by
  rw [symmWeightedCapacitance_interior_apply c₁ (by dsimp; omega) (by dsimp; omega),
    symmWeightedCapacitance_interior_apply c₂ hq0 hq1]
  let qp : Fin N₂ := ⟨(q : ℕ) - 1, by omega⟩
  have hfin : (⟨(off + q.1) - 1, by omega⟩ : Fin N₁) = ⟨off + qp.1, by omega⟩ := by
    ext; dsimp [qp]; omega
  have hpq := hparam q
  have hpq' := hparam q'
  have hqp := hparam qp
  dsimp only at hpq hpq' hqp ⊢
  have h1 : (off + q.1 = off + q'.1) ↔ ((q : ℕ) = (q' : ℕ)) := by omega
  have h2 : (off + q.1 + 1 = off + q'.1) ↔ ((q : ℕ) + 1 = (q' : ℕ)) := by omega
  have h3 : (off + q'.1 + 1 = off + q.1) ↔ ((q' : ℕ) + 1 = (q : ℕ)) := by omega
  simp only [h1, h2, h3]
  rw [hfin, hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2,
    hpq'.1, hpq'.2.1, hpq'.2.2.1, hpq'.2.2.2, hqp.2.1]

/-- Contiguous length-$W$ sub-sequence of a finite block sequence starting at block index $a$. -/
def blockSlice {D K W : ℕ} (sigma : FiniteBlockSeq D K) (a : ℕ) (ha : a + W ≤ K) :
    FiniteBlockSeq D W :=
  fun j ↦ sigma ⟨a + j.1, by omega⟩

lemma blockSlice_def {D K W : ℕ} (sigma : FiniteBlockSeq D K) (a : ℕ) (ha : a + W ≤ K) :
    blockSlice sigma a ha = fun j ↦ sigma ⟨a + j.1, by omega⟩ := by rfl

@[simp] lemma blockSlice_apply {D K W : ℕ} (sigma : FiniteBlockSeq D K) (a : ℕ)
    (ha : a + W ≤ K) (j : Fin W) :
    blockSlice sigma a ha j = sigma ⟨a + j.1, by omega⟩ := by rfl

/-- Total resonator offset preceding block index $a$ in a finite block sequence. -/
def sliceOffset {D K : ℕ} (blocks : Fin D → ResonatorBlock) (sigma : FiniteBlockSeq D K)
    (a : ℕ) : ℕ :=
  ∑ r ∈ Finset.filter (fun r : Fin K ↦ (r : ℕ) < a) Finset.univ, (blocks (sigma r)).len

lemma sliceOffset_def {D K : ℕ} (blocks : Fin D → ResonatorBlock) (sigma : FiniteBlockSeq D K)
    (a : ℕ) :
    sliceOffset blocks sigma a =
      ∑ r ∈ Finset.filter (fun r : Fin K ↦ (r : ℕ) < a) Finset.univ, (blocks (sigma r)).len := by
  rfl

lemma sliceOffset_add_totalResonators_le {D K W : ℕ} (blocks : Fin D → ResonatorBlock)
    (sigma : FiniteBlockSeq D K) (a : ℕ) (ha : a + W ≤ K) :
    sliceOffset blocks sigma a + totalResonators blocks (blockSlice sigma a ha) ≤
      totalResonators blocks sigma := by
  let S₁ := Finset.filter (fun r : Fin K ↦ (r : ℕ) < a) Finset.univ
  let f : Fin W ↪ Fin K := ⟨fun j ↦ ⟨a + j.1, by omega⟩, fun j₁ j₂ h ↦ by
    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)⟩
  have hf_val : ∀ j : Fin W, (f j : ℕ) = a + j.1 := fun _ ↦ rfl
  let S₂ := Finset.map f Finset.univ
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_map.mp hr₂ with ⟨j, _, rfl⟩
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁
    rw [hf_val] at hr₁
    omega
  have hsum2 : ∑ r ∈ S₂, (blocks (sigma r)).len =
      totalResonators blocks (blockSlice sigma a ha) := by
    rw [Finset.sum_map, totalResonators_def]
    rfl
  rw [sliceOffset, ← hsum2, ← Finset.sum_union hdisj, totalResonators_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _

private lemma sliceOffset_add_blockOffset {D K W : ℕ} (blocks : Fin D → ResonatorBlock)
    (sigma : FiniteBlockSeq D K) {a : ℕ} (ha : a + W ≤ K) (j : Fin W) :
    sliceOffset blocks sigma a + blockOffset blocks (blockSlice sigma a ha) j =
      blockOffset blocks sigma ⟨a + j.1, by omega⟩ := by
  let S₁ := Finset.filter (fun r : Fin K ↦ (r : ℕ) < a) Finset.univ
  let f : Fin W ↪ Fin K := ⟨fun k ↦ ⟨a + k.1, by omega⟩, fun k₁ k₂ h ↦ by
    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)⟩
  have hf_val : ∀ k : Fin W, (f k : ℕ) = a + k.1 := fun _ ↦ rfl
  let S₂ := Finset.map f (Finset.filter (· < j) Finset.univ)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_map.mp hr₂ with ⟨k, _, rfl⟩
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁
    rw [hf_val] at hr₁
    omega
  have hunion : S₁ ∪ S₂ =
      Finset.filter (· < (⟨a + j.1, by omega⟩ : Fin K)) Finset.univ := by
    ext r
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.lt_def, Fin.ext_iff]
    constructor
    · rintro (hr | ⟨k, hk, hkr⟩)
      · exact Nat.lt_of_lt_of_le hr (Nat.le_add_right a j.1)
      · rw [hf_val] at hkr; omega
    · intro hr
      by_cases hra : (r : ℕ) < a
      · exact Or.inl hra
      · refine Or.inr ⟨⟨(r : ℕ) - a, by omega⟩, by dsimp; omega, ?_⟩
        rw [hf_val]; dsimp; omega
  rw [sliceOffset, blockOffset_def, blockOffset_def, ← hunion, Finset.sum_union hdisj,
    Finset.sum_map]
  rfl

lemma unrollFiniteBlocks_blockSlice_params {D K W : ℕ} (blocks : Fin D → ResonatorBlock)
    (sigma : FiniteBlockSeq D K) {a : ℕ} (ha : a + W ≤ K)
    (q : Fin (totalResonators blocks (blockSlice sigma a ha))) :
    let i : Fin (totalResonators blocks sigma) :=
      ⟨sliceOffset blocks sigma a + q.1,
        lt_of_lt_of_le (Nat.add_lt_add_left q.2 _)
          (sliceOffset_add_totalResonators_le blocks sigma a ha)⟩
    let cσ := unrollFiniteBlocks blocks sigma
    let cτ := unrollFiniteBlocks blocks (blockSlice sigma a ha)
    cσ.ell i = cτ.ell q ∧ cσ.spacing i = cτ.spacing q ∧
      cσ.speed i = cτ.speed q ∧ cσ.gamma i = cτ.gamma q := by
  let τ := blockSlice sigma a ha
  let p := locateBlockResonator blocks τ q
  have hq_spec := locateBlockResonator_spec blocks τ q
  have hp1_lt : a + p.1.1 < K := by omega
  let j' : Fin K := ⟨a + p.1.1, hp1_lt⟩
  let k' : Fin (blocks (sigma j')).len := ⟨p.2.1, p.2.2⟩
  let i : Fin (totalResonators blocks sigma) :=
    ⟨sliceOffset blocks sigma a + q.1,
      lt_of_lt_of_le (Nat.add_lt_add_left q.2 _)
        (sliceOffset_add_totalResonators_le blocks sigma a ha)⟩
  have hi_eq : i =
      ⟨blockOffset blocks sigma j' + (k' : ℕ),
        lt_of_lt_of_le (Nat.add_lt_add_left k'.2 _)
          (blockOffset_add_len_le_totalResonators blocks sigma j')⟩ := by
    ext
    dsimp [i, j', k']
    rw [hq_spec, ← Nat.add_assoc, sliceOffset_add_blockOffset blocks sigma ha p.1]
  have hloc : locateBlockResonator blocks sigma i = ⟨j', k'⟩ := by
    rw [hi_eq, locateBlockResonator_offset_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unrollFiniteBlocks_ell, unrollFiniteBlocks_ell, hloc]; rfl
  · rw [unrollFiniteBlocks_spacing, unrollFiniteBlocks_spacing, hloc]; rfl
  · rw [unrollFiniteBlocks_speed, unrollFiniteBlocks_speed, hloc]; rfl
  · rw [unrollFiniteBlocks_gamma, unrollFiniteBlocks_gamma, hloc]; rfl

lemma abs_eigCount_blockSlice_sub_le {D K W : ℕ} (blocks : Fin D → ResonatorBlock)
    (sigma : FiniteBlockSeq D K) {a : ℕ} (ha : a + W ≤ K) (lambda : ℝ) :
    |(eigCount (isHermitian_macroMatrix blocks sigma) lambda : ℤ) -
        (eigCount (isHermitian_macroMatrix blocks (blockSlice sigma a ha)) lambda : ℤ)| ≤
      ((totalResonators blocks sigma -
        totalResonators blocks (blockSlice sigma a ha) : ℕ) : ℤ) + 2 := by
  let τ := blockSlice sigma a ha
  let f : Fin (totalResonators blocks τ) ↪ Fin (totalResonators blocks sigma) :=
    ⟨fun q ↦ ⟨sliceOffset blocks sigma a + q.1,
      lt_of_lt_of_le (Nat.add_lt_add_left q.2 _)
        (sliceOffset_add_totalResonators_le blocks sigma a ha)⟩,
    fun q₁ q₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hsub_le := abs_eigCount_submatrix_sub_le (isHermitian_macroMatrix blocks sigma) f lambda
  let S := Finset.filter
    (fun q : Fin (totalResonators blocks τ) ↦
      (q : ℕ) = 0 ∨ (q : ℕ) + 1 = totalResonators blocks τ)
    Finset.univ
  have hS_card : S.card ≤ 2 := by
    by_cases hN0 : totalResonators blocks τ = 0
    · have hem : S = ∅ := by ext q; exact absurd q.2 (by omega)
      simp [hem]
    · have hNpos : 0 < totalResonators blocks τ := Nat.pos_of_ne_zero hN0
      let q0 : Fin (totalResonators blocks τ) := ⟨0, hNpos⟩
      let q1 : Fin (totalResonators blocks τ) := ⟨totalResonators blocks τ - 1, by omega⟩
      have hsub : S ⊆ {q0, q1} := by
        intro q hq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, q0, q1] at hq ⊢
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hrows : ∀ q ∉ S, ∀ q' : Fin (totalResonators blocks τ),
      ((macroMatrix blocks sigma).submatrix f f) q q' = macroMatrix blocks τ q q' := by
    intro q hq q'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hq
    dsimp only [τ] at hq ⊢
    rw [Matrix.submatrix_apply, macroMatrix, macroMatrix]
    exact symmWeightedCapacitance_shift_interior _ _ (sliceOffset blocks sigma a)
      (sliceOffset_add_totalResonators_le blocks sigma a ha)
      (fun r ↦ unrollFiniteBlocks_blockSlice_params blocks sigma ha r)
      (Nat.pos_of_ne_zero hq.1) (by omega) q'
  have hrow_le := abs_eigCount_sub_le_rows
    ((isHermitian_macroMatrix blocks sigma).submatrix f) (isHermitian_macroMatrix blocks τ)
    S hrows lambda
  have hdiff := abs_sub_le (eigCount (isHermitian_macroMatrix blocks sigma) lambda : ℤ)
    (eigCount ((isHermitian_macroMatrix blocks sigma).submatrix f) lambda : ℤ)
    (eigCount (isHermitian_macroMatrix blocks τ) lambda : ℤ)
  simp only [Fintype.card_fin] at hsub_le
  dsimp only [τ] at hsub_le
  linarith [show (S.card : ℤ) ≤ 2 from Int.ofNat_le.mpr hS_card]

/-- The $r$-th $L$-block segment of a finite block sequence of length $L \cdot m$. -/
def seg {D L m : ℕ} (tau : FiniteBlockSeq D (L * m)) (r : Fin m) : FiniteBlockSeq D L :=
  blockSlice tau (r.1 * L) (by nlinarith [r.2])

lemma seg_def {D L m : ℕ} (tau : FiniteBlockSeq D (L * m)) (r : Fin m) :
    seg tau r = blockSlice tau (r.1 * L) (by nlinarith [r.2]) := by rfl

@[simp] lemma seg_apply {D L m : ℕ} (tau : FiniteBlockSeq D (L * m)) (r : Fin m)
    (j : Fin L) :
    seg tau r j = tau ⟨r.1 * L + j.1, by nlinarith [r.2, j.2]⟩ := by rfl

private def prodMulEquiv (L m : ℕ) (hL : 0 < L) : Fin m × Fin L ≃ Fin (L * m) where
  toFun p := ⟨p.1.1 * L + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun i :=
    ⟨⟨i.1 / L, Nat.div_lt_of_lt_mul (by have hi : i.1 < L * m := i.2; nlinarith)⟩,
      ⟨i.1 % L, Nat.mod_lt _ hL⟩⟩
  left_inv p := by
    ext <;> dsimp
    · rw [Nat.mul_comm p.1.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_comm p.1.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv i := by
    ext
    dsimp
    rw [Nat.mul_comm, Nat.div_add_mod]

lemma totalResonators_mul_eq_sum {D L m : ℕ} (hL : 0 < L)
    (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D (L * m)) :
    totalResonators blocks tau = ∑ r : Fin m, totalResonators blocks (seg tau r) := by
  rw [totalResonators_def, (Fintype.sum_equiv (prodMulEquiv L m hL)
    (fun p ↦ (blocks (tau (prodMulEquiv L m hL p))).len)
    (fun j ↦ (blocks (tau j)).len) fun _ ↦ rfl).symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ ↦ rfl

private lemma sliceOffset_mul_eq_sum {D L m : ℕ} (hL : 0 < L)
    (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D (L * m)) (r : Fin m) :
    sliceOffset blocks tau (r.1 * L) =
      ∑ s ∈ Finset.filter (· < r) Finset.univ, totalResonators blocks (seg tau s) := by
  rw [sliceOffset, Finset.sum_filter, (Fintype.sum_equiv (prodMulEquiv L m hL)
    (fun p ↦ if (prodMulEquiv L m hL p : ℕ) < r.1 * L
      then (blocks (tau (prodMulEquiv L m hL p))).len else 0)
    (fun j ↦ if (j : ℕ) < r.1 * L then (blocks (tau j)).len else 0) fun _ ↦ rfl).symm,
    Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hiff : ∀ j : Fin L, (s.1 * L + j.1 < r.1 * L) ↔ (s < r) := fun j ↦ by
    constructor
    · intro h
      by_contra hle
      have hge : r.1 ≤ s.1 := Fin.not_lt.mp hle
      nlinarith
    · intro h
      have h1 : s.1 + 1 ≤ r.1 := h
      nlinarith [j.2]
  dsimp [prodMulEquiv]
  by_cases hs : s < r
  · simp only [hs, ↓reduceIte, totalResonators_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [(hiff j).mpr hs, ↓reduceIte]
    rfl
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hneg : ¬(s.1 * L + j.1 < r.1 * L) := mt (hiff j).mp hs
    simp only [hneg, ↓reduceIte]

lemma sliceOffset_mul_add_len_le {D L m : ℕ} (hL : 0 < L)
    (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D (L * m)) {r₁ r₂ : Fin m}
    (hlt : r₁ < r₂) :
    sliceOffset blocks tau (r₁.1 * L) + totalResonators blocks (seg tau r₁) ≤
      sliceOffset blocks tau (r₂.1 * L) := by
  rw [sliceOffset_mul_eq_sum hL, sliceOffset_mul_eq_sum hL]
  have hsub : insert r₁ (Finset.filter (· < r₁) Finset.univ) ⊆
      Finset.filter (· < r₂) Finset.univ := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases hs with rfl | hs
    · exact hlt
    · exact lt_trans hs hlt
  calc (∑ s ∈ Finset.filter (· < r₁) Finset.univ, totalResonators blocks (seg tau s)) +
        totalResonators blocks (seg tau r₁)
      = ∑ s ∈ insert r₁ (Finset.filter (· < r₁) Finset.univ),
          totalResonators blocks (seg tau s) := by
        rw [Finset.sum_insert (by simp), add_comm]
    _ ≤ ∑ s ∈ Finset.filter (· < r₂) Finset.univ, totalResonators blocks (seg tau s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

lemma abs_eigCount_mul_seg_sub_le {D L m : ℕ} (hL : 0 < L)
    (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D (L * m)) (lambda : ℝ) :
    |(eigCount (isHermitian_macroMatrix blocks tau) lambda : ℤ) -
        ∑ r : Fin m, (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℤ)| ≤
      2 * (m : ℤ) := by
  let toFin : (Σ r : Fin m, Fin (totalResonators blocks (seg tau r))) →
      Fin (totalResonators blocks tau) := fun x ↦
    ⟨sliceOffset blocks tau (x.1.1 * L) + x.2.1,
      lt_of_lt_of_le (Nat.add_lt_add_left x.2.2 _)
        (sliceOffset_add_totalResonators_le blocks tau (x.1.1 * L) (by nlinarith [x.1.2]))⟩
  have hinj : Function.Injective toFin := by
    rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ h
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hval : sliceOffset blocks tau (r₁.1 * L) + q₁.1 =
          sliceOffset blocks tau (r₂.1 * L) + q₂.1 := congrArg Fin.val h
      have hle := sliceOffset_mul_add_len_le hL blocks tau hlt
      omega
    · have hval : sliceOffset blocks tau (r₁.1 * L) + q₁.1 =
          sliceOffset blocks tau (r₁.1 * L) + q₂.1 := congrArg Fin.val h
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · have hval : sliceOffset blocks tau (r₁.1 * L) + q₁.1 =
          sliceOffset blocks tau (r₂.1 * L) + q₂.1 := congrArg Fin.val h
      have hle := sliceOffset_mul_add_len_le hL blocks tau hgt
      omega
  have hcard : Fintype.card (Σ r : Fin m, Fin (totalResonators blocks (seg tau r))) =
      Fintype.card (Fin (totalResonators blocks tau)) := by
    rw [Fintype.card_sigma, Fintype.card_fin, totalResonators_mul_eq_sum hL]
    simp
  let e : (Σ r : Fin m, Fin (totalResonators blocks (seg tau r))) ≃
      Fin (totalResonators blocks tau) :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨hinj, hcard⟩)
  have he_val : ∀ (r : Fin m) (q : Fin (totalResonators blocks (seg tau r))),
      (e ⟨r, q⟩ : ℕ) = sliceOffset blocks tau (r.1 * L) + q.1 := fun _ _ ↦ rfl
  let A := (macroMatrix blocks tau).submatrix e e
  let hA := (isHermitian_macroMatrix blocks tau).submatrix e.toEmbedding
  let M : ∀ r : Fin m, Matrix (Fin (totalResonators blocks (seg tau r)))
      (Fin (totalResonators blocks (seg tau r))) ℝ := fun r ↦ macroMatrix blocks (seg tau r)
  let hM : ∀ r : Fin m, (M r).IsHermitian := fun r ↦ isHermitian_macroMatrix blocks (seg tau r)
  let B := Matrix.blockDiagonal' M
  have hB : B.IsHermitian := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    by_cases hr : r₁ = r₂
    · subst r₂
      simp only [Matrix.conjTranspose_apply, B, Matrix.blockDiagonal'_apply_eq, star_trivial]
      exact ((hM r₁).apply q₂ q₁).symm
    · simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ hr,
        Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hr)]
  let S : Finset (Σ r : Fin m, Fin (totalResonators blocks (seg tau r))) :=
    Finset.univ.sigma fun r : Fin m ↦
      Finset.filter (fun q : Fin (totalResonators blocks (seg tau r)) ↦
        (q : ℕ) = 0 ∨ (q : ℕ) + 1 = totalResonators blocks (seg tau r)) Finset.univ
  have hS_card : S.card ≤ 2 * m := by
    rw [Finset.card_sigma]
    calc ∑ r : Fin m, (Finset.filter (fun q : Fin (totalResonators blocks (seg tau r)) ↦
            (q : ℕ) = 0 ∨ (q : ℕ) + 1 = totalResonators blocks (seg tau r)) Finset.univ).card
        ≤ ∑ _r : Fin m, 2 := Finset.sum_le_sum fun r _ ↦ by
          have hpos : 0 < totalResonators blocks (seg tau r) :=
            lt_of_lt_of_le hL (le_totalResonators blocks (seg tau r))
          let q0 : Fin (totalResonators blocks (seg tau r)) := ⟨0, hpos⟩
          let q1 : Fin (totalResonators blocks (seg tau r)) :=
            ⟨totalResonators blocks (seg tau r) - 1, by omega⟩
          refine (Finset.card_le_card (t := {q0, q1}) fun q hq ↦ ?_).trans Finset.card_le_two
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, q0, q1] at hq ⊢
          omega
      _ = 2 * m := by simp [mul_comm]
  have hrows : ∀ x ∉ S, ∀ y, A x y = B x y := by
    rintro ⟨r, q⟩ hx ⟨r', q'⟩
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, not_or] at hx
    have hq0 : 0 < (q : ℕ) := Nat.pos_of_ne_zero hx.1
    have hq1 : (q : ℕ) + 1 < totalResonators blocks (seg tau r) := by omega
    have ha : r.1 * L + L ≤ L * m := by nlinarith [r.2]
    have hle : sliceOffset blocks tau (r.1 * L) + totalResonators blocks (seg tau r) ≤
        totalResonators blocks tau := sliceOffset_add_totalResonators_le blocks tau (r.1 * L) ha
    dsimp only [A]
    rw [Matrix.submatrix_apply, macroMatrix]
    by_cases hr : r = r'
    · subst r'
      simp only [B, Matrix.blockDiagonal'_apply_eq, M, macroMatrix]
      have he_q : e ⟨r, q⟩ = ⟨sliceOffset blocks tau (r.1 * L) + q.1, by omega⟩ := rfl
      have he_q' : e ⟨r, q'⟩ = ⟨sliceOffset blocks tau (r.1 * L) + q'.1, by omega⟩ := rfl
      rw [he_q, he_q']
      exact symmWeightedCapacitance_shift_interior _ _ (sliceOffset blocks tau (r.1 * L)) hle
        (fun t ↦ unrollFiniteBlocks_blockSlice_params blocks tau ha t) hq0 hq1 q'
    · dsimp only [B]
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hr]
      have he0 : 0 < (e ⟨r, q⟩ : ℕ) := by rw [he_val]; omega
      have he1 : (e ⟨r, q⟩ : ℕ) + 1 < totalResonators blocks tau := by rw [he_val]; omega
      rw [symmWeightedCapacitance_interior_apply _ he0 he1 (e ⟨r', q'⟩)]
      have hdisj : (e ⟨r, q⟩ : ℕ) ≠ (e ⟨r', q'⟩ : ℕ) ∧
          (e ⟨r, q⟩ : ℕ) + 1 ≠ (e ⟨r', q'⟩ : ℕ) ∧
          (e ⟨r', q'⟩ : ℕ) + 1 ≠ (e ⟨r, q⟩ : ℕ) := by
        rw [he_val, he_val]
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · have hgap := sliceOffset_mul_add_len_le hL blocks tau hlt
          omega
        · have hgap := sliceOffset_mul_add_len_le hL blocks tau hgt
          omega
      simp [hdisj.1, hdisj.2.1, hdisj.2.2]
  have hrow_le := abs_eigCount_sub_le_rows hA hB S hrows lambda
  rw [eigCount_submatrix_equiv (isHermitian_macroMatrix blocks tau) e lambda,
    eigCount_blockDiagonal' hM hB lambda] at hrow_le
  push_cast at hrow_le
  exact hrow_le.trans (Int.ofNat_le.mpr hS_card)

private def seqMulEquiv (D L m : ℕ) (hL : 0 < L) :
    FiniteBlockSeq D (L * m) ≃ (Fin m → FiniteBlockSeq D L) where
  toFun tau r := seg tau r
  invFun sig i := sig ((prodMulEquiv L m hL).symm i).1 ((prodMulEquiv L m hL).symm i).2
  left_inv tau := by
    funext i
    dsimp [seg, blockSlice, prodMulEquiv]
    congr 1
    exact Fin.ext (Nat.div_add_mod' (i : ℕ) L)
  right_inv sig := by
    ext r j
    dsimp [seg, blockSlice]
    have hp := (prodMulEquiv L m hL).symm_apply_apply (r, j)
    change (prodMulEquiv L m hL).symm ⟨r.1 * L + j.1, _⟩ = (r, j) at hp
    rw [hp]

private lemma macroWeight_mul_eq_prod {D L m : ℕ} (hL : 0 < L) (p : Fin D → ℝ)
    (tau : FiniteBlockSeq D (L * m)) :
    macroWeight p tau = ∏ r : Fin m, macroWeight p (seg tau r) := by
  rw [macroWeight, (Fintype.prod_equiv (prodMulEquiv L m hL)
    (fun q ↦ p (tau (prodMulEquiv L m hL q))) (fun i ↦ p (tau i)) fun _ ↦ rfl).symm,
    Fintype.prod_prod_type]
  rfl

private lemma sum_macroWeight_seg_fn {D L m : ℕ} (hL : 0 < L) {p : Fin D → ℝ}
    (hp_sum : ∑ d, p d = 1) (F : FiniteBlockSeq D L → ℝ) :
    ∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau * ∑ r : Fin m, F (seg tau r) =
      (m : ℝ) * ∑ sig : FiniteBlockSeq D L, macroWeight p sig * F sig := by
  calc ∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau * ∑ r : Fin m, F (seg tau r)
      = ∑ r : Fin m, ∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau * F (seg tau r) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ r : Fin m, ∑ g : Fin m → FiniteBlockSeq D L,
          (∏ s : Fin m, macroWeight p (g s)) * F (g r) := by
        refine Finset.sum_congr rfl fun r _ ↦
          Fintype.sum_equiv (seqMulEquiv D L m hL) _ _ fun tau ↦ ?_
        rw [macroWeight_mul_eq_prod hL]; rfl
    _ = ∑ r : Fin m, ∑ sig : FiniteBlockSeq D L, macroWeight p sig * F sig := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hprod : ∀ g : Fin m → FiniteBlockSeq D L,
            (∏ s : Fin m, macroWeight p (g s)) * F (g r) =
              ∏ s : Fin m, (if s = r then macroWeight p (g s) * F (g s)
                else macroWeight p (g s)) := fun g ↦ by
          have hite : ∀ s : Fin m, (if s = r then macroWeight p (g s) * F (g s)
              else macroWeight p (g s)) =
              macroWeight p (g s) * (if s = r then F (g s) else 1) := fun s ↦ by
            split_ifs <;> simp
          simp only [hite, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        simp_rw [hprod]
        rw [← Fintype.prod_sum fun s sig ↦
          if s = r then macroWeight p sig * F sig else macroWeight p sig]
        rw [Finset.prod_eq_single r]
        · simp
        · intro s _ hs; simp only [hs, ↓reduceIte, sum_macroWeight hp_sum]
        · intro hmem; exact absurd (Finset.mem_univ r) hmem
    _ = (m : ℝ) * ∑ sig : FiniteBlockSeq D L, macroWeight p sig * F sig := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma expectedMacroLen_mul {D L m : ℕ} (hL : 0 < L) (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_sum : ∑ d, p d = 1) :
    expectedMacroLen blocks p (L * m) = (m : ℝ) * expectedMacroLen blocks p L := by
  simp_rw [expectedMacroLen, totalResonators_mul_eq_sum hL, Nat.cast_sum]
  exact sum_macroWeight_seg_fn hL hp_sum fun sig ↦ (totalResonators blocks sig : ℝ)

private lemma abs_macroApproxCDF_mul_sub_le {D L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d)
    (hp_sum : ∑ d, p d = 1) (lambda : ℝ) :
    |macroApproxCDF blocks p (L * m) lambda - macroApproxCDF blocks p L lambda| ≤ 2 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdenL_le : (L : ℝ) ≤ expectedMacroLen blocks p L :=
    le_expectedMacroLen blocks hp_nonneg hp_sum L
  have hdenL : 0 < expectedMacroLen blocks p L := lt_of_lt_of_le hLpos hdenL_le
  have hdenM : expectedMacroLen blocks p (L * m) = (m : ℝ) * expectedMacroLen blocks p L :=
    expectedMacroLen_mul hL blocks hp_sum
  let numL := ∑ sig : FiniteBlockSeq D L,
    macroWeight p sig * (eigCount (isHermitian_macroMatrix blocks sig) lambda : ℝ)
  have hnumM : (m : ℝ) * numL = ∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau *
      ∑ r : Fin m, (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℝ) :=
    (sum_macroWeight_seg_fn hL hp_sum fun sig ↦
      (eigCount (isHermitian_macroMatrix blocks sig) lambda : ℝ)).symm
  have hdiff_eq : macroApproxCDF blocks p (L * m) lambda - macroApproxCDF blocks p L lambda =
      (∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau *
        ((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) -
          ∑ r : Fin m, (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℝ))) /
        ((m : ℝ) * expectedMacroLen blocks p L) := by
    rw [macroApproxCDF, macroApproxCDF, hdenM]
    have hnum_sub : (∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau *
          (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) - (m : ℝ) * numL =
        ∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau *
          ((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) -
            ∑ r : Fin m, (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℝ)) := by
      rw [hnumM, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun tau _ ↦ by ring
    rw [show numL / expectedMacroLen blocks p L =
        ((m : ℝ) * numL) / ((m : ℝ) * expectedMacroLen blocks p L) from
        (mul_div_mul_left _ _ hmpos.ne').symm, ← sub_div, hnum_sub]
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hmpos hdenL)]
  have hnum_le : |∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau *
      ((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) -
        ∑ r : Fin m, (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℝ))| ≤
      2 * (m : ℝ) := by
    calc |∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau * _|
        ≤ ∑ tau : FiniteBlockSeq D (L * m), |macroWeight p tau * _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau * (2 * (m : ℝ)) := by
          refine Finset.sum_le_sum fun tau _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (macroWeight_nonneg hp_nonneg tau)]
          refine mul_le_mul_of_nonneg_left ?_ (macroWeight_nonneg hp_nonneg tau)
          exact_mod_cast abs_eigCount_mul_seg_sub_le hL blocks tau lambda
      _ = 2 * (m : ℝ) := by rw [← Finset.sum_mul, sum_macroWeight hp_sum, one_mul]
  calc |∑ tau : FiniteBlockSeq D (L * m), macroWeight p tau * _| /
        ((m : ℝ) * expectedMacroLen blocks p L)
      ≤ (2 * (m : ℝ)) / ((m : ℝ) * expectedMacroLen blocks p L) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hmpos hdenL).le
    _ = 2 / expectedMacroLen blocks p L := by
        rw [mul_comm (2 : ℝ) (m : ℝ), mul_div_mul_left _ _ hmpos.ne']
    _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hLpos hdenL_le

private lemma abs_macroApproxCDF_sub_le {D L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d)
    (hp_sum : ∑ d, p d = 1) (lambda : ℝ) :
    |macroApproxCDF blocks p L₁ lambda - macroApproxCDF blocks p L₂ lambda| ≤
      2 / (L₁ : ℝ) + 2 / (L₂ : ℝ) := by
  have h1 := abs_macroApproxCDF_mul_sub_le hL₁ hL₂ blocks hp_nonneg hp_sum lambda
  have h2 := abs_macroApproxCDF_mul_sub_le hL₂ hL₁ blocks hp_nonneg hp_sum lambda
  rw [Nat.mul_comm L₂ L₁] at h2
  calc |macroApproxCDF blocks p L₁ lambda - macroApproxCDF blocks p L₂ lambda|
      ≤ |macroApproxCDF blocks p L₁ lambda - macroApproxCDF blocks p (L₁ * L₂) lambda| +
          |macroApproxCDF blocks p (L₁ * L₂) lambda - macroApproxCDF blocks p L₂ lambda| :=
        abs_sub_le _ _ _
    _ = |macroApproxCDF blocks p (L₁ * L₂) lambda - macroApproxCDF blocks p L₁ lambda| +
          |macroApproxCDF blocks p (L₁ * L₂) lambda - macroApproxCDF blocks p L₂ lambda| := by
        rw [abs_sub_comm (macroApproxCDF blocks p L₁ lambda)]
    _ ≤ 2 / (L₁ : ℝ) + 2 / (L₂ : ℝ) := add_le_add h1 h2

/-! ### Deterministic Limiting Cumulative Density of States and Limiting Spectral Measure -/

/-- Deterministic limiting cumulative density of states
$\lambda \mapsto D(\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}, (-\infty, \lambda])$
defined as the macro-block limit $\lim_{L \to \infty} \mathbb{E}[N_L]^{-1} \sum_{\tau} p(\tau)
\#\{\mu \in \sigma(\mathcal{C}^\gamma_{\mathrm{symm}}(\tau)) : \mu \le \lambda\}$. -/
def limitingCDF {D : ℕ} (blocks : Fin D → ResonatorBlock) (p : Fin D → ℝ) (lambda : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun L : ℕ ↦ macroApproxCDF blocks p L lambda

lemma tendsto_macroApproxCDF_limitingCDF {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) (lambda : ℝ) :
    Filter.Tendsto (fun L : ℕ ↦ macroApproxCDF blocks p L lambda) Filter.atTop
      (nhds (limitingCDF blocks p lambda)) := by
  have hcauchy : CauchySeq fun L : ℕ ↦ macroApproxCDF blocks p L lambda := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hm_pos : 0 < m := by omega
    have hn_pos : 0 < n := by omega
    have hle := abs_macroApproxCDF_sub_le hm_pos hn_pos blocks hp_nonneg hp_sum lambda
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2m : 2 / (m : ℝ) ≤ 2 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN1 (by exact_mod_cast hm)
    have h2n : 2 / (n : ℝ) ≤ 2 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hN1 (by exact_mod_cast hn)
    have h4 : 2 / ((N : ℝ) + 1) + 2 / ((N : ℝ) + 1) = 4 * (1 / ((N : ℝ) + 1)) := by ring
    linarith
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

lemma abs_macroApproxCDF_sub_limitingCDF_le {D L : ℕ} (hL : 0 < L)
    (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d)
    (hp_sum : ∑ d, p d = 1) (lambda : ℝ) :
    |macroApproxCDF blocks p L lambda - limitingCDF blocks p lambda| ≤ 2 / (L : ℝ) := by
  have ht := tendsto_macroApproxCDF_limitingCDF blocks hp_nonneg hp_sum lambda
  have ht2 : Filter.Tendsto (fun L₂ : ℕ ↦
      |macroApproxCDF blocks p L lambda - macroApproxCDF blocks p L₂ lambda| - 2 / (L₂ : ℝ))
      Filter.atTop (nhds (|macroApproxCDF blocks p L lambda - limitingCDF blocks p lambda| - 0)) :=
    ((tendsto_const_nhds.sub ht).abs).sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at ht2
  exact le_of_tendsto ht2 (Filter.eventually_atTop.mpr ⟨1, fun L₂ hL₂ ↦ by
    have hle := abs_macroApproxCDF_sub_le hL hL₂ blocks hp_nonneg hp_sum lambda
    linarith⟩)

lemma monotone_limitingCDF {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    Monotone (limitingCDF blocks p) := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto
    (tendsto_macroApproxCDF_limitingCDF blocks hp_nonneg hp_sum x)
    (tendsto_macroApproxCDF_limitingCDF blocks hp_nonneg hp_sum y)
    (Filter.eventually_atTop.mpr ⟨1, fun L hL ↦
      monotone_macroApproxCDF blocks hp_nonneg hp_sum hL hxy⟩)

lemma limitingCDF_eq_zero_of_lt {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {lambda : ℝ} (hlam : lambda < -spectralBound blocks) :
    limitingCDF blocks p lambda = 0 :=
  tendsto_nhds_unique (tendsto_macroApproxCDF_limitingCDF blocks hp_nonneg hp_sum lambda)
    (tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨0, fun L _ ↦
      macroApproxCDF_eq_zero_of_lt blocks p L hlam⟩))

lemma limitingCDF_eq_one_of_ge {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {lambda : ℝ} (hlam : spectralBound blocks ≤ lambda) :
    limitingCDF blocks p lambda = 1 :=
  tendsto_nhds_unique (tendsto_macroApproxCDF_limitingCDF blocks hp_nonneg hp_sum lambda)
    (tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨1, fun _ hL ↦
      macroApproxCDF_eq_one_of_ge blocks hp_nonneg hp_sum hL hlam⟩))

lemma continuous_limitingCDF {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    Continuous (limitingCDF blocks p) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 5 by positivity)
  let L := N + 1
  have hL : 0 < L := Nat.succ_pos N
  obtain ⟨δ, hδ_pos, hjump⟩ := exists_delta_macroApproxCDF_jump_le blocks hp_nonneg hp_sum hL x₀
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hmono := monotone_limitingCDF blocks hp_nonneg hp_sum
  have hlo : limitingCDF blocks p (x₀ - δ) ≤ limitingCDF blocks p x :=
    hmono (by linarith [abs_lt.mp hx])
  have hhi : limitingCDF blocks p x ≤ limitingCDF blocks p (x₀ + δ) :=
    hmono (by linarith [abs_lt.mp hx])
  have hlo0 : limitingCDF blocks p (x₀ - δ) ≤ limitingCDF blocks p x₀ := hmono (by linarith)
  have hhi0 : limitingCDF blocks p x₀ ≤ limitingCDF blocks p (x₀ + δ) := hmono (by linarith)
  have herr_hi := abs_le.mp
    (abs_macroApproxCDF_sub_limitingCDF_le hL blocks hp_nonneg hp_sum (x₀ + δ))
  have herr_lo := abs_le.mp
    (abs_macroApproxCDF_sub_limitingCDF_le hL blocks hp_nonneg hp_sum (x₀ - δ))
  have h5 : 2 / (L : ℝ) + 1 / (L : ℝ) + 2 / (L : ℝ) < ε := by
    have hcast : ((N : ℝ) + 1) = (L : ℝ) := by norm_cast
    have hsum : 2 / (L : ℝ) + 1 / (L : ℝ) + 2 / (L : ℝ) = 5 * (1 / ((N : ℝ) + 1)) := by
      rw [hcast]; ring
    linarith
  rw [abs_lt]
  constructor <;> linarith

private def limitingStieltjes {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    StieltjesFunction ℝ where
  toFun := limitingCDF blocks p
  mono' := monotone_limitingCDF blocks hp_nonneg hp_sum
  right_continuous' _ :=
    (continuous_limitingCDF blocks hp_nonneg hp_sum).continuousAt.continuousWithinAt

private lemma tendsto_limitingStieltjes_atBot {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    Filter.Tendsto (limitingStieltjes blocks hp_nonneg hp_sum) Filter.atBot (𝓝 0) :=
  tendsto_nhds_of_eventually_eq (Filter.eventually_atBot.mpr
    ⟨-spectralBound blocks - 1, fun _ hx ↦
      limitingCDF_eq_zero_of_lt blocks hp_nonneg hp_sum (by linarith)⟩)

private lemma tendsto_limitingStieltjes_atTop {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    Filter.Tendsto (limitingStieltjes blocks hp_nonneg hp_sum) Filter.atTop (𝓝 1) :=
  tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr
    ⟨spectralBound blocks, fun _ hx ↦ limitingCDF_eq_one_of_ge blocks hp_nonneg hp_sum hx⟩)

private lemma isProbabilityMeasure_limitingStieltjes {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    MeasureTheory.IsProbabilityMeasure
      (limitingStieltjes blocks hp_nonneg hp_sum).measure :=
  ⟨by
    simpa using (limitingStieltjes blocks hp_nonneg hp_sum).measure_univ
      (tendsto_limitingStieltjes_atBot blocks hp_nonneg hp_sum)
      (tendsto_limitingStieltjes_atTop blocks hp_nonneg hp_sum)⟩

/-- The deterministic limiting spectral probability measure
$D(\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}, d\lambda)$ induced by
`limitingCDF`. -/
def limitingSpectralMeasure {D : ℕ} (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨(limitingStieltjes blocks hp_nonneg hp_sum).measure,
    isProbabilityMeasure_limitingStieltjes blocks hp_nonneg hp_sum⟩

/-- The cumulative distribution function of `limitingSpectralMeasure` equals `limitingCDF`. -/
@[simp] theorem cdf_limitingSpectralMeasure {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    ProbabilityTheory.cdf
        (limitingSpectralMeasure blocks hp_nonneg hp_sum : MeasureTheory.Measure ℝ) =
      limitingCDF blocks p := by
  have hcdf :
      ProbabilityTheory.cdf (limitingStieltjes blocks hp_nonneg hp_sum).measure =
        limitingStieltjes blocks hp_nonneg hp_sum :=
    ProbabilityTheory.cdf_measure_stieltjesFunction
      (limitingStieltjes blocks hp_nonneg hp_sum)
      (tendsto_limitingStieltjes_atBot blocks hp_nonneg hp_sum)
      (tendsto_limitingStieltjes_atTop blocks hp_nonneg hp_sum)
  exact congrArg (fun f : StieltjesFunction ℝ ↦ (f : ℝ → ℝ)) hcdf

/-- Continuity of the cumulative distribution function of `limitingSpectralMeasure`. -/
theorem continuous_cdf_limitingSpectralMeasure {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    Continuous (ProbabilityTheory.cdf
      (limitingSpectralMeasure blocks hp_nonneg hp_sum : MeasureTheory.Measure ℝ)) := by
  rw [cdf_limitingSpectralMeasure]
  exact continuous_limitingCDF blocks hp_nonneg hp_sum

/-- Atomlessness (`NullSingletonClass`) of the limiting spectral probability measure
$D(\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}, d\lambda)$. -/
theorem nullSingletonClass_limitingSpectralMeasure {D : ℕ} (blocks : Fin D → ResonatorBlock)
    {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    MeasureTheory.NullSingletonClass
      (limitingSpectralMeasure blocks hp_nonneg hp_sum : MeasureTheory.Measure ℝ) :=
  ⟨fun x ↦ (MeasureTheory.Measure.continuousAt_cdf_iff _ x).mp
    (continuous_cdf_limitingSpectralMeasure blocks hp_nonneg hp_sum).continuousAt⟩

end Papers.arxiv_2507_02096

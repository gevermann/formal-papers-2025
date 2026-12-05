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

public import Papers.arxiv_2507_02096.SpectralConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Ergodic Spectral Convergence for Nonreciprocal Block Disordered Systems

Formalization of the almost sure weak convergence of empirical spectral distributions for both
the $K$-truncations $(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2})_K$ and the finite
block-disordered generalised gauge capacitance matrices $\mathcal{C}^\gamma(\chi_M)$ to the
deterministic atomless limiting spectral measure
$D(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2}, d\lambda)$, together with an explicit
product-measure construction verifying non-vacuity of the i.i.d. block-sequence hypotheses, from
Section 3 of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk localisation in
non-reciprocal disordered systems* (`arXiv:2507.02096v2`), proved under standard Lean axioms.

## Main declarations

- `totalResonators_truncateBlockSeq_pos`: positivity of the total resonator count for any
  $M$-truncation $\chi_M$.
- `tendsto_empiricalSpectralCDF_operatorTruncation`, `ergodic_convergence_truncations`:
  almost sure convergence of empirical CDFs and `Matrix.spectralMeasure`s of the
  $K$-truncations $(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2})_K$.
- `tendsto_empiricalSpectralCDF_genGaugeCapacitance`, `spectral_convergence_finite_blocks`,
  `spectral_convergence_finite_blocks_symmWeighted`: almost sure convergence of empirical CDFs,
  `empiricalSpectralMeasure`, and `Matrix.spectralMeasure` for the finite systems
  $\mathcal{C}^\gamma(\chi_M)$ and $V^{1/2} J^\gamma V^{1/2}$.
- `exists_iid_biInfiniteBlockSeq`: non-vacuity construction via
  `MeasureTheory.Measure.infinitePi`.

## Source correspondence

- `\label{thm:ergodic_convergence}`: `tendsto_empiricalSpectralCDF_operatorTruncation`,
  `ergodic_convergence_truncations` (`main.tex:398-407`).
- `\label{cor:spectrapconv}`: `tendsto_empiricalSpectralCDF_genGaugeCapacitance`,
  `spectral_convergence_finite_blocks` (`main.tex:411-431`).
-/

public section

noncomputable section

open scoped BigOperators Matrix ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2507_02096

/-! ### Block Bounds, Disjoint $L$-Block Windows, and Almost Sure Macro-Averaging -/

/-- Every $M$-truncation $\chi_M \in \mathbb{L}_D(2M+1)$ contains at least one resonator. -/
theorem totalResonators_truncateBlockSeq_pos {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (M : ℕ) :
    0 < totalResonators blocks (truncateBlockSeq M chi) :=
  lt_of_lt_of_le (Nat.succ_pos (2 * M)) (le_totalResonators blocks (truncateBlockSeq M chi))

private def blockLenBound {D : ℕ} (blocks : Fin D → ResonatorBlock) : ℕ :=
  ∑ d : Fin D, (blocks d).len

private lemma one_le_blockLenBound {D : ℕ} (hD : 0 < D) (blocks : Fin D → ResonatorBlock) :
    1 ≤ blockLenBound blocks :=
  (blocks ⟨0, hD⟩).len_pos.trans_le
    (Finset.single_le_sum (f := fun d : Fin D ↦ (blocks d).len)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hD⟩ : Fin D)))

private lemma len_le_blockLenBound {D : ℕ} (blocks : Fin D → ResonatorBlock) (d : Fin D) :
    (blocks d).len ≤ blockLenBound blocks :=
  Finset.single_le_sum (f := fun d : Fin D ↦ (blocks d).len)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)

private def posBlock {D : ℕ} (chi : BiInfiniteBlockSeq D) (L t : ℕ) : FiniteBlockSeq D L :=
  fun r ↦ chi ((t : ℤ) * (L : ℤ) + (r : ℕ))

private def negBlock {D : ℕ} (chi : BiInfiniteBlockSeq D) (L t : ℕ) : FiniteBlockSeq D L :=
  fun r ↦ chi (-(((t + 1 : ℕ) : ℤ) * (L : ℤ)) + (r : ℕ))

private lemma basePos_disj (L : ℕ) :
    ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≠ t₂ → ∀ r₁ r₂ : Fin L,
      (t₁ : ℤ) * (L : ℤ) + (r₁ : ℕ) ≠ (t₂ : ℤ) * (L : ℤ) + (r₂ : ℕ) := by
  intro t₁ t₂ hne r₁ r₂ h
  have hr₁ : (r₁ : ℤ) < L := by exact_mod_cast r₁.2
  have hr₂ : (r₂ : ℤ) < L := by exact_mod_cast r₂.2
  have hr₁_nn : (0 : ℤ) ≤ (r₁ : ℕ) := Nat.cast_nonneg _
  have hr₂_nn : (0 : ℤ) ≤ (r₂ : ℕ) := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (t₁ : ℤ) + 1 ≤ t₂ := by exact_mod_cast hlt
    nlinarith
  · have : (t₂ : ℤ) + 1 ≤ t₁ := by exact_mod_cast hgt
    nlinarith

private lemma baseNeg_disj (L : ℕ) :
    ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≠ t₂ → ∀ r₁ r₂ : Fin L,
      -(((t₁ + 1 : ℕ) : ℤ) * (L : ℤ)) + (r₁ : ℕ) ≠
        -(((t₂ + 1 : ℕ) : ℤ) * (L : ℤ)) + (r₂ : ℕ) := by
  intro t₁ t₂ hne r₁ r₂ h
  have hr₁ : (r₁ : ℤ) < L := by exact_mod_cast r₁.2
  have hr₂ : (r₂ : ℤ) < L := by exact_mod_cast r₂.2
  have hr₁_nn : (0 : ℤ) ≤ (r₁ : ℕ) := Nat.cast_nonneg _
  have hr₂_nn : (0 : ℤ) ≤ (r₂ : ℕ) := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (t₁ : ℤ) + 1 ≤ t₂ := by exact_mod_cast hlt
    push_cast at h
    nlinarith
  · have : (t₂ : ℤ) + 1 ≤ t₁ := by exact_mod_cast hgt
    push_cast at h
    nlinarith

private def GoodMacroAvg {D : ℕ} (p : Fin D → ℝ) (chi : BiInfiniteBlockSeq D) : Prop :=
  ∀ (L : ℕ) (tau : FiniteBlockSeq D L),
    Filter.Tendsto
        (fun m : ℕ ↦
          (∑ t ∈ Finset.range m, if posBlock chi L t = tau then (1 : ℝ) else 0) / (m : ℝ))
        Filter.atTop (nhds (macroWeight p tau)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          (∑ t ∈ Finset.range m, if negBlock chi L t = tau then (1 : ℝ) else 0) / (m : ℝ))
        Filter.atTop (nhds (macroWeight p tau))

private lemma ae_goodMacroAvg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {D : ℕ} {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ, GoodMacroAvg p (chi ω) := by
  classical
  have hsingle : ∀ q : Σ L : ℕ, FiniteBlockSeq D L, ∀ᵐ ω ∂μ,
      Filter.Tendsto
          (fun m : ℕ ↦
            (∑ t ∈ Finset.range m, if posBlock (chi ω) q.1 t = q.2 then (1 : ℝ) else 0) /
              (m : ℝ))
          Filter.atTop (nhds (macroWeight p q.2)) ∧
        Filter.Tendsto
          (fun m : ℕ ↦
            (∑ t ∈ Finset.range m, if negBlock (chi ω) q.1 t = q.2 then (1 : ℝ) else 0) /
              (m : ℝ))
          Filter.atTop (nhds (macroWeight p q.2)) := by
    rintro ⟨L, tau⟩
    let phi : FiniteBlockSeq D L → ℝ := fun sig ↦ if sig = tau then 1 else 0
    have hmean : ∑ sig : FiniteBlockSeq D L, macroWeight p sig * phi sig = macroWeight p tau := by
      rw [Finset.sum_eq_single tau]
      · simp [phi]
      · intro sig _ hne
        simp [phi, hne]
      · intro hmem
        exact absurd (Finset.mem_univ tau) hmem
    have hpos := ae_tendsto_macro_avg μ hp_nonneg hmeas hindep hlaw
      (fun t : ℕ ↦ (t : ℤ) * (L : ℤ)) (basePos_disj L) phi
    have hneg := ae_tendsto_macro_avg μ hp_nonneg hmeas hindep hlaw
      (fun t : ℕ ↦ -(((t + 1 : ℕ) : ℤ) * (L : ℤ))) (baseNeg_disj L) phi
    rw [hmean] at hpos hneg
    exact hpos.and hneg
  have hall := MeasureTheory.ae_all_iff.mpr hsingle
  filter_upwards [hall] with ω hω L tau
  exact hω ⟨L, tau⟩

private def windowSeq {D : ℕ} (chi : BiInfiniteBlockSeq D) (L m_neg m_pos : ℕ) :
    FiniteBlockSeq D (L * (m_neg + m_pos)) :=
  fun j ↦ chi (-(((m_neg * L : ℕ) : ℤ)) + (j.1 : ℤ))

private lemma seg_windowSeq_lt {D : ℕ} (chi : BiInfiniteBlockSeq D) (L m_neg m_pos : ℕ)
    (r : Fin (m_neg + m_pos)) (hr : (r : ℕ) < m_neg) :
    seg (windowSeq chi L m_neg m_pos) r = negBlock chi L (m_neg - 1 - r.1) := by
  ext q
  rw [seg_apply]
  dsimp [windowSeq, negBlock]
  congr 1
  have hsub : ((m_neg - 1 - r.1 : ℕ) : ℤ) + 1 = (m_neg : ℤ) - (r.1 : ℤ) := by omega
  rw [hsub]
  ring

private lemma seg_windowSeq_ge {D : ℕ} (chi : BiInfiniteBlockSeq D) (L m_neg m_pos : ℕ)
    (r : Fin (m_neg + m_pos)) (hr : m_neg ≤ (r : ℕ)) :
    seg (windowSeq chi L m_neg m_pos) r = posBlock chi L (r.1 - m_neg) := by
  ext q
  rw [seg_apply]
  dsimp [windowSeq, posBlock]
  congr 1
  rw [Nat.cast_sub hr]
  ring

private lemma sum_seg_windowSeq {D : ℕ} (chi : BiInfiniteBlockSeq D) (L m_neg m_pos : ℕ)
    (F : FiniteBlockSeq D L → ℝ) :
    ∑ r : Fin (m_neg + m_pos), F (seg (windowSeq chi L m_neg m_pos) r) =
      (∑ t ∈ Finset.range m_neg, F (negBlock chi L t)) +
        (∑ t ∈ Finset.range m_pos, F (posBlock chi L t)) := by
  rw [Fin.sum_univ_add]
  congr 1
  · have hleft : ∑ r : Fin m_neg,
        F (seg (windowSeq chi L m_neg m_pos) (Fin.castAdd m_pos r)) =
        ∑ r : Fin m_neg, F (negBlock chi L (Fin.rev r : ℕ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [seg_windowSeq_lt chi L m_neg m_pos (Fin.castAdd m_pos r) r.2]
      have hrev : (Fin.rev r : ℕ) = m_neg - 1 - (Fin.castAdd m_pos r : ℕ) := by
        simp [Fin.val_rev]
        omega
      rw [hrev]
    rw [hleft]
    simp_rw [← Fin.revPerm_apply]
    rw [Equiv.sum_comp Fin.revPerm (fun r : Fin m_neg ↦ F (negBlock chi L (r : ℕ)))]
    exact Fin.sum_univ_eq_sum_range (fun t ↦ F (negBlock chi L t)) m_neg
  · have hright : ∑ r : Fin m_pos,
        F (seg (windowSeq chi L m_neg m_pos) (Fin.natAdd m_neg r)) =
        ∑ r : Fin m_pos, F (posBlock chi L (r : ℕ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [seg_windowSeq_ge chi L m_neg m_pos (Fin.natAdd m_neg r) (by simp)]
      simp
    rw [hright]
    exact Fin.sum_univ_eq_sum_range (fun t ↦ F (posBlock chi L t)) m_pos

private lemma tendsto_seq_avg {D L : ℕ} {p : Fin D → ℝ} (seq : ℕ → FiniteBlockSeq D L)
    (hseq : ∀ tau : FiniteBlockSeq D L,
      Filter.Tendsto
        (fun m : ℕ ↦ (∑ t ∈ Finset.range m, if seq t = tau then (1 : ℝ) else 0) / (m : ℝ))
        Filter.atTop (nhds (macroWeight p tau)))
    (F : FiniteBlockSeq D L → ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (∑ t ∈ Finset.range m, F (seq t)) / (m : ℝ)) Filter.atTop
      (nhds (∑ tau : FiniteBlockSeq D L, macroWeight p tau * F tau)) := by
  classical
  have heq : ∀ m : ℕ, (∑ t ∈ Finset.range m, F (seq t)) / (m : ℝ) =
      ∑ tau : FiniteBlockSeq D L,
        ((∑ t ∈ Finset.range m, if seq t = tau then (1 : ℝ) else 0) / (m : ℝ)) * F tau := by
    intro m
    rw [Finset.sum_div]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single (seq t)]
    · simp [mul_comm]
    · intro tau _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (seq t)) hmem
  simp_rw [heq]
  have hsum : ∀ s : Finset (FiniteBlockSeq D L),
      Filter.Tendsto (fun m : ℕ ↦ ∑ tau ∈ s,
          ((∑ t ∈ Finset.range m, if seq t = tau then (1 : ℝ) else 0) / (m : ℝ)) * F tau)
        Filter.atTop (nhds (∑ tau ∈ s, macroWeight p tau * F tau)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hseq a).mul_const (F a)).add ih
  exact hsum Finset.univ

private lemma tendsto_sum_seg_windowSeq_div {D : ℕ} {p : Fin D → ℝ}
    {chi : BiInfiniteBlockSeq D} (hgood : GoodMacroAvg p chi) (L : ℕ)
    {m_neg m_pos : ℕ → ℕ}
    (hm_neg : Filter.Tendsto m_neg Filter.atTop Filter.atTop)
    (hm_pos : Filter.Tendsto m_pos Filter.atTop Filter.atTop)
    (F : FiniteBlockSeq D L → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
        (∑ r : Fin (m_neg n + m_pos n), F (seg (windowSeq chi L (m_neg n) (m_pos n)) r)) /
          ((m_neg n + m_pos n : ℕ) : ℝ))
      Filter.atTop (nhds (∑ tau : FiniteBlockSeq D L, macroWeight p tau * F tau)) := by
  let c := ∑ tau : FiniteBlockSeq D L, macroWeight p tau * F tau
  have hneg : Filter.Tendsto
      (fun n : ℕ ↦ (∑ t ∈ Finset.range (m_neg n), F (negBlock chi L t)) / (m_neg n : ℝ))
      Filter.atTop (nhds c) :=
    (tendsto_seq_avg (negBlock chi L) (fun tau ↦ (hgood L tau).2) F).comp hm_neg
  have hpos : Filter.Tendsto
      (fun n : ℕ ↦ (∑ t ∈ Finset.range (m_pos n), F (posBlock chi L t)) / (m_pos n : ℝ))
      Filter.atTop (nhds c) :=
    (tendsto_seq_avg (posBlock chi L) (fun tau ↦ (hgood L tau).1) F).comp hm_pos
  rw [Metric.tendsto_atTop] at hneg hpos ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hneg ε hε
  obtain ⟨N₂, hN₂⟩ := hpos ε hε
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hm_neg (Filter.eventually_ge_atTop 1))
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp (hm_pos (Filter.eventually_ge_atTop 1))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₃ : 1 ≤ m_neg n := hN₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn₄ : 1 ≤ m_pos n := hN₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hm_neg_pos : (0 : ℝ) < (m_neg n : ℝ) := by exact_mod_cast hn₃
  have hm_pos_pos : (0 : ℝ) < (m_pos n : ℝ) := by exact_mod_cast hn₄
  have hden_pos : (0 : ℝ) < (m_neg n : ℝ) + (m_pos n : ℝ) := add_pos hm_neg_pos hm_pos_pos
  have herr_neg := hN₁ n hn₁
  have herr_pos := hN₂ n hn₂
  rw [Real.dist_eq] at herr_neg herr_pos ⊢
  rw [sum_seg_windowSeq, Nat.cast_add]
  let a := (∑ t ∈ Finset.range (m_neg n), F (negBlock chi L t)) / (m_neg n : ℝ)
  let b := (∑ t ∈ Finset.range (m_pos n), F (posBlock chi L t)) / (m_pos n : ℝ)
  have ha : ∑ t ∈ Finset.range (m_neg n), F (negBlock chi L t) = (m_neg n : ℝ) * a :=
    (mul_div_cancel₀ _ hm_neg_pos.ne').symm
  have hb : ∑ t ∈ Finset.range (m_pos n), F (posBlock chi L t) = (m_pos n : ℝ) * b :=
    (mul_div_cancel₀ _ hm_pos_pos.ne').symm
  have hdiff : ((m_neg n : ℝ) * a + (m_pos n : ℝ) * b) / ((m_neg n : ℝ) + (m_pos n : ℝ)) - c =
      ((m_neg n : ℝ) * (a - c) + (m_pos n : ℝ) * (b - c)) /
        ((m_neg n : ℝ) + (m_pos n : ℝ)) := by
    field_simp [hden_pos.ne']
    ring
  rw [ha, hb, hdiff, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  calc |(m_neg n : ℝ) * (a - c) + (m_pos n : ℝ) * (b - c)|
      ≤ |(m_neg n : ℝ) * (a - c)| + |(m_pos n : ℝ) * (b - c)| := abs_add_le _ _
    _ = (m_neg n : ℝ) * |a - c| + (m_pos n : ℝ) * |b - c| := by
        rw [abs_mul, abs_mul, abs_of_pos hm_neg_pos, abs_of_pos hm_pos_pos]
    _ < (m_neg n : ℝ) * ε + (m_pos n : ℝ) * ε :=
        add_lt_add (mul_lt_mul_of_pos_left herr_neg hm_neg_pos)
          (mul_lt_mul_of_pos_left herr_pos hm_pos_pos)
    _ = ε * ((m_neg n : ℝ) + (m_pos n : ℝ)) := by ring

private lemma tendsto_seg_eigCount_div_windowSeq {D L : ℕ} (hL : 0 < L)
    (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d)
    (hp_sum : ∑ d, p d = 1) {chi : BiInfiniteBlockSeq D} (hgood : GoodMacroAvg p chi)
    {m_neg m_pos : ℕ → ℕ}
    (hm_neg : Filter.Tendsto m_neg Filter.atTop Filter.atTop)
    (hm_pos : Filter.Tendsto m_pos Filter.atTop Filter.atTop) (lambda : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
        (∑ r : Fin (m_neg n + m_pos n),
          (eigCount (isHermitian_macroMatrix blocks (seg (windowSeq chi L (m_neg n) (m_pos n)) r))
            lambda : ℝ)) /
          (totalResonators blocks (windowSeq chi L (m_neg n) (m_pos n)) : ℝ))
      Filter.atTop (nhds (macroApproxCDF blocks p L lambda)) := by
  have hnum := tendsto_sum_seg_windowSeq_div hgood L hm_neg hm_pos
    (fun tau : FiniteBlockSeq D L ↦
      (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ))
  have hden := tendsto_sum_seg_windowSeq_div hgood L hm_neg hm_pos
    (fun tau : FiniteBlockSeq D L ↦ (totalResonators blocks tau : ℝ))
  have hden_pos : expectedMacroLen blocks p L ≠ 0 :=
    (lt_of_lt_of_le (Nat.cast_pos.mpr hL) (le_expectedMacroLen blocks hp_nonneg hp_sum L)).ne'
  rw [expectedMacroLen_def] at hden_pos
  have hquot := hnum.div hden hden_pos
  have hev : ∀ᶠ n in Filter.atTop,
      ((∑ r : Fin (m_neg n + m_pos n),
          (eigCount (isHermitian_macroMatrix blocks
            (seg (windowSeq chi L (m_neg n) (m_pos n)) r)) lambda : ℝ)) /
          ((m_neg n + m_pos n : ℕ) : ℝ)) /
        ((∑ r : Fin (m_neg n + m_pos n),
          (totalResonators blocks (seg (windowSeq chi L (m_neg n) (m_pos n)) r) : ℝ)) /
          ((m_neg n + m_pos n : ℕ) : ℝ)) =
      (∑ r : Fin (m_neg n + m_pos n),
        (eigCount (isHermitian_macroMatrix blocks
          (seg (windowSeq chi L (m_neg n) (m_pos n)) r)) lambda : ℝ)) /
        (totalResonators blocks (windowSeq chi L (m_neg n) (m_pos n)) : ℝ) := by
    have hpos1 := hm_neg (Filter.eventually_ge_atTop 1)
    have hpos2 := hm_pos (Filter.eventually_ge_atTop 1)
    filter_upwards [hpos1, hpos2] with n hn1 hn2
    have hmtot : (0 : ℝ) < ((m_neg n + m_pos n : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_pos_left hn1 (m_pos n)
    rw [div_div_div_cancel_right₀ hmtot.ne',
      totalResonators_mul_eq_sum hL blocks (windowSeq chi L (m_neg n) (m_pos n)), Nat.cast_sum]
  rw [macroApproxCDF_def, expectedMacroLen_def]
  exact Filter.Tendsto.congr' hev hquot

private lemma abs_eigCount_div_sub_seg_avg_le {D L m_tot N : ℕ} (hL : 0 < L) (hm : 0 < m_tot)
    (hN : 0 < N) (blocks : Fin D → ResonatorBlock) (tau : FiniteBlockSeq D (L * m_tot))
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (lambda : ℝ)
    (hN_le : totalResonators blocks tau ≤ N)
    (hdiff : |(eigCount hA lambda : ℤ) -
        (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℤ)| ≤
      ((N - totalResonators blocks tau : ℕ) : ℤ) + 2) :
    |(eigCount hA lambda : ℝ) / (N : ℝ) -
        (∑ r : Fin m_tot, (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℝ)) /
          (totalResonators blocks tau : ℝ)| ≤
      (2 * ((N - totalResonators blocks tau : ℕ) : ℝ) + 2) / (N : ℝ) + 2 / (L : ℝ) := by
  let N' := totalResonators blocks tau
  have hN'_ge : L * m_tot ≤ N' := le_totalResonators blocks tau
  have hN'_pos : 0 < N' := lt_of_lt_of_le (Nat.mul_pos hL hm) hN'_ge
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN'r : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
  have hN'_le_r : (N' : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_le
  let C : ℝ := ∑ r : Fin m_tot,
    (eigCount (isHermitian_macroMatrix blocks (seg tau r)) lambda : ℝ)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hC_le : C ≤ (N' : ℝ) := by
    calc C ≤ ∑ r : Fin m_tot, (totalResonators blocks (seg tau r) : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ Nat.cast_le.mpr ?_
          rw [eigCount_def]
          exact (Finset.card_le_univ _).trans (by simp)
      _ = (N' : ℝ) := by
          rw [← Nat.cast_sum, ← totalResonators_mul_eq_sum hL]
  have h1 : |(eigCount hA lambda : ℝ) -
        (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)| / (N : ℝ) ≤
      (((N - N' : ℕ) : ℝ) + 2) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdiff) hNr.le
  have hseg := abs_eigCount_mul_seg_sub_le hL blocks tau lambda
  have h2 : |(eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C| / (N : ℝ) ≤
      2 / (L : ℝ) := by
    have hnum : |(eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C| ≤
        2 * (m_tot : ℝ) := by
      simpa [C] using (show _ from by exact_mod_cast hseg)
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hmpos : (0 : ℝ) < (m_tot : ℝ) := Nat.cast_pos.mpr hm
    calc |(eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C| / (N : ℝ)
        ≤ (2 * (m_tot : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hnum hNr.le
      _ ≤ (2 * (m_tot : ℝ)) / (N' : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hN'r hN'_le_r
      _ ≤ (2 * (m_tot : ℝ)) / ((L : ℝ) * (m_tot : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hLpos hmpos)
            (by exact_mod_cast hN'_ge)
      _ = 2 / (L : ℝ) := mul_div_mul_right _ _ hmpos.ne'
  have h3 : |C * (1 / (N : ℝ) - 1 / (N' : ℝ))| ≤ ((N - N' : ℕ) : ℝ) / (N : ℝ) := by
    have hsub : 1 / (N : ℝ) - 1 / (N' : ℝ) = -(((N - N' : ℕ) : ℝ) / ((N : ℝ) * (N' : ℝ))) := by
      rw [Nat.cast_sub hN_le]
      field_simp [hNr.ne', hN'r.ne']
      ring
    rw [abs_mul, abs_of_nonneg hC_nn, hsub, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hNr hN'r).le)]
    calc C * (((N - N' : ℕ) : ℝ) / ((N : ℝ) * (N' : ℝ)))
        ≤ (N' : ℝ) * (((N - N' : ℕ) : ℝ) / ((N : ℝ) * (N' : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_le (div_nonneg (Nat.cast_nonneg _) (mul_pos hNr hN'r).le)
      _ = ((N - N' : ℕ) : ℝ) / (N : ℝ) := by
          field_simp [hNr.ne', hN'r.ne']
  have hsplit : (eigCount hA lambda : ℝ) / (N : ℝ) - C / (N' : ℝ) =
      ((eigCount hA lambda : ℝ) -
          (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) / (N : ℝ) +
        ((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C) / (N : ℝ) +
        C * (1 / (N : ℝ) - 1 / (N' : ℝ)) := by
    field_simp [hNr.ne', hN'r.ne']
    ring
  rw [hsplit]
  calc |((eigCount hA lambda : ℝ) -
            (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) / (N : ℝ) +
          ((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C) / (N : ℝ) +
          C * (1 / (N : ℝ) - 1 / (N' : ℝ))|
      ≤ |((eigCount hA lambda : ℝ) - (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) /
            (N : ℝ) +
          ((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C) / (N : ℝ)| +
          |C * (1 / (N : ℝ) - 1 / (N' : ℝ))| := abs_add_le _ _
    _ ≤ (|((eigCount hA lambda : ℝ) -
              (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)) / (N : ℝ)| +
          |((eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C) / (N : ℝ)|) +
          |C * (1 / (N : ℝ) - 1 / (N' : ℝ))| := add_le_add (abs_add_le _ _) le_rfl
    _ = |(eigCount hA lambda : ℝ) - (eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ)| /
            (N : ℝ) +
          |(eigCount (isHermitian_macroMatrix blocks tau) lambda : ℝ) - C| / (N : ℝ) +
          |C * (1 / (N : ℝ) - 1 / (N' : ℝ))| := by
        rw [abs_div, abs_div, abs_of_pos hNr]
    _ ≤ (((N - N' : ℕ) : ℝ) + 2) / (N : ℝ) + 2 / (L : ℝ) + ((N - N' : ℕ) : ℝ) / (N : ℝ) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (2 * ((N - N' : ℕ) : ℝ) + 2) / (N : ℝ) + 2 / (L : ℝ) := by ring

private lemma tendsto_empiricalSpectralCDF_of_windowApprox {D : ℕ}
    (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d)
    (hp_sum : ∑ d, p d = 1) {chi : BiInfiniteBlockSeq D} (hgood : GoodMacroAvg p chi)
    (lambda : ℝ) (N : ℕ → ℕ) (hN_pos : ∀ n, 0 < N n)
    (hN_tendsto : Filter.Tendsto N Filter.atTop Filter.atTop)
    (A : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (hA : ∀ n, (A n).IsHermitian)
    (approx : ∀ L : ℕ, 0 < L →
      ∃ (m_neg m_pos : ℕ → ℕ) (B : ℝ),
        Filter.Tendsto m_neg Filter.atTop Filter.atTop ∧
        Filter.Tendsto m_pos Filter.atTop Filter.atTop ∧
        ∀ n, ∃ (_hle : totalResonators blocks (windowSeq chi L (m_neg n) (m_pos n)) ≤ N n),
          ((N n - totalResonators blocks (windowSeq chi L (m_neg n) (m_pos n)) : ℕ) : ℝ) ≤ B ∧
          |(eigCount (hA n) lambda : ℤ) -
            (eigCount (isHermitian_macroMatrix blocks (windowSeq chi L (m_neg n) (m_pos n)))
              lambda : ℤ)| ≤
            ((N n - totalResonators blocks (windowSeq chi L (m_neg n) (m_pos n)) : ℕ) : ℤ) + 2) :
    Filter.Tendsto (fun n ↦ empiricalSpectralCDF (A n) lambda) Filter.atTop
      (nhds (limitingCDF blocks p lambda)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := exists_nat_one_div_lt (show 0 < ε / 5 by positivity)
  let L := L₀ + 1
  have hL : 0 < L := Nat.succ_pos L₀
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h5L : 5 / (L : ℝ) < ε := by
    have hcast : (L : ℝ) = (L₀ : ℝ) + 1 := by exact_mod_cast rfl
    have h1L : 1 / (L : ℝ) < ε / 5 := by rwa [hcast]
    have hmul : 5 / (L : ℝ) = 5 * (1 / (L : ℝ)) := by ring
    linarith
  obtain ⟨m_neg, m_pos, B, hm_neg, hm_pos, hbound⟩ := approx L hL
  have hC_lim := tendsto_seg_eigCount_div_windowSeq hL blocks hp_nonneg hp_sum hgood
    hm_neg hm_pos lambda
  have hN_real : Filter.Tendsto (fun n ↦ (N n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hN_tendsto
  have hB_lim : Filter.Tendsto (fun n ↦ (2 * B + 2) / (N n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hN_real
  have hhalfL : (0 : ℝ) < 1 / (2 * (L : ℝ)) := by positivity
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hm_neg (Filter.eventually_ge_atTop 1))
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hm_pos (Filter.eventually_ge_atTop 1))
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hB_lim (1 / (2 * (L : ℝ))) hhalfL
  obtain ⟨K₄, hK₄⟩ := Metric.tendsto_atTop.mp hC_lim (1 / (2 * (L : ℝ))) hhalfL
  refine ⟨max (max K₁ K₂) (max K₃ K₄), fun n hn ↦ ?_⟩
  have hn₁ : 1 ≤ m_neg n := hK₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hn₂ : 1 ≤ m_pos n := hK₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hn₃ := hK₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn₄ := hK₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [Real.dist_eq, sub_zero] at hn₃
  rw [Real.dist_eq] at hn₄ ⊢
  obtain ⟨hle, hB_le, hdiff⟩ := hbound n
  have herr1 := abs_eigCount_div_sub_seg_avg_le hL (by omega : 0 < m_neg n + m_pos n)
    (hN_pos n) blocks (windowSeq chi L (m_neg n) (m_pos n)) (hA n) lambda hle hdiff
  have herr_B : (2 * ((N n - totalResonators blocks
      (windowSeq chi L (m_neg n) (m_pos n)) : ℕ) : ℝ) + 2) / (N n : ℝ) ≤
      (2 * B + 2) / (N n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have herr_B_lt : (2 * B + 2) / (N n : ℝ) < 1 / (2 * (L : ℝ)) :=
    (le_abs_self _).trans_lt hn₃
  have herr3 := abs_macroApproxCDF_sub_limitingCDF_le hL blocks hp_nonneg hp_sum lambda
  rw [empiricalSpectralCDF_eq_eigCount_div (hN_pos n) (hA n) lambda]
  let C_avg := (∑ r : Fin (m_neg n + m_pos n),
    (eigCount (isHermitian_macroMatrix blocks (seg (windowSeq chi L (m_neg n) (m_pos n)) r))
      lambda : ℝ)) / (totalResonators blocks (windowSeq chi L (m_neg n) (m_pos n)) : ℝ)
  have htri1 : |(eigCount (hA n) lambda : ℝ) / (N n : ℝ) - limitingCDF blocks p lambda| ≤
      |(eigCount (hA n) lambda : ℝ) / (N n : ℝ) - C_avg| +
        |C_avg - macroApproxCDF blocks p L lambda| +
        |macroApproxCDF blocks p L lambda - limitingCDF blocks p lambda| :=
    calc |(eigCount (hA n) lambda : ℝ) / (N n : ℝ) - limitingCDF blocks p lambda|
        ≤ |(eigCount (hA n) lambda : ℝ) / (N n : ℝ) - C_avg| +
            |C_avg - limitingCDF blocks p lambda| := abs_sub_le _ _ _
      _ ≤ |(eigCount (hA n) lambda : ℝ) / (N n : ℝ) - C_avg| +
            (|C_avg - macroApproxCDF blocks p L lambda| +
              |macroApproxCDF blocks p L lambda - limitingCDF blocks p lambda|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by ring
  have h5eq : 1 / (2 * (L : ℝ)) + 2 / (L : ℝ) + 1 / (2 * (L : ℝ)) + 2 / (L : ℝ) =
      5 / (L : ℝ) := by ring
  linarith

/-! ### Theorem 3.2: Ergodic Convergence for $K$-Truncations -/

private lemma signedBlockOffset_add_natCast {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (n : ℕ) :
    signedBlockOffset blocks chi (m + (n : ℤ)) =
      signedBlockOffset blocks chi m +
        ∑ r ∈ Finset.range n, ((blocks (chi (m + (r : ℤ)))).len : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, signedBlockOffset_add_one, ih, Finset.sum_range_succ]
    ring

private lemma signedBlockOffset_add_ge {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (n : ℕ) :
    (n : ℤ) ≤ signedBlockOffset blocks chi (m + (n : ℤ)) - signedBlockOffset blocks chi m := by
  rw [signedBlockOffset_add_natCast]
  calc (n : ℤ) = ∑ _r ∈ Finset.range n, (1 : ℤ) := by simp
    _ ≤ ∑ r ∈ Finset.range n, ((blocks (chi (m + (r : ℤ)))).len : ℤ) :=
        Finset.sum_le_sum fun r _ ↦ Nat.one_le_cast.mpr (blocks _).len_pos
    _ = _ := by ring

private lemma signedBlockOffset_add_le {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (n : ℕ) :
    signedBlockOffset blocks chi (m + (n : ℤ)) - signedBlockOffset blocks chi m ≤
      ((n * blockLenBound blocks : ℕ) : ℤ) := by
  rw [signedBlockOffset_add_natCast]
  calc signedBlockOffset blocks chi m +
        ∑ r ∈ Finset.range n, ((blocks (chi (m + (r : ℤ)))).len : ℤ) -
        signedBlockOffset blocks chi m
      = ∑ r ∈ Finset.range n, ((blocks (chi (m + (r : ℤ)))).len : ℤ) := by ring
    _ ≤ ∑ _r ∈ Finset.range n, (blockLenBound blocks : ℤ) :=
        Finset.sum_le_sum fun r _ ↦ Nat.cast_le.mpr (len_le_blockLenBound blocks _)
    _ = ((n * blockLenBound blocks : ℕ) : ℤ) := by
        simp [Finset.sum_const, Nat.cast_mul]

private lemma signedBlockOffset_add_blockOffset {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m₀ : ℤ) (W k : ℕ) (hk : k < W) :
    signedBlockOffset blocks chi m₀ +
        (blockOffset blocks (fun r : Fin W ↦ chi (m₀ + (r : ℤ))) ⟨k, hk⟩ : ℤ) =
      signedBlockOffset blocks chi (m₀ + (k : ℤ)) := by
  induction k with
  | zero => simp [blockOffset_zero]
  | succ k ih =>
    have hk' : k < W := Nat.lt_of_succ_lt hk
    rw [blockOffset_succ _ _ k hk, Nat.cast_add, ← add_assoc, ih hk',
      Nat.cast_succ, ← add_assoc, signedBlockOffset_add_one]

private lemma totalResonators_windowSeq_eq {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (L m_neg m_pos : ℕ) :
    (totalResonators blocks (windowSeq chi L m_neg m_pos) : ℤ) =
      signedBlockOffset blocks chi ((m_pos * L : ℕ) : ℤ) -
        signedBlockOffset blocks chi (-((m_neg * L : ℕ) : ℤ)) := by
  let m₀ : ℤ := -((m_neg * L : ℕ) : ℤ)
  have hm_end : m₀ + ((L * (m_neg + m_pos) : ℕ) : ℤ) = ((m_pos * L : ℕ) : ℤ) := by
    have hcast : ((L * (m_neg + m_pos) : ℕ) : ℤ) =
        ((m_neg * L : ℕ) : ℤ) + ((m_pos * L : ℕ) : ℤ) := by
      exact_mod_cast (by ring : L * (m_neg + m_pos) = m_neg * L + m_pos * L)
    dsimp [m₀]; linarith
  have htel := signedBlockOffset_add_natCast blocks chi m₀ (L * (m_neg + m_pos))
  rw [hm_end] at htel
  have hsum : (totalResonators blocks (windowSeq chi L m_neg m_pos) : ℤ) =
      ∑ r ∈ Finset.range (L * (m_neg + m_pos)), ((blocks (chi (m₀ + (r : ℤ)))).len : ℤ) := by
    rw [totalResonators_def, Nat.cast_sum]
    exact Fin.sum_univ_eq_sum_range
      (fun r : ℕ ↦ ((blocks (chi (m₀ + (r : ℤ)))).len : ℤ)) (L * (m_neg + m_pos))
  dsimp only [m₀] at htel hsum
  linarith

private lemma windowSeq_biInfinite_params {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (L m_neg m_pos : ℕ)
    (q : Fin (totalResonators blocks (windowSeq chi L m_neg m_pos))) :
    let w := windowSeq chi L m_neg m_pos
    let c := unrollFiniteBlocks blocks w
    let i : ℤ := signedBlockOffset blocks chi (-((m_neg * L : ℕ) : ℤ)) + (q : ℤ)
    biInfiniteEll blocks chi i = c.ell q ∧
      biInfiniteSpacing blocks chi i = c.spacing q ∧
      biInfiniteSpeed blocks chi i = c.speed q ∧
      biInfiniteGamma blocks chi i = c.gamma q := by
  let w := windowSeq chi L m_neg m_pos
  let p := locateBlockResonator blocks w q
  have hq : (q : ℕ) = blockOffset blocks w p.1 + (p.2 : ℕ) :=
    locateBlockResonator_spec blocks w q
  let m₀ : ℤ := -((m_neg * L : ℕ) : ℤ)
  have hshift := signedBlockOffset_add_blockOffset blocks chi m₀ (L * (m_neg + m_pos)) p.1.1 p.1.2
  have hfin : (⟨p.1.1, p.1.2⟩ : Fin (L * (m_neg + m_pos))) = p.1 := Fin.ext rfl
  rw [hfin] at hshift
  have hshift' : signedBlockOffset blocks chi m₀ + (blockOffset blocks w p.1 : ℤ) =
      signedBlockOffset blocks chi (m₀ + (p.1 : ℤ)) := hshift
  have hi_off : signedBlockOffset blocks chi m₀ + (q : ℤ) =
      signedBlockOffset blocks chi (m₀ + (p.1 : ℤ)) + (p.2 : ℕ) := by
    calc signedBlockOffset blocks chi m₀ + (q : ℤ)
        = signedBlockOffset blocks chi m₀ +
            ((blockOffset blocks w p.1 : ℤ) + (p.2 : ℕ)) := by
          congr 1; exact_mod_cast hq
      _ = (signedBlockOffset blocks chi m₀ + (blockOffset blocks w p.1 : ℤ)) + (p.2 : ℕ) := by
          ring
      _ = signedBlockOffset blocks chi (m₀ + (p.1 : ℤ)) + (p.2 : ℕ) := by
          rw [hshift']
  let k : Fin (blocks (chi (m₀ + (p.1 : ℤ)))).len := p.2
  have hk_nat : (p.2 : ℕ) = (k : ℕ) := rfl
  dsimp only
  rw [hi_off, hk_nat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [biInfiniteEll_offset_add, unrollFiniteBlocks_ell]; rfl
  · rw [biInfiniteSpacing_offset_add, unrollFiniteBlocks_spacing]; rfl
  · rw [biInfiniteSpeed_offset_add, unrollFiniteBlocks_speed]; rfl
  · rw [biInfiniteGamma_offset_add, unrollFiniteBlocks_gamma]; rfl

private lemma operatorTruncation_approx_windowSeq {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (L : ℕ) (hL : 0 < L)
    (lambda : ℝ) :
    ∃ (m_neg m_pos : ℕ → ℕ) (B : ℝ),
      Filter.Tendsto m_neg Filter.atTop Filter.atTop ∧
      Filter.Tendsto m_pos Filter.atTop Filter.atTop ∧
      ∀ K : ℕ, ∃ (_hle : totalResonators blocks (windowSeq chi L (m_neg K) (m_pos K)) ≤
          2 * K + 1),
        ((2 * K + 1 - totalResonators blocks
          (windowSeq chi L (m_neg K) (m_pos K)) : ℕ) : ℝ) ≤ B ∧
        |(eigCount (isHermitian_operatorTruncation_infiniteSymmWeightedJacobi blocks chi K)
            lambda : ℤ) -
          (eigCount (isHermitian_macroMatrix blocks (windowSeq chi L (m_neg K) (m_pos K)))
            lambda : ℤ)| ≤
          ((2 * K + 1 - totalResonators blocks
            (windowSeq chi L (m_neg K) (m_pos K)) : ℕ) : ℤ) + 2 := by
  let L_max := blockLenBound blocks
  have hLmax : 1 ≤ L_max := one_le_blockLenBound hD blocks
  let S_pos : ℕ → Finset ℕ := fun K ↦
    Finset.filter (fun m : ℕ ↦ signedBlockOffset blocks chi ((m * L : ℕ) : ℤ) ≤ (K : ℤ) + 1)
      (Finset.range (K + 2))
  let S_neg : ℕ → Finset ℕ := fun K ↦
    Finset.filter (fun m : ℕ ↦ -(K : ℤ) ≤ signedBlockOffset blocks chi (-((m * L : ℕ) : ℤ)))
      (Finset.range (K + 1))
  have h0_pos : ∀ K, 0 ∈ S_pos K := fun K ↦ by
    simp only [S_pos, Finset.mem_filter, Finset.mem_range, zero_mul, Nat.cast_zero,
      signedBlockOffset_zero]
    exact ⟨Nat.succ_pos _, by omega⟩
  have h0_neg : ∀ K, 0 ∈ S_neg K := fun K ↦ by
    simp only [S_neg, Finset.mem_filter, Finset.mem_range, zero_mul, Nat.cast_zero, neg_zero,
      signedBlockOffset_zero]
    exact ⟨Nat.succ_pos _, by omega⟩
  let m_pos : ℕ → ℕ := fun K ↦ (S_pos K).max' ⟨0, h0_pos K⟩
  let m_neg : ℕ → ℕ := fun K ↦ (S_neg K).max' ⟨0, h0_neg K⟩
  have hm_pos_mem : ∀ K, m_pos K ∈ S_pos K := fun K ↦ Finset.max'_mem _ _
  have hm_neg_mem : ∀ K, m_neg K ∈ S_neg K := fun K ↦ Finset.max'_mem _ _
  have hm_pos_succ : ∀ K : ℕ, (K : ℤ) + 1 <
      signedBlockOffset blocks chi (((m_pos K + 1) * L : ℕ) : ℤ) := fun K ↦ by
    by_cases hlt : m_pos K + 1 < K + 2
    · by_contra hle
      push Not at hle
      have hmem : m_pos K + 1 ∈ S_pos K :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
      have hmax : m_pos K + 1 ≤ m_pos K := Finset.le_max' (S_pos K) (m_pos K + 1) hmem
      omega
    · have hm_lt : m_pos K < K + 2 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (hm_pos_mem K)).1
      have hge := signedBlockOffset_add_ge blocks chi 0 ((m_pos K + 1) * L)
      rw [zero_add, signedBlockOffset_zero, sub_zero] at hge
      have hmul : K + 2 ≤ (m_pos K + 1) * L := by
        have : K + 2 ≤ m_pos K + 1 := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ hL)
      omega
  have hm_neg_succ : ∀ K : ℕ,
      signedBlockOffset blocks chi (-(((m_neg K + 1) * L : ℕ) : ℤ)) < -(K : ℤ) := fun K ↦ by
    by_cases hlt : m_neg K + 1 < K + 1
    · by_contra hle
      push Not at hle
      have hmem : m_neg K + 1 ∈ S_neg K :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
      have hmax : m_neg K + 1 ≤ m_neg K := Finset.le_max' (S_neg K) (m_neg K + 1) hmem
      omega
    · have hm_lt : m_neg K < K + 1 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (hm_neg_mem K)).1
      have hge := signedBlockOffset_add_ge blocks chi (-(((m_neg K + 1) * L : ℕ) : ℤ))
        ((m_neg K + 1) * L)
      have hzero : -(((m_neg K + 1) * L : ℕ) : ℤ) + (((m_neg K + 1) * L : ℕ) : ℤ) = 0 := by ring
      rw [hzero, signedBlockOffset_zero, zero_sub] at hge
      have hmul : K + 1 ≤ (m_neg K + 1) * L := by
        have : K + 1 ≤ m_neg K + 1 := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ hL)
      omega
  have htend_pos : Filter.Tendsto m_pos Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨(M + 1) * L * L_max, fun K hK ↦ ?_⟩
    have h1 := hm_pos_succ K
    have h2 := signedBlockOffset_add_le blocks chi 0 ((m_pos K + 1) * L)
    rw [zero_add, signedBlockOffset_zero, sub_zero] at h2
    have hlt : (K : ℤ) + 1 < (((m_pos K + 1) * L * L_max : ℕ) : ℤ) := h1.trans_le h2
    have hnat : K + 1 < (m_pos K + 1) * L * L_max := by exact_mod_cast hlt
    by_contra hltM
    push Not at hltM
    have hle_mul : (m_pos K + 1) * L * L_max ≤ (M + 1) * L * L_max :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have htend_neg : Filter.Tendsto m_neg Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨(M + 1) * L * L_max, fun K hK ↦ ?_⟩
    have h1 := hm_neg_succ K
    have h2 := signedBlockOffset_add_le blocks chi (-(((m_neg K + 1) * L : ℕ) : ℤ))
      ((m_neg K + 1) * L)
    have hzero : -(((m_neg K + 1) * L : ℕ) : ℤ) + (((m_neg K + 1) * L : ℕ) : ℤ) = 0 := by ring
    rw [hzero, signedBlockOffset_zero, zero_sub] at h2
    have hlt : (K : ℤ) < (((m_neg K + 1) * L * L_max : ℕ) : ℤ) := by linarith
    have hnat : K < (m_neg K + 1) * L * L_max := by exact_mod_cast hlt
    by_contra hltM
    push Not at hltM
    have hle_mul : (m_neg K + 1) * L * L_max ≤ (M + 1) * L * L_max :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  refine ⟨m_neg, m_pos, (2 * (L * L_max) : ℝ), htend_neg, htend_pos, fun K ↦ ?_⟩
  let w := windowSeq chi L (m_neg K) (m_pos K)
  let N' := totalResonators blocks w
  let a_off := signedBlockOffset blocks chi (-((m_neg K * L : ℕ) : ℤ))
  let b_off := signedBlockOffset blocks chi ((m_pos K * L : ℕ) : ℤ)
  have ha_ge : -(K : ℤ) ≤ a_off := (Finset.mem_filter.mp (hm_neg_mem K)).2
  have hb_le : b_off ≤ (K : ℤ) + 1 := (Finset.mem_filter.mp (hm_pos_mem K)).2
  have hN'_eq : (N' : ℤ) = b_off - a_off := totalResonators_windowSeq_eq blocks chi L _ _
  have hN'_le : N' ≤ 2 * K + 1 := by omega
  have hgap_pos : signedBlockOffset blocks chi (((m_pos K + 1) * L : ℕ) : ℤ) - b_off ≤
      ((L * L_max : ℕ) : ℤ) := by
    have hadd : ((m_pos K * L : ℕ) : ℤ) + (L : ℤ) = (((m_pos K + 1) * L : ℕ) : ℤ) := by
      push_cast; ring
    have hle := signedBlockOffset_add_le blocks chi ((m_pos K * L : ℕ) : ℤ) L
    rwa [hadd] at hle
  have hgap_neg : a_off - signedBlockOffset blocks chi (-(((m_neg K + 1) * L : ℕ) : ℤ)) ≤
      ((L * L_max : ℕ) : ℤ) := by
    have hadd : -(((m_neg K + 1) * L : ℕ) : ℤ) + (L : ℤ) = -((m_neg K * L : ℕ) : ℤ) := by
      push_cast; ring
    have hle := signedBlockOffset_add_le blocks chi (-(((m_neg K + 1) * L : ℕ) : ℤ)) L
    rwa [hadd] at hle
  have hdiff_N' : ((2 * K + 1 - N' : ℕ) : ℝ) ≤ (2 * (L * L_max) : ℝ) := by
    have h1 : (K : ℤ) + 1 - b_off < ((L * L_max : ℕ) : ℤ) := by linarith [hm_pos_succ K]
    have h2 : a_off + (K : ℤ) < ((L * L_max : ℕ) : ℤ) := by linarith [hm_neg_succ K]
    have h3 : (2 * K + 1 - N' : ℕ) ≤ 2 * (L * L_max) := by omega
    exact_mod_cast h3
  refine ⟨hN'_le, hdiff_N', ?_⟩
  let f : Fin N' ↪ Fin (2 * K + 1) :=
    ⟨fun q ↦ ⟨(a_off + (q.1 : ℤ) + (K : ℤ)).toNat, by omega⟩,
      fun q₁ q₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hf_val : ∀ q : Fin N', (f q : ℤ) = a_off + (q.1 : ℤ) + (K : ℤ) := fun q ↦ by
    dsimp [f]
    exact Int.toNat_of_nonneg (by omega)
  have hf_trunc : ∀ q : Fin N', truncIdx K (f q) = a_off + (q.1 : ℤ) := fun q ↦ by
    change ((f q : ℕ) : ℤ) - (K : ℤ) = a_off + (q.1 : ℤ)
    rw [hf_val q]; ring
  let hA_K := isHermitian_operatorTruncation_infiniteSymmWeightedJacobi blocks chi K
  have hsub_le := abs_eigCount_submatrix_sub_le hA_K f lambda
  let S := Finset.filter (fun q : Fin N' ↦ (q : ℕ) = 0 ∨ (q : ℕ) + 1 = N') Finset.univ
  have hS_card : S.card ≤ 2 := by
    by_cases hN0 : N' = 0
    · have hem : S = ∅ := by ext q; exact absurd q.2 (by omega)
      simp [hem]
    · have hNpos : 0 < N' := Nat.pos_of_ne_zero hN0
      let q0 : Fin N' := ⟨0, hNpos⟩
      let q1 : Fin N' := ⟨N' - 1, by omega⟩
      have hsub : S ⊆ {q0, q1} := by
        intro q hq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, q0, q1] at hq ⊢
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hrows : ∀ q ∉ S, ∀ q' : Fin N',
      ((operatorTruncation (infiniteSymmWeightedJacobi blocks chi) K).submatrix f f) q q' =
        macroMatrix blocks w q q' := by
    intro q hq q'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hq
    have hq0 : 0 < (q : ℕ) := Nat.pos_of_ne_zero hq.1
    have hq1 : (q : ℕ) + 1 < N' := by omega
    rw [Matrix.submatrix_apply, infiniteSymmWeightedJacobi_def, operatorTruncation_jacobiOperator]
    rw [macroMatrix_def]
    rw [symmWeightedCapacitance_interior_apply _ hq0 hq1 q']
    have h1 : (f q = f q') ↔ ((q : ℕ) = (q' : ℕ)) := by
      rw [f.injective.eq_iff, Fin.ext_iff]
    have h2 : ((f q' : ℕ) = (f q : ℕ) + 1) ↔ ((q : ℕ) + 1 = (q' : ℕ)) := by
      have hq_z := hf_val q; have hq'_z := hf_val q'; omega
    have h3 : ((f q : ℕ) = (f q' : ℕ) + 1) ↔ ((q' : ℕ) + 1 = (q : ℕ)) := by
      have hq_z := hf_val q; have hq'_z := hf_val q'; omega
    simp only [h1, h2, h3, biInfiniteWeightedDiag_apply, biInfiniteWeightedOffDiag_apply]
    have pq := windowSeq_biInfinite_params blocks chi L (m_neg K) (m_pos K) q
    have pq' := windowSeq_biInfinite_params blocks chi L (m_neg K) (m_pos K) q'
    dsimp only at pq pq'
    by_cases hqq' : (q : ℕ) = (q' : ℕ)
    · have hfin : q' = q := Fin.ext hqq'.symm
      subst q'
      simp only [↓reduceIte, biInfiniteWeightedDiagSeq_def, biInfiniteSymmDiag_def, hf_trunc q]
      let qm : Fin N' := ⟨(q : ℕ) - 1, by omega⟩
      have pqm := windowSeq_biInfinite_params blocks chi L (m_neg K) (m_pos K) qm
      dsimp only at pqm
      have hqm_idx : a_off + (q : ℤ) - 1 = a_off + (qm : ℤ) := by dsimp [qm]; omega
      rw [hqm_idx, pq.1, pq.2.1, pq.2.2.1, pq.2.2.2, pqm.2.1]
    · simp only [hqq', ↓reduceIte]
      by_cases hsup : (q : ℕ) + 1 = (q' : ℕ)
      · simp only [hsup, ↓reduceIte, biInfiniteWeightedOffDiagSeq_def, biInfiniteSymmOffDiag_def,
          hf_trunc q]
        have hqp_idx : a_off + (q : ℤ) + 1 = a_off + (q' : ℤ) := by omega
        rw [hqp_idx, pq.1, pq.2.1, pq.2.2.1, pq.2.2.2, pq'.1, pq'.2.2.1, pq'.2.2.2]
      · simp only [hsup, ↓reduceIte]
        by_cases hsub : (q' : ℕ) + 1 = (q : ℕ)
        · simp only [hsub, ↓reduceIte, biInfiniteWeightedOffDiagSeq_def,
            biInfiniteSymmOffDiag_def, hf_trunc q']
          have hqp_idx : a_off + (q' : ℤ) + 1 = a_off + (q : ℤ) := by omega
          rw [hqp_idx, pq.1, pq.2.2.1, pq.2.2.2, pq'.1, pq'.2.1, pq'.2.2.1, pq'.2.2.2]
        · simp [hsub]
  have hrow_le := abs_eigCount_sub_le_rows (hA_K.submatrix f) (isHermitian_macroMatrix blocks w)
    S hrows lambda
  have hdiff := abs_sub_le (eigCount hA_K lambda : ℤ)
    (eigCount (hA_K.submatrix f) lambda : ℤ)
    (eigCount (isHermitian_macroMatrix blocks w) lambda : ℤ)
  simp only [Fintype.card_fin] at hsub_le
  dsimp only [N', w] at hsub_le hrow_le hdiff ⊢
  linarith [show (S.card : ℤ) ≤ 2 from Int.ofNat_le.mpr hS_card]

/-- Almost sure convergence of the empirical cumulative densities of states of the $K$-truncations
of $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ to `limitingCDF`. -/
theorem tendsto_empiricalSpectralCDF_operatorTruncation {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (hD : 0 < D) (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ, ∀ lambda : ℝ,
      Filter.Tendsto
        (fun K : ℕ ↦
          empiricalSpectralCDF (operatorTruncation (infiniteSymmWeightedJacobi blocks (chi ω)) K)
            lambda)
        Filter.atTop (nhds (limitingCDF blocks p lambda)) := by
  filter_upwards [ae_goodMacroAvg μ hp_nonneg hmeas hindep hlaw] with ω hgood lambda
  refine tendsto_empiricalSpectralCDF_of_windowApprox blocks hp_nonneg hp_sum hgood lambda
    (fun K ↦ 2 * K + 1) (fun K ↦ Nat.succ_pos _) ?_
    (fun K ↦ operatorTruncation (infiniteSymmWeightedJacobi blocks (chi ω)) K)
    (fun K ↦ isHermitian_operatorTruncation_infiniteSymmWeightedJacobi blocks (chi ω) K)
    (fun L hL ↦ operatorTruncation_approx_windowSeq hD blocks (chi ω) L hL lambda)
  rw [Filter.tendsto_atTop_atTop]
  intro M
  exact ⟨M, fun K hK ↦ by omega⟩

/-- Almost sure weak convergence of the empirical spectral probability measures of the
$K$-truncations of $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ (via `TauCeti`'s
canonical `Matrix.spectralMeasure`) to the deterministic atomless limiting spectral measure. -/
theorem ergodic_convergence_truncations {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (hD : 0 < D) (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun K : ℕ ↦
          (operatorTruncation (infiniteSymmWeightedJacobi blocks (chi ω)) K).spectralMeasure
            (isHermitian_operatorTruncation_infiniteSymmWeightedJacobi blocks (chi ω) K))
        Filter.atTop (nhds (limitingSpectralMeasure blocks hp_nonneg hp_sum)) := by
  have hnull : MeasureTheory.NullSingletonClass
      (limitingSpectralMeasure blocks hp_nonneg hp_sum : MeasureTheory.Measure ℝ) :=
    nullSingletonClass_limitingSpectralMeasure blocks hp_nonneg hp_sum
  filter_upwards [tendsto_empiricalSpectralCDF_operatorTruncation μ hD blocks hp_nonneg hp_sum
    hmeas hindep hlaw] with ω hω
  exact (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf).mpr fun x ↦ by
    simpa [cdf_spectralMeasure, cdf_limitingSpectralMeasure] using hω x

/-! ### Corollary 3.3: Convergence for Finite Block-Disordered Systems -/

private lemma totalResonators_sub_blockSlice_le {D K W : ℕ}
    (blocks : Fin D → ResonatorBlock) (sigma : FiniteBlockSeq D K) {a : ℕ} (ha : a + W ≤ K) :
    totalResonators blocks sigma - totalResonators blocks (blockSlice sigma a ha) ≤
      (K - W) * blockLenBound blocks := by
  let f : Fin W ↪ Fin K :=
    ⟨fun j ↦ ⟨a + j.1, by omega⟩,
      fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let S := Finset.map f Finset.univ
  have hS_sum : ∑ r ∈ S, (blocks (sigma r)).len =
      totalResonators blocks (blockSlice sigma a ha) := by
    rw [Finset.sum_map, totalResonators_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockSlice_apply]
    rfl
  have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun r ↦ (blocks (sigma r)).len)
  rw [← totalResonators_def, hS_sum] at hsplit
  have hrem : totalResonators blocks sigma - totalResonators blocks (blockSlice sigma a ha) =
      ∑ r ∈ Finset.univ \ S, (blocks (sigma r)).len := by omega
  rw [hrem]
  have hcard : (Finset.univ \ S).card = K - W := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp [S]
  calc ∑ r ∈ Finset.univ \ S, (blocks (sigma r)).len
      ≤ ∑ _r ∈ Finset.univ \ S, blockLenBound blocks :=
        Finset.sum_le_sum fun r _ ↦ len_le_blockLenBound blocks _
    _ = (Finset.univ \ S).card * blockLenBound blocks := by simp [Finset.sum_const]
    _ = (K - W) * blockLenBound blocks := by rw [hcard]

private lemma truncateBlockSeq_approx_windowSeq {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (L : ℕ) (hL : 0 < L)
    (lambda : ℝ) :
    ∃ (m_neg m_pos : ℕ → ℕ) (B : ℝ),
      Filter.Tendsto m_neg Filter.atTop Filter.atTop ∧
      Filter.Tendsto m_pos Filter.atTop Filter.atTop ∧
      ∀ M : ℕ, ∃ (_hle : totalResonators blocks (windowSeq chi L (m_neg M) (m_pos M)) ≤
          totalResonators blocks (truncateBlockSeq M chi)),
        ((totalResonators blocks (truncateBlockSeq M chi) -
          totalResonators blocks (windowSeq chi L (m_neg M) (m_pos M)) : ℕ) : ℝ) ≤ B ∧
        |(eigCount (isHermitian_macroMatrix blocks (truncateBlockSeq M chi)) lambda : ℤ) -
          (eigCount (isHermitian_macroMatrix blocks (windowSeq chi L (m_neg M) (m_pos M)))
            lambda : ℤ)| ≤
          ((totalResonators blocks (truncateBlockSeq M chi) -
            totalResonators blocks (windowSeq chi L (m_neg M) (m_pos M)) : ℕ) : ℤ) + 2 := by
  let L_max := blockLenBound blocks
  have hLmax : 1 ≤ L_max := one_le_blockLenBound hD blocks
  let m : ℕ → ℕ := fun M ↦ M / L
  have hm_tend : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro k
    exact ⟨k * L, fun M hM ↦ (Nat.le_div_iff_mul_le hL).mpr hM⟩
  refine ⟨m, m, ((2 * L) * L_max : ℝ), hm_tend, hm_tend, fun M ↦ ?_⟩
  let a := M - m M * L
  have hmL : m M * L ≤ M := Nat.div_mul_le_self M L
  have hmul : L * (m M + m M) = m M * L + m M * L := by ring
  have ha : a + L * (m M + m M) ≤ 2 * M + 1 := by
    dsimp [a]
    rw [hmul]
    omega
  have hslice_eq : blockSlice (truncateBlockSeq M chi) a ha = windowSeq chi L (m M) (m M) := by
    ext j
    rw [blockSlice_apply, truncateBlockSeq_apply]
    dsimp [windowSeq]
    have hti : truncIdx M ⟨a + j.1, by omega⟩ = ((a + j.1 : ℕ) : ℤ) - (M : ℤ) := rfl
    rw [hti]
    congr 1
    dsimp [a]
    zify [hmL]
    ring
  have hle : totalResonators blocks (windowSeq chi L (m M) (m M)) ≤
      totalResonators blocks (truncateBlockSeq M chi) := by
    rw [← hslice_eq]
    exact (Nat.le_add_left _ _).trans
      (sliceOffset_add_totalResonators_le blocks (truncateBlockSeq M chi) a ha)
  have hdiff_nat : totalResonators blocks (truncateBlockSeq M chi) -
      totalResonators blocks (windowSeq chi L (m M) (m M)) ≤ (2 * L) * L_max := by
    rw [← hslice_eq]
    have hmod : M < m M * L + L := by
      have hdiv := Nat.div_add_mod M L
      have hlt := Nat.mod_lt M hL
      dsimp [m]
      nlinarith
    have hrem : 2 * M + 1 - L * (m M + m M) ≤ 2 * L := by
      rw [hmul]
      omega
    exact (totalResonators_sub_blockSlice_le blocks (truncateBlockSeq M chi) ha).trans
      (Nat.mul_le_mul_right _ hrem)
  have hdiff_eig := abs_eigCount_blockSlice_sub_le blocks (truncateBlockSeq M chi) ha lambda
  rw [hslice_eq] at hdiff_eig
  exact ⟨hle, by exact_mod_cast hdiff_nat, hdiff_eig⟩

/-- Almost sure convergence of the empirical cumulative densities of states of the finite
generalised gauge capacitance matrices $\mathcal{C}^\gamma(\chi_M)$ to `limitingCDF`. -/
theorem tendsto_empiricalSpectralCDF_genGaugeCapacitance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (hD : 0 < D) (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ, ∀ lambda : ℝ,
      Filter.Tendsto
        (fun M : ℕ ↦
          empiricalSpectralCDF
            (unrollFiniteBlocks blocks (truncateBlockSeq M (chi ω))).genGaugeCapacitanceMatrix
            lambda)
        Filter.atTop (nhds (limitingCDF blocks p lambda)) := by
  filter_upwards [ae_goodMacroAvg μ hp_nonneg hmeas hindep hlaw] with ω hgood lambda
  simp_rw [ResonatorChain.empiricalSpectralCDF_genGaugeCapacitance_eq_symmWeighted,
    ← macroMatrix_def]
  have htend_N : Filter.Tendsto (fun M ↦ totalResonators blocks (truncateBlockSeq M (chi ω)))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨K, fun M hM ↦ ?_⟩
    calc K ≤ 2 * M + 1 := by omega
      _ ≤ totalResonators blocks (truncateBlockSeq M (chi ω)) :=
          le_totalResonators blocks (truncateBlockSeq M (chi ω))
  exact tendsto_empiricalSpectralCDF_of_windowApprox blocks hp_nonneg hp_sum hgood lambda
    (fun M ↦ totalResonators blocks (truncateBlockSeq M (chi ω)))
    (fun M ↦ totalResonators_truncateBlockSeq_pos blocks (chi ω) M) htend_N
    (fun M ↦ macroMatrix blocks (truncateBlockSeq M (chi ω)))
    (fun M ↦ isHermitian_macroMatrix blocks (truncateBlockSeq M (chi ω)))
    (fun L hL ↦ truncateBlockSeq_approx_windowSeq hD blocks (chi ω) L hL lambda)

/-- Almost sure weak convergence of the empirical spectral probability measures
$D(\mathcal{C}^\gamma(\chi_M), d\lambda)$ to the deterministic atomless limiting spectral
measure $D(\mathcal{V}^{1/2}\mathcal{J}^\gamma\mathcal{V}^{1/2}, d\lambda)$. -/
theorem spectral_convergence_finite_blocks {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (hD : 0 < D) (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun M : ℕ ↦
          empiricalSpectralMeasure
            (totalResonators_truncateBlockSeq_pos blocks (chi ω) M)
            (unrollFiniteBlocks blocks (truncateBlockSeq M (chi ω))).genGaugeCapacitanceMatrix
            (unrollFiniteBlocks blocks
              (truncateBlockSeq M (chi ω))).card_roots_charpoly_genGaugeCapacitanceMatrix)
        Filter.atTop (nhds (limitingSpectralMeasure blocks hp_nonneg hp_sum)) := by
  have hnull : MeasureTheory.NullSingletonClass
      (limitingSpectralMeasure blocks hp_nonneg hp_sum : MeasureTheory.Measure ℝ) :=
    nullSingletonClass_limitingSpectralMeasure blocks hp_nonneg hp_sum
  filter_upwards [tendsto_empiricalSpectralCDF_genGaugeCapacitance μ hD blocks hp_nonneg hp_sum
    hmeas hindep hlaw] with ω hω
  exact (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf).mpr fun x ↦ by
    simpa [cdf_empiricalSpectralMeasure, cdf_limitingSpectralMeasure] using hω x

/-- Almost sure weak convergence of `TauCeti`'s canonical `Matrix.spectralMeasure` for the
symmetrised finite chains $V^{1/2} J^\gamma(\chi_M) V^{1/2}$ to `limitingSpectralMeasure`. -/
theorem spectral_convergence_finite_blocks_symmWeighted {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {D : ℕ} (hD : 0 < D) (blocks : Fin D → ResonatorBlock) {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1)
    {chi : Ω → BiInfiniteBlockSeq D}
    (hmeas : ∀ m : ℤ, Measurable fun ω ↦ chi ω m)
    (hindep : ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ)
    (hlaw : ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d)) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun M : ℕ ↦
          let c := unrollFiniteBlocks blocks (truncateBlockSeq M (chi ω))
          have : Nonempty (Fin (totalResonators blocks (truncateBlockSeq M (chi ω)))) :=
            Fin.pos_iff_nonempty.mp (totalResonators_truncateBlockSeq_pos blocks (chi ω) M)
          c.symmWeightedCapacitance.spectralMeasure c.isHermitian_symmWeightedCapacitance)
        Filter.atTop (nhds (limitingSpectralMeasure blocks hp_nonneg hp_sum)) := by
  filter_upwards [spectral_convergence_finite_blocks μ hD blocks hp_nonneg hp_sum hmeas hindep hlaw]
    with ω hω
  refine hω.congr fun M ↦ ?_
  have : Nonempty (Fin (totalResonators blocks (truncateBlockSeq M (chi ω)))) :=
    Fin.pos_iff_nonempty.mp (totalResonators_truncateBlockSeq_pos blocks (chi ω) M)
  exact (unrollFiniteBlocks blocks
    (truncateBlockSeq M (chi ω))).empiricalSpectralMeasure_genGaugeCapacitance_eq_spectralMeasure

/-! ### Non-Vacuity: Product-Measure Construction of I.I.D. Block Sequences -/

/-- Existence of a probability space `(Ω, μ)` carrying a measurable i.i.d. bi-infinite block
sequence `chi : Ω → BiInfiniteBlockSeq D` with marginal block weights `p`. -/
theorem exists_iid_biInfiniteBlockSeq {D : ℕ} {p : Fin D → ℝ}
    (hp_nonneg : ∀ d, 0 ≤ p d) (hp_sum : ∑ d, p d = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ) (chi : Ω → BiInfiniteBlockSeq D),
      (∀ m : ℤ, Measurable fun ω ↦ chi ω m) ∧
      ProbabilityTheory.iIndepFun (fun m ω ↦ chi ω m) μ ∧
      ∀ (m : ℤ) (d : Fin D), μ {ω | chi ω m = d} = ENNReal.ofReal (p d) := by
  let ν : MeasureTheory.Measure (Fin D) :=
    ∑ d : Fin D, ENNReal.ofReal (p d) • MeasureTheory.Measure.dirac d
  have hsum_apply : ∀ (s : Finset (Fin D)) (A : Set (Fin D)),
      (∑ d ∈ s, ENNReal.ofReal (p d) • MeasureTheory.Measure.dirac d) A =
        ∑ d ∈ s, ENNReal.ofReal (p d) * (A.indicator (fun _ ↦ 1) d) := by
    intro s A
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, add_apply, ih, smul_apply,
        MeasureTheory.Measure.dirac_apply, smul_eq_mul]
      rfl
  have hν_prob : MeasureTheory.IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp [ν]
    rw [hsum_apply]
    simp only [Set.mem_univ, Set.indicator_of_mem, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ hp_nonneg d), hp_sum, ENNReal.ofReal_one]
  let μ : MeasureTheory.Measure (BiInfiniteBlockSeq D) :=
    MeasureTheory.Measure.infinitePi (fun _ : ℤ ↦ ν)
  refine ⟨BiInfiniteBlockSeq D, inferInstance, μ, inferInstance, id, ?_, ?_, ?_⟩
  · exact fun m ↦ measurable_pi_apply m
  · exact ProbabilityTheory.iIndepFun_infinitePi
      (X := fun (_ : ℤ) (d : Fin D) ↦ d) (fun _ ↦ measurable_id)
  · intro m d
    have heval : {ω : BiInfiniteBlockSeq D | ω m = d} =
        (fun ω : BiInfiniteBlockSeq D ↦ ω m) ⁻¹' {d} := rfl
    change μ {ω : BiInfiniteBlockSeq D | ω m = d} = ENNReal.ofReal (p d)
    rw [heval, ← MeasureTheory.Measure.map_apply (measurable_pi_apply m)
        (MeasurableSet.singleton d), MeasureTheory.Measure.infinitePi_map_eval]
    dsimp [ν]
    rw [hsum_apply, Finset.sum_eq_single d]
    · simp
    · intro d' _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ d) hmem

end Papers.arxiv_2507_02096

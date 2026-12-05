module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Fang, Ava Irons, Ella Lippelman,
   Steven J. Miller, "Benford Behavior in Stick Fragmentation Problems", arXiv:2508.17360,
   https://arxiv.org/abs/2508.17360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17360.BenfordConvergence
public import Papers.arxiv_2508_17360.StickModel

import PaperLib.Probability.Distributions.Benford.DensityFourier
import Mathlib.MeasureTheory.Function.Floor

/-!
# Necessary and Sufficient Condition for Strong Benford Convergence in Stick Fragmentation

Complete proof of the necessary and sufficient condition for strong Benford behavior in the fixed
multi-proportion 1-dimensional stick fragmentation model from `arXiv:2508.17360` (*Benford Behavior
in Stick Fragmentation Problems*, Fang–Irons–Lippelman–Miller), together with its specialization
to Becker et al.'s fixed single-proportion model (`m = 2`) and concrete trinomial and binary
witnesses.

## Main declarations

* `Papers.arxiv_2508_17360.card_image_fract_logb_pathStickLength_le`: when every adjacent ratio
  $\log_b(w_i / w_{i+1}) = q_i \in \mathbb{Q}$, the stage-$N$ fractional parts
  $\{\log_b(L \prod_t w_{\sigma(t)})\}$ take at most $\prod_{i=1}^{m-1} \mathrm{den}(q_i)$
  distinct values modulo $1$.
* `Papers.arxiv_2508_17360.not_isStrongBenford_fragStickLength_of_all_rat`: necessity direction —
  rationality of all adjacent logarithmic ratios precludes equidistribution modulo $1$ and hence
  strong Benford convergence.
* `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_of_exists_irrational`: sufficiency
  direction — irrationality of at least one adjacent logarithmic ratio yields exponential decay of
  nonzero torus Fourier moments and strong Benford convergence.
* `Papers.arxiv_2508_17360.general_stickFragmentation_iff`,
  `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_iff_tendsto_ncard`,
  `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_iff_tendsto_multinomial`,
  `Papers.arxiv_2508_17360.isStrongBenford_fragStickLength_iff_tendsto_multinomial_sum`: full
  base-$b$ characterization across the trajectory space, finite-stage uniform path counting, and
  multinomial representations.
* `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation`,
  `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_iff_tendsto_ncard`,
  `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_iff_tendsto_multinomial_sum`,
  `Papers.arxiv_2508_17360.mainTheorem_stickFragmentation_hasBenfordLeadingDigit`: fixed
  multi-proportion stick fragmentation theorem (`m > 2`, base $10$) and weak leading-digit
  corollary.
* `Papers.arxiv_2508_17360.becker_fixedSingleProportion`: specialization to Becker et al.'s fixed
  single-proportion stick fragmentation theorem (`m = 2`).
* `Papers.arxiv_2508_17360.example_tri_rational_not_isStrongBenford`,
  `Papers.arxiv_2508_17360.example_tri_irrational_isStrongBenford`,
  `Papers.arxiv_2508_17360.example_becker_rational_not_isStrongBenford`,
  `Papers.arxiv_2508_17360.example_becker_irrational_isStrongBenford`: explicit $m = 3$ and
  $m = 2$ witnesses confirming joint hypothesis satisfiability for both the rational (non-Benford)
  and irrational (Benford) regimes.

## Source correspondence

Corresponds to `Benford_group_paper.tex` (`arXiv:2508.17360`):

* `thm: 1 dimensional main theorem`, `thm: 1 dimensional main result` (and necessity proof in
  Section 2): `card_image_fract_logb_pathStickLength_le`,
  `not_isStrongBenford_fragStickLength_of_all_rat`,
  `isStrongBenford_fragStickLength_of_exists_irrational`, `mainTheorem_stickFragmentation`,
  `mainTheorem_stickFragmentation_iff_tendsto_ncard`,
  `mainTheorem_stickFragmentation_iff_tendsto_multinomial_sum`,
  `mainTheorem_stickFragmentation_hasBenfordLeadingDigit`.
* `thm:becker`: `becker_fixedSingleProportion`, `example_becker_rational_not_isStrongBenford`,
  `example_becker_irrational_isStrongBenford`.
* Appendix Figures `fig:tri1`, `fig:tri5`: `example_tri_rational_not_isStrongBenford`,
  `example_tri_irrational_isStrongBenford`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_17360

open Convexity Filter MeasureTheory PaperLib ProbabilityTheory TauCeti.Probability Topology

/-! ### Rationality obstruction: finite image modulo 1 -/

private lemma measurable_fract_logb_fragStickLength {m : ℕ} (b L : ℝ) (w : Fin m → ℝ) (N : ℕ) :
    Measurable (fun ω : ℕ → Fin m ↦ Int.fract (Real.logb b (fragStickLength L w N ω))) :=
  measurable_fract.comp ((Real.measurable_log.div_const (Real.log b)).comp
    (measurable_fragStickLength L w N))

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, CircleMethod.stdExp_add, ih]

/-- **Finite mod-1 support under rational ratios**: when $m > 0$, $L > 0$, $w_j > 0$, and every
adjacent base-$b$ logarithmic ratio $\log_b(w_i / w_{i+1})$ equals a rational number $q_i$, the
stage-$N$ fractional parts $\{\log_b(L \prod_{t=1}^N w_{\sigma(t)})\}$ take at most
$\prod_{i=1}^{m-1} \mathrm{den}(q_i)$ distinct values modulo $1$. -/
theorem card_image_fract_logb_pathStickLength_le {m : ℕ} (hm : 0 < m) {b L : ℝ} (hL : 0 < L)
    {w : Fin m → ℝ} (hw : ∀ j, 0 < w j) {q : Fin (m - 1) → ℚ}
    (hq : ∀ i : Fin (m - 1), Real.logb b (w (adjLeft i) / w (adjRight i)) = q i) (N : ℕ) :
    ((Finset.univ : Finset (Fin N → Fin m)).image
      (fun σ ↦ Int.fract (Real.logb b (pathStickLength L w σ)))).card ≤
      ∏ i : Fin (m - 1), (q i).den := by
  classical
  set D : ℕ := ∏ i : Fin (m - 1), (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hD_int_ne : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD_pos.ne'
  set cN : ℝ := Real.logb b L + (N : ℝ) * Real.logb b (w ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
  set Z : (Fin N → Fin m) → ℤ := fun σ ↦
    ∑ i : Fin (m - 1),
      ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), cutCounts σ j : ℕ) : ℤ) *
        (((D / (q i).den : ℕ) : ℤ) * (q i).num)
  have hfract_eq (σ : Fin N → Fin m) :
      Int.fract (Real.logb b (pathStickLength L w σ)) =
        Int.fract (cN + (((Z σ % (D : ℤ)).toNat : ℕ) : ℝ) / (D : ℝ)) := by
    have hlog := logb_pathStickLength_telescoping hm (b := b) hL hw σ
    simp_rw [hq] at hlog
    have hZ_real :
        ∑ i : Fin (m - 1),
          ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), cutCounts σ j : ℕ) : ℝ) *
            ((q i : ℚ) : ℝ) = (Z σ : ℝ) / (D : ℝ) := by
      refine (eq_div_iff hD_ne).mpr ?_
      rw [Finset.sum_mul]
      simp only [Z, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
      have hmul : ((D / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [Rat.cast_def, ← hmul]
      field_simp [hden_ne]
    rw [hlog, hZ_real]
    have hrem_nn : 0 ≤ Z σ % (D : ℤ) := Int.emod_nonneg (Z σ) hD_int_ne
    have hrem_real : (((Z σ % (D : ℤ)).toNat : ℕ) : ℝ) = ((Z σ % (D : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hrem_nn
    have hsplit : (Z σ : ℝ) / (D : ℝ) =
        (((Z σ % (D : ℤ)).toNat : ℕ) : ℝ) / (D : ℝ) + ((Z σ / (D : ℤ) : ℤ) : ℝ) := by
      apply (div_eq_iff hD_ne).mpr
      have hcast : (Z σ : ℝ) =
          (D : ℝ) * ((Z σ / (D : ℤ) : ℤ) : ℝ) + ((Z σ % (D : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (Int.mul_ediv_add_emod (Z σ) (D : ℤ)).symm
      rw [hcast, hrem_real]
      field_simp [hD_ne]
      ring
    rw [hsplit, ← add_assoc, Int.fract_add_intCast]
  have hsub :
      (Finset.univ : Finset (Fin N → Fin m)).image
          (fun σ ↦ Int.fract (Real.logb b (pathStickLength L w σ))) ⊆
        (Finset.univ : Finset (Fin D)).image
          (fun r ↦ Int.fract (cN + (r.1 : ℝ) / (D : ℝ))) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨σ, _, rfl⟩
    have hrem_lt : Z σ % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos (Z σ) (by exact_mod_cast hD_pos)
    have hr_lt : (Z σ % (D : ℤ)).toNat < D := by
      have hrem_nn : 0 ≤ Z σ % (D : ℤ) := Int.emod_nonneg (Z σ) hD_int_ne
      exact_mod_cast (Int.toNat_of_nonneg hrem_nn).symm ▸ hrem_lt
    exact Finset.mem_image.mpr ⟨⟨(Z σ % (D : ℤ)).toNat, hr_lt⟩, Finset.mem_univ _,
      (hfract_eq σ).symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [D]))

/-- **Necessity of an irrational logarithmic ratio**: if $m > 0$, $L > 0$, $b > 1$, $w_j > 0$, and
$\log_b(w_i / w_{i+1}) \in \mathbb{Q}$ for all $i \in \mathrm{Fin}\, (m - 1)$, then
`fragStickLength L w` does not converge to strong Benford's law in base $b$ under `fragMeasure m`.
-/
theorem not_isStrongBenford_fragStickLength_of_all_rat {m : ℕ} (hm : 0 < m) {b L : ℝ}
    (hb : 1 < b) (hL : 0 < L) {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (hrat : ∀ i : Fin (m - 1), ¬ Irrational (Real.logb b (w (adjLeft i) / w (adjRight i)))) :
    ¬ IsStrongBenford b (fragStickLength L w) (@fragMeasure m ⟨hm.ne'⟩) := by
  have : NeZero m := ⟨hm.ne'⟩
  intro hB
  have hex (i : Fin (m - 1)) :
      ∃ q : ℚ, Real.logb b (w (adjLeft i) / w (adjRight i)) = q := by
    have h := hrat i
    rw [Irrational, Set.mem_range, not_not] at h
    exact h.imp fun q hq ↦ hq.symm
  choose q hq using hex
  have heq : IsEquidistributedModOneRV (fun N ω ↦ Real.logb b (fragStickLength L w N ω))
      (fragMeasure m) :=
    (isStrongBenford_iff_isEquidistributedModOneRV_logb hb _ _).mp hB
  set D : ℕ := ∏ i : Fin (m - 1), (q i).den
  have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  let I : Fin (D + 1) → Set ℝ := fun r ↦
    Set.Ioc ((r.1 : ℝ) / ((D : ℝ) + 1)) (((r.1 : ℝ) + 1) / ((D : ℝ) + 1))
  have htend (r : Fin (D + 1)) :
      Tendsto (fun N ↦
        (fragMeasure m).real {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ∈ I r})
        atTop (nhds (1 / ((D : ℝ) + 1))) := by
    set u : ℝ := (r.1 : ℝ) / ((D : ℝ) + 1)
    set v : ℝ := ((r.1 : ℝ) + 1) / ((D : ℝ) + 1)
    have hr_le : (r.1 : ℝ) + 1 ≤ (D : ℝ) + 1 := by
      have : r.1 + 1 ≤ D + 1 := r.2
      exact_mod_cast this
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hD_pos.le, div_le_one_of_le₀ (by linarith) hD_pos.le⟩
    have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by positivity) hD_pos.le, div_le_one_of_le₀ hr_le hD_pos.le⟩
    have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hD_pos.le
    have hprob (N : ℕ) :
        (fragMeasure m).real {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ∈ I r} =
          (fragMeasure m).real {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ v} -
            (fragMeasure m).real {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ u} := by
      have hset :
          {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ∈ I r} =
            {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ v} \
              {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ u} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioc, I, u, v, not_le]
        exact and_comm
      have hsub :
          {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ u} ⊆
            {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ v} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans huv
      have hmeas : MeasurableSet {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ≤ u} :=
        measurableSet_Iic.preimage (measurable_fract_logb_fragStickLength b L w N)
      rw [hset, measureReal_sdiff hsub hmeas (measure_ne_top _ _)]
    simp_rw [hprob]
    have hlim_sub : v - u = 1 / ((D : ℝ) + 1) := by simp only [u, v]; ring
    rw [← hlim_sub]
    exact (heq v hv_mem).sub (heq u hu_mem)
  have hev_all : ∀ᶠ N in atTop, ∀ r : Fin (D + 1),
      0 < (fragMeasure m).real {ω | Int.fract (Real.logb b (fragStickLength L w N ω)) ∈ I r} := by
    rw [Filter.eventually_all]
    exact fun r ↦ (htend r).eventually (Ioi_mem_nhds (one_div_pos.mpr hD_pos))
  obtain ⟨N₀, hN₀⟩ := hev_all.exists
  have hpick : ∀ r : Fin (D + 1),
      ∃ σ : Fin N₀ → Fin m, Int.fract (Real.logb b (pathStickLength L w σ)) ∈ I r := by
    intro r
    have hpos_div :
        0 < ({σ : Fin N₀ → Fin m |
          Int.fract (Real.logb b (pathStickLength L w σ)) ∈ I r}.ncard : ℝ) / (m ^ N₀ : ℝ) := by
      simpa only [← fragMeasure_real_preimage_eq_div (m := m) (N := N₀) (L := L) (w := w)
        (Q := fun x ↦ Int.fract (Real.logb b x) ∈ I r)] using hN₀ r
    have hncard_pos :
        0 < {σ : Fin N₀ → Fin m |
          Int.fract (Real.logb b (pathStickLength L w σ)) ∈ I r}.ncard := by
      exact_mod_cast (div_pos_iff_of_pos_right (pow_pos (Nat.cast_pos.mpr hm) N₀)).mp hpos_div
    exact Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
  choose σ hσ using hpick
  let f : Fin (D + 1) → ℝ := fun r ↦ Int.fract (Real.logb b (pathStickLength L w (σ r)))
  have hinj : Function.Injective f := by
    suffices hlt_imp : ∀ r₁ r₂ : Fin (D + 1), r₁.1 < r₂.1 → f r₁ < f r₂ by
      intro r₁ r₂ heq_f
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (hlt_imp r₁ r₂ hlt).ne heq_f
      · exact (hlt_imp r₂ r₁ hlt).ne heq_f.symm
    intro r₁ r₂ hlt
    have hle : ((r₁.1 : ℝ) + 1) / ((D : ℝ) + 1) ≤ (r₂.1 : ℝ) / ((D : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hD_pos.le
    exact lt_of_le_of_lt (hσ r₁).2 (lt_of_le_of_lt hle (hσ r₂).1)
  have himage_sub :
      Finset.univ.image f ⊆
        (Finset.univ : Finset (Fin N₀ → Fin m)).image
          (fun τ ↦ Int.fract (Real.logb b (pathStickLength L w τ))) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (σ r))
  have hcard_lo : D + 1 ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcontr : D + 1 ≤ D :=
    hcard_lo.trans ((Finset.card_le_card himage_sub).trans
      (card_image_fract_logb_pathStickLength_le hm hL hw hq N₀))
  omega

/-! ### Irrationality sufficiency: Fourier contraction on the product space -/

private lemma norm_integral_stdExp_categorical_lt_one {m : ℕ} [NeZero m] {b : ℝ}
    {w : Fin m → ℝ} (hw : ∀ j, 0 < w j) {i₀ : Fin (m - 1)}
    (hirr : Irrational (Real.logb b (w (adjLeft i₀) / w (adjRight i₀)))) {h : ℤ} (hh : h ≠ 0) :
    ‖∫ j : Fin m, CircleMethod.stdExp ((h : ℝ) * Real.logb b (w j))
      ∂(categoricalMeasure (uniformSimplex (Fin m)))‖ < 1 := by
  let μ : Measure (Fin m) := categoricalMeasure (uniformSimplex (Fin m))
  let φ : Fin m → ℝ := fun j ↦ Real.logb b (w j)
  let ν : Measure ℝ := μ.map φ
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_of_finite φ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hint_eq :
      ∫ j : Fin m, CircleMethod.stdExp ((h : ℝ) * Real.logb b (w j)) ∂μ =
        ∫ x : ℝ, CircleMethod.stdExp ((h : ℝ) * x) ∂ν := by
    symm
    refine integral_map (measurable_of_finite φ).aemeasurable ?_
    exact (CircleMethod.continuous_stdExp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hnorm_le : ‖∫ x : ℝ, CircleMethod.stdExp ((h : ℝ) * x) ∂ν‖ ≤ 1 := by
    calc ‖∫ x : ℝ, CircleMethod.stdExp ((h : ℝ) * x) ∂ν‖
        ≤ ∫ x : ℝ, ‖CircleMethod.stdExp ((h : ℝ) * x)‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ _ : ℝ, (1 : ℝ) ∂ν := by simp_rw [CircleMethod.norm_stdExp]
      _ = 1 := by simp [probReal_univ]
  rw [hint_eq]
  refine lt_of_le_of_ne hnorm_le fun heq ↦ ?_
  obtain ⟨a, _, hae⟩ := (norm_integral_stdExp_eq_one_iff (μ := ν) hh).mp heq
  have hpoint (j : Fin m) : ∃ z : ℤ, φ j = a + (z : ℝ) / h := by
    have hmem : φ j ∈ (uniformSimplex (Fin m)).weights.support.image φ := by
      refine Finset.mem_image_of_mem φ ?_
      rw [Finsupp.mem_support_iff, uniformSimplex_weights_apply, Fintype.card_fin]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
    have hne0 : ν {φ j} ≠ 0 :=
      Convexity.StdSimplex.map_categoricalMeasure_singleton_ne_zero (uniformSimplex (Fin m)) φ hmem
    by_contra hnot
    have hsub : ({φ j} : Set ℝ) ⊆ {x : ℝ | ¬ ∃ z : ℤ, x = a + (z : ℝ) / h} := fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      simpa only [Set.mem_ofPred_eq, hx] using hnot
    exact hne0 (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨z₁, hz₁⟩ := hpoint (adjLeft i₀)
  obtain ⟨z₂, hz₂⟩ := hpoint (adjRight i₀)
  have hrat :
      Real.logb b (w (adjLeft i₀) / w (adjRight i₀)) = (((z₁ - z₂ : ℤ) / (h : ℚ) : ℚ) : ℝ) := by
    rw [Real.logb_div (hw _).ne' (hw _).ne']
    change φ (adjLeft i₀) - φ (adjRight i₀) = _
    rw [hz₁, hz₂]
    push_cast
    ring
  exact hirr ⟨(z₁ - z₂ : ℤ) / (h : ℚ), hrat.symm⟩

/-- **Sufficiency of an irrational logarithmic ratio**: if $m > 0$, $L > 0$, $b > 1$, $w_j > 0$,
and at least one adjacent logarithmic ratio $\log_b(w_i / w_{i+1})$ is irrational, then
`fragStickLength L w` converges to strong Benford's law in base $b$ under `fragMeasure m`. -/
theorem isStrongBenford_fragStickLength_of_exists_irrational {m : ℕ} (hm : 0 < m) {b L : ℝ}
    (hb : 1 < b) (hL : 0 < L) {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (hirr : ∃ i : Fin (m - 1), Irrational (Real.logb b (w (adjLeft i) / w (adjRight i)))) :
    IsStrongBenford b (fragStickLength L w) (@fragMeasure m ⟨hm.ne'⟩) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i₀, hi₀⟩ := hirr
  have hX (N : ℕ) : AEMeasurable (fragStickLength L w N) (fragMeasure m) :=
    (measurable_fragStickLength L w N).aemeasurable
  rw [isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hX]
  intro h hh
  let z : ℂ := ∫ j : Fin m, CircleMethod.stdExp ((h : ℝ) * Real.logb b (w j))
    ∂(categoricalMeasure (uniformSimplex (Fin m)))
  let c : ℂ := CircleMethod.stdExp ((h : ℝ) * Real.logb b L)
  have hint (N : ℕ) :
      ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (fragStickLength L w N ω))
        ∂(fragMeasure m) = c * z ^ N := by
    have hmap :
        ∫ ω, CircleMethod.stdExp ((h : ℝ) * Real.logb b (fragStickLength L w N ω))
          ∂(fragMeasure m) =
          ∫ σ : Fin N → Fin m,
            CircleMethod.stdExp ((h : ℝ) * Real.logb b (pathStickLength L w σ))
            ∂(stageMeasure m N) := by
      rw [← map_prefixPath_fragMeasure m N]
      symm
      exact integral_map (measurable_prefixPath N).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable
    rw [hmap]
    have hfun (σ : Fin N → Fin m) :
        CircleMethod.stdExp ((h : ℝ) * Real.logb b (pathStickLength L w σ)) =
          c * ∏ t : Fin N, CircleMethod.stdExp ((h : ℝ) * Real.logb b (w (σ t))) := by
      rw [logb_pathStickLength hL hw σ, mul_add, CircleMethod.stdExp_add, Finset.mul_sum,
        stdExp_sum]
    simp_rw [hfun, integral_const_mul]
    congr 1
    rw [stageMeasure_def]
    simpa only [Fintype.card_fin] using
      MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin N)
        (fun j : Fin m ↦ CircleMethod.stdExp ((h : ℝ) * Real.logb b (w j)))
        (μ := categoricalMeasure (uniformSimplex (Fin m)))
  have hz_lt : ‖z‖ < 1 :=
    norm_integral_stdExp_categorical_lt_one hw hi₀ (by omega : (h : ℤ) ≠ 0)
  have hnorm_pow : Tendsto (fun N : ℕ ↦ ‖z ^ N‖) atTop (nhds 0) := by
    simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz_lt
  have hz_pow : Tendsto (fun N ↦ z ^ N) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_pow
  simpa only [hint, mul_zero] using hz_pow.const_mul c

/-! ### General characterization, finite counting & multinomial equivalences -/

/-- **General multi-proportion characterization** in arbitrary base $b > 1$ ($m > 0$, $L > 0$,
positive piece proportions $w_1, \dots, w_m > 0$): `fragStickLength L w` converges to strong
Benford's law in base $b$ under `fragMeasure m` iff at least one adjacent logarithmic ratio
$\log_b(w_i / w_{i+1})$ is irrational. -/
theorem general_stickFragmentation_iff {m : ℕ} (hm : 0 < m) {b L : ℝ} (hb : 1 < b) (hL : 0 < L)
    {w : Fin m → ℝ} (hw : ∀ j, 0 < w j) :
    IsStrongBenford b (fragStickLength L w) (@fragMeasure m ⟨hm.ne'⟩) ↔
      ∃ i : Fin (m - 1), Irrational (Real.logb b (w (adjLeft i) / w (adjRight i))) := by
  refine ⟨fun hB ↦ ?_, isStrongBenford_fragStickLength_of_exists_irrational hm hb hL hw⟩
  by_contra hno
  push Not at hno
  exact not_isStrongBenford_fragStickLength_of_all_rat hm hb hL hw hno hB

/-- Empirical uniform path-counting equivalence for strong Benford convergence across the $m^N$
paths of length $N$. -/
theorem isStrongBenford_fragStickLength_iff_tendsto_ncard {m : ℕ} (hm : 0 < m) {b : ℝ} (L : ℝ)
    (w : Fin m → ℝ) :
    IsStrongBenford b (fragStickLength L w) (@fragMeasure m ⟨hm.ne'⟩) ↔
      ∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N : ℕ ↦
          ({σ : Fin N → Fin m | Real.mantissa b (pathStickLength L w σ) ≤ s}.ncard : ℝ) /
            (m ^ N : ℝ))
          atTop (nhds (Real.logb b s)) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [isStrongBenford_iff]
  refine forall₂_congr fun s _ ↦ ?_
  simp only [fragMeasure_real_preimage_eq_div (m := m) (L := L) (w := w)
    (Q := fun x ↦ Real.mantissa b x ≤ s)]

/-- Multinomial-law equivalence for strong Benford convergence of $N$-stage stick lengths. -/
theorem isStrongBenford_fragStickLength_iff_tendsto_multinomial {m : ℕ} (hm : 0 < m) {b : ℝ}
    (L : ℝ) (w : Fin m → ℝ) :
    IsStrongBenford b (fragStickLength L w) (@fragMeasure m ⟨hm.ne'⟩) ↔
      ∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N : ℕ ↦
          (multinomialMeasure N (@uniformSimplex (Fin m) _ ⟨⟨0, hm⟩⟩)).real
            {k : Fin m → ℕ | Real.mantissa b (multinomialStickLength L w k) ≤ s})
          atTop (nhds (Real.logb b s)) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [isStrongBenford_iff]
  refine forall₂_congr fun s _ ↦ ?_
  simp only [fragMeasure_real_preimage_eq_multinomialMeasure (m := m) (L := L) (w := w)
    (Q := fun x ↦ Real.mantissa b x ≤ s)]

/-- Multinomial coefficient sum equivalence for strong Benford convergence of $N$-stage stick
lengths. -/
theorem isStrongBenford_fragStickLength_iff_tendsto_multinomial_sum {m : ℕ} (hm : 0 < m) {b : ℝ}
    (L : ℝ) (w : Fin m → ℝ) :
    IsStrongBenford b (fragStickLength L w) (@fragMeasure m ⟨hm.ne'⟩) ↔
      ∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N : ℕ ↦
          (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin m)) N).filter
              (fun k ↦ Real.mantissa b (multinomialStickLength L w k) ≤ s),
            (Nat.multinomial Finset.univ k : ℝ)) / (m ^ N : ℝ))
          atTop (nhds (Real.logb b s)) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [isStrongBenford_iff]
  refine forall₂_congr fun s _ ↦ ?_
  simp only [fragMeasure_real_preimage_eq_sum_multinomial (m := m) (L := L) (w := w)
    (Q := fun x ↦ Real.mantissa b x ≤ s)]

/-! ### Main Theorem (`m > 2`, base 10) and Becker's model (`m = 2`) -/

/-- **Fixed Multi-Proportion Stick Fragmentation Theorem** (`m > 2`, base $10$): given
$p_1, \dots, p_{m-1} \in (0, 1)$ with $\sum_{i=1}^{m-1} p_i < 1$, initial stick length $L > 0$,
and $p_m := 1 - \sum_{i=1}^{m-1} p_i$ (`cutProportion p`), the $m^N$ stick lengths converge to
strong Benford's law in base $10$ if and only if
$y_i = \log_{10}(p_i / p_{i+1}) \notin \mathbb{Q}$ for some $i \in \{1, \dots, m - 1\}$. -/
theorem mainTheorem_stickFragmentation {m : ℕ} (hm : 2 < m) {L : ℝ} (hL : 0 < L)
    (p : Fin (m - 1) → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin (m - 1), p i < 1) :
    IsStrongBenford 10 (fragStickLength L (cutProportion p))
      (@fragMeasure m ⟨(lt_trans zero_lt_two hm).ne'⟩) ↔
      ∃ i : Fin (m - 1),
        Irrational (Real.logb 10 (cutProportion p (adjLeft i) / cutProportion p (adjRight i))) :=
  general_stickFragmentation_iff (lt_trans zero_lt_two hm) (by norm_num) hL
    (cutProportion_pos (fun i ↦ (hp i).1) hsum)

/-- Uniform $m^N$-path counting formulation of `mainTheorem_stickFragmentation` over the lengths
$A_{k_1,\dots,k_m} = L p_1^{k_1} \cdots p_m^{k_m}$ (`multinomialStickLength L (cutProportion p)
(cutCounts σ)`). -/
theorem mainTheorem_stickFragmentation_iff_tendsto_ncard {m : ℕ} (hm : 2 < m) {L : ℝ} (hL : 0 < L)
    (p : Fin (m - 1) → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin (m - 1), p i < 1) :
    (∀ s ∈ Set.Icc (1 : ℝ) 10,
      Tendsto (fun N : ℕ ↦
        ({σ : Fin N → Fin m |
          Real.mantissa 10 (multinomialStickLength L (cutProportion p) (cutCounts σ)) ≤ s}.ncard :
          ℝ) / (m ^ N : ℝ))
        atTop (nhds (Real.logb 10 s))) ↔
      ∃ i : Fin (m - 1),
        Irrational (Real.logb 10 (cutProportion p (adjLeft i) / cutProportion p (adjRight i))) := by
  have hm0 : 0 < m := lt_trans zero_lt_two hm
  have hnc :=
    isStrongBenford_fragStickLength_iff_tendsto_ncard hm0 (b := 10) L (cutProportion p)
  simp_rw [pathStickLength_eq_multinomialStickLength] at hnc
  exact hnc.symm.trans (mainTheorem_stickFragmentation hm hL p hp hsum)

/-- Multinomial-weighted cumulative distribution formulation of `mainTheorem_stickFragmentation`
over exponent tuples $(k_1, \dots, k_m)$ with $k_1 + \cdots + k_m = N$. -/
theorem mainTheorem_stickFragmentation_iff_tendsto_multinomial_sum {m : ℕ} (hm : 2 < m) {L : ℝ}
    (hL : 0 < L) (p : Fin (m - 1) → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin (m - 1), p i < 1) :
    (∀ s ∈ Set.Icc (1 : ℝ) 10,
      Tendsto (fun N : ℕ ↦
        (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin m)) N).filter
            (fun k ↦ Real.mantissa 10 (multinomialStickLength L (cutProportion p) k) ≤ s),
          (Nat.multinomial Finset.univ k : ℝ)) / (m ^ N : ℝ))
        atTop (nhds (Real.logb 10 s))) ↔
      ∃ i : Fin (m - 1),
        Irrational (Real.logb 10 (cutProportion p (adjLeft i) / cutProportion p (adjRight i))) := by
  have hm0 : 0 < m := lt_trans zero_lt_two hm
  exact (isStrongBenford_fragStickLength_iff_tendsto_multinomial_sum hm0 (b := 10) L
    (cutProportion p)).symm.trans (mainTheorem_stickFragmentation hm hL p hp hsum)

/-- **Weak Benford leading-digit law** for the multi-proportion stick fragmentation model: when
at least one adjacent ratio $\log_{10}(p_i / p_{i+1})$ is irrational, each leading digit
$d \in \{1, \dots, 9\}$ occurs with asymptotic probability $\log_{10}((d + 1)/d)$. -/
theorem mainTheorem_stickFragmentation_hasBenfordLeadingDigit {m : ℕ} (hm : 2 < m) {L : ℝ}
    (hL : 0 < L) (p : Fin (m - 1) → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin (m - 1), p i < 1)
    (hirr : ∃ i : Fin (m - 1),
      Irrational (Real.logb 10 (cutProportion p (adjLeft i) / cutProportion p (adjRight i)))) :
    HasBenfordLeadingDigit 10 (fragStickLength L (cutProportion p))
      (@fragMeasure m ⟨(lt_trans zero_lt_two hm).ne'⟩) := by
  have : NeZero m := ⟨(lt_trans zero_lt_two hm).ne'⟩
  exact isStrongBenford_hasBenfordLeadingDigit (by norm_num)
    (fun N ↦ (measurable_fragStickLength L (cutProportion p) N).aemeasurable)
    ((mainTheorem_stickFragmentation hm hL p hp hsum).mpr hirr)

/-- **Fixed Single-Proportion Stick Fragmentation Theorem** (`m = 2`, Becker et al.): for
$0 < p < 1$, initial stick length $L > 0$, and $y \in \mathbb{R}$ with $10^y = (1 - p) / p$, the
binary stick fragmentation process converges to strong Benford's law in base $10$ iff
$y \notin \mathbb{Q}$. -/
theorem becker_fixedSingleProportion {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {L : ℝ} (hL : 0 < L)
    {y : ℝ} (hy : (10 : ℝ) ^ y = (1 - p) / p) :
    IsStrongBenford 10 (fragStickLength L (cutProportion (m := 2) (fun _ ↦ p))) (fragMeasure 2) ↔
      Irrational y := by
  have hw : ∀ j : Fin 2, 0 < cutProportion (m := 2) (fun _ ↦ p) j :=
    cutProportion_pos (fun _ ↦ hp0) (by simpa using hp1)
  rw [general_stickFragmentation_iff (m := 2) (by decide) (by norm_num) hL hw]
  have hlog : Real.logb 10 ((1 - p) / p) = y := by
    rw [← hy, Real.logb_rpow (by norm_num) (by norm_num)]
  have hcut0 : cutProportion (m := 2) (fun _ ↦ p) (adjLeft 0) = p := cutProportion_adjLeft _ 0
  have hcut1 : cutProportion (m := 2) (fun _ ↦ p) (adjRight 0) = 1 - p := by
    simpa [adjRight_def] using cutProportion_last (m := 2) (by decide) (fun _ ↦ p)
  have hneg :
      Real.logb 10 (cutProportion (m := 2) (fun _ ↦ p) (adjLeft 0) /
        cutProportion (m := 2) (fun _ ↦ p) (adjRight 0)) = -y := by
    rw [hcut0, hcut1, show p / (1 - p) = ((1 - p) / p)⁻¹ by field_simp, Real.logb_inv, hlog]
  constructor
  · rintro ⟨i, hi⟩
    rw [Fin.eq_zero i, hneg] at hi
    exact irrational_neg_iff.mp hi
  · intro hyi
    refine ⟨0, ?_⟩
    rw [hneg]
    exact irrational_neg_iff.mpr hyi

/-! ### Concrete trinomial (`m = 3`) and binary (`m = 2`) witnesses -/

private noncomputable def triWitnessProportions (y₁ y₂ : ℝ) : Fin 2 → ℝ :=
  let w₀ : ℝ := (10 : ℝ) ^ (y₁ + y₂)
  let w₁ : ℝ := (10 : ℝ) ^ y₂
  let w₂ : ℝ := 1
  let S : ℝ := w₀ + w₁ + w₂
  ![w₀ / S, w₁ / S]

private lemma triWitnessProportions_mem_Ioo (y₁ y₂ : ℝ) :
    ∀ i : Fin 2, triWitnessProportions y₁ y₂ i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hw₀ : 0 < (10 : ℝ) ^ (y₁ + y₂) := by positivity
  have hw₁ : 0 < (10 : ℝ) ^ y₂ := by positivity
  have hS : 0 < (10 : ℝ) ^ (y₁ + y₂) + (10 : ℝ) ^ y₂ + 1 := by positivity
  intro i
  fin_cases i
  · exact ⟨div_pos hw₀ hS, (div_lt_one hS).mpr (by linarith)⟩
  · exact ⟨div_pos hw₁ hS, (div_lt_one hS).mpr (by linarith)⟩

private lemma triWitnessProportions_sum_lt_one (y₁ y₂ : ℝ) :
    ∑ i : Fin 2, triWitnessProportions y₁ y₂ i < 1 := by
  have hS : 0 < (10 : ℝ) ^ (y₁ + y₂) + (10 : ℝ) ^ y₂ + 1 := by positivity
  rw [Fin.sum_univ_two]
  dsimp only [triWitnessProportions]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← add_div]
  exact (div_lt_one hS).mpr (by linarith)

private lemma logb_cutProportion_triWitness (y₁ y₂ : ℝ) :
    Real.logb 10 (cutProportion (m := 3) (triWitnessProportions y₁ y₂) (adjLeft 0) /
      cutProportion (m := 3) (triWitnessProportions y₁ y₂) (adjRight 0)) = y₁ ∧
    Real.logb 10 (cutProportion (m := 3) (triWitnessProportions y₁ y₂) (adjLeft 1) /
      cutProportion (m := 3) (triWitnessProportions y₁ y₂) (adjRight 1)) = y₂ := by
  let w₀ : ℝ := (10 : ℝ) ^ (y₁ + y₂)
  let w₁ : ℝ := (10 : ℝ) ^ y₂
  let S : ℝ := w₀ + w₁ + 1
  have hS_pos : 0 < S := by positivity
  have hw₁_pos : 0 < w₁ := by positivity
  have hcut0 : cutProportion (m := 3) (triWitnessProportions y₁ y₂) 0 = w₀ / S := by
    simpa [adjLeft_def, triWitnessProportions, w₀, w₁, S] using
      cutProportion_adjLeft (m := 3) (triWitnessProportions y₁ y₂) 0
  have hcut1 : cutProportion (m := 3) (triWitnessProportions y₁ y₂) 1 = w₁ / S := by
    simpa [adjLeft_def, triWitnessProportions, w₀, w₁, S] using
      cutProportion_adjLeft (m := 3) (triWitnessProportions y₁ y₂) 1
  have hcut2 : cutProportion (m := 3) (triWitnessProportions y₁ y₂) 2 = 1 / S := by
    have hl := cutProportion_last (m := 3) (by decide) (triWitnessProportions y₁ y₂)
    have hsum : ∑ i : Fin 2, triWitnessProportions y₁ y₂ i = (w₀ + w₁) / S := by
      rw [Fin.sum_univ_two]
      dsimp only [triWitnessProportions]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, w₀, w₁, S, ← add_div]
    rw [show (2 : Fin 3) = ⟨3 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ from rfl, hl, hsum]
    field_simp [hS_pos.ne']
    simp only [S]
    ring
  have hadj0 : (adjLeft (m := 3) 0, adjRight (m := 3) 0) = (0, 1) := by ext <;> rfl
  have hadj1 : (adjLeft (m := 3) 1, adjRight (m := 3) 1) = (1, 2) := by ext <;> rfl
  constructor
  · have hleft : adjLeft (m := 3) 0 = 0 := congrArg Prod.fst hadj0
    have hright : adjRight (m := 3) 0 = 1 := congrArg Prod.snd hadj0
    rw [hleft, hright, hcut0, hcut1]
    have hdiv : (w₀ / S) / (w₁ / S) = (10 : ℝ) ^ y₁ := by
      have hr : w₀ / w₁ = (10 : ℝ) ^ y₁ := by
        simp only [w₀, w₁, Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
        field_simp [hw₁_pos.ne']
      rw [← hr]
      field_simp [hS_pos.ne', hw₁_pos.ne']
    rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]
  · have hleft : adjLeft (m := 3) 1 = 1 := congrArg Prod.fst hadj1
    have hright : adjRight (m := 3) 1 = 2 := congrArg Prod.snd hadj1
    rw [hleft, hright, hcut1, hcut2]
    rw [show (w₁ / S) / (1 / S) = w₁ by field_simp [hS_pos.ne'],
      Real.logb_rpow (by norm_num) (by norm_num)]

/-- Concrete non-Benford trinomial witness (`m = 3`, $y_1 = -1/3$, $y_2 = -1/2$, $L = 1$):
jointly satisfies every hypothesis of `mainTheorem_stickFragmentation` and fails strong Benford
convergence. -/
theorem example_tri_rational_not_isStrongBenford :
    ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∑ i : Fin 2, p i < 1) ∧
      ¬ IsStrongBenford 10 (fragStickLength 1 (cutProportion p)) (fragMeasure 3) := by
  refine ⟨triWitnessProportions (-1 / 3) (-1 / 2),
    triWitnessProportions_mem_Ioo (-1 / 3) (-1 / 2),
    triWitnessProportions_sum_lt_one (-1 / 3) (-1 / 2), ?_⟩
  rw [mainTheorem_stickFragmentation (m := 3) (by decide) one_pos _
    (triWitnessProportions_mem_Ioo _ _) (triWitnessProportions_sum_lt_one _ _)]
  push Not
  intro i
  obtain ⟨h0, h1⟩ := logb_cutProportion_triWitness (-1 / 3) (-1 / 2)
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
  · rw [show i = 0 from Fin.ext hi, h0]
    exact fun h ↦ h ⟨-1 / 3, by norm_num⟩
  · rw [show i = 1 from Fin.ext hi, h1]
    exact fun h ↦ h ⟨-1 / 2, by norm_num⟩

/-- Concrete Benford trinomial witness (`m = 3`, $y_1 = -1/2$, $y_2 = -\sqrt{2}$, $L = 1$):
jointly satisfies every hypothesis of `mainTheorem_stickFragmentation` and exhibits both strong
Benford convergence and the base-10 leading-digit law. -/
theorem example_tri_irrational_isStrongBenford :
    ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∑ i : Fin 2, p i < 1) ∧
      IsStrongBenford 10 (fragStickLength 1 (cutProportion p)) (fragMeasure 3) ∧
      HasBenfordLeadingDigit 10 (fragStickLength 1 (cutProportion p)) (fragMeasure 3) := by
  refine ⟨triWitnessProportions (-1 / 2) (-√2),
    triWitnessProportions_mem_Ioo (-1 / 2) (-√2),
    triWitnessProportions_sum_lt_one (-1 / 2) (-√2), ?_, ?_⟩
  · refine (mainTheorem_stickFragmentation (m := 3) (by decide) one_pos _
      (triWitnessProportions_mem_Ioo _ _) (triWitnessProportions_sum_lt_one _ _)).mpr ?_
    refine ⟨1, ?_⟩
    rw [(logb_cutProportion_triWitness (-1 / 2) (-√2)).2]
    exact irrational_neg_iff.mpr irrational_sqrt_two
  · refine mainTheorem_stickFragmentation_hasBenfordLeadingDigit (m := 3) (by decide) one_pos _
      (triWitnessProportions_mem_Ioo _ _) (triWitnessProportions_sum_lt_one _ _) ⟨1, ?_⟩
    rw [(logb_cutProportion_triWitness (-1 / 2) (-√2)).2]
    exact irrational_neg_iff.mpr irrational_sqrt_two

/-- Concrete non-Benford Becker witness (`m = 2`, $p = 1/11$, $y = 1$, $L = 1$): jointly satisfies
every hypothesis of `becker_fixedSingleProportion` and fails strong Benford convergence. -/
theorem example_becker_rational_not_isStrongBenford :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ¬ IsStrongBenford 10 (fragStickLength 1 (cutProportion (m := 2) (fun _ ↦ p)))
        (fragMeasure 2) := by
  refine ⟨1 / 11, by norm_num, by norm_num, ?_⟩
  rw [becker_fixedSingleProportion (by norm_num) (by norm_num) one_pos (y := 1)
    (by rw [Real.rpow_one]; norm_num)]
  exact fun h ↦ h ⟨1, by norm_num⟩

/-- Concrete Benford Becker witness (`m = 2`, $p = (1 + 10^{\sqrt{2}})^{-1}$, $y = \sqrt{2}$,
$L = 1$): jointly satisfies every hypothesis of `becker_fixedSingleProportion` and exhibits both
strong Benford convergence and the base-10 leading-digit law. -/
theorem example_becker_irrational_isStrongBenford :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      IsStrongBenford 10 (fragStickLength 1 (cutProportion (m := 2) (fun _ ↦ p)))
        (fragMeasure 2) ∧
      HasBenfordLeadingDigit 10 (fragStickLength 1 (cutProportion (m := 2) (fun _ ↦ p)))
        (fragMeasure 2) := by
  let p : ℝ := (1 + (10 : ℝ) ^ (√2 : ℝ))⁻¹
  have hden : 0 < 1 + (10 : ℝ) ^ (√2 : ℝ) := by positivity
  have hp0 : 0 < p := inv_pos.mpr hden
  have hp1 : p < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) < (10 : ℝ) ^ (√2 : ℝ) by positivity])
  have hy : (10 : ℝ) ^ (√2 : ℝ) = (1 - p) / p := by
    dsimp only [p]
    field_simp [hden.ne']
    ring
  have hB :
      IsStrongBenford 10 (fragStickLength 1 (cutProportion (m := 2) (fun _ ↦ p)))
        (fragMeasure 2) :=
    (becker_fixedSingleProportion hp0 hp1 one_pos hy).mpr irrational_sqrt_two
  refine ⟨p, hp0, hp1, hB, ?_⟩
  exact isStrongBenford_hasBenfordLeadingDigit (by norm_num)
    (fun N ↦ (measurable_fragStickLength 1 (cutProportion (m := 2) (fun _ ↦ p)) N).aemeasurable)
    hB

end Papers.arxiv_2508_17360

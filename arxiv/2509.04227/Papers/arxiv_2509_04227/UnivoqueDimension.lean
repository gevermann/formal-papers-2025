module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.CubicExample
public import Papers.arxiv_2509_04227.EqualDimension
public import Papers.arxiv_2509_04227.PeriodicPerturbation
public import Papers.arxiv_2509_04227.SubstitutionContinuity

/-!
# Hausdorff Dimension and Continuity for Double-Base Univoque Sets

This module establishes the main results on the Hausdorff dimension of the double-base univoque
set $\mathcal{U}_{q_0, q_1}$ and the topological entropy of the symbolic unique-expansion set
$U_{q_0, q_1}$ for arbitrary real bases $q_0, q_1 > 1$:

- **Complete dichotomy for open-hole subshifts**: `ENNReal` Hausdorff dimension companions on
  `admissiblePairs` in both the zero-entropy regime (`∀ β > 1, π_{β,β}(a) < π_{β,β}(b)`) and its
  literal negation (`¬ ∀ β > 1, π_{β,β}(a) < π_{β,β}(b)`).
- **Joint continuity in `(q₀, q₁)`**: continuity on `{p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2}` of
  `(dimH (univoqueSet q₀ q₁)).toReal`, `dimH (univoqueSet q₀ q₁)`,
  `holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)`, and Bowen--Dinaburg cover entropy
  `Dynamics.coverEntropy (shift 1) (uniqueExpSeqs q₀ q₁)`.
- **Explicit regime formulas across all `1 < q₀, 1 < q₁`**:
  vanishing dimension and entropy for $q_1 \le \mathcal{K}(q_0)$, strict $(0, 1)$ bounds and
  maximal-root equations on $(\ell(\mathbf{a}_{q_0,q_1}, \mathbf{b}_{q_0,q_1}),
  r(\mathbf{a}_{q_0,q_1}, \mathbf{b}_{q_0,q_1}))$ (and directly on
  $(\mathbf{a}_{q_0,q_1}, \mathbf{b}_{q_0,q_1})$ when admissible) for
  $\mathcal{K}(q_0) < q_1 < \frac{q_0}{q_0 - 1}$, full dimension $1$ at
  $q_1 = \frac{q_0}{q_0 - 1}$, and the Moran--Hutchinson maximal root for
  $q_1 > \frac{q_0}{q_0 - 1}$.
- **Threshold equivalences and concrete intended-domain verification**: exact equivalences for
  $\dim_H \mathcal{U}_{q_0, q_1} = 0$, $\dim_H \mathcal{U}_{q_0, q_1} > 0$, and
  $\dim_H \mathcal{U}_{q_0, q_1} = 1 \iff (q_0 - 1)(q_1 - 1) = 1$, together with joint verification
  of the intermediate regime hypotheses on `(cubicBase0, cubicBase1)`.

## Main declarations

* `holeEntropy_and_dimH_of_forall_lt`,
  `holeEntropy_and_holeDim_of_not_forall_lt`.
* `continuousOn_toReal_dimH_univoqueSet`,
  `continuousOn_dimH_univoqueSet`,
  `continuousOn_holeEntropy_univoque`,
  `coverEntropy_uniqueExpSeqs`,
  `continuousOn_coverEntropy_uniqueExpSeqs`.
* `holeEntropy_quasiGreedy_quasiLazy_of_le_genKomornikLoreti`,
  `toReal_dimH_univoqueSet_of_le_genKomornikLoreti`,
  `dimH_univoqueSet_of_le_genKomornikLoreti`,
  `holeEntropy_pos_of_gt_genKomornikLoreti_of_lt_div`,
  `holeEntropy_quasiGreedy_quasiLazy_of_gt_genKomornikLoreti_of_lt_div`,
  `toReal_dimH_univoqueSet_of_gt_genKomornikLoreti_of_lt_div`,
  `toReal_dimH_univoqueSet_of_mem_holeShift`,
  `holeEntropy_quasiGreedy_quasiLazy_of_ge_div`,
  `dimH_univoqueSet_of_eq_div`,
  `toReal_dimH_univoqueSet_isGreatest_of_gt_div`.
* `toReal_dimH_univoqueSet_pos_of_gt_genKomornikLoreti`,
  `dimH_univoqueSet_pos_of_gt_genKomornikLoreti`,
  `dimH_univoqueSet_eq_zero_iff`,
  `dimH_univoqueSet_pos_iff`,
  `dimH_univoqueSet_eq_one_iff`,
  `genKomornikLoreti_cubicBase0_lt_cubicBase1`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  - Abstract (line 52) & Section 1 (lines 104--108, 127--130, 195):
    `coverEntropy_uniqueExpSeqs`, `continuousOn_holeEntropy_univoque`,
    `continuousOn_coverEntropy_uniqueExpSeqs`, `dimH_univoqueSet_pos_of_gt_genKomornikLoreti`,
    `dimH_univoqueSet_eq_zero_iff`, `dimH_univoqueSet_pos_iff`, `dimH_univoqueSet_eq_one_iff`.
  - , , , ,
    (lines 171--191, 555--572):
    `holeEntropy_quasiGreedy_quasiLazy_of_le_genKomornikLoreti`,
    `toReal_dimH_univoqueSet_of_le_genKomornikLoreti`,
    `dimH_univoqueSet_of_le_genKomornikLoreti`,
    `holeEntropy_pos_of_gt_genKomornikLoreti_of_lt_div`,
    `holeEntropy_quasiGreedy_quasiLazy_of_gt_genKomornikLoreti_of_lt_div`,
    `toReal_dimH_univoqueSet_of_gt_genKomornikLoreti_of_lt_div`,
    `toReal_dimH_univoqueSet_of_mem_holeShift`,
    `holeEntropy_quasiGreedy_quasiLazy_of_ge_div`,
    `dimH_univoqueSet_of_eq_div`,
    `toReal_dimH_univoqueSet_isGreatest_of_gt_div`,
    `genKomornikLoreti_cubicBase0_lt_cubicBase1`.
  - , ,  (lines 205--221, 533--536):
    `holeEntropy_and_dimH_of_forall_lt`, `holeEntropy_and_holeDim_of_not_forall_lt`.
  -  (lines 249--251, 967--976):
    `continuousOn_toReal_dimH_univoqueSet`, `continuousOn_dimH_univoqueSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Complete Dichotomy for Admissible Open-Hole Subshifts -/

/-- **Zero-entropy and `ℝ≥0∞` Hausdorff dimension formula on `admissiblePairs`**: for
`1 < q₀, 1 < q₁` and `(a, b) ∈ admissiblePairs`, if
`doubleBaseEval β β a < doubleBaseEval β β b` for every `β > 1`, then `holeEntropy a b = 0`,
`holeDim q₀ q₁ a b = 0`, and `dimH (doubleBaseEval q₀ q₁ '' holeShift a b) = 0`. -/
theorem holeEntropy_and_dimH_of_forall_lt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hall : ∀ β : ℝ, 1 < β → doubleBaseEval β β a < doubleBaseEval β β b) :
    holeEntropy a b = 0 ∧ holeDim q₀ q₁ a b = 0 ∧
      dimH (doubleBaseEval q₀ q₁ '' holeShift a b) = 0 := by
  obtain ⟨hent, hdim⟩ := holeEntropy_and_holeDim_of_forall_lt hq₀ hq₁ hW hall
  exact ⟨hent, hdim, by rw [← ennreal_ofReal_holeDim, hdim, ENNReal.ofReal_zero]⟩

/-- **Literal `"Otherwise"` positive-entropy and Hausdorff dimension formula on
`admissiblePairs`**: for `1 < q₀, 1 < q₁` and `(a, b) ∈ admissiblePairs`, if
`¬ ∀ β : ℝ, 1 < β → doubleBaseEval β β a < doubleBaseEval β β b`, then `0 < holeEntropy a b`,
`0 < holeDim q₀ q₁ a b`, `kneadingEqualBaseMaxRoot a b` is the greatest root `β > 1` of
`doubleBaseEval β β a = doubleBaseEval β β b` with
`holeEntropy a b = Real.log (kneadingEqualBaseMaxRoot a b)`, and `kneadingMaxRoot q₀ q₁ a b` is the
greatest root `t > 0` of
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b` with
`holeDim q₀ q₁ a b = min 1 (kneadingMaxRoot q₀ q₁ a b)` and
`dimH (doubleBaseEval q₀ q₁ '' holeShift a b) =
  ENNReal.ofReal (min 1 (kneadingMaxRoot q₀ q₁ a b))`. -/
theorem holeEntropy_and_holeDim_of_not_forall_lt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hnot : ¬ ∀ β : ℝ, 1 < β → doubleBaseEval β β a < doubleBaseEval β β b) :
    0 < holeEntropy a b ∧ 0 < holeDim q₀ q₁ a b ∧
      IsGreatest {β : ℝ | 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b}
        (kneadingEqualBaseMaxRoot a b) ∧
      holeEntropy a b = Real.log (kneadingEqualBaseMaxRoot a b) ∧
      IsGreatest
        {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}
        (kneadingMaxRoot q₀ q₁ a b) ∧
      holeDim q₀ q₁ a b = min 1 (kneadingMaxRoot q₀ q₁ a b) ∧
      dimH (doubleBaseEval q₀ q₁ '' holeShift a b) =
        ENNReal.ofReal (min 1 (kneadingMaxRoot q₀ q₁ a b)) := by
  have hent_ne : holeEntropy a b ≠ 0 := fun h0 ↦ hnot fun β hβ1 ↦ by
    let t := Real.log β / Real.log 2
    have ht0 : 0 < t := div_pos (Real.log_pos hβ1) (Real.log_pos one_lt_two)
    have h2t : (2 : ℝ) ^ t = β := by
      rw [Real.rpow_def_of_pos zero_lt_two,
        show Real.log 2 * t = Real.log β by dsimp [t]; field_simp [(Real.log_pos one_lt_two).ne'],
        Real.exp_log (zero_lt_one.trans hβ1)]
    simpa [h2t] using
      (holeEntropy_eq_zero_iff_forall_rpow_lt one_lt_two one_lt_two hW).mp h0 t ht0
  have hex_t : ∃ t : ℝ, 0 < t ∧
      doubleBaseEval ((2 : ℝ) ^ t) ((2 : ℝ) ^ t) a =
        doubleBaseEval ((2 : ℝ) ^ t) ((2 : ℝ) ^ t) b := by
    by_contra! hall_ne
    exact hent_ne ((holeEntropy_eq_zero_iff_forall_rpow_ne one_lt_two one_lt_two hW).mpr hall_ne)
  obtain ⟨t, ht0, hteq⟩ := hex_t
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := holeEntropy_and_holeDim_of_exists_eq hq₀ hq₁ hW
    ⟨(2 : ℝ) ^ t, Real.one_lt_rpow one_lt_two ht0, hteq⟩
  exact ⟨h1, h2, h3, h4, h5, h6, by rw [← ennreal_ofReal_holeDim, h6]⟩

/-! ### 2. Joint Continuity of Univoque Hausdorff Dimension and Symbolic Entropy -/

/-- **Joint continuity of real-valued Hausdorff dimension of `univoqueSet`**: the map
`(q₀, q₁) ↦ (dimH (univoqueSet q₀ q₁)).toReal` is continuous on `{p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2}`.
-/
theorem continuousOn_toReal_dimH_univoqueSet :
    ContinuousOn (fun p : ℝ × ℝ ↦ (dimH (univoqueSet p.1 p.2)).toReal)
      {p | 1 < p.1 ∧ 1 < p.2} := by
  have hopen : IsOpen {p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2} := isOpen_Ioi.prod isOpen_Ioi
  rw [hopen.continuousOn_iff]
  rintro ⟨q₀, q₁⟩ ⟨hq₀, hq₁⟩
  dsimp only at hq₀ hq₁
  rw [ContinuousAt, tendsto_def]
  intro V hV
  set a := quasiGreedyBase q₀ q₁
  set b := quasiLazyBase q₀ q₁
  have ha0 : a 0 = 0 := quasiGreedyBase_zero q₀ q₁
  have hb0 : b 0 = 1 := quasiLazyBase_zero hq₀ hq₁
  dsimp only at hV
  rw [toReal_dimH_univoqueSet_eq_holeDim hq₀ hq₁] at hV
  let S : Set (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) :=
    {t | 1 < t.1 ∧ 1 < t.2.1 ∧ t.2.2.1 0 = 0 ∧ t.2.2.2 0 = 1}
  have hmem_nhdsW := continuousOn_holeDim_joint (q₀, q₁, a, b) ⟨hq₀, hq₁, ha0, hb0⟩ hV
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem_nhdsW
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
  obtain ⟨U₀, hU₀, U₁₂, hU₁₂, hU₀_sub⟩ := hU_nhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU₁₂
  obtain ⟨U₁, hU₁, W₀, hW₀, hU₁_sub⟩ := hU₁₂
  filter_upwards [hopen.mem_nhds ⟨hq₀, hq₁⟩, prod_mem_nhds hU₀ hU₁,
    eventually_exists_holeShift_quasiGreedy_quasiLazy_eq hq₀ hq₁ hW₀] with p ⟨hp1, hp2⟩
    ⟨hpU₀, hpU₁⟩ ⟨a', b', hab'_W₀, ha'0, hb'0, hshift_eq⟩
  have hdim_eq : (dimH (univoqueSet p.1 p.2)).toReal = holeDim p.1 p.2 a' b' := by
    rw [toReal_dimH_univoqueSet_eq_holeDim hp1 hp2, holeDim_def, holeDim_def, hshift_eq]
  change (dimH (univoqueSet p.1 p.2)).toReal ∈ V
  rw [hdim_eq]
  exact @hU_sub (p.1, p.2, a', b')
    ⟨hU₀_sub ⟨hpU₀, hU₁_sub ⟨hpU₁, hab'_W₀⟩⟩, hp1, hp2, ha'0, hb'0⟩

/-- **Joint continuity of `ℝ≥0∞`-valued Hausdorff dimension of `univoqueSet`**: the map
`(q₀, q₁) ↦ dimH (univoqueSet q₀ q₁)` is continuous on `{p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2}`. -/
theorem continuousOn_dimH_univoqueSet :
    ContinuousOn (fun p : ℝ × ℝ ↦ dimH (univoqueSet p.1 p.2))
      {p | 1 < p.1 ∧ 1 < p.2} :=
  (ENNReal.continuous_ofReal.comp_continuousOn continuousOn_toReal_dimH_univoqueSet).congr
    fun p _ ↦ (ENNReal.ofReal_toReal (dimH_real_ne_top (univoqueSet p.1 p.2))).symm

/-- **Joint continuity of symbolic univoque subshift entropy**: the map
`(q₀, q₁) ↦ holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)` is continuous on
`{p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2}`. -/
theorem continuousOn_holeEntropy_univoque :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ holeEntropy (quasiGreedyBase p.1 p.2) (quasiLazyBase p.1 p.2))
      {p | 1 < p.1 ∧ 1 < p.2} := by
  have hopen : IsOpen {p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2} := isOpen_Ioi.prod isOpen_Ioi
  rw [hopen.continuousOn_iff]
  rintro ⟨q₀, q₁⟩ ⟨hq₀, hq₁⟩
  dsimp only at hq₀ hq₁
  rw [ContinuousAt, tendsto_def]
  intro V hV
  set a := quasiGreedyBase q₀ q₁
  set b := quasiLazyBase q₀ q₁
  have ha0 : a 0 = 0 := quasiGreedyBase_zero q₀ q₁
  have hb0 : b 0 = 1 := quasiLazyBase_zero hq₀ hq₁
  have hmem := continuousOn_holeEntropy (a, b) ⟨ha0, hb0⟩ hV
  obtain ⟨W₀, hW₀, hW₀_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  filter_upwards [eventually_exists_holeShift_quasiGreedy_quasiLazy_eq hq₀ hq₁ hW₀] with p
    ⟨a', b', hab'_W₀, ha'0, hb'0, hshift_eq⟩
  change holeEntropy (quasiGreedyBase p.1 p.2) (quasiLazyBase p.1 p.2) ∈ V
  rw [holeEntropy_def, hshift_eq, ← holeEntropy_def]
  exact @hW₀_sub (a', b') ⟨hab'_W₀, ha'0, hb'0⟩

private theorem weightedSubshiftPressure_zero_eq_mul_dim {X : Set (ℕ → Fin 2)} (hX : X.Nonempty) :
    weightedSubshiftPressure (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) X 0 =
      weightedSubshiftDim (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) X * Real.log 2 := by
  set r : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  have hr0 : ∀ a : Fin 2, 0 < r a := fun _ ↦ by norm_num [r]
  have hr1 : ∀ a : Fin 2, r a < 1 := fun _ ↦ by norm_num [r]
  set s := weightedSubshiftDim r X
  have hs0 : 0 ≤ s := weightedSubshiftDim_nonneg hr0 hr1 X
  have hPs : weightedSubshiftPressure r X s = 0 :=
    weightedSubshiftPressure_weightedSubshiftDim hr0 hr1 hX
  have hsup : Finset.univ.sup' Finset.univ_nonempty r = 2⁻¹ :=
    le_antisymm ((Finset.sup'_le_iff _ _).mpr fun _ _ ↦ le_rfl)
      (Finset.le_sup' r (Finset.mem_univ 0))
  have hinf : Finset.univ.inf' Finset.univ_nonempty r = 2⁻¹ :=
    le_antisymm (Finset.inf'_le r (Finset.mem_univ 0))
      ((Finset.le_inf'_iff _ _).mpr fun _ _ ↦ le_rfl)
  have hub := weightedSubshiftPressure_sub_le hr0 hX hs0
  have hlb := le_weightedSubshiftPressure_sub hr0 hX hs0
  rw [hPs, sub_zero, zero_sub, hsup, Real.log_inv, mul_neg] at hub
  rw [hPs, sub_zero, zero_sub, hinf, Real.log_inv, mul_neg] at hlb
  linarith

/-- **Bowen--Dinaburg cover entropy of `uniqueExpSeqs` equals `holeEntropy`**: for all
`1 < q₀, 1 < q₁`, the topological cover entropy `Dynamics.coverEntropy (shift 1)
(uniqueExpSeqs q₀ q₁)` (under the discrete product uniformity) coincides with
`((holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) : ℝ) : EReal)`. -/
theorem coverEntropy_uniqueExpSeqs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    @Dynamics.coverEntropy (ℕ → Fin 2) (@Pi.uniformSpace ℕ (fun _ ↦ Fin 2) fun _ ↦ ⊥)
        (shift 1) (uniqueExpSeqs q₀ q₁) =
      ((holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) : ℝ) : EReal) := by
  let r : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  have hr0 : ∀ a : Fin 2, 0 < r a := fun _ ↦ by norm_num [r]
  have hr1 : ∀ a : Fin 2, r a < 1 := fun _ ↦ by norm_num [r]
  set U := uniqueExpSeqs q₀ q₁
  set H := holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
  have hU_ne : U.Nonempty := ⟨fun _ ↦ 0, const_zero_mem_uniqueExpSeqs hq₀ hq₁⟩
  have hU_inv : MapsTo (shift (1 : ℕ)) U U := fun _ hu ↦ shift_mem_uniqueExpSeqs hq₀ hq₁ hu 1
  have hcl_inv : MapsTo (shift (1 : ℕ)) (closure U) (closure U) :=
    hU_inv.closure (continuous_shift 1)
  have hcl_sub_H : closure U ⊆ H :=
    closure_minimal (uniqueExpSeqs_subset_holeShift hq₀ hq₁) (isClosed_holeShift _ _)
  have hdim_eq : weightedSubshiftDim r (closure U) = weightedSubshiftDim r H := by
    let _ : MetricSpace (ℕ → Fin 2) := PiNat.weightedSymMetricSpace r hr0 hr1
    let _ : MeasurableSpace (ℕ → Fin 2) := borel (ℕ → Fin 2)
    have _ : BorelSpace (ℕ → Fin 2) := ⟨rfl⟩
    have hH_sub : H ⊆ U ∪ (H \ U) := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact .inl hxU
      · exact .inr ⟨hx, hxU⟩
    have hc : (H \ U).Countable := countable_holeShift_sdiff_uniqueExpSeqs hq₀ hq₁
    have hdim_cl_H : dimH (closure U) = dimH H := by
      refine le_antisymm (dimH_mono hcl_sub_H) ?_
      calc dimH H ≤ dimH (U ∪ (H \ U)) := dimH_mono hH_sub
        _ = max (dimH U) (dimH (H \ U)) := dimH_union U (H \ U)
        _ = dimH U := by rw [hc.dimH_zero, max_eq_left zero_le]
        _ ≤ dimH (closure U) := dimH_mono subset_closure
    have heq_ofReal : ENNReal.ofReal (weightedSubshiftDim r (closure U)) =
        ENNReal.ofReal (weightedSubshiftDim r H) := by
      rw [← dimH_weightedSym_eq_weightedSubshiftDim hr0 hr1 isClosed_closure hcl_inv,
        ← dimH_weightedSym_eq_weightedSubshiftDim hr0 hr1 (isClosed_holeShift _ _)
          (mapsTo_shift_holeShift _ _ 1)]
      exact hdim_cl_H
    have h1 := congrArg ENNReal.toReal heq_ofReal
    rwa [ENNReal.toReal_ofReal (weightedSubshiftDim_nonneg hr0 hr1 _),
      ENNReal.toReal_ofReal (weightedSubshiftDim_nonneg hr0 hr1 _)] at h1
  let _ : UniformSpace (Fin 2) := ⊥
  have _ : DiscreteUniformity (Fin 2) := ⟨rfl⟩
  rw [← coe_weightedSubshiftPressure_zero_eq_coverEntropy r hU_ne hU_inv,
    weightedSubshiftPressure_zero_eq_mul_dim hU_ne, ← weightedSubshiftDim_closure r U, hdim_eq,
    ← weightedSubshiftPressure_zero_eq_mul_dim (holeShift_nonempty _ _), ← holeEntropy_def]

/-- **Joint continuity of Bowen--Dinaburg cover entropy of `uniqueExpSeqs`**: the map
`(q₀, q₁) ↦ Dynamics.coverEntropy (shift 1) (uniqueExpSeqs q₀ q₁)` (under the discrete product
uniformity) is continuous on `{p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2}`. -/
theorem continuousOn_coverEntropy_uniqueExpSeqs :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        @Dynamics.coverEntropy (ℕ → Fin 2) (@Pi.uniformSpace ℕ (fun _ ↦ Fin 2) fun _ ↦ ⊥)
          (shift 1) (uniqueExpSeqs p.1 p.2))
      {p | 1 < p.1 ∧ 1 < p.2} :=
  (continuous_coe_real_ereal.comp_continuousOn continuousOn_holeEntropy_univoque).congr
    fun _ ⟨hp1, hp2⟩ ↦ coverEntropy_uniqueExpSeqs hp1 hp2

/-! ### 3. Explicit Regime Formulas for Univoque Dimension and Symbolic Entropy -/

/-- **Subcritical / critical symbolic entropy formula (`q₁ ≤ genKomornikLoreti q₀`)**: for
`1 < q₀`, `1 < q₁`, and `q₁ ≤ genKomornikLoreti q₀`, the symbolic univoque subshift entropy
vanishes: `holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) = 0`. -/
theorem holeEntropy_quasiGreedy_quasiLazy_of_le_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) (hle : q₁ ≤ genKomornikLoreti q₀) :
    holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) = 0 := by
  have hent_lt : ∀ r : ℝ, 1 < r → r < genKomornikLoreti q₀ →
      holeEntropy (quasiGreedyBase q₀ r) (quasiLazyBase q₀ r) = 0 := fun r hr hlt ↦ by
    have hdim0 : holeDim q₀ r (quasiGreedyBase q₀ r) (quasiLazyBase q₀ r) = 0 := by
      rw [← toReal_dimH_univoqueSet_eq_holeDim hq₀ hr,
        dimH_univoqueSet_lt_genKomornikLoreti hq₀ hr hlt, ENNReal.toReal_zero]
    exact (holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one hq₀ hr
      (quasiGreedyBase_zero q₀ r) (quasiLazyBase_zero hq₀ hr)).mp hdim0
  rcases hle.lt_or_eq with hlt | rfl
  · exact hent_lt q₁ hq₁ hlt
  · set K := genKomornikLoreti q₀
    have hopen : IsOpen {p : ℝ × ℝ | 1 < p.1 ∧ 1 < p.2} := isOpen_Ioi.prod isOpen_Ioi
    have hcont : ContinuousAt
        (fun p : ℝ × ℝ ↦ holeEntropy (quasiGreedyBase p.1 p.2) (quasiLazyBase p.1 p.2))
        (q₀, K) :=
      continuousOn_holeEntropy_univoque.continuousAt (hopen.mem_nhds ⟨hq₀, hq₁⟩)
    let u : ℕ → ℝ × ℝ := fun n ↦ (q₀, K - 1 / ((n : ℝ) + 1))
    have hu_tend : Tendsto u atTop (𝓝 (q₀, K)) :=
      (tendsto_const_nhds (x := q₀)).prodMk_nhds
        (by simpa using (tendsto_const_nhds (x := K)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    have hev0 : (fun n : ℕ ↦
        holeEntropy (quasiGreedyBase (u n).1 (u n).2) (quasiLazyBase (u n).1 (u n).2)) =ᶠ[atTop]
        fun _ ↦ 0 := by
      have hev_small : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < K - 1 :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.mpr hq₁))
      filter_upwards [hev_small] with n hn
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact hent_lt (K - 1 / ((n : ℝ) + 1)) (by linarith) (by linarith)
    exact tendsto_nhds_unique (hcont.tendsto.comp hu_tend)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr' hev0.symm)

/-- **Subcritical / critical real Hausdorff dimension formula (`q₁ ≤ genKomornikLoreti q₀`)**: for
`1 < q₀`, `1 < q₁`, and `q₁ ≤ genKomornikLoreti q₀`, `(dimH (univoqueSet q₀ q₁)).toReal = 0`. -/
theorem toReal_dimH_univoqueSet_of_le_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hle : q₁ ≤ genKomornikLoreti q₀) :
    (dimH (univoqueSet q₀ q₁)).toReal = 0 := by
  rw [toReal_dimH_univoqueSet_eq_holeDim hq₀ hq₁]
  exact (holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one hq₀ hq₁
    (quasiGreedyBase_zero q₀ q₁) (quasiLazyBase_zero hq₀ hq₁)).mpr
    (holeEntropy_quasiGreedy_quasiLazy_of_le_genKomornikLoreti hq₀ hq₁ hle)

/-- **Subcritical / critical `ℝ≥0∞` Hausdorff dimension formula (`q₁ ≤ genKomornikLoreti q₀`)**:
for `1 < q₀`, `1 < q₁`, and `q₁ ≤ genKomornikLoreti q₀`, `dimH (univoqueSet q₀ q₁) = 0`. -/
theorem dimH_univoqueSet_of_le_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hle : q₁ ≤ genKomornikLoreti q₀) :
    dimH (univoqueSet q₀ q₁) = 0 := by
  rw [← ENNReal.ofReal_toReal (dimH_real_ne_top _),
    toReal_dimH_univoqueSet_of_le_genKomornikLoreti hq₀ hq₁ hle, ENNReal.ofReal_zero]

/-- **Positive symbolic entropy above `genKomornikLoreti q₀`**: for `1 < q₀` and
`genKomornikLoreti q₀ < q₁ < q₀ / (q₀ - 1)`,
`0 < holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)`. -/
theorem holeEntropy_pos_of_gt_genKomornikLoreti_of_lt_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genKomornikLoreti q₀ < q₁) (hlt : q₁ < q₀ / (q₀ - 1)) :
    0 < holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) := by
  have hK : 1 < genKomornikLoreti q₀ := one_lt_genKomornikLoreti hq₀
  let q'₁ := (genKomornikLoreti q₀ + q₁) / 2
  let q''₁ := (q'₁ + q₁) / 2
  have hK_lt : genKomornikLoreti q₀ < q'₁ := by dsimp [q'₁]; linarith
  have hlt1 : q'₁ < q''₁ := by dsimp [q'₁, q''₁]; linarith
  have hlt2 : q''₁ < q₁ := by dsimp [q'₁, q''₁]; linarith
  have hq'₁ : 1 < q'₁ := hK.trans hK_lt
  have hq''₁ : 1 < q''₁ := hq'₁.trans hlt1
  have hunc_U : ¬ (univoqueSet q₀ q'₁).Countable :=
    uncountable_univoqueSet_of_gt_genKomornikLoreti hq₀ hK_lt
  have hunc_hole : ¬ (holeShift (quasiGreedyBase q₀ q'₁) (quasiLazyBase q₀ q'₁)).Countable :=
    fun hc ↦ hunc_U (image_doubleBaseEval_uniqueExpSeqs q₀ q'₁ ▸
      (hc.mono (uniqueExpSeqs_subset_holeShift hq₀ hq'₁)).image _)
  exact holeEntropy_pos_of_uncountable_of_lt_lt
    (quasiGreedyBase_zero q₀ q'₁) (quasiLazyBase_zero hq₀ hq'₁)
    (quasiGreedyBase_strictMono_right hq₀ hq'₁ hlt1 (hlt2.le.trans hlt.le))
    (quasiGreedyBase_strictMono_right hq₀ hq''₁ hlt2 hlt.le)
    (quasiLazyBase_strictAnti_right hq₀ hq''₁ hlt2 hlt.le)
    (quasiLazyBase_strictAnti_right hq₀ hq'₁ hlt1 (hlt2.le.trans hlt.le))
    hunc_hole

/-- **Supercritical overlapping symbolic entropy formula (`genKomornikLoreti q₀ < q₁ <
q₀ / (q₀ - 1)`)**: in the supercritical overlapping regime,
`holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)` is strictly positive and equals
`Real.log β` for the greatest root `β > 1` of
`doubleBaseEval β β (leftExt ...) = doubleBaseEval β β (rightExt ...)`. -/
theorem holeEntropy_quasiGreedy_quasiLazy_of_gt_genKomornikLoreti_of_lt_div {q₀ q₁ : ℝ}
    (hq₀ : 1 < q₀) (hgt : genKomornikLoreti q₀ < q₁) (hlt : q₁ < q₀ / (q₀ - 1)) :
    let a' := leftExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
    let b' := rightExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
    let β := kneadingEqualBaseMaxRoot a' b'
    0 < holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) ∧
      IsGreatest {r : ℝ | 1 < r ∧ doubleBaseEval r r a' = doubleBaseEval r r b'} β ∧
      holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) = Real.log β := by
  have hq₁ : 1 < q₁ := (one_lt_genKomornikLoreti hq₀).trans hgt
  set a := quasiGreedyBase q₀ q₁
  set b := quasiLazyBase q₀ q₁
  have hW' : (leftExt a b, rightExt a b) ∈ admissiblePairs :=
    leftExt_rightExt_mem_admissiblePairs (quasiGreedyBase_zero q₀ q₁) (quasiLazyBase_zero hq₀ hq₁)
  have hent_pos : 0 < holeEntropy (leftExt a b) (rightExt a b) := by
    rw [holeEntropy_leftExt_rightExt]
    exact holeEntropy_pos_of_gt_genKomornikLoreti_of_lt_div hq₀ hgt hlt
  have hnot : ¬ ∀ r : ℝ, 1 < r →
      doubleBaseEval r r (leftExt a b) < doubleBaseEval r r (rightExt a b) := fun hall ↦
    hent_pos.ne' (holeEntropy_and_holeDim_of_forall_lt hq₀ hq₁ hW' hall).1
  obtain ⟨_, _, hgr_β, hent_eq, _, _, _⟩ :=
    holeEntropy_and_holeDim_of_not_forall_lt hq₀ hq₁ hW' hnot
  dsimp only
  rw [← holeEntropy_leftExt_rightExt]
  exact ⟨hent_pos, hgr_β, hent_eq⟩

/-- **Supercritical overlapping Hausdorff dimension formula (`genKomornikLoreti q₀ < q₁ <
q₀ / (q₀ - 1)`)**: for `1 < q₀` and `genKomornikLoreti q₀ < q₁ < q₀ / (q₀ - 1)`,
`s := (dimH (univoqueSet q₀ q₁)).toReal` satisfies `0 < s < 1` and is the greatest positive root of
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) (leftExt ...) =
  doubleBaseEval (q₀ ^ t) (q₁ ^ t) (rightExt ...)`. -/
theorem toReal_dimH_univoqueSet_of_gt_genKomornikLoreti_of_lt_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genKomornikLoreti q₀ < q₁) (hlt : q₁ < q₀ / (q₀ - 1)) :
    let a' := leftExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
    let b' := rightExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
    let s := (dimH (univoqueSet q₀ q₁)).toReal
    0 < s ∧ s < 1 ∧
      IsGreatest
        {t : ℝ | 0 < t ∧
          doubleBaseEval (q₀ ^ t) (q₁ ^ t) a' = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b'} s :=
  toReal_dimH_univoqueSet_of_pos_holeEntropy hq₀ ((one_lt_genKomornikLoreti hq₀).trans hgt) hlt
    (holeEntropy_pos_of_gt_genKomornikLoreti_of_lt_div hq₀ hgt hlt)

/-- **Admissible-endpoint Hausdorff dimension formula**: when `1 < q₀`,
`genKomornikLoreti q₀ < q₁ < q₀ / (q₀ - 1)`, and both `quasiGreedyBase q₀ q₁` and
`quasiLazyBase q₀ q₁` belong to `holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)`,
`s := (dimH (univoqueSet q₀ q₁)).toReal` satisfies `0 < s < 1` and is the greatest positive root of
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) (quasiGreedyBase q₀ q₁) =
  doubleBaseEval (q₀ ^ t) (q₁ ^ t) (quasiLazyBase q₀ q₁)`. -/
theorem toReal_dimH_univoqueSet_of_mem_holeShift {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genKomornikLoreti q₀ < q₁) (hlt : q₁ < q₀ / (q₀ - 1))
    (ha : quasiGreedyBase q₀ q₁ ∈
      holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁))
    (hb : quasiLazyBase q₀ q₁ ∈
      holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)) :
    let s := (dimH (univoqueSet q₀ q₁)).toReal
    0 < s ∧ s < 1 ∧
      IsGreatest
        {t : ℝ | 0 < t ∧
          doubleBaseEval (q₀ ^ t) (q₁ ^ t) (quasiGreedyBase q₀ q₁) =
            doubleBaseEval (q₀ ^ t) (q₁ ^ t) (quasiLazyBase q₀ q₁)} s := by
  have h := toReal_dimH_univoqueSet_of_gt_genKomornikLoreti_of_lt_div hq₀ hgt hlt
  dsimp only at h ⊢
  rwa [leftExt_eq_self_iff.mpr ha, rightExt_eq_self_iff.mpr hb] at h

/-- **Full-shift symbolic entropy in the non-overlapping / critical regime
(`q₀ / (q₀ - 1) ≤ q₁`)**: for `1 < q₀` and `q₀ / (q₀ - 1) ≤ q₁`,
`holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) = Real.log 2`. -/
theorem holeEntropy_quasiGreedy_quasiLazy_of_ge_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq : q₀ / (q₀ - 1) ≤ q₁) :
    holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) = Real.log 2 := by
  have hq₁ : 1 < q₁ := ((one_lt_div (sub_pos.mpr hq₀)).mpr (by linarith)).trans_le hq
  rw [quasiGreedyBase_of_ge hq₀ hq₁ hq, quasiLazyBase_of_ge hq₀ hq₁ hq,
    holeEntropy_prependWord_0_oneSeq_1_zeroSeq]

/-- **Critical overlap `ℝ≥0∞` Hausdorff dimension formula (`q₁ = q₀ / (q₀ - 1)`)**: at the
critical overlap boundary `q₁ = q₀ / (q₀ - 1)`, `dimH (univoqueSet q₀ q₁) = 1`. -/
theorem dimH_univoqueSet_of_eq_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq : q₁ = q₀ / (q₀ - 1)) :
    dimH (univoqueSet q₀ q₁) = 1 := by
  rw [← ENNReal.ofReal_toReal (dimH_real_ne_top _), toReal_dimH_univoqueSet_of_eq_div hq₀ hq,
    ENNReal.ofReal_one]

/-- **Separated-regime greatest-root Hausdorff dimension formula (`q₀ / (q₀ - 1) < q₁`)**: in the
separated regime `1 < q₀` and `q₀ / (q₀ - 1) < q₁`, `s := (dimH (univoqueSet q₀ q₁)).toReal`
satisfies `0 < s < 1` and is the greatest real root of `q₀ ^ (-t) + q₁ ^ (-t) = 1`. -/
theorem toReal_dimH_univoqueSet_isGreatest_of_gt_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq : q₀ / (q₀ - 1) < q₁) :
    let s := (dimH (univoqueSet q₀ q₁)).toReal
    0 < s ∧ s < 1 ∧ IsGreatest {t : ℝ | q₀ ^ (-t) + q₁ ^ (-t) = 1} s := by
  obtain ⟨hs_pos, hs_lt1, hs_root, hs_uniq⟩ := toReal_dimH_univoqueSet_of_gt_div hq₀ hq
  exact ⟨hs_pos, hs_lt1, ⟨hs_root, fun t ht ↦ (hs_uniq t ht).le⟩⟩

/-! ### 4. Threshold Equivalences, Full-Dimension Locus, and Cubic Sanity Check -/

/-- Above `genKomornikLoreti q₀`, `(dimH (univoqueSet q₀ q₁)).toReal` is strictly positive. -/
theorem toReal_dimH_univoqueSet_pos_of_gt_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genKomornikLoreti q₀ < q₁) :
    0 < (dimH (univoqueSet q₀ q₁)).toReal := by
  rcases lt_trichotomy q₁ (q₀ / (q₀ - 1)) with hlt | heq | hgt_div
  · exact (toReal_dimH_univoqueSet_of_gt_genKomornikLoreti_of_lt_div hq₀ hgt hlt).1
  · rw [toReal_dimH_univoqueSet_of_eq_div hq₀ heq]; exact zero_lt_one
  · exact (toReal_dimH_univoqueSet_of_gt_div hq₀ hgt_div).1

/-- Above `genKomornikLoreti q₀`, `dimH (univoqueSet q₀ q₁)` is strictly positive. -/
theorem dimH_univoqueSet_pos_of_gt_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genKomornikLoreti q₀ < q₁) :
    0 < dimH (univoqueSet q₀ q₁) :=
  (ENNReal.toReal_pos_iff.mp (toReal_dimH_univoqueSet_pos_of_gt_genKomornikLoreti hq₀ hgt)).1

/-- **Zero Hausdorff dimension characterization of `genKomornikLoreti`**: for `1 < q₀` and
`1 < q₁`, `dimH (univoqueSet q₀ q₁) = 0 ↔ q₁ ≤ genKomornikLoreti q₀`. -/
theorem dimH_univoqueSet_eq_zero_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    dimH (univoqueSet q₀ q₁) = 0 ↔ q₁ ≤ genKomornikLoreti q₀ :=
  ⟨fun h0 ↦ le_of_not_gt fun hgt ↦ (dimH_univoqueSet_pos_of_gt_genKomornikLoreti hq₀ hgt).ne' h0,
    dimH_univoqueSet_of_le_genKomornikLoreti hq₀ hq₁⟩

/-- **Positive Hausdorff dimension characterization of `genKomornikLoreti`**: for `1 < q₀` and
`1 < q₁`, `0 < dimH (univoqueSet q₀ q₁) ↔ genKomornikLoreti q₀ < q₁`. -/
theorem dimH_univoqueSet_pos_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    0 < dimH (univoqueSet q₀ q₁) ↔ genKomornikLoreti q₀ < q₁ := by
  rw [pos_iff_ne_zero, not_iff_comm, not_lt]
  exact (dimH_univoqueSet_eq_zero_iff hq₀ hq₁).symm

/-- **Full Hausdorff dimension characterization**: for `1 < q₀` and `1 < q₁`,
`dimH (univoqueSet q₀ q₁) = 1 ↔ (q₀ - 1) * (q₁ - 1) = 1`. -/
theorem dimH_univoqueSet_eq_one_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    dimH (univoqueSet q₀ q₁) = 1 ↔ (q₀ - 1) * (q₁ - 1) = 1 := by
  have hdiv_iff : q₁ = q₀ / (q₀ - 1) ↔ (q₀ - 1) * (q₁ - 1) = 1 := by
    rw [eq_div_iff (sub_pos.mpr hq₀).ne']
    constructor <;> intro h <;> linarith
  rw [← hdiv_iff]
  refine ⟨fun h1 ↦ ?_, dimH_univoqueSet_of_eq_div hq₀⟩
  have htr1 : (dimH (univoqueSet q₀ q₁)).toReal = 1 := by rw [h1, ENNReal.toReal_one]
  rcases lt_trichotomy q₁ (q₀ / (q₀ - 1)) with hlt | heq | hgt
  · rcases le_or_gt q₁ (genKomornikLoreti q₀) with hleK | hgtK
    · linarith [toReal_dimH_univoqueSet_of_le_genKomornikLoreti hq₀ hq₁ hleK]
    · linarith [(toReal_dimH_univoqueSet_of_gt_genKomornikLoreti_of_lt_div hq₀ hgtK hlt).2.1]
  · exact heq
  · linarith [(toReal_dimH_univoqueSet_of_gt_div hq₀ hgt).2.1]

/-- **Concrete intended-domain verification on `(cubicBase0, cubicBase1)`**: the cubic base pair
satisfies all hypotheses `1 < cubicBase0`, `1 < cubicBase1`,
`genKomornikLoreti cubicBase0 < cubicBase1`, and `cubicBase1 < cubicBase0 / (cubicBase0 - 1)` of
the supercritical overlapping regime simultaneously. -/
theorem genKomornikLoreti_cubicBase0_lt_cubicBase1 :
    1 < cubicBase0 ∧ 1 < cubicBase1 ∧
      genKomornikLoreti cubicBase0 < cubicBase1 ∧
      cubicBase1 < cubicBase0 / (cubicBase0 - 1) := by
  have h0 : 1 < cubicBase0 := by linarith [cubicBase0_bounds_and_eq.1]
  have h1 : 1 < cubicBase1 := by linarith [cubicBase1_bounds.1]
  have h0_pos : 0 < cubicBase0 := zero_lt_one.trans h0
  have htr_pos : 0 < (dimH (univoqueSet cubicBase0 cubicBase1)).toReal := by
    linarith [dimH_univoqueSet_cubicBase.1]
  have hdim_pos : 0 < dimH (univoqueSet cubicBase0 cubicBase1) :=
    (ENNReal.toReal_pos_iff.mp htr_pos).1
  have hlt_div : cubicBase1 < cubicBase0 / (cubicBase0 - 1) := by
    rw [cubicBase1_def, lt_div_iff₀ (sub_pos.mpr h0)]
    have hmul : (1 + 1 / cubicBase0) * (cubicBase0 - 1) = cubicBase0 - 1 / cubicBase0 := by
      field_simp; ring
    linarith [hmul, one_div_pos.mpr h0_pos]
  exact ⟨h0, h1, (dimH_univoqueSet_pos_iff h0 h1).mp hdim_pos, hlt_div⟩

end Papers.arxiv_2509_04227

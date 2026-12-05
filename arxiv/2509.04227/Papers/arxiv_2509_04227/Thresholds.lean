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

public import Papers.arxiv_2509_04227.Univoque
public import Papers.arxiv_2509_04227.DimensionFormula

/-!
# Univoque Set Dimension Bridge, Generalized Thresholds, and Periodic Perturbation Stability

This module establishes the symbolic and Hausdorff-dimension bridge between the univoque set
$\mathcal{U}_{q_0, q_1}$ and the open-hole subshift
$\Omega_{\mathbf{a}_{q_0, q_1}, \mathbf{b}_{q_0, q_1}}$, strict base monotonicity of
$\mathbf{a}_{q_0, q_1}$ and $\mathbf{b}_{q_0, q_1}$, the generalized golden ratio
$\mathcal{G}(q_0)$ and generalized Komornik--Loreti constant $\mathcal{K}(q_0)$, and periodic
perturbation neighborhood stability near $(q_0, q_1)$.

## Main declarations

* `quasiGreedyBase_of_ge`, `quasiLazyBase_of_ge`,
  `holeShift_quasiGreedyBase_quasiLazyBase_of_ge`,
  `uniqueExpSeqs_subset_holeShift`,
  `countable_holeShift_sdiff_uniqueExpSeqs`,
  `dimH_univoqueSet_eq_dimH_holeShift`,
  `dimH_univoqueSet_eq_ofReal_holeDim`,
  `toReal_dimH_univoqueSet_eq_holeDim`.
* `quasiGreedyBase_strictMono_right`,
  `quasiLazyBase_strictAnti_right`.
* `genGoldenRatio`, `genKomornikLoreti`,
  `exists_univoqueSet_eq_pair_near_one`,
  `one_lt_genGoldenRatio`,
  `genGoldenRatio_le_genKomornikLoreti`,
  `genKomornikLoreti_le`,
  `univoqueSet_eq_pair_of_lt_genGoldenRatio`,
  `infinite_univoqueSet_of_gt_genGoldenRatio`,
  `countable_univoqueSet_of_lt_genKomornikLoreti`,
  `uncountable_univoqueSet_of_gt_genKomornikLoreti`,
  `dimH_univoqueSet_lt_genKomornikLoreti`,
  `toReal_dimH_univoqueSet_of_eq_div`,
  `toReal_dimH_univoqueSet_of_gt_div`,
  `toReal_dimH_univoqueSet_of_pos_holeEntropy`.

## Source correspondence

* `uniquehd.tex`:
  - Section 1 (lines 110--158): `genGoldenRatio`, `genKomornikLoreti`, `one_lt_genGoldenRatio`,
    `genGoldenRatio_le_genKomornikLoreti`, `genKomornikLoreti_le`,
    `univoqueSet_eq_pair_of_lt_genGoldenRatio`, `infinite_univoqueSet_of_gt_genGoldenRatio`,
    `countable_univoqueSet_of_lt_genKomornikLoreti`,
    `uncountable_univoqueSet_of_gt_genKomornikLoreti`, `dimH_univoqueSet_eq_dimH_holeShift`.
  - , ,  (lines 186--190, 558--572):
    `toReal_dimH_univoqueSet_of_eq_div`, `toReal_dimH_univoqueSet_of_gt_div`,
    `toReal_dimH_univoqueSet_of_pos_holeEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Symbolic & Hausdorff-Dimension Bridge for All `1 < q₀, 1 < q₁` -/

/-- In the boundary / non-overlapping regime `q₀ / (q₀ - 1) ≤ q₁`, the canonical quasi-greedy base
expansion is `01^∞ = prependWord [0] oneSeq`. -/
theorem quasiGreedyBase_of_ge {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₀ / (q₀ - 1) ≤ q₁) :
    quasiGreedyBase q₀ q₁ = prependWord [0] oneSeq := by
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have hmul_ge : q₀ + q₁ ≤ q₀ * q₁ := by rw [div_le_iff₀ hq₀_sub] at hq; linarith
  have horb1 : quasiGreedyOrbit q₀ q₁ (1 / q₁) 1 = q₀ / q₁ := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_zero, expandingBranch_zero,
      quasiGreedyOrbit_zero, mul_one_div]
  have horb2 : quasiGreedyOrbit q₀ q₁ (1 / q₁) 2 = q₀ - 1 := by
    rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_one hq₀ hq₁,
      expandingBranch_one, horb1]
    field_simp
  have hge_thresh : 1 / (q₁ - 1) ≤ q₀ - 1 := by rw [div_le_iff₀ hq₁_sub]; nlinarith
  have hinv_lt : 1 / q₁ < 1 / (q₁ - 1) := one_div_lt_one_div_of_lt hq₁_sub (by linarith)
  have horb_ge : ∀ m : ℕ, 1 / (q₁ - 1) ≤ quasiGreedyOrbit q₀ q₁ (1 / q₁) (m + 2) := by
    intro m
    induction m with
    | zero => rw [Nat.zero_add, horb2]; exact hge_thresh
    | succ m ih =>
      classical
      have hgt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) (m + 2) := hinv_lt.trans_le ih
      have hdig : quasiGreedyBase q₀ q₁ (m + 2) = 1 := by
        rw [quasiGreedyBase_def, quasiGreedy_def]; exact ite_eq_left hgt
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, quasiGreedyOrbit_succ, ← quasiGreedyBase_def,
        hdig, expandingBranch_one]
      have hcalc : q₁ * (1 / (q₁ - 1)) - 1 = 1 / (q₁ - 1) := by field_simp; ring
      nlinarith
  ext n
  rcases n with _ | _ | m
  · rw [quasiGreedyBase_zero, prependWord_apply_of_lt (by simp)]; rfl
  · rw [quasiGreedyBase_one hq₀ hq₁, prependWord_apply_of_le (by simp), oneSeq_apply]
  · classical
    have hgt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) (m + 2) := hinv_lt.trans_le (horb_ge m)
    rw [quasiGreedyBase_def, quasiGreedy_def, ite_eq_left hgt,
      prependWord_apply_of_le (by simp), oneSeq_apply]

/-- In the boundary / non-overlapping regime `q₀ / (q₀ - 1) ≤ q₁`, the canonical quasi-lazy base
expansion is `10^∞ = prependWord [1] zeroSeq`. -/
theorem quasiLazyBase_of_ge {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₀ / (q₀ - 1) ≤ q₁) :
    quasiLazyBase q₀ q₁ = prependWord [1] zeroSeq := by
  have hq_sym : q₁ / (q₁ - 1) ≤ q₀ := by
    rw [div_le_iff₀ (sub_pos.mpr hq₁)]; rw [div_le_iff₀ (sub_pos.mpr hq₀)] at hq; linarith
  ext n
  rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ n, quasiGreedyBase_of_ge hq₁ hq₀ hq_sym]
  rcases n with _ | m
  · simp [prependWord_apply_of_lt (w := [(0 : Fin 2)]) (n := 0),
      prependWord_apply_of_lt (w := [(1 : Fin 2)]) (n := 0)]
  · simp [prependWord_apply_of_le (w := [(0 : Fin 2)]) (n := m + 1),
      prependWord_apply_of_le (w := [(1 : Fin 2)]) (n := m + 1)]

/-- When `q₀ / (q₀ - 1) ≤ q₁`, the open-hole subshift of `(quasiGreedyBase q₀ q₁,
quasiLazyBase q₀ q₁)` is `univ`. -/
theorem holeShift_quasiGreedyBase_quasiLazyBase_of_ge {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₀ / (q₀ - 1) ≤ q₁) :
    holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) = univ := by
  rw [quasiGreedyBase_of_ge hq₀ hq₁ hq, quasiLazyBase_of_ge hq₀ hq₁ hq,
    holeShift_prependWord_0_oneSeq_1_zeroSeq]

/-- Every symbolic unique `(q₀, q₁)`-expansion lies in
`holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)` for all `1 < q₀, 1 < q₁`. -/
theorem uniqueExpSeqs_subset_holeShift {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    uniqueExpSeqs q₀ q₁ ⊆ holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) := by
  rcases le_or_gt q₁ (q₀ / (q₀ - 1)) with hle | hgt
  · rw [uniqueExpSeqs_eq_setOf hq₀ hq₁ hle]
    exact fun u hu ↦ mem_holeShift_iff_le_or_le.mpr fun k ↦ (hu k).imp (·.le) (·.le)
  · rw [holeShift_quasiGreedyBase_quasiLazyBase_of_ge hq₀ hq₁ hgt.le]; exact subset_univ _

/-- The difference `holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) \ uniqueExpSeqs q₀ q₁`
is countable for all `1 < q₀, 1 < q₁`. -/
theorem countable_holeShift_sdiff_uniqueExpSeqs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    (holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) \ uniqueExpSeqs q₀ q₁).Countable := by
  rcases le_or_gt q₁ (q₀ / (q₀ - 1)) with hle | hgt
  · refine Countable.mono
      (s₂ := (range fun w : List (Fin 2) ↦ prependWord w (quasiGreedyBase q₀ q₁)) ∪
        range fun w : List (Fin 2) ↦ prependWord w (quasiLazyBase q₀ q₁))
      (fun u ⟨hu_hole, hu_not⟩ ↦ ?_) ((countable_range _).union (countable_range _))
    rw [uniqueExpSeqs_eq_setOf hq₀ hq₁ hle, mem_ofPred_eq, doubleBaseUnivoqueSeq_def] at hu_not
    push Not at hu_not
    obtain ⟨k, hk_ge, hk_le⟩ := hu_not
    rcases mem_holeShift_iff_le_or_le.mp hu_hole k with hle_a | hge_b
    · exact .inl ⟨prefixList u k, by
        dsimp only; rw [← toLex_inj.mp (le_antisymm hle_a (not_lt.mp hk_ge)),
          prependWord_prefixList_shift]⟩
    · exact .inr ⟨prefixList u k, by
        dsimp only; rw [← toLex_inj.mp (le_antisymm (not_lt.mp hk_le) hge_b),
          prependWord_prefixList_shift]⟩
  · rw [uniqueExpSeqs_eq_univ_of_gt hq₀ hq₁ hgt, sdiff_univ]; exact countable_empty

/-- **Symbolic-to-geometric Hausdorff dimension bridge (`ℝ≥0∞` image form)**: for all
`1 < q₀, 1 < q₁`, the Hausdorff dimension of `univoqueSet q₀ q₁` equals the Hausdorff dimension of
`doubleBaseEval q₀ q₁ '' holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)`. -/
theorem dimH_univoqueSet_eq_dimH_holeShift {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    dimH (univoqueSet q₀ q₁) =
      dimH (doubleBaseEval q₀ q₁ ''
        holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)) := by
  rw [← image_doubleBaseEval_uniqueExpSeqs]
  refine le_antisymm (dimH_mono (image_mono (uniqueExpSeqs_subset_holeShift hq₀ hq₁))) ?_
  set H := holeShift (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
  set U := uniqueExpSeqs q₀ q₁
  have hsub : H ⊆ U ∪ (H \ U) := fun x hx ↦ by
    by_cases hU : x ∈ U
    · exact .inl hU
    · exact .inr ⟨hx, hU⟩
  have hc : (doubleBaseEval q₀ q₁ '' (H \ U)).Countable :=
    (countable_holeShift_sdiff_uniqueExpSeqs hq₀ hq₁).image _
  calc dimH (doubleBaseEval q₀ q₁ '' H)
      ≤ dimH (doubleBaseEval q₀ q₁ '' (U ∪ (H \ U))) := dimH_mono (image_mono hsub)
    _ = dimH (doubleBaseEval q₀ q₁ '' U) := by
      rw [image_union, dimH_union, hc.dimH_zero]; exact max_eq_left zero_le

/-- **Symbolic-to-geometric Hausdorff dimension bridge (`ENNReal.ofReal` form)**: for all
`1 < q₀, 1 < q₁`, `dimH (univoqueSet q₀ q₁)` equals
`ENNReal.ofReal (holeDim q₀ q₁ (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁))`. -/
theorem dimH_univoqueSet_eq_ofReal_holeDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    dimH (univoqueSet q₀ q₁) =
      ENNReal.ofReal (holeDim q₀ q₁ (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)) := by
  rw [dimH_univoqueSet_eq_dimH_holeShift hq₀ hq₁, ennreal_ofReal_holeDim]

/-- **Symbolic-to-geometric Hausdorff dimension bridge (`toReal` form)**: for all `1 < q₀, 1 < q₁`,
`(dimH (univoqueSet q₀ q₁)).toReal` equals
`holeDim q₀ q₁ (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)`. -/
@[simp]
theorem toReal_dimH_univoqueSet_eq_holeDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    (dimH (univoqueSet q₀ q₁)).toReal =
      holeDim q₀ q₁ (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁) := by
  rw [dimH_univoqueSet_eq_dimH_holeShift hq₀ hq₁, holeDim_def]

/-! ### 2. Strict Base Monotonicity on `(1, q₀ / (q₀ - 1)]` -/

private theorem prod_baseVal_le_lt {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hle_a : a ≤ a') (hle_b : b ≤ b') (u : ℕ → Fin 2) (n : ℕ) :
    (∏ j ∈ Finset.range n, baseVal a b (u j) ≤ ∏ j ∈ Finset.range n, baseVal a' b' (u j)) ∧
      ((∃ j < n, baseVal a b (u j) < baseVal a' b' (u j)) →
        ∏ j ∈ Finset.range n, baseVal a b (u j) < ∏ j ∈ Finset.range n, baseVal a' b' (u j)) := by
  induction n with
  | zero => exact ⟨le_rfl, fun ⟨_, hj, _⟩ ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hp1 : 0 < ∏ j ∈ Finset.range n, baseVal a b (u j) :=
      Finset.prod_pos fun j _ ↦ baseVal_pos ha hb (u j)
    have ht1 : 0 < baseVal a b (u n) := baseVal_pos ha hb (u n)
    have htle : baseVal a b (u n) ≤ baseVal a' b' (u n) := by
      rcases (by omega : u n = 0 ∨ u n = 1) with h0 | h1
      · simpa [h0] using hle_a
      · simpa [h1] using hle_b
    have hp2 : 0 < ∏ j ∈ Finset.range n, baseVal a' b' (u j) := hp1.trans_le ih.1
    refine ⟨mul_le_mul ih.1 htle ht1.le hp2.le, fun ⟨j, hj, hlt⟩ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | hjeq
    · calc (∏ i ∈ Finset.range n, baseVal a b (u i)) * baseVal a b (u n)
          < (∏ i ∈ Finset.range n, baseVal a' b' (u i)) * baseVal a b (u n) :=
            mul_lt_mul_of_pos_right (ih.2 ⟨j, hjn, hlt⟩) ht1
        _ ≤ (∏ i ∈ Finset.range n, baseVal a' b' (u i)) * baseVal a' b' (u n) :=
            mul_le_mul_of_nonneg_left htle hp2.le
    · subst hjeq
      calc (∏ i ∈ Finset.range j, baseVal a b (u i)) * baseVal a b (u j)
          ≤ (∏ i ∈ Finset.range j, baseVal a' b' (u i)) * baseVal a b (u j) :=
            mul_le_mul_of_nonneg_right ih.1 ht1.le
        _ < (∏ i ∈ Finset.range j, baseVal a' b' (u i)) * baseVal a' b' (u j) :=
            mul_lt_mul_of_pos_left hlt hp2

/-- **Strict right-base monotonicity of `quasiGreedyBase`**: for `1 < q₀` and
`1 < q'₁ < q₁ ≤ q₀ / (q₀ - 1)`,
`toLex (quasiGreedyBase q₀ q'₁) < toLex (quasiGreedyBase q₀ q₁)`. -/
theorem quasiGreedyBase_strictMono_right {q₀ q'₁ q₁ : ℝ} (hq₀ : 1 < q₀) (hq'₁ : 1 < q'₁)
    (hlt : q'₁ < q₁) (hq₁ : q₁ ≤ q₀ / (q₀ - 1)) :
    toLex (quasiGreedyBase q₀ q'₁) < toLex (quasiGreedyBase q₀ q₁) := by
  have hq₁_gt1 : 1 < q₁ := hq'₁.trans hlt
  have hq'₁_le : q'₁ ≤ q₀ / (q₀ - 1) := hlt.le.trans hq₁
  refine lt_of_le_of_ne
    (quasiGreedyBase_le_of_le hq₀ hq'₁ hq'₁_le hq₀ hq₁_gt1 le_rfl hlt.le) fun heq_lex ↦ ?_
  have heq : quasiGreedyBase q₀ q'₁ = quasiGreedyBase q₀ q₁ := toLex_inj.mp heq_lex
  set a := quasiGreedyBase q₀ q'₁
  have ha0 : a 0 = 0 := quasiGreedyBase_zero q₀ q'₁
  have ha1 : a 1 = 1 := quasiGreedyBase_one hq₀ hq'₁
  have hnz : ¬ EventuallyZero a := not_eventuallyZero_quasiGreedyBase hq₀ hq'₁ hq'₁_le
  have hex2 : ∃ k : ℕ, a (k + 2) = 1 ∧ ∃ j ≤ k, a (j + 2) = 1 := by
    have hex_ge2 : ∃ m ≥ 2, a m = 1 := by
      by_contra! hall0; exact hnz ⟨2, fun m hm ↦ by have := hall0 m hm; omega⟩
    obtain ⟨m, hm2, ham1⟩ := hex_ge2
    have hnot_ez_m : ¬ ∀ n ≥ m + 1, a n = 0 := fun h0 ↦ hnz ⟨m + 1, h0⟩
    push Not at hnot_ez_m
    obtain ⟨n, hnm, han1⟩ := hnot_ez_m
    exact ⟨n - 2, by rw [show n - 2 + 2 = n by omega]; omega,
      m - 2, by omega, by rwa [show m - 2 + 2 = m by omega]⟩
  obtain ⟨k₀, hak₀1, j₀, hj₀k₀, haj₀1⟩ := hex2
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq'₁_pos : 0 < q'₁ := zero_lt_one.trans hq'₁
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁_gt1
  let f : ℝ → ℕ → ℝ := fun r k ↦
    r * (((a k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ r (a j))
  have hf_sum : ∀ r, 1 < r → Summable (f r) := fun r hr ↦
    (summable_doubleBaseEval_term hq₀ hr a).mul_left r
  have hsplit_prod : ∀ (r : ℝ) (k : ℕ),
      ∏ j ∈ Finset.range (k + 3), baseVal q₀ r (a j) =
        q₀ * r * ∏ j ∈ Finset.range (k + 1), baseVal q₀ r (a (j + 2)) := fun r k ↦ by
    rw [Finset.prod_range_succ', Finset.prod_range_succ', ha0, ha1, baseVal_zero, baseVal_one]
    ring
  have hf_le : ∀ k : ℕ, f q₁ k ≤ f q'₁ k := by
    intro k
    rcases k with _ | _ | k
    · simp [f, ha0]
    · simp only [f, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, ha0, ha1,
        baseVal_zero, baseVal_one, Fin.val_one, Nat.cast_one]
      have h1 : q₁ * (1 / (q₀ * q₁)) = 1 / q₀ := by field_simp
      have h2 : q'₁ * (1 / (q₀ * q'₁)) = 1 / q₀ := by field_simp
      rw [h1, h2]
    · have hprod_le :=
        (prod_baseVal_le_lt hq₀_pos hq'₁_pos le_rfl hlt.le (fun j ↦ a (j + 2)) (k + 1)).1
      have hprod_pos : 0 < ∏ j ∈ Finset.range (k + 1), baseVal q₀ q'₁ (a (j + 2)) :=
        Finset.prod_pos fun j _ ↦ baseVal_pos hq₀_pos hq'₁_pos _
      dsimp only [f]
      rw [hsplit_prod q₁ k, hsplit_prod q'₁ k]
      have hc₁ :
          q₁ * (((a (k + 2)).val : ℝ) /
            (q₀ * q₁ * ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (a (j + 2)))) =
            ((a (k + 2)).val : ℝ) /
              (q₀ * ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (a (j + 2))) := by field_simp
      have hc' :
          q'₁ * (((a (k + 2)).val : ℝ) /
            (q₀ * q'₁ * ∏ j ∈ Finset.range (k + 1), baseVal q₀ q'₁ (a (j + 2)))) =
            ((a (k + 2)).val : ℝ) /
              (q₀ * ∏ j ∈ Finset.range (k + 1), baseVal q₀ q'₁ (a (j + 2))) := by field_simp
      rw [hc₁, hc']
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hq₀_pos hprod_pos)
        (mul_le_mul_of_nonneg_left hprod_le hq₀_pos.le)
  have hf_lt : f q₁ (k₀ + 2) < f q'₁ (k₀ + 2) := by
    have hprod_lt :=
      (prod_baseVal_le_lt hq₀_pos hq'₁_pos le_rfl hlt.le (fun j ↦ a (j + 2)) (k₀ + 1)).2
        ⟨j₀, by omega, by simpa [haj₀1] using hlt⟩
    have hprod_pos : 0 < ∏ j ∈ Finset.range (k₀ + 1), baseVal q₀ q'₁ (a (j + 2)) :=
      Finset.prod_pos fun j _ ↦ baseVal_pos hq₀_pos hq'₁_pos _
    dsimp only [f]
    rw [hsplit_prod q₁ k₀, hsplit_prod q'₁ k₀, hak₀1, Fin.val_one, Nat.cast_one]
    have hc₁ : q₁ * (1 / (q₀ * q₁ * ∏ j ∈ Finset.range (k₀ + 1), baseVal q₀ q₁ (a (j + 2)))) =
        1 / (q₀ * ∏ j ∈ Finset.range (k₀ + 1), baseVal q₀ q₁ (a (j + 2))) := by field_simp
    have hc' : q'₁ * (1 / (q₀ * q'₁ * ∏ j ∈ Finset.range (k₀ + 1), baseVal q₀ q'₁ (a (j + 2)))) =
        1 / (q₀ * ∏ j ∈ Finset.range (k₀ + 1), baseVal q₀ q'₁ (a (j + 2))) := by field_simp
    rw [hc₁, hc']
    exact one_div_lt_one_div_of_lt (mul_pos hq₀_pos hprod_pos)
      (mul_lt_mul_of_pos_left hprod_lt hq₀_pos)
  have htsum_lt : (∑' k, f q₁ k) < ∑' k, f q'₁ k :=
    Summable.tsum_lt_tsum (i := k₀ + 2) hf_le hf_lt (hf_sum q₁ hq₁_gt1) (hf_sum q'₁ hq'₁)
  have h1 : (∑' k, f q₁ k) = 1 := by
    dsimp only [f]; rw [tsum_mul_left, ← doubleBaseEval_def, heq,
      doubleBaseEval_quasiGreedyBase hq₀ hq₁_gt1 hq₁, mul_one_div_cancel hq₁_pos.ne']
  have h2 : (∑' k, f q'₁ k) = 1 := by
    dsimp only [f]; rw [tsum_mul_left, ← doubleBaseEval_def,
      doubleBaseEval_quasiGreedyBase hq₀ hq'₁ hq'₁_le, mul_one_div_cancel hq'₁_pos.ne']
  linarith

/-- **Strict right-base antitonicity of `quasiLazyBase`**: for `1 < q₀` and
`1 < q'₁ < q₁ ≤ q₀ / (q₀ - 1)`,
`toLex (quasiLazyBase q₀ q₁) < toLex (quasiLazyBase q₀ q'₁)`. -/
theorem quasiLazyBase_strictAnti_right {q₀ q'₁ q₁ : ℝ} (hq₀ : 1 < q₀) (hq'₁ : 1 < q'₁)
    (hlt : q'₁ < q₁) (hq₁ : q₁ ≤ q₀ / (q₀ - 1)) :
    toLex (quasiLazyBase q₀ q₁) < toLex (quasiLazyBase q₀ q'₁) := by
  have hq₁_gt1 : 1 < q₁ := hq'₁.trans hlt
  have hq'₁_le : q'₁ ≤ q₀ / (q₀ - 1) := hlt.le.trans hq₁
  refine lt_of_le_of_ne
    (quasiLazyBase_le_of_le hq₀ hq'₁ hq'₁_le hq₀ hq₁_gt1 le_rfl hlt.le) fun heq_lex ↦ ?_
  have heq : quasiLazyBase q₀ q₁ = quasiLazyBase q₀ q'₁ := toLex_inj.mp heq_lex
  have ha_eq : quasiGreedyBase q₁ q₀ = quasiGreedyBase q'₁ q₀ := by
    ext n
    have h1 := quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁_gt1 n
    have h2 := quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq'₁ n
    have h3 := congrFun heq n; omega
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq'₁_pos : 0 < q'₁ := zero_lt_one.trans hq'₁
  have hq_sym₁ : q₀ ≤ q₁ / (q₁ - 1) :=
    (base_overlap_iff hq₁_gt1).mpr (by linarith [(base_overlap_iff hq₀).mp hq₁])
  have hq_sym' : q₀ ≤ q'₁ / (q'₁ - 1) :=
    (base_overlap_iff hq'₁).mpr (by linarith [(base_overlap_iff hq₀).mp hq'₁_le])
  set c := quasiGreedyBase q₁ q₀
  let g : ℝ → ℕ → ℝ := fun r k ↦
    ((c k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal r q₀ (c j)
  have hg_le : ∀ k : ℕ, g q₁ k ≤ g q'₁ k := fun k ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Finset.prod_pos fun j _ ↦ baseVal_pos hq'₁_pos hq₀_pos _)
      (prod_baseVal_le_lt hq'₁_pos hq₀_pos hlt.le le_rfl c (k + 1)).1
  have hg_lt1 : g q₁ 1 < g q'₁ 1 := by
    simp only [g, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      show c 0 = 0 from quasiGreedyBase_zero q₁ q₀,
      show c 1 = 1 from quasiGreedyBase_one hq₁_gt1 hq₀, baseVal_zero, baseVal_one, Fin.val_one,
      Nat.cast_one]
    exact one_div_lt_one_div_of_lt (mul_pos hq'₁_pos hq₀_pos) (mul_lt_mul_of_pos_right hlt hq₀_pos)
  have htsum_lt : doubleBaseEval q₁ q₀ c < doubleBaseEval q'₁ q₀ c := by
    rw [doubleBaseEval_def, doubleBaseEval_def]
    exact Summable.tsum_lt_tsum (i := 1) hg_le hg_lt1
      (summable_doubleBaseEval_term hq₁_gt1 hq₀ c) (summable_doubleBaseEval_term hq'₁ hq₀ c)
  have hev' : doubleBaseEval q'₁ q₀ c = 1 / q₀ :=
    ha_eq ▸ doubleBaseEval_quasiGreedyBase hq'₁ hq₀ hq_sym'
  linarith [doubleBaseEval_quasiGreedyBase hq₁_gt1 hq₀ hq_sym₁]

/-! ### 3. Generalized Thresholds `genGoldenRatio` and `genKomornikLoreti` -/

/-- Generalized golden ratio $\mathcal{G}(q_0) =
\inf \{q_1 > 1 \mid \mathcal{U}_{q_0, q_1} \ne \{0, 1 / (q_1 - 1)\}\}$. -/
def genGoldenRatio (q₀ : ℝ) : ℝ :=
  sInf {q₁ : ℝ | 1 < q₁ ∧ univoqueSet q₀ q₁ ≠ {0, 1 / (q₁ - 1)}}

/-- Definitional expansion of `genGoldenRatio`. -/
theorem genGoldenRatio_def (q₀ : ℝ) :
    genGoldenRatio q₀ = sInf {q₁ : ℝ | 1 < q₁ ∧ univoqueSet q₀ q₁ ≠ {0, 1 / (q₁ - 1)}} := rfl

/-- Generalized Komornik--Loreti constant $\mathcal{K}(q_0) =
\inf \{q_1 > 1 \mid \mathcal{U}_{q_0, q_1}\text{ is uncountable}\}$. -/
def genKomornikLoreti (q₀ : ℝ) : ℝ :=
  sInf {q₁ : ℝ | 1 < q₁ ∧ ¬ (univoqueSet q₀ q₁).Countable}

/-- Definitional expansion of `genKomornikLoreti`. -/
theorem genKomornikLoreti_def (q₀ : ℝ) :
    genKomornikLoreti q₀ = sInf {q₁ : ℝ | 1 < q₁ ∧ ¬ (univoqueSet q₀ q₁).Countable} := rfl

private theorem countable_of_injOn_image {α β : Type*} {f : α → β} {s : Set α}
    (hinj : InjOn f s) (hc : (f '' s).Countable) : s.Countable := by
  have : Countable (f '' s) := hc.to_subtype
  have : Countable s := (hinj.bijOn_image.equiv).countable_iff.mpr ‹_›
  exact countable_coe_iff.mp ‹_›

private theorem not_countable_nat_fin2 : ¬ (univ : Set (ℕ → Fin 2)).Countable := by
  classical
  intro hc
  let emb : Set ℕ → (ℕ → Fin 2) := fun s n ↦ if n ∈ s then 1 else 0
  have hinj : Injective emb := fun s t hst ↦ Set.ext fun n ↦ by
    have hn := congrFun hst n
    dsimp [emb] at hn
    by_cases hns : n ∈ s <;> by_cases hnt : n ∈ t
    · simp [hns, hnt]
    · rw [ite_eq_left hns, ite_eq_right hnt] at hn; exact absurd hn (by decide)
    · rw [ite_eq_right hns, ite_eq_left hnt] at hn; exact absurd hn (by decide)
    · simp [hns, hnt]
  have hrange_cnt : (range emb).Countable := hc.mono (subset_univ _)
  have : Countable (range emb) := hrange_cnt.to_subtype
  have : Countable (Set ℕ) := Injective.countable (rangeFactorization_injective.mpr hinj)
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

/-- Outside the overlap regime (`q₀ / (q₀ - 1) < q₁`), `univoqueSet q₀ q₁` is uncountable for
`1 < q₀, 1 < q₁`. -/
theorem uncountable_univoqueSet_of_gt_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₀ / (q₀ - 1) < q₁) :
    ¬ (univoqueSet q₀ q₁).Countable := by
  intro hc
  rw [← image_doubleBaseEval_uniqueExpSeqs] at hc
  have hu_cnt : (uniqueExpSeqs q₀ q₁).Countable :=
    countable_of_injOn_image (injOn_doubleBaseEval_uniqueExpSeqs q₀ q₁) hc
  rw [uniqueExpSeqs_eq_univ_of_gt hq₀ hq₁ hq] at hu_cnt
  exact not_countable_nat_fin2 hu_cnt

/-- Lower-boundedness of `{q₁ | 1 < q₁ ∧ ¬ (univoqueSet q₀ q₁).Countable}`. -/
theorem bddBelow_uncountable_univoqueSet (q₀ : ℝ) :
    BddBelow {q₁ : ℝ | 1 < q₁ ∧ ¬ (univoqueSet q₀ q₁).Countable} := ⟨1, fun _ h ↦ h.1.le⟩

/-- Lower-boundedness of `{q₁ | 1 < q₁ ∧ univoqueSet q₀ q₁ ≠ {0, 1 / (q₁ - 1)}}`. -/
theorem bddBelow_nontrivial_univoqueSet (q₀ : ℝ) :
    BddBelow {q₁ : ℝ | 1 < q₁ ∧ univoqueSet q₀ q₁ ≠ {0, 1 / (q₁ - 1)}} := ⟨1, fun _ h ↦ h.1.le⟩

/-- Nonemptiness of `{q₁ | 1 < q₁ ∧ ¬ (univoqueSet q₀ q₁).Countable}` for `1 < q₀`. -/
theorem nonempty_uncountable_univoqueSet {q₀ : ℝ} (hq₀ : 1 < q₀) :
    {q₁ : ℝ | 1 < q₁ ∧ ¬ (univoqueSet q₀ q₁).Countable}.Nonempty := by
  have h : 1 < q₀ / (q₀ - 1) := (one_lt_div (sub_pos.mpr hq₀)).mpr (by linarith)
  exact ⟨q₀ / (q₀ - 1) + 1, by linarith,
    uncountable_univoqueSet_of_gt_div hq₀ (by linarith) (lt_add_one _)⟩

/-- Nonemptiness of `{q₁ | 1 < q₁ ∧ univoqueSet q₀ q₁ ≠ {0, 1 / (q₁ - 1)}}` for `1 < q₀`. -/
theorem nonempty_nontrivial_univoqueSet {q₀ : ℝ} (hq₀ : 1 < q₀) :
    {q₁ : ℝ | 1 < q₁ ∧ univoqueSet q₀ q₁ ≠ {0, 1 / (q₁ - 1)}}.Nonempty :=
  let ⟨q₁, hq₁, hunc⟩ := nonempty_uncountable_univoqueSet hq₀
  ⟨q₁, hq₁, fun heq ↦ hunc (heq ▸ (Set.toFinite _).countable)⟩

/-- **Small-`q₁` triviality of `univoqueSet q₀ q₁`**: for every `1 < q₀`, there exists `δ > 0` such
that `univoqueSet q₀ q₁ = {0, 1 / (q₁ - 1)}` for all `q₁ ∈ Ioo 1 (1 + δ)`. -/
theorem exists_univoqueSet_eq_pair_near_one {q₀ : ℝ} (hq₀ : 1 < q₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q₁ ∈ Ioo 1 (1 + δ), univoqueSet q₀ q₁ = {0, 1 / (q₁ - 1)} := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * q₀)
  let δ₀ : ℝ := q₀ / (q₀ - 1) - 1
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr ((one_lt_div hq₀_sub).mpr (by linarith))
  let δ₁ : ℝ := 1 / (2 * q₀)
  have hδ₁_pos : 0 < δ₁ := by positivity
  let δ₂ : ℝ := 1 / (2 ^ (M + 1) * q₀)
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min (min 1 δ₀) (min δ₁ δ₂),
    lt_min (lt_min zero_lt_one hδ₀_pos) (lt_min hδ₁_pos hδ₂_pos), fun q₁ ⟨hq₁, hq₁_lt⟩ ↦ ?_⟩
  have hmin_lt : q₁ - 1 < min (min 1 δ₀) (min δ₁ δ₂) := by linarith
  have hq₁_le2 : q₁ ≤ 2 := by
    linarith [hmin_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
  have hlt_δ₀ : q₁ - 1 < δ₀ :=
    hmin_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt_δ₁ : q₁ - 1 < δ₁ :=
    hmin_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt_δ₂ : q₁ - 1 < δ₂ :=
    hmin_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq_ov : q₁ < q₀ / (q₀ - 1) := by dsimp [δ₀] at hlt_δ₀; linarith
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  have hex_a0 : ∃ k ∈ Icc 1 (M + 1), quasiGreedyBase q₀ q₁ k = 0 := by
    by_contra! hall1
    have horb1 : quasiGreedyOrbit q₀ q₁ (1 / q₁) 1 = q₀ / q₁ := by
      rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_zero, expandingBranch_zero,
        quasiGreedyOrbit_zero, mul_one_div]
    have hq₁_mul_le : (q₁ - 1) * q₀ < 1 / 2 := by
      have hmul : (q₁ - 1) * (2 * q₀) < 1 := (lt_div_iff₀ (by positivity)).mp hlt_δ₁
      linarith
    have horb_ub : ∀ j ≤ M,
        quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1) ≤ q₀ - (j : ℝ) / 2 := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.cast_zero, zero_div, sub_zero, horb1]
        exact div_le_self hq₀_pos.le hq₁.le
      | succ j ih =>
        have hj' : j ≤ M := Nat.le_of_succ_le hj
        have hprev := ih hj'
        have hprev_q₀ : quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1) ≤ q₀ := by
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
          linarith
        have hmul_step : (q₁ - 1) * quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1) ≤
            (q₁ - 1) * q₀ := mul_le_mul_of_nonneg_left hprev_q₀ hq₁_sub.le
        have hne0 := hall1 (j + 1) ⟨by omega, by omega⟩
        have hdig1 : quasiGreedyBase q₀ q₁ (j + 1) = 1 := by omega
        rw [show j + 1 + 1 = (j + 1) + 1 by omega, quasiGreedyOrbit_succ, ← quasiGreedyBase_def,
          hdig1, expandingBranch_one]
        have hlin : q₁ * quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1) - 1 =
            quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1) +
              (q₁ - 1) * quasiGreedyOrbit q₀ q₁ (1 / q₁) (j + 1) - 1 := by ring
        rw [hlin]
        push_cast
        linarith
    have horb_pos : 0 < quasiGreedyOrbit q₀ q₁ (1 / q₁) (M + 1) :=
      (quasiGreedyOrbit_mem_Ioc hq₀ hq₁ hq_ov.le
        ⟨by positivity, one_div_le_one_div_of_le hq₁_sub (by linarith)⟩ (M + 1)).1
    linarith [horb_ub M le_rfl]
  obtain ⟨k₀, ⟨hk₀_ge1, hk₀_le⟩, hak₀0⟩ := hex_a0
  have hb_ones : ∀ s ≤ M, quasiLazyBase q₀ q₁ (s + 2) = 1 := by
    have horb1 : quasiGreedyOrbit q₁ q₀ (1 / q₀) 1 = q₁ / q₀ := by
      rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_zero, expandingBranch_zero,
        quasiGreedyOrbit_zero, mul_one_div]
    have horb2 : quasiGreedyOrbit q₁ q₀ (1 / q₀) 2 = q₁ - 1 := by
      rw [quasiGreedyOrbit_succ, ← quasiGreedyBase_def, quasiGreedyBase_one hq₁ hq₀,
        expandingBranch_one, horb1]
      field_simp
    have hlt2 : (q₁ - 1) * (2 ^ (M + 1) * q₀) < 1 :=
      (lt_div_iff₀ (by positivity)).mp hlt_δ₂
    have hth_bound : ∀ s ≤ M, q₁ ^ s * (q₁ - 1) ≤ 1 / q₀ := fun s hs ↦ by
      have hpow_le : q₁ ^ s ≤ 2 ^ (M + 1) :=
        (pow_le_pow_left₀ hq₁_pos.le hq₁_le2 s).trans
          (pow_le_pow_right₀ one_le_two (by omega))
      have hmul_le : q₁ ^ s * ((q₁ - 1) * q₀) ≤ 2 ^ (M + 1) * ((q₁ - 1) * q₀) :=
        mul_le_mul_of_nonneg_right hpow_le (mul_pos hq₁_sub hq₀_pos).le
      rw [le_div_iff₀ hq₀_pos]
      linarith
    have hpow_orb : ∀ s ≤ M,
        quasiGreedyOrbit q₁ q₀ (1 / q₀) (s + 2) = q₁ ^ s * (q₁ - 1) := by
      intro s hs
      induction s with
      | zero => simpa using horb2
      | succ s ih =>
        have hs' : s ≤ M := Nat.le_of_succ_le hs
        have hprev := ih hs'
        classical
        have hdig0 : quasiGreedyBase q₁ q₀ (s + 2) = 0 := by
          rw [quasiGreedyBase_def, quasiGreedy_def]
          exact ite_eq_right (not_lt.mpr (hprev.trans_le (hth_bound s hs')))
        rw [show s + 1 + 2 = (s + 2) + 1 by omega, quasiGreedyOrbit_succ, ← quasiGreedyBase_def,
          hdig0, expandingBranch_zero, hprev, pow_succ', mul_assoc]
    intro s hs
    classical
    have hdig0 : quasiGreedyBase q₁ q₀ (s + 2) = 0 := by
      rw [quasiGreedyBase_def, quasiGreedy_def]
      exact ite_eq_right (not_lt.mpr ((hpow_orb s hs).trans_le (hth_bound s hs)))
    rw [quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ (s + 2), hdig0, sub_zero]
  set a := quasiGreedyBase q₀ q₁
  set b := quasiLazyBase q₀ q₁
  have ha0 : a 0 = 0 := quasiGreedyBase_zero q₀ q₁
  have hb0 : b 0 = 1 := quasiLazyBase_zero hq₀ hq₁
  have hb1 : b 1 = 0 := quasiLazyBase_one hq₀ hq₁
  classical
  let P : ℕ → Prop := fun r ↦ 1 ≤ r ∧ r ≤ M + 1 ∧ a r = 0
  have hP : ∃ r, P r := ⟨k₀, hk₀_ge1, hk₀_le, hak₀0⟩
  let r₀ := Nat.find hP
  have hr₀_ge1 : 1 ≤ r₀ := (Nat.find_spec hP).1
  have hr₀_le : r₀ ≤ M + 1 := (Nat.find_spec hP).2.1
  have har₀0 : a r₀ = 0 := (Nat.find_spec hP).2.2
  have ha_lt_of_ones : ∀ y : ℕ → Fin 2, y 0 = 0 → (∀ s < r₀ - 1, y (s + 1) = 1) →
      y r₀ = 1 → toLex a < toLex y := fun y hy0 hy_pre hyr₀ ↦ by
    refine toLex_lt_of_prefix_eq (k := r₀) (fun j hj ↦ ?_) (by rw [har₀0, hyr₀]; decide)
    rcases eq_or_ne j 0 with rfl | hj0
    · exact ha0.trans hy0.symm
    · have hj_ge1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have haj_ne0 : a j ≠ 0 := fun h0 ↦ Nat.find_min hP hj ⟨hj_ge1, hj.le.trans hr₀_le, h0⟩
      have haj1 : a j = 1 := by omega
      have hyj1 : y j = 1 := by
        simpa [Nat.sub_add_cancel hj_ge1] using hy_pre (j - 1) (by omega)
      rw [haj1, hyj1]
  have hhole_trivial : holeShift a b = {zeroSeq, oneSeq} := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hno10 : ∀ n : ℕ, ¬ (x n = 1 ∧ x (n + 1) = 0) := by
        rintro n ⟨hxn1, hxn10⟩
        have hb_le : toLex b ≤ toLex (shift n x) :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx).2 n hxn1
        have hones : ∀ s ≤ M, x (n + 2 + s) = 1 := by
          intro s hs
          induction s using Nat.strong_induction_on with
          | ind s ihs =>
            have hpre : ∀ j < s + 2, b j = shift n x j := fun j hj ↦ by
              rcases j with _ | _ | t
              · simpa [shift_apply, hb0] using hxn1.symm
              · simpa [shift_apply, hb1] using hxn10.symm
              · have ht_lt : t < s := by omega
                rw [hb_ones t (by omega)]
                simpa [shift_apply, add_assoc, add_comm 2 t] using (ihs t ht_lt (by omega)).symm
            have hle_dig : b (s + 2) ≤ shift n x (s + 2) := Pi.apply_le_of_toLex hb_le hpre
            rw [hb_ones s hs, show shift n x (s + 2) = x (n + 2 + s) by
              simp [shift_apply, add_assoc, add_comm 2 s]] at hle_dig
            omega
        have hy_le_a : toLex (shift (n + 1) x) ≤ toLex a :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx).1 (n + 1) hxn10
        refine not_lt_of_ge hy_le_a (ha_lt_of_ones (shift (n + 1) x)
          (by simpa [shift_apply] using hxn10) (fun s hs ↦ ?_) ?_)
        · have hs_lt : s < r₀ - 1 := hs
          have hs_le : s ≤ M := by have : r₀ ≤ M + 1 := hr₀_le; omega
          have hidx : n + 1 + (s + 1) = n + 2 + s := by omega
          simpa [shift_apply, hidx] using hones s hs_le
        · have hr_le : r₀ - 1 ≤ M := Nat.sub_le_iff_le_add.mpr hr₀_le
          have hidx : n + 1 + r₀ = n + 2 + (r₀ - 1) := by omega
          simpa [shift_apply, hidx] using hones (r₀ - 1) hr_le
      have hno01 : ∀ n : ℕ, ¬ (x n = 0 ∧ x (n + 1) = 1) := by
        rintro n ⟨hxn0, hxn11⟩
        have hall1 : ∀ s : ℕ, x (n + 1 + s) = 1 := fun s ↦ by
          induction s with
          | zero => simpa using hxn11
          | succ s ihs =>
            rcases (by omega : x (n + 1 + (s + 1)) = 0 ∨ x (n + 1 + (s + 1)) = 1) with hx0 | hx1
            · exact (hno10 (n + 1 + s) ⟨ihs, by simpa [add_assoc] using hx0⟩).elim
            · exact hx1
        have hidx : n + r₀ = n + 1 + (r₀ - 1) := by
          rw [add_assoc, add_comm 1 (r₀ - 1), Nat.sub_add_cancel hr₀_ge1]
        exact not_lt_of_ge (((mem_holeShift_iff_of_zero_one ha0 hb0).mp hx).1 n hxn0)
          (ha_lt_of_ones (shift n x) (by simpa [shift_apply] using hxn0)
            (fun s _ ↦ by simpa [shift_apply, show n + (s + 1) = n + 1 + s by omega] using hall1 s)
            (by simpa [shift_apply, hidx] using hall1 (r₀ - 1)))
      have hconst : ∀ n : ℕ, x n = x 0 := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ihn =>
          rcases (by omega : x n = 0 ∨ x n = 1) with h0 | h1 <;>
            rcases (by omega : x (n + 1) = 0 ∨ x (n + 1) = 1) with h0' | h1'
          · exact h0'.trans (h0.symm.trans ihn)
          · exact (hno01 n ⟨h0, h1'⟩).elim
          · exact (hno10 n ⟨h1, h0'⟩).elim
          · exact h1'.trans (h1.symm.trans ihn)
      rcases (by omega : x 0 = 0 ∨ x 0 = 1) with hx0 | hx1
      · left; ext n; rw [hconst n, hx0, zeroSeq_apply]
      · right; rw [mem_singleton_iff]; ext n; rw [hconst n, hx1, oneSeq_apply]
    · rcases hx with rfl | rfl
      · exact zeroSeq_mem_holeShift a b
      · exact oneSeq_mem_holeShift a b
  refine Subset.antisymm ?_ (pair_subset_univoqueSet hq₀ hq₁)
  rw [← image_doubleBaseEval_uniqueExpSeqs]
  refine (image_mono (uniqueExpSeqs_subset_holeShift hq₀ hq₁)).trans ?_
  rw [hhole_trivial, image_pair, zeroSeq_def, oneSeq_def, doubleBaseEval_const_zero,
    doubleBaseEval_const_one hq₁]

/-- Strict lower bound `1 < genGoldenRatio q₀` for `1 < q₀`. -/
theorem one_lt_genGoldenRatio {q₀ : ℝ} (hq₀ : 1 < q₀) : 1 < genGoldenRatio q₀ := by
  obtain ⟨δ, hδ, htriv⟩ := exists_univoqueSet_eq_pair_near_one hq₀
  have hge : 1 + δ ≤ genGoldenRatio q₀ := by
    rw [genGoldenRatio_def]
    refine le_csInf (nonempty_nontrivial_univoqueSet hq₀) fun q₁ ⟨hq₁, hne⟩ ↦ ?_
    by_contra! hlt
    exact hne (htriv q₁ ⟨hq₁, hlt⟩)
  linarith

/-- Ordering `genGoldenRatio q₀ ≤ genKomornikLoreti q₀` for `1 < q₀`. -/
theorem genGoldenRatio_le_genKomornikLoreti {q₀ : ℝ} (hq₀ : 1 < q₀) :
    genGoldenRatio q₀ ≤ genKomornikLoreti q₀ := by
  rw [genGoldenRatio_def, genKomornikLoreti_def]
  exact csInf_le_csInf (bddBelow_nontrivial_univoqueSet q₀) (nonempty_uncountable_univoqueSet hq₀)
    fun _ ⟨hq₁, hunc⟩ ↦ ⟨hq₁, fun heq ↦ hunc (heq ▸ (Set.toFinite _).countable)⟩

/-- Upper bound `genKomornikLoreti q₀ ≤ q₀ / (q₀ - 1)` for `1 < q₀`. -/
theorem genKomornikLoreti_le {q₀ : ℝ} (hq₀ : 1 < q₀) :
    genKomornikLoreti q₀ ≤ q₀ / (q₀ - 1) := by
  have hdiv_gt1 : 1 < q₀ / (q₀ - 1) := (one_lt_div (sub_pos.mpr hq₀)).mpr (by linarith)
  by_contra! hgt
  let q₁ := (q₀ / (q₀ - 1) + genKomornikLoreti q₀) / 2
  have hq₁_gt_div : q₀ / (q₀ - 1) < q₁ := by dsimp [q₁]; linarith
  have hq₁_lt_K : q₁ < genKomornikLoreti q₀ := by dsimp [q₁]; linarith
  have hle : genKomornikLoreti q₀ ≤ q₁ := by
    rw [genKomornikLoreti_def]
    exact csInf_le (bddBelow_uncountable_univoqueSet q₀)
      ⟨hdiv_gt1.trans hq₁_gt_div,
        uncountable_univoqueSet_of_gt_div hq₀ (hdiv_gt1.trans hq₁_gt_div) hq₁_gt_div⟩
  linarith

/-- Strict lower bound `1 < genKomornikLoreti q₀` for `1 < q₀`. -/
theorem one_lt_genKomornikLoreti {q₀ : ℝ} (hq₀ : 1 < q₀) : 1 < genKomornikLoreti q₀ :=
  (one_lt_genGoldenRatio hq₀).trans_le (genGoldenRatio_le_genKomornikLoreti hq₀)

/-- Below `genGoldenRatio q₀`, `univoqueSet q₀ q₁` is trivial (`{0, 1 / (q₁ - 1)}`). -/
theorem univoqueSet_eq_pair_of_lt_genGoldenRatio {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hlt : q₁ < genGoldenRatio q₀) :
    univoqueSet q₀ q₁ = {0, 1 / (q₁ - 1)} := by
  have hbound : genGoldenRatio q₀ ≤ q₀ / (q₀ - 1) :=
    (genGoldenRatio_le_genKomornikLoreti hq₀).trans (genKomornikLoreti_le hq₀)
  by_contra hne
  have hle : genGoldenRatio q₀ ≤ q₁ := by
    rw [genGoldenRatio_def]
    exact csInf_le (bddBelow_nontrivial_univoqueSet q₀) ⟨hq₁, hne⟩
  linarith

/-- Above `genGoldenRatio q₀`, `univoqueSet q₀ q₁` is infinite. -/
theorem infinite_univoqueSet_of_gt_genGoldenRatio {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genGoldenRatio q₀ < q₁) :
    (univoqueSet q₀ q₁).Infinite := by
  have hq₁ : 1 < q₁ := (one_lt_genGoldenRatio hq₀).trans hgt
  rcases lt_or_ge (q₀ / (q₀ - 1)) q₁ with hgt_div | hle_div
  · exact fun hfin ↦ uncountable_univoqueSet_of_gt_div hq₀ hq₁ hgt_div hfin.countable
  · rw [genGoldenRatio_def] at hgt
    obtain ⟨q'₁, ⟨hq'₁, hne'⟩, hq'₁_lt⟩ :=
      (csInf_lt_iff (bddBelow_nontrivial_univoqueSet q₀) (nonempty_nontrivial_univoqueSet hq₀)).mp
        hgt
    have hex_int : ∃ u ∈ uniqueExpSeqs q₀ q'₁, u ≠ zeroSeq ∧ u ≠ oneSeq := by
      by_contra! hall
      refine hne' (Subset.antisymm ?_ (pair_subset_univoqueSet hq₀ hq'₁))
      rw [← image_doubleBaseEval_uniqueExpSeqs]
      rintro _ ⟨u, hu, rfl⟩
      rcases Classical.em (u = zeroSeq) with rfl | hne0
      · left; exact doubleBaseEval_const_zero q₀ q'₁
      · right; rw [mem_singleton_iff, hall u hu hne0]; exact doubleBaseEval_const_one hq'₁
    obtain ⟨u₀, hu₀_mem, hu₀_ne0, hu₀_ne1⟩ := hex_int
    have ⟨hu₀_nez, hu₀_neo⟩ :=
      not_eventuallyZero_not_eventuallyOne_of_mem_uniqueExpSeqs_interior hq₀ hq'₁
        (hq'₁_lt.trans_le hle_div) hu₀_mem hu₀_ne0 hu₀_ne1
    have hex_z : ∃ m : ℕ, u₀ m = 0 := by
      by_contra! hall1; exact hu₀_neo ⟨0, fun n _ ↦ by have := hall1 n; omega⟩
    obtain ⟨m₀, hm₀0⟩ := hex_z
    let v := shift m₀ u₀
    have hv_mem : v ∈ uniqueExpSeqs q₀ q₁ :=
      univoque_base_mono hq₀ hq'₁ hq₀ hq₁ le_rfl hq'₁_lt.le
        (shift_mem_uniqueExpSeqs hq₀ hq'₁ hu₀_mem m₀)
    have hv0 : v 0 = 0 := by simpa [v, shift_apply] using hm₀0
    have hv_nez : ¬ EventuallyZero v := mt eventuallyZero_shift_iff.mp hu₀_nez
    let fam : ℕ → (ℕ → Fin 2) := fun k ↦ prependWord (List.replicate (k + 1) 0) v
    have hfam_mem : ∀ k : ℕ, fam k ∈ uniqueExpSeqs q₀ q₁ := fun k ↦ by
      rw [uniqueExpSeqs_eq_setOf hq₀ hq₁ hle_div, mem_ofPred_eq]; intro j
      have hlen : (List.replicate (k + 1) (0 : Fin 2)).length = k + 1 := List.length_replicate
      rcases lt_or_ge j (k + 1) with hjk | hjk
      · left; rw [shift_prependWord_of_lt (by rw [hlen]; exact hjk), List.drop_replicate]
        refine toLex_lt_of_prefix_eq (k := 1) (fun i hi ↦ ?_) ?_
        · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
          rw [prependWord_apply_of_lt (by simp; omega), List.getElem_replicate,
            quasiGreedyBase_zero]
        · rw [quasiGreedyBase_one hq₀ hq₁]
          rcases eq_or_lt_of_le (by omega : 1 ≤ k + 1 - j) with hr1 | hr_gt1
          · rw [prependWord_apply_of_le (by simp; omega),
              show 1 - (List.replicate (k + 1 - j) (0 : Fin 2)).length = 0 by simp; omega, hv0]
            decide
          · rw [prependWord_apply_of_lt (by simp; omega), List.getElem_replicate]; decide
      · rw [shift_prependWord_of_le (by rw [hlen]; exact hjk), hlen]
        have hv_spec : DoubleBaseUnivoqueSeq q₀ q₁ v := by
          rwa [uniqueExpSeqs_eq_setOf hq₀ hq₁ hle_div, mem_ofPred_eq] at hv_mem
        exact hv_spec (j - (k + 1))
    have hex1 : ∃ r : ℕ, v r = 1 := by
      by_contra! hall0; exact hv_nez ⟨0, fun n _ ↦ by have := hall0 n; omega⟩
    classical
    let r₀ := Nat.find hex1
    have hvr₀1 : v r₀ = 1 := Nat.find_spec hex1
    have hvr₀_pre : ∀ i < r₀, v i = 0 := fun i hi ↦ by have := Nat.find_min hex1 hi; omega
    have hfam_ne_of_lt : ∀ {a b : ℕ}, a < b → fam a ≠ fam b := fun {a b} hab heq ↦ by
      have hidx1 : fam a (a + 1 + r₀) = 1 := by
        dsimp [fam]; rw [prependWord_apply_of_le (by simp), List.length_replicate,
          Nat.add_sub_cancel_left, hvr₀1]
      have hidx2 : fam b (a + 1 + r₀) = 0 := by
        dsimp [fam]; rcases lt_or_ge (a + 1 + r₀) (b + 1) with hlt2 | hge2
        · rw [prependWord_apply_of_lt (by simp; omega), List.getElem_replicate]
        · rw [prependWord_apply_of_le (by simp; omega), List.length_replicate]
          exact hvr₀_pre _ (by omega)
      rw [heq, hidx2] at hidx1; exact absurd hidx1 (by decide)
    have hfam_inj : Injective fam := fun k₁ k₂ heq ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact (hfam_ne_of_lt hlt heq).elim
      · rfl
      · exact (hfam_ne_of_lt hgt heq.symm).elim
    have hevalFam_inj : Injective (fun k ↦ doubleBaseEval q₀ q₁ (fam k)) := fun k₁ k₂ heq ↦
      hfam_inj ((injOn_doubleBaseEval_uniqueExpSeqs q₀ q₁) (hfam_mem k₁) (hfam_mem k₂) heq)
    refine (infinite_range_of_injective hevalFam_inj).mono ?_
    rw [← image_doubleBaseEval_uniqueExpSeqs]; rintro _ ⟨k, rfl⟩; exact ⟨fam k, hfam_mem k, rfl⟩

/-- Below `genKomornikLoreti q₀`, `univoqueSet q₀ q₁` is countable. -/
theorem countable_univoqueSet_of_lt_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hlt : q₁ < genKomornikLoreti q₀) :
    (univoqueSet q₀ q₁).Countable := by
  have hbound : genKomornikLoreti q₀ ≤ q₀ / (q₀ - 1) := genKomornikLoreti_le hq₀
  by_contra hunc
  linarith [show genKomornikLoreti q₀ ≤ q₁ from
    genKomornikLoreti_def q₀ ▸ csInf_le (bddBelow_uncountable_univoqueSet q₀) ⟨hq₁, hunc⟩]

/-- Above `genKomornikLoreti q₀`, `univoqueSet q₀ q₁` is uncountable. -/
theorem uncountable_univoqueSet_of_gt_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hgt : genKomornikLoreti q₀ < q₁) :
    ¬ (univoqueSet q₀ q₁).Countable := by
  have hq₁ : 1 < q₁ := (one_lt_genKomornikLoreti hq₀).trans hgt
  rw [genKomornikLoreti_def] at hgt
  obtain ⟨q'₁, ⟨hq'₁, hunc'⟩, hq'₁_lt⟩ :=
    (csInf_lt_iff (bddBelow_uncountable_univoqueSet q₀) (nonempty_uncountable_univoqueSet hq₀)).mp
      hgt
  intro hc
  rw [← image_doubleBaseEval_uniqueExpSeqs] at hc hunc'
  exact hunc' (((countable_of_injOn_image (injOn_doubleBaseEval_uniqueExpSeqs q₀ q₁) hc).mono
    (univoque_base_mono hq₀ hq'₁ hq₀ hq₁ le_rfl hq'₁_lt.le)).image _)

/-- Below `genKomornikLoreti q₀`, `dimH (univoqueSet q₀ q₁) = 0`. -/
theorem dimH_univoqueSet_lt_genKomornikLoreti {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hlt : q₁ < genKomornikLoreti q₀) :
    dimH (univoqueSet q₀ q₁) = 0 :=
  (countable_univoqueSet_of_lt_genKomornikLoreti hq₀ hq₁ hlt).dimH_zero

/-- At the critical overlap boundary `q₁ = q₀ / (q₀ - 1)`, `(dimH (univoqueSet q₀ q₁)).toReal = 1`.
-/
theorem toReal_dimH_univoqueSet_of_eq_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq : q₁ = q₀ / (q₀ - 1)) :
    (dimH (univoqueSet q₀ q₁)).toReal = 1 := by
  have hq₁ : 1 < q₁ := by rw [hq, one_lt_div (sub_pos.mpr hq₀)]; linarith
  rw [toReal_dimH_univoqueSet_eq_holeDim hq₀ hq₁, quasiGreedyBase_of_ge hq₀ hq₁ hq.symm.le,
    quasiLazyBase_of_ge hq₀ hq₁ hq.symm.le,
    (holeDim_prependWord_0_oneSeq_1_zeroSeq_of_le hq₀ hq₁ hq.le).1]

/-- In the separated regime `q₀ / (q₀ - 1) < q₁`, `s := (dimH (univoqueSet q₀ q₁)).toReal` lies in
`(0, 1)` and is the unique solution of `q₀ ^ (-s) + q₁ ^ (-s) = 1`. -/
theorem toReal_dimH_univoqueSet_of_gt_div {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq : q₀ / (q₀ - 1) < q₁) :
    let s := (dimH (univoqueSet q₀ q₁)).toReal
    0 < s ∧ s < 1 ∧ q₀ ^ (-s) + q₁ ^ (-s) = 1 ∧
      ∀ t : ℝ, q₀ ^ (-t) + q₁ ^ (-t) = 1 → t = s := by
  have hq₁ : 1 < q₁ := ((one_lt_div (sub_pos.mpr hq₀)).mpr (by linarith)).trans hq
  dsimp only
  rw [toReal_dimH_univoqueSet_eq_holeDim hq₀ hq₁, quasiGreedyBase_of_ge hq₀ hq₁ hq.le,
    quasiLazyBase_of_ge hq₀ hq₁ hq.le]
  exact holeDim_prependWord_0_oneSeq_1_zeroSeq_of_gt hq₀ hq₁ hq

/-- Bit-complement symmetry sending `quasiLazyBase q₀ q₁` to `quasiGreedyBase q₁ q₀`. -/
theorem flipSeq_quasiLazyBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    flipSeq (quasiLazyBase q₀ q₁) = quasiGreedyBase q₁ q₀ := by
  ext n
  rw [flipSeq_apply, flipBit_def, quasiLazyBase_eq_sub_quasiGreedyBase hq₀ hq₁ n]
  rcases (by omega : quasiGreedyBase q₁ q₀ n = 0 ∨ quasiGreedyBase q₁ q₀ n = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Bit-complement symmetry sending `quasiGreedyBase q₀ q₁` to `quasiLazyBase q₁ q₀`. -/
theorem flipSeq_quasiGreedyBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    flipSeq (quasiGreedyBase q₀ q₁) = quasiLazyBase q₁ q₀ := by
  ext n
  rw [flipSeq_apply, flipBit_def, quasiLazyBase_eq_sub_quasiGreedyBase hq₁ hq₀ n]

private theorem sSup_holeCyl_zero_le_inv_quasiGreedy {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ ≤ q₀ / (q₀ - 1)) :
    sSup (doubleBaseEval q₀ q₁ ''
      holeCyl (leftExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁))
        (rightExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)) [0]) ≤ 1 / q₁ := by
  set a := quasiGreedyBase q₀ q₁
  set b := quasiLazyBase q₀ q₁
  rcases (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ (leftExt a b) (rightExt a b)).1 with
    ⟨u, hu_cyl, hu_eq⟩
  rcases mem_holeCyl_singleton_iff.mp hu_cyl with ⟨hu_mem, hu0⟩
  rw [holeShift_leftExt_rightExt] at hu_mem
  rw [← hu_eq]
  by_contra! hgt_u
  have hu_le_a : toLex u ≤ toLex a := by
    simpa using ((mem_holeShift_iff_of_zero_one (quasiGreedyBase_zero q₀ q₁)
      (quasiLazyBase_zero hq₀ hq₁)).mp hu_mem).1 0 hu0
  have hu_lt_a : toLex u < toLex a := lt_of_le_of_ne hu_le_a fun heq ↦
    hgt_u.ne' (by rw [toLex_inj.mp heq, doubleBaseEval_quasiGreedyBase hq₀ hq₁ hq])
  obtain ⟨m, hm_pref, hm_lt⟩ : ∃ m : ℕ, (∀ j < m, u j = a j) ∧ u m < a m := hu_lt_a
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | _
    · rw [hu0, show a 0 = 0 from quasiGreedyBase_zero q₀ q₁] at hm_lt
      exact absurd hm_lt (by decide)
    · omega
  have hum0 : u m = 0 := by change u m < a m at hm_lt; omega
  have ham1 : a m = 1 := by change u m < a m at hm_lt; omega
  have horb_gt : 1 / q₁ < quasiGreedyOrbit q₀ q₁ (1 / q₁) m := by
    classical
    by_contra! hle_orb
    have h0 : a m = 0 := by
      rw [show a = quasiGreedyBase q₀ q₁ from rfl, quasiGreedyBase_def, quasiGreedy_def]
      exact ite_eq_right (not_lt.mpr hle_orb)
    rw [ham1] at h0; exact absurd h0 (by decide)
  let w := List.ofFn fun i : Fin m ↦ a i
  have hwu : (List.ofFn fun i : Fin m ↦ u i) = w :=
    List.ext_getElem (by simp [w]) fun i hi _ ↦ by
      simp only [List.getElem_ofFn, w]; exact hm_pref i (by simpa [w] using hi)
  have hev_u := doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ u m
  rw [hwu] at hev_u
  have hev_a : doubleBaseWordEval q₀ q₁ w +
      wordWeight (baseInv q₀ q₁) w * quasiGreedyOrbit q₀ q₁ (1 / q₁) m = 1 / q₁ :=
    wordEval_add_orbit_quasiGreedy hq₀ hq₁ (x := 1 / q₁) m
  have hshu_cyl : shift m u ∈ holeCyl (leftExt a b) (rightExt a b) [0] := by
    rw [mem_holeCyl_singleton_iff, holeShift_leftExt_rightExt]
    exact ⟨mapsTo_shift_holeShift a b m hu_mem, by simpa [shift_apply] using hum0⟩
  have hshu_le : doubleBaseEval q₀ q₁ (shift m u) ≤ doubleBaseEval q₀ q₁ u :=
    hu_eq ▸ (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ _ _).2 ⟨_, hshu_cyl, rfl⟩
  have hw_pos : 0 < wordWeight (baseInv q₀ q₁) w := wordWeight_pos (baseInv_pos hq₀ hq₁) w
  have hw_lt1 : wordWeight (baseInv q₀ q₁) w < 1 :=
    wordWeight_lt_one_of_ne_nil (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
      (List.ne_nil_of_length_pos (by simp [w]; omega))
  nlinarith

/-- In the strict overlap regime `q₁ < q₀ / (q₀ - 1)` with positive symbolic entropy
`0 < holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)`,
`s := (dimH (univoqueSet q₀ q₁)).toReal` satisfies `0 < s < 1` and is the greatest positive root of
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) (leftExt ...) = doubleBaseEval (q₀ ^ t) (q₁ ^ t) (rightExt ...)`.
-/
theorem toReal_dimH_univoqueSet_of_pos_holeEntropy {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hq : q₁ < q₀ / (q₀ - 1))
    (hent : 0 < holeEntropy (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)) :
    let a' := leftExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
    let b' := rightExt (quasiGreedyBase q₀ q₁) (quasiLazyBase q₀ q₁)
    let s := (dimH (univoqueSet q₀ q₁)).toReal
    0 < s ∧ s < 1 ∧
      IsGreatest
        {t : ℝ | 0 < t ∧
          doubleBaseEval (q₀ ^ t) (q₁ ^ t) a' = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b'} s := by
  set a := quasiGreedyBase q₀ q₁
  set b := quasiLazyBase q₀ q₁
  set a' := leftExt a b
  set b' := rightExt a b
  have ha0 : a 0 = 0 := quasiGreedyBase_zero q₀ q₁
  have hb0 : b 0 = 1 := quasiLazyBase_zero hq₀ hq₁
  have hW' : (a', b') ∈ admissiblePairs := leftExt_rightExt_mem_admissiblePairs ha0 hb0
  have hent' : 0 < holeEntropy a' b' := by rwa [holeEntropy_leftExt_rightExt]
  have hs_pos : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a' b') :=
    lt_of_le_of_ne
      (weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) _)
      (Ne.symm (mt (weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ a' b').mp
        hent'.ne'))
  have hgr := isGreatest_root_of_weightedSubshiftDim_pos hq₀ hq₁ hW' hs_pos
  have hgap : sSup (doubleBaseEval q₀ q₁ '' holeCyl a' b' [0]) <
      sInf (doubleBaseEval q₀ q₁ '' holeCyl a' b' [1]) := by
    have hu_le := sSup_holeCyl_zero_le_inv_quasiGreedy hq₀ hq₁ hq.le
    rcases (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a' b').1 with ⟨v, hv_cyl, hv_eq⟩
    rcases mem_holeCyl_singleton_iff.mp hv_cyl with ⟨hv_mem, hv0⟩
    rw [holeShift_leftExt_rightExt] at hv_mem
    have hq_sym : q₀ < q₁ / (q₁ - 1) := by
      rw [lt_div_iff₀ (sub_pos.mpr hq₁)]
      rw [lt_div_iff₀ (sub_pos.mpr hq₀)] at hq
      linarith
    have hfv_cyl : flipSeq v ∈
        holeCyl (leftExt (quasiGreedyBase q₁ q₀) (quasiLazyBase q₁ q₀))
          (rightExt (quasiGreedyBase q₁ q₀) (quasiLazyBase q₁ q₀)) [0] := by
      rw [mem_holeCyl_singleton_iff, holeShift_leftExt_rightExt,
        ← flipSeq_quasiLazyBase hq₀ hq₁, ← flipSeq_quasiGreedyBase hq₀ hq₁,
        mem_holeShift_flipSeq_iff]
      exact ⟨hv_mem, by simp [hv0]⟩
    have hfv_le : doubleBaseEval q₁ q₀ (flipSeq v) ≤ 1 / q₀ :=
      ((isGreatest_image_doubleBaseEval_holeCyl_zero hq₁ hq₀ _ _).2 ⟨_, hfv_cyl, rfl⟩).trans
        (sSup_holeCyl_zero_le_inv_quasiGreedy hq₁ hq₀ hq_sym.le)
    rw [flipSeq_def, doubleBaseEval_sub_one hq₀ hq₁ v,
      div_le_div_iff₀ (sub_pos.mpr hq₀) (zero_lt_one.trans hq₀)] at hfv_le
    have hv_ge : 1 / (q₀ * (q₁ - 1)) ≤ doubleBaseEval q₀ q₁ v := by
      rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hq₀) (sub_pos.mpr hq₁))]
      nlinarith
    have hmid_lt : 1 / q₁ < 1 / (q₀ * (q₁ - 1)) := by
      have := doubleBaseEval_quasiGreedyBase_lt_doubleBaseEval_quasiLazyBase hq₀ hq₁ hq
      rwa [doubleBaseEval_quasiGreedyBase hq₀ hq₁ hq.le,
        doubleBaseEval_quasiLazyBase hq₀ hq₁ hq.le] at this
    linarith
  have hdim_eq_ws : holeDim q₀ q₁ a' b' =
      weightedSubshiftDim (baseInv q₀ q₁) (holeShift a' b') :=
    holeDim_eq_weightedSubshiftDim_of_max_lt_min hq₀ hq₁ hgap
  have hdim_lt1 : holeDim q₀ q₁ a' b' < 1 := by
    refine lt_of_le_of_ne (holeDim_le_one q₀ q₁ a' b') fun h1 ↦ ?_
    have heq_ab : doubleBaseEval q₀ q₁ a' = doubleBaseEval q₀ q₁ b' := by
      have h := hgr.1.2; rwa [hdim_eq_ws.symm.trans h1, Real.rpow_one, Real.rpow_one] at h
    rcases mem_admissiblePairs_iff.mp hW' with ⟨ha'0, hb'0, ha'_mem, hb'_mem⟩
    linarith [(isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a' b').2
        ⟨a', mem_holeCyl_singleton_iff.mpr ⟨ha'_mem, ha'0⟩, rfl⟩,
      (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a' b').2
        ⟨b', mem_holeCyl_singleton_iff.mpr ⟨hb'_mem, hb'0⟩, rfl⟩]
  dsimp only
  rw [toReal_dimH_univoqueSet_eq_holeDim hq₀ hq₁, ← holeDim_leftExt_rightExt, hdim_eq_ws]
  exact ⟨hs_pos, hdim_eq_ws ▸ hdim_lt1, hgr⟩

end Papers.arxiv_2509_04227

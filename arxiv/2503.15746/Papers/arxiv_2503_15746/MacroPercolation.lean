module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.SealedDiamond

/-!
# Polluted Modified Bootstrap Percolation: Macro-Lattice Oriented Percolation

This module implements the Section 2 Peierls / dependent-percolation reduction (`main.tex:504-518`)
feeding into `UpperBound.lean`:
- Fixed upper-bound safe-block constants (`ubOddM = 37`, `ubProtK = 7`, `ubEta`),
  `exists_ubSafeParams` via Lemma 2.1 (`prob_isSafeBlock_ge`), and dimension bounds `3 * N ≤ H_V`,
  `H_V ≤ 4 * N`.
- Macro-lattice embedding `macroGridPt z₀ a b = z₀ + (2a + b, a + 2b)` with `2 × 2` tiles,
  modulo-10 footprint disjointness, block-$\sigma$ measurability, and Peierls contour bounds
  (`isBadLocalContour` and `isBadTailContour`).
- Path-lifting from finite oriented paths in `orientedWetCluster` to `IsValidBlockPath` and
  `IsBlockingWallSeg` (`exists_isBlockingWallSeg_of_orientedPath`), with slope bounds for
  `loWallFn` and `yc_w`.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory

/-! ### Fixed upper-bound block parameters (`main.tex:504-512`) -/

/-- Odd corridor width `m = 37 ≥ 19` used in the sealed-diamond upper bound. -/
def ubOddM : ℕ := 37

/-- Protective aspect multiplier `k = 7 ≥ 3` giving `3 * N ≤ H_V ≤ 4 * N`. -/
def ubProtK : ℕ := 7

/-- Single-block failure budget `η = (1 / 64)^200 / 10` (`4 * η ≤ (1 / 64)^200`). -/
noncomputable def ubEta : ℝ := ((1 / 64 : ℝ) ^ 10) ^ 20 / 10

lemma ubOddM_def : ubOddM = 37 := by rfl

lemma ubProtK_def : ubProtK = 7 := by rfl

lemma ubEta_def : ubEta = (1 / 64 : ℝ) ^ 200 / 10 := by unfold ubEta; rw [← pow_mul]

lemma odd_ubOddM : Odd ubOddM := ⟨18, rfl⟩

lemma ubEta_pos : 0 < ubEta := by unfold ubEta; positivity

/-- For `p ≤ ε / 222` (`0 < p`), `3 * blockHeight 37 ε p ≤ vertProtHeight 7 ε p` and
`max (blockHeight 37 ε p) (vertProtHeight 7 ε p) ≤ 4 * blockHeight 37 ε p`. -/
lemma blockHeight_vertProtHeight_bounds {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_eps : p ≤ ε / 222) :
    3 * blockHeight ubOddM ε p ≤ vertProtHeight ubProtK ε p ∧
    max (blockHeight ubOddM ε p) (vertProtHeight ubProtK ε p) ≤ 4 * blockHeight ubOddM ε p ∧
    100 ≤ blockHeight ubOddM ε p := by
  have h222 : 222 ≤ ε * p⁻¹ := by
    have hpm : 222 * p ≤ ε := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 222)).mp hp_eps]
    calc (222 : ℝ) = (222 * p) * p⁻¹ := by field_simp [hp.ne']
      _ ≤ ε * p⁻¹ := mul_le_mul_of_nonneg_right hpm (inv_nonneg.mpr hp.le)
  have hc1_lt : (⌈ε / (37 * p)⌉₊ : ℝ) < ε / (37 * p) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc1_le : ε / (37 * p) ≤ (⌈ε / (37 * p)⌉₊ : ℝ) := Nat.le_ceil _
  have hc2_le : ε * p⁻¹ ≤ (⌈ε * p⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  have hc2_lt : (⌈ε * p⁻¹⌉₊ : ℝ) < ε * p⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN_eq : (blockHeight ubOddM ε p : ℝ) = 74 * (⌈ε / (37 * p)⌉₊ : ℝ) := by
    rw [blockHeight_def, ubOddM]; push_cast; ring
  have hHV_eq : (vertProtHeight ubProtK ε p : ℝ) = 7 * (⌈ε * p⁻¹⌉₊ : ℝ) := by
    rw [vertProtHeight_def, ubProtK]; push_cast; ring
  have hmul : 222 * (ε / (37 * p)) = 6 * (ε * p⁻¹) := by field_simp [hp.ne']; ring
  have hmul2 : 296 * (ε / (37 * p)) = 8 * (ε * p⁻¹) := by field_simp [hp.ne']; ring
  have h3N_HV : (3 * blockHeight ubOddM ε p : ℝ) < (vertProtHeight ubProtK ε p : ℝ) := by
    calc (3 * blockHeight ubOddM ε p : ℝ) = 222 * (⌈ε / (37 * p)⌉₊ : ℝ) := by
          push_cast [hN_eq]; ring
      _ < 222 * (ε / (37 * p) + 1) := by linarith
      _ = 6 * (ε * p⁻¹) + 222 := by linarith [hmul]
      _ ≤ 7 * (ε * p⁻¹) := by linarith
      _ ≤ (vertProtHeight ubProtK ε p : ℝ) := by rw [hHV_eq]; linarith
  have hHV_4N : (vertProtHeight ubProtK ε p : ℝ) < (4 * blockHeight ubOddM ε p : ℝ) := by
    calc (vertProtHeight ubProtK ε p : ℝ) = 7 * (⌈ε * p⁻¹⌉₊ : ℝ) := hHV_eq
      _ < 7 * (ε * p⁻¹ + 1) := by linarith
      _ < 8 * (ε * p⁻¹) := by linarith
      _ = 296 * (ε / (37 * p)) := hmul2.symm
      _ ≤ 296 * (⌈ε / (37 * p)⌉₊ : ℝ) := by linarith
      _ = (4 * blockHeight ubOddM ε p : ℝ) := by push_cast [hN_eq]; ring
  have h100 : 100 ≤ blockHeight ubOddM ε p := by
    have hge1 : (1 : ℝ) < ε / ((37 : ℕ) * p) := by
      have hpm : 222 * p ≤ ε := by
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 222)).mp hp_eps]
      rw [lt_div_iff₀ (by positivity)]
      norm_num
      linarith
    have hceil2 : 2 ≤ ⌈ε / ((37 : ℕ) * p)⌉₊ :=
      Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hge1))
    rw [blockHeight_def, ubOddM]
    omega
  refine ⟨by exact_mod_cast h3N_HV.le, max_le (Nat.le_mul_of_pos_left _ (by norm_num))
    (by exact_mod_cast hHV_4N.le), h100⟩

/-- Package of safe-block parameters from Lemma 2.1 (`prob_isSafeBlock_ge_with_delta`) with
$\delta = 1 / 1036$, together with uniform lower bounds on `blockWidth`, `blockHeight`, and
`3 * N ≤ H_V ≤ 4 * N`. -/
theorem exists_ubSafeParams :
    ∃ ε > 0, ∃ C ≥ 4, ∃ p₀ > 0, p₀ ≤ 1 / 4 ∧ p₀ ≤ ε / 222 ∧
      (∀ z {p q : ℝ}, 0 < p → p ≤ p₀ → p + q ≤ 1 → C * p ^ 2 / Real.log (1 / p) ≤ q →
        1 - ubEta ≤ (pollutedMeasure p q).real
          {ξ | IsSafeBlock ubOddM ubProtK ε (1 / 1036) p z ξ}) ∧
      (∀ {p : ℝ}, 0 < p → p ≤ p₀ →
        60 ≤ blockWidth (1 / 1036) p ∧
        3 * blockHeight ubOddM ε p ≤ vertProtHeight ubProtK ε p ∧
        max (blockHeight ubOddM ε p) (vertProtHeight ubProtK ε p) ≤
          4 * blockHeight ubOddM ε p ∧
        100 ≤ blockHeight ubOddM ε p) := by
  obtain ⟨ε, hε, C₀, hC₀, p_safe, hp_safe, hsafe⟩ :=
    prob_isSafeBlock_ge_with_delta odd_ubOddM (by decide : 2 ≤ ubProtK) ubEta_pos
  have hδ_eq : (1 / (4 * (ubOddM : ℝ) * (ubProtK : ℝ)) : ℝ) = 1 / 1036 := by
    norm_num [ubOddM, ubProtK]
  let δ : ℝ := 1 / 1036
  have hδ : 0 < δ := by norm_num [δ]
  let C : ℝ := max C₀ 4
  let p₀ : ℝ := min p_safe (min (1 / 4) (min (ε / 222) (δ / 122)))
  have hp₀ : 0 < p₀ :=
    lt_min hp_safe (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨ε, hε, C, le_max_right _ _, p₀, hp₀,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_, ?_⟩
  · intro z p q hp hpp₀ hpq hqC
    have hlog_pos : 0 < Real.log (1 / p) := by
      have hp14 : p ≤ 1 / 4 := hpp₀.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [one_div]
      exact Real.log_pos (by rw [one_lt_inv₀ hp]; linarith)
    have hC₀_le : C₀ * p ^ 2 / Real.log (1 / p) ≤ q :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 4) (sq_nonneg p)) hlog_pos.le).trans hqC
    have hs := hsafe z hp (hpp₀.trans (min_le_left _ _)) hpq hC₀_le
    rwa [hδ_eq] at hs
  · intro p hp hpp₀
    have hp14 : p ≤ 1 / 4 := hpp₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hp_eps : p ≤ ε / 222 :=
      hpp₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp_wid : p ≤ δ / 122 :=
      hpp₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hb := blockHeight_vertProtHeight_bounds hε hp hp_eps
    have hM60 : 60 ≤ blockWidth (1 / 1036) p := by
      have hpinv2 : (2 : ℝ) ≤ p⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp]; linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log p⁻¹ := by
        have h1 : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
          exact inv_le_of_inv_le₀ (by norm_num) h1
        have hhalf_log : (1 / 2 : ℝ) ≤ Real.log 2 :=
          calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
            _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hlt
        exact hhalf_log.trans (Real.log_le_log zero_lt_two hpinv2)
      have hdp : 122 ≤ δ * p⁻¹ := by
        have hpw : 122 * p ≤ δ := by
          linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 122)).mp hp_wid]
        calc (122 : ℝ) = (122 * p) * p⁻¹ := by field_simp [hp.ne']
          _ ≤ δ * p⁻¹ := mul_le_mul_of_nonneg_right hpw (inv_nonneg.mpr hp.le)
      have hprod : (60 : ℝ) ≤ δ * p⁻¹ * Real.log p⁻¹ := by nlinarith
      rw [blockWidth_def]
      exact Nat.le_floor hprod
    exact ⟨hM60, hb.1, hb.2.1, hb.2.2⟩

/-! ### Macro-lattice `2 × 2` tiles, measurability, and Peierls contour bounds -/

/-- Macro-lattice embedding `g z₀ a b = z₀ + (2a + b, a + 2b)`. -/
def macroGridPt (z₀ : ℤ × ℤ) (a b : ℕ) : ℤ × ℤ :=
  (z₀.1 + 2 * (a : ℤ) + (b : ℤ), z₀.2 + (a : ℤ) + 2 * (b : ℤ))

lemma macroGridPt_def (z₀ : ℤ × ℤ) (a b : ℕ) :
    macroGridPt z₀ a b =
      (z₀.1 + 2 * (a : ℤ) + (b : ℤ), z₀.2 + (a : ℤ) + 2 * (b : ℤ)) := by rfl

/-- Coordinate footprint of macro-tile `(q.1, q.2)` under symmetry `e : ℤ × ℤ ≃ ℤ × ℤ`. -/
noncomputable def macroTileFootprint (m k : ℕ) (ε δ p : ℝ) (z₀ : ℤ × ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (q : ℕ × ℕ) : Set (ℤ × ℤ) :=
  ⋃ dx ∈ Finset.range 2, ⋃ dy ∈ Finset.range 2,
    ((safeBlockFootprint m k ε δ p (macroGridPt z₀ q.1 q.2 + ((dx : ℤ), (dy : ℤ)))).image e :
      Set (ℤ × ℤ))

/-- Boolean indicator that all 4 blocks in the `2 × 2` tile of `(q.1, q.2)` are safe in
`fun u ↦ ξ (e u)`. -/
noncomputable def macroTileIndicator (m k : ℕ) (ε δ p : ℝ) (z₀ : ℤ × ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (ξ : (ℤ × ℤ) → SiteState) (q : ℕ × ℕ) : Bool := by
  classical
  exact decide (∀ dx : ℕ, dx < 2 → ∀ dy : ℕ, dy < 2 →
    IsSafeBlock m k ε δ p (macroGridPt z₀ q.1 q.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u)))

lemma macroTileIndicator_eq_true_iff {m k : ℕ} {ε δ p : ℝ} {z₀ : ℤ × ℤ}
    {e : (ℤ × ℤ) ≃ (ℤ × ℤ)} {ξ : (ℤ × ℤ) → SiteState} {q : ℕ × ℕ} :
    macroTileIndicator m k ε δ p z₀ e ξ q = true ↔
      ∀ dx : ℕ, dx < 2 → ∀ dy : ℕ, dy < 2 →
        IsSafeBlock m k ε δ p (macroGridPt z₀ q.1 q.2 + ((dx : ℤ), (dy : ℤ)))
          (fun u ↦ ξ (e u)) := by
  classical unfold macroTileIndicator; simp

lemma macroTileIndicator_eq_false_iff {m k : ℕ} {ε δ p : ℝ} {z₀ : ℤ × ℤ}
    {e : (ℤ × ℤ) ≃ (ℤ × ℤ)} {ξ : (ℤ × ℤ) → SiteState} {q : ℕ × ℕ} :
    macroTileIndicator m k ε δ p z₀ e ξ q = false ↔
      ∃ dx : ℕ, dx < 2 ∧ ∃ dy : ℕ, dy < 2 ∧
        ¬ IsSafeBlock m k ε δ p (macroGridPt z₀ q.1 q.2 + ((dx : ℤ), (dy : ℤ)))
          (fun u ↦ ξ (e u)) := by
  classical unfold macroTileIndicator; simp

lemma macroTileIndicator_eq_refl (m k : ℕ) (ε δ p : ℝ) (z₀ : ℤ × ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (ξ : (ℤ × ℤ) → SiteState) :
    macroTileIndicator m k ε δ p z₀ e ξ =
      macroTileIndicator m k ε δ p z₀ (Equiv.refl _) (fun u ↦ ξ (e u)) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [macroTileIndicator_eq_true_iff]

lemma measurable_blockSigma_macroTileIndicator (m k : ℕ) (ε δ p : ℝ) (z₀ : ℤ × ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (q : ℕ × ℕ) :
    Measurable[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (macroTileFootprint m k ε δ p z₀ e q)]
      fun ξ ↦ macroTileIndicator m k ε δ p z₀ e ξ q := by
  have htrue : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (macroTileFootprint m k ε δ p z₀ e q)]
      {ξ | macroTileIndicator m k ε δ p z₀ e ξ q = true} := by
    have heq : {ξ : (ℤ × ℤ) → SiteState | macroTileIndicator m k ε δ p z₀ e ξ q = true} =
        ⋂ dx ∈ Finset.range 2, ⋂ dy ∈ Finset.range 2,
          {ξ | IsSafeBlock m k ε δ p (macroGridPt z₀ q.1 q.2 + ((dx : ℤ), (dy : ℤ)))
            (fun u ↦ ξ (e u))} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, macroTileIndicator_eq_true_iff, Set.mem_iInter,
        Finset.mem_range]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun dx hdx ↦
      Finset.measurableSet_biInter _ fun dy hdy ↦ ?_
    have hsub :
        ((safeBlockFootprint m k ε δ p
          (macroGridPt z₀ q.1 q.2 + ((dx : ℤ), (dy : ℤ)))).image e : Set (ℤ × ℤ)) ⊆
        macroTileFootprint m k ε δ p z₀ e q := fun x hx ↦
      Set.mem_biUnion hdx (Set.mem_biUnion hdy hx)
    exact TauCeti.Probability.blockSigma_mono hsub _
      (measurableSet_blockSigma_isSafeBlock_comp_equiv m k ε δ p _ e)
  intro s _
  have hcases : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · right; right; right; ext b; cases b <;> simp [ht, hf]
    · right; left; ext b; cases b <;> simp [ht, hf]
    · right; right; left; ext b; cases b <;> simp [ht, hf]
    · left; ext b; cases b <;> simp [ht, hf]
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · exact htrue
  · have hfalse : (fun ξ : (ℤ × ℤ) → SiteState ↦ macroTileIndicator m k ε δ p z₀ e ξ q) ⁻¹'
        {false} = {ξ | macroTileIndicator m k ε δ p z₀ e ξ q = true}ᶜ := by
      ext ξ; simp
    rw [hfalse]
    exact htrue.compl
  · simpa only [Set.preimage_univ] using
      (@MeasurableSet.univ _ (TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (macroTileFootprint m k ε δ p z₀ e q)))

lemma disjoint_macroTileFootprint_modTen {m k K_y : ℕ} (hk : k ≤ 9) (hKy : K_y ≤ 9)
    {ε δ p : ℝ} (hHV : max (blockHeight m ε p) (vertProtHeight k ε p) ≤ K_y * blockHeight m ε p)
    (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) {q₁ q₂ : ℕ × ℕ} (hq : q₁ ≠ q₂)
    (hmod : (q₁.1 % 10, q₁.2 % 10) = (q₂.1 % 10, q₂.2 % 10)) :
    Disjoint (macroTileFootprint m k ε δ p z₀ e q₁)
      (macroTileFootprint m k ε δ p z₀ e q₂) := by
  have hm := Prod.mk.inj hmod
  let da : ℤ := (q₁.1 : ℤ) - q₂.1
  let db : ℤ := (q₁.2 : ℤ) - q₂.2
  have hda : (10 : ℤ) ∣ da := Int.ModEq.dvd (by exact_mod_cast hm.1.symm)
  have hdb : (10 : ℤ) ∣ db := Int.ModEq.dvd (by exact_mod_cast hm.2.symm)
  have hne : da ≠ 0 ∨ db ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (Prod.ext (by omega) (by omega))
  let u : ℤ := 2 * da + db
  let v : ℤ := da + 2 * db
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    have h2 : 3 * da = 2 * u - v := by dsimp only [u, v]; ring
    have h3 : 3 * db = 2 * v - u := by dsimp only [u, v]; ring
    omega
  have hu10 : (10 : ℤ) ∣ u := dvd_add (dvd_mul_of_dvd_right hda 2) hdb
  have hv10 : (10 : ℤ) ∣ v := dvd_add hda (dvd_mul_of_dvd_right hdb 2)
  have huv10 : 10 ≤ u.natAbs ∨ 10 ≤ v.natAbs := by
    rcases huv_ne with hu | hv
    · left; exact Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (Int.natCast_dvd.mp hu10)
    · right; exact Nat.le_of_dvd (Int.natAbs_pos.mpr hv) (Int.natCast_dvd.mp hv10)
  rw [macroTileFootprint, macroTileFootprint, Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_coe, Finset.mem_image,
    exists_prop] at hx₁ hx₂
  rcases hx₁ with ⟨dx₁, hdx₁, dy₁, hdy₁, a, ha, rfl⟩
  rcases hx₂ with ⟨dx₂, hdx₂, dy₂, hdy₂, b, hb, heq⟩
  have hab := e.injective heq
  subst hab
  let w₁ := macroGridPt z₀ q₁.1 q₁.2 + ((dx₁ : ℤ), (dy₁ : ℤ))
  let w₂ := macroGridPt z₀ q₂.1 q₂.2 + ((dx₂ : ℤ), (dy₂ : ℤ))
  have hw1 : w₁.1 - w₂.1 = u + ((dx₁ : ℤ) - dx₂) := by
    dsimp only [w₁, w₂, macroGridPt, u, da, db]; simp; ring
  have hw2 : w₁.2 - w₂.2 = v + ((dy₁ : ℤ) - dy₂) := by
    dsimp only [w₁, w₂, macroGridPt, v, da, db]; simp; ring
  have hsep : max k 1 ≤ (w₁.1 - w₂.1).natAbs ∨ K_y ≤ (w₁.2 - w₂.2).natAbs := by
    rcases huv10 with hu | hv <;> [left; right] <;> omega
  have hdisj := disjoint_safeBlockFootprint (δ := δ) hHV hsep
  exact Finset.disjoint_left.mp hdisj ha hb

private lemma prob_macroTileIndicator_false_le {ε δ p q : ℝ}
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (v : ℕ × ℕ) :
    (pollutedMeasure p q).real {ξ | macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ v = false} ≤
      (1 / 64 : ℝ) ^ 200 := by
  have hsub : {ξ : (ℤ × ℤ) → SiteState |
        macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ v = false} =
      ⋃ dx ∈ Finset.range 2, ⋃ dy ∈ Finset.range 2,
        {ξ | ¬ IsSafeBlock ubOddM ubProtK ε δ p
          (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, macroTileIndicator_eq_false_iff, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
  rw [hsub]
  calc (pollutedMeasure p q).real
        (⋃ dx ∈ Finset.range 2, ⋃ dy ∈ Finset.range 2,
          {ξ | ¬ IsSafeBlock ubOddM ubProtK ε δ p
            (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))})
      ≤ ∑ dx ∈ Finset.range 2, (pollutedMeasure p q).real
          (⋃ dy ∈ Finset.range 2,
            {ξ | ¬ IsSafeBlock ubOddM ubProtK ε δ p
              (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ dx ∈ Finset.range 2, ∑ dy ∈ Finset.range 2,
          (pollutedMeasure p q).real
            {ξ | ¬ IsSafeBlock ubOddM ubProtK ε δ p
              (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _dx ∈ Finset.range 2, ∑ _dy ∈ Finset.range 2, ubEta := by
        refine Finset.sum_le_sum fun dx _ ↦ Finset.sum_le_sum fun dy _ ↦ ?_
        have hm : MeasurableSet
            {ξ : (ℤ × ℤ) → SiteState |
              IsSafeBlock ubOddM ubProtK ε δ p
                (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))} :=
          TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
            (measurableSet_blockSigma_isSafeBlock_comp_equiv ubOddM ubProtK ε δ p _ e)
        have hcomp :
            {ξ : (ℤ × ℤ) → SiteState |
              ¬ IsSafeBlock ubOddM ubProtK ε δ p
                (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))} =
            {ξ | IsSafeBlock ubOddM ubProtK ε δ p
              (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ))) (fun u ↦ ξ (e u))}ᶜ := rfl
        rw [hcomp, probReal_compl_eq_one_sub hm, pollutedMeasure_real_isSafeBlock_comp_equiv]
        linarith [hsafe (macroGridPt z₀ v.1 v.2 + ((dx : ℤ), (dy : ℤ)))]
    _ = 4 * ubEta := by simp [Finset.card_range]; ring
    _ ≤ (1 / 64 : ℝ) ^ 200 := by norm_num [ubEta]

lemma one_sub_prob_macroTile_inf_le {ε δ p q : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_eps : p ≤ ε / 222) (_hq0 : 0 ≤ q) (_hpq : p + q ≤ 1)
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    1 - (pollutedMeasure p q).real
        (macroTileIndicator ubOddM ubProtK ε δ p z₀ e ⁻¹' orientedInfEvent) ≤
      (1 / 64 : ℝ) ^ 200 + 64 * (1 / 64 : ℝ) ^ 2 / (1 - 16 * (1 / 64 : ℝ)) := by
  have hb := blockHeight_vertProtHeight_bounds hε hp hp_eps
  rw [pollutedMeasure_def]
  refine one_sub_measureReal_preimage_orientedInfEvent_le_of_infinitePi
    (fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q)
    (macroTileIndicator ubOddM ubProtK ε δ p z₀ e)
    (macroTileFootprint ubOddM ubProtK ε δ p z₀ e)
    (K := 10) (by decide) (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num : (1 / 64 : ℝ) < 1 / 16)
    (fun v ↦ measurable_blockSigma_macroTileIndicator ubOddM ubProtK ε δ p z₀ e v)
    (fun z w hzw hmod ↦
      disjoint_macroTileFootprint_modTen (by decide) (by decide) hb.2.1 z₀ e hzw hmod)
    (fun v ↦ ?_)
  rw [← pollutedMeasure_def, show 2 * 10 ^ 2 = 200 by rfl]
  exact prob_macroTileIndicator_false_le hsafe z₀ e v

/-! ### Local vs. tail contour splitting and finite footprint isolation -/

/-- Local contour failure below scale `L_loc`: either `(0, 0)` fails or an anchor contour of
half-length `k ∈ [2, L_loc)` is closed. -/
def isBadLocalContour (ω : ℕ × ℕ → Bool) (L_loc : ℕ) : Prop :=
  ω (0, 0) = false ∨
    ∃ k ∈ Finset.Ico 2 L_loc, ∃ c ∈ anchorDualContours k, ∀ z ∈ contourClosedSites c, ω z = false

/-- Tail contour failure at scale `≥ L_loc`. -/
def isBadTailContour (ω : ℕ × ℕ → Bool) (L_loc : ℕ) : Prop :=
  ∃ k ≥ L_loc, 2 ≤ k ∧ ∃ c ∈ anchorDualContours k, ∀ z ∈ contourClosedSites c, ω z = false

lemma isBadLocalContour_iff (ω : ℕ × ℕ → Bool) (L_loc : ℕ) :
    isBadLocalContour ω L_loc ↔
      ω (0, 0) = false ∨
        ∃ k ∈ Finset.Ico 2 L_loc,
          ∃ c ∈ anchorDualContours k, ∀ z ∈ contourClosedSites c, ω z = false := by rfl

lemma isBadTailContour_iff (ω : ℕ × ℕ → Bool) (L_loc : ℕ) :
    isBadTailContour ω L_loc ↔
      ∃ k ≥ L_loc, 2 ≤ k ∧
        ∃ c ∈ anchorDualContours k, ∀ z ∈ contourClosedSites c, ω z = false := by rfl

lemma orientedInfEvent_of_not_badLocal_not_badTail {ω : ℕ × ℕ → Bool} {L_loc : ℕ}
    (hloc : ¬ isBadLocalContour ω L_loc) (htail : ¬ isBadTailContour ω L_loc) :
    ω ∈ orientedInfEvent := by
  have h0 : ω (0, 0) = true := by
    cases h : ω (0, 0)
    · exact absurd (Or.inl h) hloc
    · rfl
  rw [mem_orientedInfEvent_iff]
  by_contra hnot
  obtain ⟨k, c, hk2, hc, hclosed⟩ :=
    exists_anchorDualContour_closed_of_finite_orientedWetCluster h0 (Set.not_infinite.mp hnot)
  by_cases hlt : k < L_loc
  · exact hloc (Or.inr ⟨k, Finset.mem_Ico.mpr ⟨hk2, hlt⟩, c, hc, hclosed⟩)
  · exact htail ⟨k, not_lt.mp hlt, hk2, c, hc, hclosed⟩

private lemma mem_unitChain_dist_le_local :
    ∀ (l : List (ℤ × ℤ)) {u z : ℤ × ℤ}, l.head? = some u →
      List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) l →
      z ∈ l → (z.1 - u.1).natAbs + (z.2 - u.2).natAbs ≤ l.length
  | [], _, _, hhd, _, _ => by simp at hhd
  | a :: xs, u, z, hhd, hc, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases List.mem_cons.mp hz with rfl | hmem
    · simp
    · cases xs with
      | nil => simp at hmem
      | cons b ys =>
        rw [List.isChain_cons_cons] at hc
        have ih := mem_unitChain_dist_le_local (b :: ys) rfl hc.2 hmem
        simp only [List.length_cons] at ih ⊢
        omega

private lemma finite_anchorDualContours_local (k : ℕ) : (anchorDualContours k).Finite := by
  classical
  let R : ℕ := 2 * k + 2
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hsub : anchorDualContours k ⊆
      Set.range (fun f : Fin (2 * k + 1) → box ↦ List.ofFn fun i ↦ (f i).1) := by
    intro c hc
    obtain ⟨hlen, hhd, _, _, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
    have hmem_box : ∀ z ∈ c, z ∈ box := fun z hz ↦ by
      have hdist := mem_unitChain_dist_le_local c hhd hchain hz
      rw [hlen] at hdist
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      omega
    refine ⟨fun i ↦ ⟨c[i.cast hlen.symm], hmem_box _ (List.getElem_mem _)⟩, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_ofFn]
    rfl
  exact (Set.finite_range _).subset hsub

private lemma contourClosedSites_coord_le {k : ℕ} {c : List (ℤ × ℤ)}
    (hc : c ∈ anchorDualContours k) {z : ℕ × ℕ} (hz : z ∈ contourClosedSites c) :
    z.1 ≤ 2 * k + 1 ∧ z.2 ≤ 2 * k + 2 := by
  obtain ⟨hlen, hhd, _, _, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
  rw [contourClosedSites_def, List.mem_toFinset, List.mem_filterMap] at hz
  obtain ⟨e, he_f, hopt⟩ := hz
  obtain ⟨he_sp, he_dir⟩ := List.mem_filter.mp he_f
  dsimp only at hopt
  split_ifs at hopt with hq
  simp only [Option.some.injEq] at hopt
  have he_mem : e.1 ∈ c := by
    let rec hmem_sp : ∀ (l : List (ℤ × ℤ)) (p : (ℤ × ℤ) × (ℤ × ℤ)),
        p ∈ contourStepPairs l → p.1 ∈ l
      | [], p, hp => by
        change p ∈ ([] : List ((ℤ × ℤ) × (ℤ × ℤ))) at hp
        exact absurd hp List.not_mem_nil
      | [_], p, hp => by
        change p ∈ ([] : List ((ℤ × ℤ) × (ℤ × ℤ))) at hp
        exact absurd hp List.not_mem_nil
      | a :: b :: t, p, hp => by
        change p ∈ (a, b) :: contourStepPairs (b :: t) at hp
        rcases List.mem_cons.mp hp with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hmem_sp (b :: t) p ht)
    exact hmem_sp c e he_sp
  have hdist := mem_unitChain_dist_le_local c hhd hchain he_mem
  rw [hlen] at hdist
  have hd : e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 - 1, e.1.2) := by
    change decide (e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 - 1, e.1.2)) = true at he_dir
    exact of_decide_eq_true he_dir
  have hq_le : (dualStepRightCell e).1 ≤ e.1.1 ∧ (dualStepRightCell e).2 ≤ e.1.2 := by
    change (if e.2 = (e.1.1, e.1.2 + 1) then e.1 else (e.1.1 - 1, e.1.2)).1 ≤ e.1.1 ∧
      (if e.2 = (e.1.1, e.1.2 + 1) then e.1 else (e.1.1 - 1, e.1.2)).2 ≤ e.1.2
    rcases hd with hup | hleft
    · simp [hup]
    · have hne : e.2 ≠ (e.1.1, e.1.2 + 1) := by rw [hleft]; simp [Prod.ext_iff]
      simp [hne]
  rw [← hopt]
  omega

/-- Local lattice bounding box containing `macroTileFootprint` for all macro-vertices in any
contour of half-length `< L_loc`. -/
noncomputable def localMacroBox (ε δ p : ℝ) (z₀ : ℤ × ℤ) (L_loc : ℕ) : Finset (ℤ × ℤ) :=
  rectFinset ((blockWidth δ p : ℤ) * z₀.1)
    ((blockHeight ubOddM ε p : ℤ) * z₀.2 - 3 * (blockHeight ubOddM ε p : ℤ))
    ((6 * L_loc + 10) * blockWidth δ p) ((6 * L_loc + 6) * blockHeight ubOddM ε p)

lemma localMacroBox_def (ε δ p : ℝ) (z₀ : ℤ × ℤ) (L_loc : ℕ) :
    localMacroBox ε δ p z₀ L_loc =
      rectFinset ((blockWidth δ p : ℤ) * z₀.1)
        ((blockHeight ubOddM ε p : ℤ) * z₀.2 - 3 * (blockHeight ubOddM ε p : ℤ))
        ((6 * L_loc + 10) * blockWidth δ p) ((6 * L_loc + 6) * blockHeight ubOddM ε p) := by rfl

lemma macroTileFootprint_subset_localMacroBox {ε δ p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_eps : p ≤ ε / 222) (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    {L_loc : ℕ} {q : ℕ × ℕ} (hq1 : q.1 ≤ 2 * L_loc) (hq2 : q.2 ≤ 2 * L_loc) :
    macroTileFootprint ubOddM ubProtK ε δ p z₀ e q ⊆
      ((localMacroBox ε δ p z₀ L_loc).image e : Set (ℤ × ℤ)) := by
  have hb := blockHeight_vertProtHeight_bounds hε hp hp_eps
  set M := blockWidth δ p
  set N := blockHeight ubOddM ε p
  set H := max N (vertProtHeight ubProtK ε p)
  have hH_le : H ≤ 4 * N := hb.2.1
  have hW_le : max M (horizProtWidth ubProtK δ p) = 7 * M := by
    rw [horizProtWidth_def, ubProtK]
    exact max_eq_right (Nat.le_mul_of_pos_left M (by decide))
  intro u hu
  simp only [macroTileFootprint, Set.mem_iUnion, Finset.mem_range, Finset.mem_coe,
    Finset.mem_image] at hu
  rcases hu with ⟨dx, hdx, dy, hdy, v, hv, rfl⟩
  rw [safeBlockFootprint_def, hW_le, ← Nat.cast_max, mem_rectFinset_iff] at hv
  simp only [Finset.mem_coe, Finset.mem_image]
  refine ⟨v, ?_, rfl⟩
  rw [localMacroBox, mem_rectFinset_iff]
  rw [macroGridPt_def] at hv
  simp only [Prod.fst_add, Prod.snd_add] at hv
  change _ at hv
  dsimp only [M, N, H] at hH_le hv
  have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
  have hN0 : (0 : ℤ) ≤ blockHeight ubOddM ε p := Nat.cast_nonneg _
  have hH_cast : (max (blockHeight ubOddM ε p) (vertProtHeight ubProtK ε p) : ℤ) ≤
      4 * (blockHeight ubOddM ε p : ℤ) := by exact_mod_cast hH_le
  have hm_x1 : (blockWidth δ p : ℤ) * z₀.1 ≤
      (blockWidth δ p : ℤ) * (z₀.1 + 2 * (q.1 : ℤ) + (q.2 : ℤ) + (dx : ℤ)) :=
    mul_le_mul_of_nonneg_left (by omega) hM0
  have hm_x2 : (blockWidth δ p : ℤ) * (z₀.1 + 2 * (q.1 : ℤ) + (q.2 : ℤ) + (dx : ℤ)) +
        ((7 * blockWidth δ p : ℕ) : ℤ) ≤
      (blockWidth δ p : ℤ) * z₀.1 + (((6 * L_loc + 10) * blockWidth δ p : ℕ) : ℤ) := by
    have hmul : (blockWidth δ p : ℤ) * (2 * (q.1 : ℤ) + (q.2 : ℤ) + (dx : ℤ) + 7) ≤
        (blockWidth δ p : ℤ) * (6 * (L_loc : ℤ) + 10) :=
      mul_le_mul_of_nonneg_left (by omega) hM0
    push_cast at hmul ⊢
    linarith
  have hm_y1 : (blockHeight ubOddM ε p : ℤ) * z₀.2 ≤
      (blockHeight ubOddM ε p : ℤ) * (z₀.2 + (q.1 : ℤ) + 2 * (q.2 : ℤ) + (dy : ℤ)) :=
    mul_le_mul_of_nonneg_left (by omega) hN0
  have hm_y2 : (blockHeight ubOddM ε p : ℤ) * (z₀.2 + (q.1 : ℤ) + 2 * (q.2 : ℤ) + (dy : ℤ)) +
        (blockHeight ubOddM ε p : ℤ) ≤
      (blockHeight ubOddM ε p : ℤ) * z₀.2 - 3 * (blockHeight ubOddM ε p : ℤ) +
        (((6 * L_loc + 6) * blockHeight ubOddM ε p : ℕ) : ℤ) := by
    have hmul : (blockHeight ubOddM ε p : ℤ) * ((q.1 : ℤ) + 2 * (q.2 : ℤ) + (dy : ℤ) + 4) ≤
        (blockHeight ubOddM ε p : ℤ) * (6 * (L_loc : ℤ) + 6) :=
      mul_le_mul_of_nonneg_left (by omega) hN0
    push_cast at hmul ⊢
    linarith
  refine ⟨⟨by linarith [hv.1.1, hm_x1], by linarith [hv.1.2, hm_x2]⟩,
    ⟨by linarith [hv.2.1, hm_y1, hH_cast], by linarith [hv.2.2, hm_y2]⟩⟩

lemma measurableSet_blockSigma_isBadLocalContour {ε δ p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_eps : p ≤ ε / 222) (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (L_loc : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        (((localMacroBox ε δ p z₀ L_loc).image e : Finset _) : Set (ℤ × ℤ))]
      {ξ | isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ) L_loc} := by
  let S : Set (ℤ × ℤ) := ((localMacroBox ε δ p z₀ L_loc).image e : Set (ℤ × ℤ))
  have hsite : ∀ {q : ℕ × ℕ}, q.1 ≤ 2 * L_loc → q.2 ≤ 2 * L_loc →
      MeasurableSet[TauCeti.Probability.blockSigma
          (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) S]
        {ξ | macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ q = false} := by
    intro q hq1 hq2
    have hm := (measurableSet_singleton false).preimage
      (measurable_blockSigma_macroTileIndicator ubOddM ubProtK ε δ p z₀ e q)
    exact TauCeti.Probability.blockSigma_mono
      (macroTileFootprint_subset_localMacroBox hε hp hp_eps z₀ e hq1 hq2) _ hm
  have heq :
      {ξ : (ℤ × ℤ) → SiteState |
        isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ) L_loc} =
      {ξ | macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ (0, 0) = false} ∪
        ⋃ k ∈ Finset.Ico 2 L_loc, ⋃ c ∈ (finite_anchorDualContours_local k).toFinset,
          ⋂ q ∈ contourClosedSites c,
            {ξ | macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ q = false} := by
    ext ξ
    simp only [isBadLocalContour, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      Set.mem_iInter, exists_prop, Set.Finite.mem_toFinset]
  rw [heq]
  refine (hsite (Nat.zero_le _) (Nat.zero_le _)).union ?_
  refine Finset.measurableSet_biUnion _ fun k hk ↦
    Finset.measurableSet_biUnion _ fun c hc ↦ Finset.measurableSet_biInter _ fun q hq ↦ ?_
  have hc' : c ∈ anchorDualContours k := (Set.Finite.mem_toFinset _).mp hc
  have hk_lt : k < L_loc := (Finset.mem_Ico.mp hk).2
  have hcoord := contourClosedSites_coord_le hc' hq
  exact hsite (by omega) (by omega)

private lemma prob_contourRow_le {ε δ p q : ℝ} (hε : 0 < ε) (hp : 0 < p) (hp_eps : p ≤ ε / 222)
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (k : ℕ) (hk : 2 ≤ k) :
    (pollutedMeasure p q).real
        (⋃ c ∈ (finite_anchorDualContours_local k).toFinset,
          {ξ | ∀ z ∈ contourClosedSites c,
            macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ z = false}) ≤
      (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
  have hb := blockHeight_vertProtHeight_bounds hε hp hp_eps
  let F := (finite_anchorDualContours_local k).toFinset
  let X := macroTileIndicator ubOddM ubProtK ε δ p z₀ e
  let closedEv (S : Finset (ℕ × ℕ)) : Set ((ℤ × ℤ) → SiteState) := {ξ | ∀ z ∈ S, X ξ z = false}
  have hsite : ∀ v : ℕ × ℕ, (pollutedMeasure p q).real {ξ | X ξ v = false} ≤ (1 / 64 : ℝ) ^ 200 :=
    fun v ↦ prob_macroTileIndicator_false_le hsafe z₀ e v
  have hsingle : ∀ c ∈ F, (pollutedMeasure p q).real (closedEv (contourClosedSites c)) ≤
      (1 / 64 : ℝ) ^ k := by
    intro c hcF
    obtain ⟨col, _, hcard_col⟩ := exists_le_mul_card_gridModClass (K := 10) (by decide)
      (contourClosedSites c)
    let T := gridModClass 10 col (contourClosedSites c)
    have hsub : closedEv (contourClosedSites c) ⊆ closedEv T :=
      fun ξ hξ z hz ↦ hξ z (gridModClass_subset 10 col (contourClosedSites c) hz)
    have hmono : (pollutedMeasure p q).real (closedEv (contourClosedSites c)) ≤
        (pollutedMeasure p q).real (closedEv T) :=
      measureReal_mono hsub (measure_ne_top _ _)
    have hdisj : (T : Set (ℕ × ℕ)).Pairwise
        (Function.onFun Disjoint (macroTileFootprint ubOddM ubProtK ε δ p z₀ e)) :=
      fun z hz w hw hzw ↦ disjoint_macroTileFootprint_modTen (by decide) (by decide) hb.2.1 z₀ e
        hzw ((mem_gridModClass_iff.mp hz).2.trans (mem_gridModClass_iff.mp hw).2.symm)
    have hE : ∀ z ∈ T,
        MeasurableSet[TauCeti.Probability.blockSigma
          (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
          (macroTileFootprint ubOddM ubProtK ε δ p z₀ e z)] {ξ | X ξ z = false} :=
      fun z _ ↦ (measurableSet_singleton false).preimage
        (measurable_blockSigma_macroTileIndicator ubOddM ubProtK ε δ p z₀ e z)
    have hinter : closedEv T = ⋂ z ∈ T, {ξ | X ξ z = false} := by ext; simp [closedEv]
    have hprod : (pollutedMeasure p q).real (closedEv T) =
        ∏ z ∈ T, (pollutedMeasure p q).real {ξ | X ξ z = false} := by
      rw [hinter, pollutedMeasure_def]
      exact infinitePi_measureReal_biInter_eq_prod _ hdisj hE
    have hprod_le : ∏ z ∈ T, (pollutedMeasure p q).real {ξ | X ξ z = false} ≤
        ((1 / 64 : ℝ) ^ 200) ^ T.card := by
      calc ∏ z ∈ T, (pollutedMeasure p q).real {ξ | X ξ z = false}
          ≤ ∏ _z ∈ T, (1 / 64 : ℝ) ^ 200 := by
            gcongr with z _
            exact hsite z
        _ = ((1 / 64 : ℝ) ^ 200) ^ T.card := by simp
    have hexp : k ≤ 200 * T.card := calc
      k ≤ 2 * (contourClosedSites c).card :=
        le_two_mul_card_contourClosedSites ((Set.Finite.mem_toFinset _).mp hcF)
      _ ≤ 2 * (10 ^ 2 * T.card) := Nat.mul_le_mul_left 2 hcard_col
      _ = 200 * T.card := by ring
    have hpow : (1 / 64 : ℝ) ^ (200 * T.card) ≤ (1 / 64 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    rw [← pow_mul] at hprod_le
    exact hmono.trans ((hprod.trans_le hprod_le).trans hpow)
  calc (pollutedMeasure p q).real
        (⋃ c ∈ F, closedEv (contourClosedSites c))
      ≤ ∑ c ∈ F, (pollutedMeasure p q).real (closedEv (contourClosedSites c)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ F, (1 / 64 : ℝ) ^ k := Finset.sum_le_sum hsingle
    _ = (F.card : ℝ) * (1 / 64 : ℝ) ^ k := by simp
    _ ≤ ((4 ^ (2 * k - 1) : ℕ) : ℝ) * (1 / 64 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : F.card ≤ 4 ^ (2 * k - 1) :=
          Set.ncard_coe_finset F ▸ (Set.Finite.coe_toFinset _).symm ▸ ncard_anchorDualContours_le k
        exact_mod_cast hcard
    _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        push_cast
        have h4 : (4 : ℝ) ^ (2 * k - 1) = (1 / 4 : ℝ) * (16 : ℝ) ^ k := by
          rw [show 16 = (4 : ℝ) ^ 2 by norm_num, ← pow_mul]
          have : 2 * k = (2 * k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        rw [h4]
        calc ((1 / 4 : ℝ) * (16 : ℝ) ^ k) * (1 / 64 : ℝ) ^ k
            = (1 / 4 : ℝ) * ((16 * (1 / 64 : ℝ)) ^ k) := by rw [mul_assoc, ← mul_pow]
          _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by norm_num

lemma prob_isBadLocalContour_le {ε δ p q : ℝ} (hε : 0 < ε) (hp : 0 < p) (hp_eps : p ≤ ε / 222)
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (L_loc : ℕ) :
    (pollutedMeasure p q).real
        {ξ | isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ) L_loc} ≤
      1 / 16 := by
  let X := macroTileIndicator ubOddM ubProtK ε δ p z₀ e
  have hcov : {ξ | isBadLocalContour (X ξ) L_loc} ⊆
      {ξ | X ξ (0, 0) = false} ∪
        ⋃ k ∈ Finset.Ico 2 L_loc, ⋃ c ∈ (finite_anchorDualContours_local k).toFinset,
          {ξ | ∀ z ∈ contourClosedSites c, X ξ z = false} := by
    intro ξ hξ
    rcases hξ with h0 | ⟨k, hk, c, hc, hcl⟩
    · exact Or.inl h0
    · exact Or.inr (Set.mem_biUnion hk (Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr hc) hcl))
  have h0_le : (pollutedMeasure p q).real {ξ | X ξ (0, 0) = false} ≤ (1 / 64 : ℝ) ^ 200 :=
    prob_macroTileIndicator_false_le hsafe z₀ e (0, 0)
  have hsum_le : ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 1 / 48 := by
    have hgeom : ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) ^ k ≤ 1 / 12 := by
      have htsum : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 2) = 1 / 12 := by
        calc ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 2)
            = (1 / 4 : ℝ) ^ 2 * ∑' m : ℕ, (1 / 4 : ℝ) ^ m := by
              rw [← tsum_mul_left]; congr 1 with m; ring
          _ = (1 / 4 : ℝ) ^ 2 * (1 - 1 / 4)⁻¹ := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = 1 / 12 := by norm_num
      have hsub_sum : ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) ^ k ≤
          ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 2) := by
        have hmap : ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) ^ k =
            ∑ m ∈ Finset.range (L_loc - 2), (1 / 4 : ℝ) ^ (m + 2) := by
          refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨m + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1]
        rw [hmap]
        exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
          ((summable_nat_add_iff 2).mpr
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
      exact hsub_sum.trans_eq htsum
    calc ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k
        = (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * (1 / 12) := by gcongr
      _ = 1 / 48 := by norm_num
  have h164 : (1 / 64 : ℝ) ^ 200 ≤ 1 / 64 := by norm_num
  calc (pollutedMeasure p q).real {ξ | isBadLocalContour (X ξ) L_loc}
      ≤ (pollutedMeasure p q).real
          ({ξ | X ξ (0, 0) = false} ∪
            ⋃ k ∈ Finset.Ico 2 L_loc, ⋃ c ∈ (finite_anchorDualContours_local k).toFinset,
              {ξ | ∀ z ∈ contourClosedSites c, X ξ z = false}) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ (pollutedMeasure p q).real {ξ | X ξ (0, 0) = false} +
          (pollutedMeasure p q).real
            (⋃ k ∈ Finset.Ico 2 L_loc, ⋃ c ∈ (finite_anchorDualContours_local k).toFinset,
              {ξ | ∀ z ∈ contourClosedSites c, X ξ z = false}) :=
        measureReal_union_le _ _
    _ ≤ (1 / 64 : ℝ) ^ 200 +
          ∑ k ∈ Finset.Ico 2 L_loc,
            (pollutedMeasure p q).real
              (⋃ c ∈ (finite_anchorDualContours_local k).toFinset,
                {ξ | ∀ z ∈ contourClosedSites c, X ξ z = false}) :=
        add_le_add h0_le (measureReal_biUnion_finset_le _ _)
    _ ≤ (1 / 64 : ℝ) ^ 200 + ∑ k ∈ Finset.Ico 2 L_loc, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k :=
        add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦
          prob_contourRow_le hε hp hp_eps hsafe z₀ e k (Finset.mem_Ico.mp hk).1)
    _ ≤ 1 / 64 + 1 / 48 := add_le_add h164 hsum_le
    _ ≤ 1 / 16 := by norm_num

lemma prob_isBadTailContour_le {ε δ p q : ℝ} (hε : 0 < ε) (hp : 0 < p) (hp_eps : p ≤ ε / 222)
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (z₀ : ℤ × ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) {L_loc : ℕ} (hL : 2 ≤ L_loc) :
    (pollutedMeasure p q).real
        {ξ | isBadTailContour (macroTileIndicator ubOddM ubProtK ε δ p z₀ e ξ) L_loc} ≤
      (1 / 4 : ℝ) ^ L_loc := by
  let X := macroTileIndicator ubOddM ubProtK ε δ p z₀ e
  let rowEv (m : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
    ⋃ c ∈ (finite_anchorDualContours_local (L_loc + m)).toFinset,
      {ξ | ∀ z ∈ contourClosedSites c, X ξ z = false}
  have hcov : {ξ | isBadTailContour (X ξ) L_loc} ⊆ ⋃ m : ℕ, rowEv m := by
    intro ξ ⟨k, hkL, _, c, hc, hcl⟩
    refine Set.mem_iUnion.mpr ⟨k - L_loc, Set.mem_biUnion (x := c) ?_ ?_⟩
    · rw [Nat.add_sub_cancel' hkL]
      exact (Set.Finite.mem_toFinset _).mpr hc
    · simpa [Nat.add_sub_cancel' hkL] using hcl
  have hm_prob : ∀ m : ℕ,
      pollutedMeasure p q (rowEv m) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (L_loc + m)) := by
    intro m
    have hr := prob_contourRow_le hε hp hp_eps hsafe z₀ e (L_loc + m) (by omega)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hr
  have hnn : ∀ m : ℕ, 0 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (L_loc + m) := fun _ ↦ by positivity
  have hsumm : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (L_loc + m)) := by
    have : (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (L_loc + m)) =
        fun m ↦ ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ L_loc) * (1 / 4 : ℝ) ^ m := by
      ext m; rw [pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hmeas : pollutedMeasure p q {ξ | isBadTailContour (X ξ) L_loc} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ L_loc) := by
    have htsum_eq : ∑' m : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (L_loc + m) =
        (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ L_loc := by
      calc ∑' m : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (L_loc + m)
          = ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ L_loc) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m := by
            rw [← tsum_mul_left]; congr 1 with m; rw [pow_add]; ring
        _ = ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ L_loc) * (1 - 1 / 4)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ L_loc := by ring
    rw [← htsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    exact (measure_mono hcov).trans ((measure_iUnion_le rowEv).trans (tsum_le_tsum hm_prob))
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas).trans
    ((ENNReal.toReal_ofReal (by positivity)).le.trans (by
      have : 0 ≤ (1 / 4 : ℝ) ^ L_loc := by positivity
      linarith))

/-! ### Path-lifting from macro-percolation to `IsBlockingWallSeg` -/

private noncomputable def liftedStepVec (q : ℕ → ℕ × ℕ) (L_end : ℕ) (i : ℤ) : ℤ × ℤ :=
  if i < 0 then
    if i % 2 = 0 then (0, 1) else (1, 0)
  else if i < (3 * L_end : ℤ) then
    let t : ℕ := i.toNat / 3
    let rem : ℕ := i.toNat % 3
    if q (t + 1) = (q t + (1, 0)) then
      match rem with | 0 => (1, 0) | 1 => (0, 1) | _ => (1, 0)
    else
      match rem with | 0 => (0, 1) | 1 => (1, 0) | _ => (0, 1)
  else
    if (i - (3 * L_end : ℤ)) % 2 = 0 then (0, 1) else (1, 0)

private lemma liftedStepVec_eq_or (q : ℕ → ℕ × ℕ) (L_end : ℕ) (i : ℤ) :
    liftedStepVec q L_end i = (1, 0) ∨ liftedStepVec q L_end i = (0, 1) := by
  by_cases h1 : i < 0
  · by_cases h2 : i % 2 = 0 <;> simp [liftedStepVec, h1, h2]
  · by_cases h2 : i < (3 * L_end : ℤ)
    · rcases show i.toNat % 3 = 0 ∨ i.toNat % 3 = 1 ∨ i.toNat % 3 = 2 by omega with h | h | h <;>
        by_cases hq : q (i.toNat / 3 + 1) = q (i.toNat / 3) + (1, 0) <;>
        simp [liftedStepVec, h1, h2, h, hq]
    · by_cases h3 : (i - (3 * L_end : ℤ)) % 2 = 0 <;> simp [liftedStepVec, h1, h2, h3]

private lemma liftedStepVec_neg_one (q : ℕ → ℕ × ℕ) (L_end : ℕ) :
    liftedStepVec q L_end (-1) = (1, 0) := by
  norm_num [liftedStepVec]

private lemma liftedStepVec_three_step {q : ℕ → ℕ × ℕ} {L_end : ℕ} {t : ℕ} (ht : t < L_end)
    (hstep : OrientedQuadStep (q t) (q (t + 1))) :
    liftedStepVec q L_end (3 * t) + liftedStepVec q L_end (3 * t + 1) +
        liftedStepVec q L_end (3 * t + 2) =
      (if q (t + 1) = q t + (1, 0) then ((2 : ℤ), (1 : ℤ)) else ((1 : ℤ), (2 : ℤ))) ∧
    liftedStepVec q L_end (3 * t) ≠ liftedStepVec q L_end (3 * t + 1) ∧
    liftedStepVec q L_end (3 * t + 1) ≠ liftedStepVec q L_end (3 * t + 2) := by
  have h1 : ¬ ((3 * (t : ℤ) : ℤ) < 0) ∧ (3 * (t : ℤ) : ℤ) < (3 * L_end : ℤ) := by omega
  have h2 : ¬ ((3 * (t : ℤ) + 1 : ℤ) < 0) ∧ (3 * (t : ℤ) + 1 : ℤ) < (3 * L_end : ℤ) := by omega
  have h3 : ¬ ((3 * (t : ℤ) + 2 : ℤ) < 0) ∧ (3 * (t : ℤ) + 2 : ℤ) < (3 * L_end : ℤ) := by omega
  have hn0 : (3 * (t : ℤ)).toNat = 3 * t := by omega
  have hn1 : (3 * (t : ℤ) + 1).toNat = 3 * t + 1 := by omega
  have hn2 : (3 * (t : ℤ) + 2).toNat = 3 * t + 2 := by omega
  have hd0 : (3 * t) / 3 = t ∧ (3 * t) % 3 = 0 := ⟨by omega, by omega⟩
  have hd1 : (3 * t + 1) / 3 = t ∧ (3 * t + 1) % 3 = 1 := ⟨by omega, by omega⟩
  have hd2 : (3 * t + 2) / 3 = t ∧ (3 * t + 2) % 3 = 2 := ⟨by omega, by omega⟩
  rw [orientedQuadStep_iff] at hstep
  rcases hstep with hE | hN
  · have hqt : q (t + 1) = q t + (1, 0) := by rw [hE]; rfl
    simp only [liftedStepVec, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hn0, hn1, hn2,
      hd0.1, hd0.2, hd1.1, hd1.2, hd2.1, hd2.2, hqt, ↓reduceIte]
    exact ⟨rfl, by decide, by decide⟩
  · have hqt : q (t + 1) ≠ q t + (1, 0) := by rw [hN]; simp [Prod.ext_iff]
    simp only [liftedStepVec, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hn0, hn1, hn2,
      hd0.1, hd0.2, hd1.1, hd1.2, hd2.1, hd2.2, hqt, ↓reduceIte]
    exact ⟨rfl, by decide, by decide⟩

private noncomputable def liftedPathPos (q : ℕ → ℕ × ℕ) (L_end : ℕ) (z₀ : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z₀
  | n + 1 => liftedPathPos q L_end z₀ n + liftedStepVec q L_end n

private noncomputable def liftedPathNeg (q : ℕ → ℕ × ℕ) (L_end : ℕ) (z₀ : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z₀
  | n + 1 => liftedPathNeg q L_end z₀ n - liftedStepVec q L_end (-((n + 1 : ℕ) : ℤ))

private noncomputable def liftedMacroPath (q : ℕ → ℕ × ℕ) (L_end : ℕ) (z₀ : ℤ × ℤ) : ℤ → ℤ × ℤ
  | Int.ofNat n => liftedPathPos q L_end z₀ n
  | Int.negSucc n => liftedPathNeg q L_end z₀ (n + 1)

private lemma liftedMacroPath_step (q : ℕ → ℕ × ℕ) (L_end : ℕ) (z₀ : ℤ × ℤ) (i : ℤ) :
    liftedMacroPath q L_end z₀ (i + 1) - liftedMacroPath q L_end z₀ i =
      liftedStepVec q L_end i := by
  cases i with
  | ofNat n =>
    change liftedPathPos q L_end z₀ (n + 1) - liftedPathPos q L_end z₀ n =
      liftedStepVec q L_end n
    simp [liftedPathPos]
  | negSucc n =>
    cases n with
    | zero =>
      change liftedPathPos q L_end z₀ 0 - liftedPathNeg q L_end z₀ 1 =
        liftedStepVec q L_end (-1)
      simp [liftedPathPos, liftedPathNeg]
    | succ n =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      change liftedPathNeg q L_end z₀ (n + 1) - liftedPathNeg q L_end z₀ (n + 2) =
        liftedStepVec q L_end (-((n + 2 : ℕ) : ℤ))
      have hsub : liftedPathNeg q L_end z₀ (n + 2) =
          liftedPathNeg q L_end z₀ (n + 1) - liftedStepVec q L_end (-((n + 2 : ℕ) : ℤ)) := rfl
      rw [hsub, sub_sub_cancel]

private lemma liftedMacroPath_isValid {q : ℕ → ℕ × ℕ} {L_end : ℕ} (hL : 1 ≤ L_end)
    (hq : ∀ t < L_end, OrientedQuadStep (q t) (q (t + 1))) (z₀ : ℤ × ℤ) :
    IsValidBlockPath (liftedMacroPath q L_end z₀) := by
  rw [isValidBlockPath_def]
  refine ⟨fun i ↦ by rw [liftedMacroPath_step]; exact liftedStepVec_eq_or q L_end i, fun i ↦ ?_⟩
  have s0 := liftedMacroPath_step q L_end z₀ i
  have s1 := liftedMacroPath_step q L_end z₀ (i + 1)
  have s2 := liftedMacroPath_step q L_end z₀ (i + 2)
  rw [show i + 1 + 1 = i + 2 by omega] at s1
  rw [show i + 2 + 1 = i + 3 by omega] at s2
  rw [s0, s1, s2]
  by_cases hi_neg : i + 2 < 0
  · have hm : i % 2 ≠ (i + 1) % 2 := by omega
    have h1 : liftedStepVec q L_end i ≠ liftedStepVec q L_end (i + 1) := by
      simp only [liftedStepVec, show i < 0 by omega, show i + 1 < 0 by omega, ↓reduceIte]
      split_ifs <;> simp_all
    exact fun ⟨heq, _⟩ ↦ h1 heq
  · by_cases hi_ge : (3 * L_end : ℤ) ≤ i
    · have h1 : liftedStepVec q L_end i ≠ liftedStepVec q L_end (i + 1) := by
        simp only [liftedStepVec, show ¬ i < 0 by omega, show ¬ i < (3 * L_end : ℤ) by omega,
          show ¬ i + 1 < 0 by omega, show ¬ i + 1 < (3 * L_end : ℤ) by omega, ↓reduceIte]
        split_ifs <;> simp_all <;> omega
      exact fun ⟨heq, _⟩ ↦ h1 heq
    · have hi_rng : -2 ≤ i ∧ i < 3 * (L_end : ℤ) := ⟨by omega, by omega⟩
      rcases show i = -2 ∨ i = -1 ∨ i = 3 * (L_end : ℤ) - 2 ∨ i = 3 * (L_end : ℤ) - 1 ∨
          (0 ≤ i ∧ i + 2 < 3 * (L_end : ℤ)) by omega with
        rfl | rfl | heq2 | heq1 | hmid
      · have h1 : liftedStepVec q L_end (-2) ≠ liftedStepVec q L_end (-1) := by
          norm_num [liftedStepVec]
        exact fun ⟨heq, _⟩ ↦ h1 (by simpa using heq)
      · have hs := (liftedStepVec_three_step (q := q) (L_end := L_end) (t := 0) hL (hq 0 hL)).2.1
        exact fun ⟨_, h⟩ ↦ hs (by simpa using h)
      · rw [heq2]
        have hs := (liftedStepVec_three_step (q := q) (L_end := L_end) (t := L_end - 1)
          (by omega) (hq (L_end - 1) (by omega))).2.2
        have h_eq1 : (3 * (L_end : ℤ) - 2) = 3 * ((L_end - 1 : ℕ) : ℤ) + 1 := by omega
        rw [h_eq1, show 3 * ((L_end - 1 : ℕ) : ℤ) + 1 + 1 = 3 * ((L_end - 1 : ℕ) : ℤ) + 2 by omega]
        exact fun ⟨h, _⟩ ↦ hs h
      · rw [heq1]
        have h3L : liftedStepVec q L_end (3 * (L_end : ℤ)) = (0, 1) := by
          simp [liftedStepVec]
        have h3L1 : liftedStepVec q L_end (3 * (L_end : ℤ) + 1) = (1, 0) := by
          simp only [liftedStepVec, show ¬ (3 * (L_end : ℤ) + 1 < 0) by omega,
            show ¬ (3 * (L_end : ℤ) + 1 < (3 * L_end : ℤ)) by omega, ↓reduceIte]
          norm_num
        have hne : liftedStepVec q L_end (3 * (L_end : ℤ) - 1 + 1) ≠
            liftedStepVec q L_end (3 * (L_end : ℤ) - 1 + 2) := by
          rw [show (3 * (L_end : ℤ) - 1 + 1 : ℤ) = 3 * (L_end : ℤ) by omega,
            show (3 * (L_end : ℤ) - 1 + 2 : ℤ) = 3 * (L_end : ℤ) + 1 by omega, h3L, h3L1]
          decide
        exact fun ⟨_, h⟩ ↦ hne h
      · let t := i.toNat / 3
        let rem := i.toNat % 3
        have ht : t < L_end := by omega
        have hts := liftedStepVec_three_step (q := q) (L_end := L_end) ht (hq t ht)
        rcases show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega with hr | hr | hr
        · have hi_eq : i = 3 * (t : ℤ) := by omega
          rw [hi_eq]; exact fun ⟨h, _⟩ ↦ hts.2.1 h
        · have hi_eq : i = 3 * (t : ℤ) + 1 := by omega
          rw [hi_eq]; exact fun ⟨h, _⟩ ↦ hts.2.2 h
        · have ht1 : t + 1 < L_end := by omega
          have hts1 := liftedStepVec_three_step (q := q) (L_end := L_end) ht1 (hq (t + 1) ht1)
          have hi1 : i + 1 = 3 * ((t + 1 : ℕ) : ℤ) := by omega
          have hi2 : i + 2 = 3 * ((t + 1 : ℕ) : ℤ) + 1 := by omega
          rw [hi1, hi2]; exact fun ⟨_, h⟩ ↦ hts1.2.1 h

private lemma liftedMacroPath_at_three_mul {q : ℕ → ℕ × ℕ} {L_end : ℕ} (z₀ : ℤ × ℤ)
    (hq0 : q 0 = (0, 0)) (hq : ∀ t < L_end, OrientedQuadStep (q t) (q (t + 1))) :
    ∀ t ≤ L_end, liftedMacroPath q L_end z₀ (3 * (t : ℤ)) =
      macroGridPt z₀ (q t).1 (q t).2 := by
  intro t ht
  induction t with
  | zero => simp [liftedMacroPath, liftedPathPos, macroGridPt, hq0]
  | succ t ih =>
    have hstep :=
      (liftedStepVec_three_step (q := q) (L_end := L_end) (t := t) (by omega) (hq t (by omega))).1
    have hsum : liftedMacroPath q L_end z₀ (3 * ((t + 1 : ℕ) : ℤ)) =
        liftedMacroPath q L_end z₀ (3 * (t : ℤ)) +
        (liftedStepVec q L_end (3 * (t : ℤ)) + liftedStepVec q L_end (3 * (t : ℤ) + 1) +
          liftedStepVec q L_end (3 * (t : ℤ) + 2)) := by
      have s0 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ))
      have s1 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ) + 1)
      have s2 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ) + 2)
      rw [show (3 * (t : ℤ) + 1 + 1) = 3 * (t : ℤ) + 2 by omega] at s1
      rw [show (3 * (t : ℤ) + 2 + 1) = 3 * ((t + 1 : ℕ) : ℤ) by omega] at s2
      have hfst0 := congrArg Prod.fst s0
      have hfst1 := congrArg Prod.fst s1
      have hfst2 := congrArg Prod.fst s2
      have hsnd0 := congrArg Prod.snd s0
      have hsnd1 := congrArg Prod.snd s1
      have hsnd2 := congrArg Prod.snd s2
      simp only [Prod.fst_sub, Prod.snd_sub] at hfst0 hfst1 hfst2 hsnd0 hsnd1 hsnd2
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    rw [hsum, ih (by omega), hstep]
    have hst := orientedQuadStep_iff.mp (hq t (by omega))
    rcases hst with hE | hN
    · have hqt : q (t + 1) = q t + (1, 0) := by rw [hE]; rfl
      have hif : (if q (t + 1) = q t + (1, 0) then ((2 : ℤ), (1 : ℤ)) else ((1 : ℤ), (2 : ℤ))) =
          (2, 1) := by simp [hqt]
      rw [hif, hE, macroGridPt, macroGridPt]
      ext <;> simp <;> ring
    · have hqt : q (t + 1) ≠ q t + (1, 0) := by rw [hN]; simp [Prod.ext_iff]
      have hif : (if q (t + 1) = q t + (1, 0) then ((2 : ℤ), (1 : ℤ)) else ((1 : ℤ), (2 : ℤ))) =
          (1, 2) := by simp [hqt]
      rw [hif, hN, macroGridPt, macroGridPt]
      ext <;> simp <;> ring

private lemma liftedStepVec_sum_two {q : ℕ → ℕ × ℕ} {L_end : ℕ} {t : ℕ} (ht : t < L_end)
    (hstep : OrientedQuadStep (q t) (q (t + 1))) :
    liftedStepVec q L_end (3 * (t : ℤ)) + liftedStepVec q L_end (3 * (t : ℤ) + 1) = (1, 1) := by
  have hn0 : (3 * (t : ℤ)).toNat = 3 * t := by omega
  have hn1 : (3 * (t : ℤ) + 1).toNat = 3 * t + 1 := by omega
  have hd0_1 : 3 * t / 3 = t := by omega
  have hd0_2 : 3 * t % 3 = 0 := by omega
  have hd1_1 : (3 * t + 1) / 3 = t := by omega
  have hd1_2 : (3 * t + 1) % 3 = 1 := by omega
  rcases orientedQuadStep_iff.mp hstep with hE | hN
  · have hqt : q (t + 1) = q t + (1, 0) := by rw [hE]; rfl
    have hsv0 : liftedStepVec q L_end (3 * (t : ℤ)) = (1, 0) := by
      simp only [liftedStepVec, show ¬ (3 * (t : ℤ) : ℤ) < 0 by omega,
        show (3 * (t : ℤ) : ℤ) < (3 * L_end : ℤ) by omega, hn0, hd0_1, hd0_2, hqt, ↓reduceIte]
    have hsv1 : liftedStepVec q L_end (3 * (t : ℤ) + 1) = (0, 1) := by
      simp only [liftedStepVec, show ¬ (3 * (t : ℤ) + 1 : ℤ) < 0 by omega,
        show (3 * (t : ℤ) + 1 : ℤ) < (3 * L_end : ℤ) by omega, hn1, hd1_1, hd1_2, hqt, ↓reduceIte]
    rw [hsv0, hsv1]; rfl
  · have hne : q (t + 1) ≠ q t + (1, 0) := by rw [hN]; simp [Prod.ext_iff]
    have hsv0 : liftedStepVec q L_end (3 * (t : ℤ)) = (0, 1) := by
      simp only [liftedStepVec, show ¬ (3 * (t : ℤ) : ℤ) < 0 by omega,
        show (3 * (t : ℤ) : ℤ) < (3 * L_end : ℤ) by omega, hn0, hd0_1, hd0_2, hne, ↓reduceIte]
    have hsv1 : liftedStepVec q L_end (3 * (t : ℤ) + 1) = (1, 0) := by
      simp only [liftedStepVec, show ¬ (3 * (t : ℤ) + 1 : ℤ) < 0 by omega,
        show (3 * (t : ℤ) + 1 : ℤ) < (3 * L_end : ℤ) by omega, hn1, hd1_1, hd1_2, hne, ↓reduceIte]
    rw [hsv0, hsv1]; rfl

private lemma liftedMacroPath_safe_segment {m k : ℕ} {ε δ p : ℝ} {z₀ : ℤ × ℤ}
    {ξ₀ : (ℤ × ℤ) → SiteState} {q : ℕ → ℕ × ℕ} {L_end : ℕ}
    (hq0 : q 0 = (0, 0)) (hq : ∀ t < L_end, OrientedQuadStep (q t) (q (t + 1)))
    (hsafe : ∀ t ≤ L_end, macroTileIndicator m k ε δ p z₀ (Equiv.refl _) ξ₀ (q t) = true)
    {i : ℤ} (hi0 : 0 ≤ i) (hiL : i ≤ 3 * (L_end : ℤ)) :
    IsSafeBlock m k ε δ p (liftedMacroPath q L_end z₀ i) ξ₀ := by
  have hp00 : ∀ a : ℤ × ℤ, a + (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = a := fun a ↦
    Prod.ext (add_zero _) (add_zero _)
  by_cases hi_end : i = 3 * (L_end : ℤ)
  · subst hi_end
    rw [liftedMacroPath_at_three_mul z₀ hq0 hq L_end le_rfl]
    have h0 := macroTileIndicator_eq_true_iff.mp (hsafe L_end le_rfl) 0 (by decide) 0 (by decide)
    rw [hp00] at h0
    exact h0
  · let t : ℕ := i.toNat / 3
    let rem : ℕ := i.toNat % 3
    have ht : t < L_end := by omega
    have h3t := liftedMacroPath_at_three_mul z₀ hq0 hq t ht.le
    have hs0 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ))
    have hs1 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ) + 1)
    have hn0 : (3 * (t : ℤ)).toNat = 3 * t := by omega
    have hd0_1 : 3 * t / 3 = t := by omega
    have hd0_2 : 3 * t % 3 = 0 := by omega
    have h0' := macroTileIndicator_eq_true_iff.mp (hsafe t ht.le)
    have hstep_t := orientedQuadStep_iff.mp (hq t ht)
    rcases show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega with hr | hr | hr
    · have hieq : i = 3 * (t : ℤ) := by omega
      rw [hieq, h3t]
      have h00 := h0' 0 (by decide) 0 (by decide)
      rw [hp00] at h00
      exact h00
    · have hieq : i = 3 * (t : ℤ) + 1 := by omega
      rw [hieq]
      rcases hstep_t with hE | hN
      · have hqt : q (t + 1) = q t + (1, 0) := by rw [hE]; rfl
        have hsv : liftedStepVec q L_end (3 * (t : ℤ)) = (1, 0) := by
          simp only [liftedStepVec, show ¬ (3 * (t : ℤ) : ℤ) < 0 by omega,
            show (3 * (t : ℤ) : ℤ) < (3 * L_end : ℤ) by omega, hn0, hd0_1, hd0_2, hqt, ↓reduceIte]
        have hpos : liftedMacroPath q L_end z₀ (3 * (t : ℤ) + 1) =
            macroGridPt z₀ (q t).1 (q t).2 + (1, 0) := by
          have hf := congrArg Prod.fst hs0; have hs := congrArg Prod.snd hs0
          simp only [Prod.fst_sub, Prod.snd_sub, hsv, h3t] at hf hs
          ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
        rw [hpos]
        simpa only [Nat.cast_one, Nat.cast_zero, Equiv.refl_apply] using
          h0' 1 (by decide) 0 (by decide)
      · have hne : q (t + 1) ≠ q t + (1, 0) := by rw [hN]; simp [Prod.ext_iff]
        have hsv : liftedStepVec q L_end (3 * (t : ℤ)) = (0, 1) := by
          simp only [liftedStepVec, show ¬ (3 * (t : ℤ) : ℤ) < 0 by omega,
            show (3 * (t : ℤ) : ℤ) < (3 * L_end : ℤ) by omega, hn0, hd0_1, hd0_2, hne, ↓reduceIte]
        have hpos : liftedMacroPath q L_end z₀ (3 * (t : ℤ) + 1) =
            macroGridPt z₀ (q t).1 (q t).2 + (0, 1) := by
          have hf := congrArg Prod.fst hs0; have hs := congrArg Prod.snd hs0
          simp only [Prod.fst_sub, Prod.snd_sub, hsv, h3t] at hf hs
          ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
        rw [hpos]
        simpa only [Nat.cast_zero, Nat.cast_one, Equiv.refl_apply] using
          h0' 0 (by decide) 1 (by decide)
    · have hieq : i = 3 * (t : ℤ) + 2 := by omega
      rw [hieq, show (3 * (t : ℤ) + 2 : ℤ) = 3 * (t : ℤ) + 1 + 1 by omega]
      have hsum := liftedStepVec_sum_two ht (hq t ht)
      have hpos : liftedMacroPath q L_end z₀ (3 * (t : ℤ) + 1 + 1) =
          macroGridPt z₀ (q t).1 (q t).2 + (1, 1) := by
        have hf0 := congrArg Prod.fst hs0; have hs0' := congrArg Prod.snd hs0
        have hf1 := congrArg Prod.fst hs1; have hs1' := congrArg Prod.snd hs1
        have hsf := congrArg Prod.fst hsum; have hss := congrArg Prod.snd hsum
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, h3t] at hf0 hs0' hf1 hs1' hsf hss
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      rw [hpos]
      simpa only [Nat.cast_one, Equiv.refl_apply] using h0' 1 (by decide) 1 (by decide)

private lemma liftedMacroPath_slope_bounds {q : ℕ → ℕ × ℕ} {L_end : ℕ} {z₀ : ℤ × ℤ}
    (hq0 : q 0 = (0, 0)) (hq : ∀ t < L_end, OrientedQuadStep (q t) (q (t + 1)))
    {i : ℤ} (hi0 : 0 ≤ i) (hiL : i ≤ 3 * (L_end : ℤ)) :
    2 * ((liftedMacroPath q L_end z₀ i).2 - z₀.2) ≥
        (liftedMacroPath q L_end z₀ i).1 - z₀.1 - 1 ∧
      (liftedMacroPath q L_end z₀ i).2 - z₀.2 ≤
        2 * ((liftedMacroPath q L_end z₀ i).1 - z₀.1) + 3 := by
  let t : ℕ := min (i.toNat / 3) L_end
  have ht_le : t ≤ L_end := min_le_right _ _
  have h3t := liftedMacroPath_at_three_mul z₀ hq0 hq t ht_le
  have h3_exact :
      2 * ((liftedMacroPath q L_end z₀ (3 * (t : ℤ))).2 - z₀.2) ≥
        (liftedMacroPath q L_end z₀ (3 * (t : ℤ))).1 - z₀.1 ∧
      (liftedMacroPath q L_end z₀ (3 * (t : ℤ))).2 - z₀.2 ≤
        2 * ((liftedMacroPath q L_end z₀ (3 * (t : ℤ))).1 - z₀.1) := by
    rw [h3t, macroGridPt_def]; dsimp; omega
  have hgap : (3 * (t : ℤ)) ≤ i ∧ i ≤ 3 * (t : ℤ) + 2 := by
    rcases eq_or_lt_of_le hiL with rfl | hlt
    · have : t = L_end := by dsimp [t]; omega
      rw [this]; omega
    · have : t = i.toNat / 3 := by dsimp [t]; omega
      rw [this]; omega
  have hstep1 : ∀ a : ℤ,
      0 ≤ (liftedMacroPath q L_end z₀ (a + 1)).1 - (liftedMacroPath q L_end z₀ a).1 ∧
      (liftedMacroPath q L_end z₀ (a + 1)).1 - (liftedMacroPath q L_end z₀ a).1 ≤ 1 ∧
      0 ≤ (liftedMacroPath q L_end z₀ (a + 1)).2 - (liftedMacroPath q L_end z₀ a).2 ∧
      (liftedMacroPath q L_end z₀ (a + 1)).2 - (liftedMacroPath q L_end z₀ a).2 ≤ 1 := by
    intro a
    have hs := liftedMacroPath_step q L_end z₀ a
    have hf := congrArg Prod.fst hs
    have hsn := congrArg Prod.snd hs
    simp only [Prod.fst_sub, Prod.snd_sub] at hf hsn
    rcases liftedStepVec_eq_or q L_end a with h | h <;> rw [h] at hf hsn <;> dsimp at hf hsn <;>
      omega
  have h01 := hstep1 (3 * (t : ℤ))
  rcases show i = 3 * (t : ℤ) ∨ i = 3 * (t : ℤ) + 1 ∨ i = 3 * (t : ℤ) + 2 by omega with
    hi_eq | hi_eq | hi_eq
  · rw [hi_eq]; exact ⟨by omega, by omega⟩
  · rw [hi_eq]; omega
  · rw [hi_eq]
    have ht_lt : t < L_end := by
      have : 3 * (t : ℤ) + 2 ≤ 3 * (L_end : ℤ) := hi_eq ▸ hiL
      omega
    have hs0 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ))
    have hs1 := liftedMacroPath_step q L_end z₀ (3 * (t : ℤ) + 1)
    have hsum11 := liftedStepVec_sum_two ht_lt (hq t ht_lt)
    have hdx : (liftedMacroPath q L_end z₀ (3 * (t : ℤ) + 2)).1 -
        (liftedMacroPath q L_end z₀ (3 * (t : ℤ))).1 = 1 := by
      have hf0 := congrArg Prod.fst hs0
      have hf1 := congrArg Prod.fst hs1
      have hsf := congrArg Prod.fst hsum11
      rw [show 3 * (t : ℤ) + 1 + 1 = 3 * (t : ℤ) + 2 by omega] at hf1
      simp only [Prod.fst_sub, Prod.fst_add] at hf0 hf1 hsf
      omega
    have hdy : (liftedMacroPath q L_end z₀ (3 * (t : ℤ) + 2)).2 -
        (liftedMacroPath q L_end z₀ (3 * (t : ℤ))).2 = 1 := by
      have hs0' := congrArg Prod.snd hs0
      have hs1' := congrArg Prod.snd hs1
      have hss := congrArg Prod.snd hsum11
      rw [show 3 * (t : ℤ) + 1 + 1 = 3 * (t : ℤ) + 2 by omega] at hs1'
      simp only [Prod.snd_sub, Prod.snd_add] at hs0' hs1' hss
      omega
    omega

private lemma exists_turnIndexSeq_eq_of_isTurnIndex {z : ℤ → ℤ × ℤ} (hz : IsValidBlockPath z)
    {j : ℤ} (hj_t : IsTurnIndex z j) (hj0 : turnIndexSeq z hz 0 ≤ j) :
    ∃ r : ℕ, turnIndexSeq z hz r = j := by
  have hrec : ∀ n : ℕ, ∀ r : ℕ, (j - turnIndexSeq z hz r).toNat ≤ n →
      turnIndexSeq z hz r ≤ j → ∃ r' : ℕ, turnIndexSeq z hz r' = j := by
    intro n
    induction n with
    | zero =>
      intro r hn hle
      exact ⟨r, by omega⟩
    | succ n ih =>
      intro r hn hle
      rcases eq_or_lt_of_le hle with h | hlt
      · exact ⟨r, h⟩
      · have hs := turnIndexSeq_succ_step z hz r
        have hspec := nextTurn_spec hz (turnIndexSeq z hz r)
        have hnot : ¬ j < turnIndexSeq z hz (r + 1) := fun hlt2 ↦ by
          rw [hs.1] at hlt2
          exact hspec.2.2.2 j hlt hlt2 hj_t
        have hle1 : turnIndexSeq z hz (r + 1) ≤ j := not_lt.mp hnot
        have hm := turnIndexSeq_mono hz r
        have hr1_cast : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hr1_cast] at hle1 hm
        exact ih (r + 1) (by omega) hle1
  exact hrec (j - turnIndexSeq z hz 0).toNat 0 le_rfl hj0

/-- Lift a finite oriented macro-path of level `L_end ≥ 2` in `macroTileIndicator` to an
`IsBlockingWallSeg` with explicit starting position, far-right crossing, slope lower bound, and
height upper bound. -/
theorem exists_isBlockingWallSeg_of_orientedPath {ε δ p : ℝ}
    (hHV : 3 * blockHeight ubOddM ε p ≤ vertProtHeight ubProtK ε p)
    {z₀ : ℤ × ℤ} {ξ₀ : (ℤ × ℤ) → SiteState} {L_end : ℕ} (hL : 2 ≤ L_end)
    (hpath : ∃ u ∈ orientedWetCluster (macroTileIndicator ubOddM ubProtK ε δ p z₀
      (Equiv.refl _) ξ₀), u.1 + u.2 = L_end)
    {y_init : ℤ}
    (hy_init_lo : (blockHeight ubOddM ε p : ℤ) * (z₀.2 - 2) + (ubOddM / 2 : ℕ) ≤ y_init)
    (hy_init_hi : y_init < (blockHeight ubOddM ε p : ℤ) * z₀.2 +
      (blockHeight ubOddM ε p / 2 : ℕ)) :
    ∃ (R : ℕ) (x_w y_w y_c : ℕ → ℤ),
      IsBlockingWallSeg ubOddM ξ₀ R x_w y_w y_c y_init ∧
      ((blockWidth δ p : ℤ) * z₀.1 + 18 ≤ x_w 0 ∧
        x_w 0 + 18 < (blockWidth δ p : ℤ) * (z₀.1 + 2)) ∧
      (blockHeight ubOddM ε p : ℤ) * z₀.2 + 18 ≤ y_w 0 ∧
      (blockWidth δ p : ℤ) * (z₀.1 + (L_end : ℤ) - 5) + 18 ≤ x_w R ∧
      (∀ (d : ℤ) (x : ℤ), 2 ≤ d →
        (blockWidth δ p : ℤ) * (z₀.1 + d + 1) ≤ x → x ≤ x_w R →
        (blockHeight ubOddM ε p : ℤ) * (z₀.2 + (d - 3) / 2) + 18 ≤
          loWallFn R x_w y_w y_init x) ∧
      (∀ (X_max : ℤ) (r : ℕ), r ≤ R → x_w r ≤ (blockWidth δ p : ℤ) * X_max →
        1 ≤ (blockWidth δ p : ℤ) →
        y_c r < (blockHeight ubOddM ε p : ℤ) * (z₀.2 + 2 * (X_max - z₀.1) + 4)) := by
  obtain ⟨u, hu_mem, hu_sum⟩ := hpath
  rw [mem_orientedWetCluster_iff, hasOpenOrientedPath_iff_exists_chain] at hu_mem
  obtain ⟨l, h0_true, hl_true, hl_chain, hl_last⟩ := hu_mem
  let L_list := (0, 0) :: l
  have hl_len_eq : ∀ (a : ℕ × ℕ) (xs : List (ℕ × ℕ)),
      List.IsChain OrientedQuadStep (a :: xs) →
      ((a :: xs).getLast (List.cons_ne_nil a xs)).1 +
        ((a :: xs).getLast (List.cons_ne_nil a xs)).2 =
      a.1 + a.2 + xs.length := by
    intro a xs hc
    induction xs generalizing a with
    | nil => simp
    | cons b ys ih =>
      rw [List.isChain_cons_cons] at hc
      have hget : (a :: b :: ys).getLast (List.cons_ne_nil a (b :: ys)) =
          (b :: ys).getLast (List.cons_ne_nil b ys) := rfl
      rw [hget, ih b hc.2, hc.1.add_eq]
      simp [List.length_cons]; omega
  have hl_len : l.length = L_end := by
    have := hl_len_eq (0, 0) l hl_chain
    rw [hl_last] at this
    omega
  let q : ℕ → ℕ × ℕ := fun t ↦ if ht : t ≤ L_end then L_list[t]'(by simp [L_list, hl_len]; omega)
    else u + (t - L_end, 0)
  have hq0 : q 0 = (0, 0) := by simp [q, L_list]
  have hq_end : q L_end = u := by
    simp only [q, le_rfl, ↓reduceDIte]
    have : L_list[L_end]'(by simp [L_list, hl_len]) = L_list.getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_eq_getElem]; congr 1; simp [L_list, hl_len]
    rw [this]; exact hl_last
  have hq_step : ∀ t < L_end, OrientedQuadStep (q t) (q (t + 1)) := by
    intro t ht
    simp only [q, ht.le, show t + 1 ≤ L_end by omega, ↓reduceDIte]
    exact (List.isChain_iff_getElem.mp hl_chain) t (by simp [hl_len]; omega)
  have hq_safe : ∀ t ≤ L_end,
      macroTileIndicator ubOddM ubProtK ε δ p z₀ (Equiv.refl _) ξ₀ (q t) = true := by
    intro t ht
    simp only [q, ht, ↓reduceDIte]
    have hmem : L_list[t]'(by simp [L_list, hl_len]; omega) ∈ L_list := List.getElem_mem _
    rcases List.mem_cons.mp hmem with heq | hml
    · rw [heq]; exact h0_true
    · exact hl_true _ hml
  let z := liftedMacroPath q L_end z₀
  have hz : IsValidBlockPath z := liftedMacroPath_isValid (by omega) hq_step z₀
  have ht0_rng : 0 ≤ turnIndexSeq z hz 0 ∧ turnIndexSeq z hz 0 ≤ 1 := by
    rw [turnIndexSeq_zero_eq_nextTurn]
    have hs_neg : z 0 - z (-1) = (1, 0) := by
      have hz0 : z 0 = z (-1 + 1) := by congr 1
      rw [hz0, liftedMacroPath_step, liftedStepVec_neg_one]
    have hspec := nextTurn_spec hz (-1)
    by_cases h0 : IsTurnIndex z 0
    · have : nextTurn z hz (-1) ≤ 0 := by
        by_contra hlt; exact hspec.2.2.2 0 (by omega) (not_le.mp hlt) h0
      omega
    · have hz_step0 := (isValidBlockPath_def z).mp hz |>.1 0
      have hs0 : z 1 - z 0 = (1, 0) := by
        rcases hz_step0 with h | h
        · exact h
        · exact absurd ((isTurnIndex_def z 0).mpr ⟨hs_neg, by simpa using h⟩) h0
      have hs1 : z 2 - z 1 = (0, 1) := by
        have hstep0 : liftedStepVec q L_end 0 = (1, 0) := by
          have hs' := liftedMacroPath_step q L_end z₀ 0
          change z (0 + 1) - z 0 = liftedStepVec q L_end 0 at hs'
          rw [show (0 : ℤ) + 1 = 1 by rfl] at hs'
          exact hs'.symm.trans hs0
        have htr := (liftedStepVec_three_step (q := q) (L_end := L_end) (t := 0) (by omega)
          (hq_step 0 (by omega))).2.1
        simp only [Nat.cast_zero, mul_zero, zero_add] at htr
        have hstep1 : liftedStepVec q L_end 1 = (0, 1) := by
          rcases liftedStepVec_eq_or q L_end 1 with h1 | h1
          · exact absurd (hstep0.trans h1.symm) htr
          · exact h1
        have h2 : z 2 - z 1 = liftedStepVec q L_end 1 := by
          simpa [show (2 : ℤ) = 1 + 1 by rfl] using liftedMacroPath_step q L_end z₀ 1
        exact h2.trans hstep1
      have h1 : IsTurnIndex z 1 :=
        (isTurnIndex_def z 1).mpr ⟨by simpa using hs0, by simpa using hs1⟩
      have : nextTurn z hz (-1) ≤ 1 := by
        by_contra hlt; exact hspec.2.2.2 1 (by omega) (not_le.mp hlt) h1
      omega
  have hzt0_y : (z (turnIndexSeq z hz 0)).2 = z₀.2 := by
    rcases show turnIndexSeq z hz 0 = 0 ∨ turnIndexSeq z hz 0 = 1 by omega with h | h <;> rw [h]
    · simp [z, liftedMacroPath, liftedPathPos]
    · have ht1 : IsTurnIndex z 1 := by
        rw [← h]; exact (turnIndexSeq_succ_step z hz 0).2
      have hs0 := ((isTurnIndex_def z 1).mp ht1).1
      have h0eq : z 0 = z₀ := rfl
      have hsub : (z 1).2 - (z 0).2 = 0 := congrArg Prod.snd hs0
      rw [h0eq] at hsub; omega
  have hzt0_x : z₀.1 ≤ (z (turnIndexSeq z hz 0)).1 ∧ (z (turnIndexSeq z hz 0)).1 ≤ z₀.1 + 1 := by
    rcases show turnIndexSeq z hz 0 = 0 ∨ turnIndexSeq z hz 0 = 1 by omega with h | h <;> rw [h]
    · simp [z, liftedMacroPath, liftedPathPos]
    · have hs0 := liftedMacroPath_step q L_end z₀ 0
      have hs1 := congrArg Prod.fst hs0
      change (z (0 + 1)).1 - (z 0).1 = (liftedStepVec q L_end 0).1 at hs1
      have h0eq : z 0 = z₀ := rfl
      rw [show (0 : ℤ) + 1 = 1 by rfl, h0eq] at hs1
      rcases liftedStepVec_eq_or q L_end 0 with hv | hv <;> rw [hv] at hs1 <;>
        dsimp at hs1 <;> omega
  have hnt := nextTurn_spec hz (3 * (L_end : ℤ) - 6)
  let j_hi := nextTurn z hz (3 * (L_end : ℤ) - 6)
  have hj_lo : 3 * (L_end : ℤ) - 5 ≤ j_hi := by omega
  have hj_le : j_hi ≤ 3 * (L_end : ℤ) - 1 := by omega
  have hj_turn : IsTurnIndex z j_hi := hnt.2.2.1
  have hj_le' : j_hi ≤ 3 * (L_end : ℤ) := by omega
  have hj0 : turnIndexSeq z hz 0 ≤ j_hi := by omega
  obtain ⟨r_hi, hr_hi⟩ := exists_turnIndexSeq_eq_of_isTurnIndex hz hj_turn hj0
  have hsafe_seg : ∀ i : ℤ, turnIndexSeq z hz 0 ≤ i → i ≤ turnIndexSeq z hz (r_hi : ℤ) →
      IsSafeBlock ubOddM ubProtK ε δ p (z i) ξ₀ := by
    intro i hi1 hi2
    rw [hr_hi] at hi2
    exact liftedMacroPath_safe_segment hq0 hq_step hq_safe (by omega) (by omega)
  have hy_lo' : (blockHeight ubOddM ε p : ℤ) * ((z (turnIndexSeq z hz 0)).2 - 2) +
      (ubOddM / 2 : ℕ) ≤ y_init := by
    rwa [hzt0_y]
  have hy_hi' : y_init < (blockHeight ubOddM ε p : ℤ) * (z (turnIndexSeq z hz 0)).2 +
      (blockHeight ubOddM ε p / 2 : ℕ) := by
    rwa [hzt0_y]
  obtain ⟨x_w, y_w, y_c, hwall, hbounds⟩ := exists_isBlockingWallSeg_of_validPath odd_ubOddM
    (by decide : 5 ≤ ubOddM) (by decide : 3 ≤ ubProtK) hHV hz (r_lo := 0) (r_hi := (r_hi : ℤ))
    (Int.natCast_nonneg r_hi) hsafe_seg y_init hy_lo' hy_hi'
  have hR_eq : ((r_hi : ℤ) - 0).toNat = r_hi := by omega
  rw [hR_eq] at hwall hbounds
  refine ⟨r_hi, x_w, y_w, y_c, hwall, ?_, ?_, ?_, ?_, ?_⟩
  · have hb0 := hbounds 0 (Nat.zero_le r_hi)
    simp only [Nat.cast_zero, add_zero] at hb0
    have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
    have hm18 : ((ubOddM / 2 : ℕ) : ℤ) = 18 := rfl
    rw [hm18] at hb0
    have hm1 : (blockWidth δ p : ℤ) * z₀.1 ≤
        (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz 0)).1 :=
      mul_le_mul_of_nonneg_left hzt0_x.1 hM0
    have hm2 : (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz 0)).1 ≤
        (blockWidth δ p : ℤ) * (z₀.1 + 1) :=
      mul_le_mul_of_nonneg_left hzt0_x.2 hM0
    have hmul_eq : (blockWidth δ p : ℤ) * (z₀.1 + 2) =
        (blockWidth δ p : ℤ) * (z₀.1 + 1) + (blockWidth δ p : ℤ) := by ring
    exact ⟨by linarith [hb0.1, hm1], by linarith [hb0.2.1, hm2, hmul_eq]⟩
  · have hb0 := hbounds 0 (Nat.zero_le r_hi)
    simp only [Nat.cast_zero, add_zero] at hb0
    have hm18 : ((ubOddM / 2 : ℕ) : ℤ) = 18 := rfl
    rw [hm18, hzt0_y] at hb0
    exact hb0.2.2.1
  · have hbR := hbounds r_hi le_rfl
    have h_zero_add : (0 : ℤ) + (r_hi : ℤ) = (r_hi : ℤ) := zero_add _
    rw [h_zero_add, hr_hi] at hbR
    have hz_end : (z (3 * (L_end : ℤ))).1 = z₀.1 + 2 * (u.1 : ℤ) + (u.2 : ℤ) := by
      change (liftedMacroPath q L_end z₀ (3 * (L_end : ℤ))).1 = _
      rw [liftedMacroPath_at_three_mul z₀ hq0 hq_step L_end le_rfl, hq_end, macroGridPt_def]
    have hz_end_ge : z₀.1 + (L_end : ℤ) ≤ (z (3 * (L_end : ℤ))).1 := by
      rw [hz_end]; omega
    have hz_diff : (z (3 * (L_end : ℤ))).1 - (z j_hi).1 ≤ 5 := by
      have : ∀ k : ℕ, ∀ a : ℤ, (z (a + k)).1 - (z a).1 ≤ k := by
        intro k
        induction k with
        | zero => intro a; simp
        | succ k ih =>
          intro a
          have hs := congrArg Prod.fst (liftedMacroPath_step q L_end z₀ (a + k))
          change (z (a + k + 1)).1 - (z (a + k)).1 = (liftedStepVec q L_end (a + k)).1 at hs
          have ih' := ih a
          have heq : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by omega
          rw [heq]
          rcases liftedStepVec_eq_or q L_end (a + k) with h | h <;> rw [h] at hs <;>
            dsimp at hs <;> omega
      have hle5 := this (3 * (L_end : ℤ) - j_hi).toNat j_hi
      rw [show j_hi + ((3 * (L_end : ℤ) - j_hi).toNat : ℤ) = 3 * (L_end : ℤ) by omega] at hle5
      omega
    have hm18 : ((ubOddM / 2 : ℕ) : ℤ) = 18 := rfl
    rw [hm18] at hbR
    have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
    have hmul : (blockWidth δ p : ℤ) * (z₀.1 + (L_end : ℤ) - 5) ≤
        (blockWidth δ p : ℤ) * (z j_hi).1 :=
      mul_le_mul_of_nonneg_left (by omega) hM0
    linarith [hbR.1, hmul]
  · intro d x hd hx_lo hx_hi
    by_cases hx0 : x ≤ x_w 0
    · exfalso
      have hb0 := hbounds 0 (Nat.zero_le r_hi)
      simp only [Nat.cast_zero, add_zero] at hb0
      have hm18 : ((ubOddM / 2 : ℕ) : ℤ) = 18 := rfl
      rw [hm18] at hb0
      have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
      have hm1 : (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz 0)).1 + (blockWidth δ p : ℤ) ≤
          (blockWidth δ p : ℤ) * (z₀.1 + d + 1) := by
        have : (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz 0)).1 + (blockWidth δ p : ℤ) =
            (blockWidth δ p : ℤ) * ((z (turnIndexSeq z hz 0)).1 + 1) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by omega) hM0
      linarith [hb0.2.1, hm1, hx_lo, hx0]
    · have hfind : ∀ k : ℕ, k ≤ r_hi → x ≤ x_w k →
          ∃ r < k, x_w r < x ∧ x ≤ x_w (r + 1) := by
        intro k
        induction k with
        | zero => intro _ hle; exact absurd hle hx0
        | succ k ih =>
          intro hk hle
          by_cases hxk : x ≤ x_w k
          · obtain ⟨r, hr_lt, h1, h2⟩ := ih (by omega) hxk
            exact ⟨r, Nat.lt_succ_of_lt hr_lt, h1, h2⟩
          · exact ⟨k, Nat.lt_succ_self k, not_le.mp hxk, hle⟩
      obtain ⟨r, hr_lt, hr1, hr2⟩ := hfind r_hi le_rfl hx_hi
      have hbr1 := hbounds (r + 1) hr_lt
      rw [show (0 : ℤ) + ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega] at hbr1
      have hm18 : ((ubOddM / 2 : ℕ) : ℤ) = 18 := rfl
      rw [hm18] at hbr1
      have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
      have hz1_gt : z₀.1 + d < (z (turnIndexSeq z hz ((r : ℤ) + 1))).1 + 1 := by
        have hlt : (blockWidth δ p : ℤ) * (z₀.1 + d + 1) <
            (blockWidth δ p : ℤ) * ((z (turnIndexSeq z hz ((r : ℤ) + 1))).1 + 1) := by
          have heq : (blockWidth δ p : ℤ) * (z (turnIndexSeq z hz ((r : ℤ) + 1))).1 +
              (blockWidth δ p : ℤ) =
              (blockWidth δ p : ℤ) * ((z (turnIndexSeq z hz ((r : ℤ) + 1))).1 + 1) := by ring
          linarith [hbr1.2.1, heq, hx_lo, hr2]
        nlinarith [hM0]
      have hgap := turnIndexSeq_gap hz r
      have hzr_x : z₀.1 + d - 2 ≤ (z (turnIndexSeq z hz r)).1 := by omega
      have ht_ge0 : 0 ≤ turnIndexSeq z hz r := by
        have := int_strictMono_le (turnIndexSeq_mono hz) (show (0 : ℤ) ≤ r by omega)
        omega
      have ht_leL : turnIndexSeq z hz r ≤ 3 * (L_end : ℤ) := by
        have := int_strictMono_le (turnIndexSeq_mono hz) (show (r : ℤ) ≤ r_hi by omega)
        omega
      have hslope := liftedMacroPath_slope_bounds (z₀ := z₀) hq0 hq_step ht_ge0 ht_leL
      change 2 * ((z (turnIndexSeq z hz r)).2 - z₀.2) ≥
          (z (turnIndexSeq z hz r)).1 - z₀.1 - 1 ∧
        (z (turnIndexSeq z hz r)).2 - z₀.2 ≤
          2 * ((z (turnIndexSeq z hz r)).1 - z₀.1) + 3 at hslope
      have hzy : z₀.2 + (d - 3) / 2 ≤ (z (turnIndexSeq z hz r)).2 := by omega
      have hbr := hbounds r hr_lt.le
      rw [zero_add, hm18] at hbr
      have hlo_eq : loWallFn r_hi x_w y_w y_init x = y_w r :=
        loWallFn_of_gt_le hwall hr_lt hr1 hr2
      have hN0 : (0 : ℤ) ≤ blockHeight ubOddM ε p := Nat.cast_nonneg _
      have hmulN : (blockHeight ubOddM ε p : ℤ) * (z₀.2 + (d - 3) / 2) ≤
          (blockHeight ubOddM ε p : ℤ) * (z (turnIndexSeq z hz r)).2 :=
        mul_le_mul_of_nonneg_left hzy hN0
      rw [hlo_eq]
      linarith [hbr.2.2.1, hmulN]
  · intro X_max r hr hxM hM1
    have hbr := hbounds r hr
    rw [zero_add] at hbr
    have hm18 : ((ubOddM / 2 : ℕ) : ℤ) = 18 := rfl
    rw [hm18] at hbr
    have hz_x : (z (turnIndexSeq z hz r)).1 ≤ X_max := by
      have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
      nlinarith [hbr.1, hxM, hM1]
    have ht_ge0 : 0 ≤ turnIndexSeq z hz r := by
      have := int_strictMono_le (turnIndexSeq_mono hz) (show (0 : ℤ) ≤ r by omega)
      omega
    have ht_leL : turnIndexSeq z hz r ≤ 3 * (L_end : ℤ) := by
      have := int_strictMono_le (turnIndexSeq_mono hz) (show (r : ℤ) ≤ r_hi by omega)
      omega
    have hslope := liftedMacroPath_slope_bounds (z₀ := z₀) hq0 hq_step ht_ge0 ht_leL
    change 2 * ((z (turnIndexSeq z hz r)).2 - z₀.2) ≥
        (z (turnIndexSeq z hz r)).1 - z₀.1 - 1 ∧
      (z (turnIndexSeq z hz r)).2 - z₀.2 ≤
        2 * ((z (turnIndexSeq z hz r)).1 - z₀.1) + 3 at hslope
    have hz_y : (z (turnIndexSeq z hz r)).2 + 1 ≤ z₀.2 + 2 * (X_max - z₀.1) + 4 := by omega
    have hN0 : (0 : ℤ) ≤ blockHeight ubOddM ε p := Nat.cast_nonneg _
    have hmulN : (blockHeight ubOddM ε p : ℤ) * ((z (turnIndexSeq z hz r)).2 + 1) ≤
        (blockHeight ubOddM ε p : ℤ) * (z₀.2 + 2 * (X_max - z₀.1) + 4) :=
      mul_le_mul_of_nonneg_left hz_y hN0
    linarith [hbr.2.2.2.2.2, hmulN]

end Papers.arxiv_2503_15746

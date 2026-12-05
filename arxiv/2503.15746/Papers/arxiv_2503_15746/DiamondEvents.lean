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

public import Papers.arxiv_2503_15746.MacroPercolation

/-!
# Polluted Modified Bootstrap Percolation: Sealed-Diamond Probabilistic Events

This module builds the independent side-bar / local-contour trial events and the elementary real
and union-bound estimates used by `UpperBound.lean` to prove Theorem 1.1 (`thm:ub`,
`main.tex:250-257`):
- Quadrant lattice symmetries (`equivId`, `equivNegFst`, `equivNegSnd`, `equivNegFstNegSnd`) and
  invariance of `pollutedMeasure` probabilities under them.
- Elementary exponential, logarithmic, and binomial bounds (`real_exp_neg_le_one_sub_half`,
  `real_exp_neg_le_pow6`, `real_log_inv_le_16_pow`, `real_four_cube_le_of_regime`).
- Vertical side-bar event `SideBarColGood`, block-column disjunction `LeftBarBlockGood`,
  independent trial event `LeftDiamondTrial`, and `prob_not_exists_leftDiamondTrial_le`.
- Initial horizontal strip bound `prob_not_initStripGood_le`, `19 × 19` droplet six-occupation
  bound `prob_union_six_occupied_le`, and origin neighborhood bound `prob_center_occupied_le`.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory

/-! ### Quadrant lattice symmetries and probability invariance -/

/-- Identity symmetry on `ℤ × ℤ` (NW quadrant). -/
def equivId : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.refl (ℤ × ℤ)

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `ℤ × ℤ` (NE quadrant). -/
def equivNegFst : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := fun u ↦ (-u.1, u.2)
  invFun := fun u ↦ (-u.1, u.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- Vertical reflection `(x, y) ↦ (x, -y)` on `ℤ × ℤ` (SW quadrant). -/
def equivNegSnd : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := fun u ↦ (u.1, -u.2)
  invFun := fun u ↦ (u.1, -u.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- 180-degree rotation `(x, y) ↦ (-x, -y)` on `ℤ × ℤ` (SE quadrant). -/
def equivNegFstNegSnd : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := fun u ↦ (-u.1, -u.2)
  invFun := fun u ↦ (-u.1, -u.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

@[simp] lemma equivId_apply (u : ℤ × ℤ) : equivId u = u := by rfl
@[simp] lemma equivNegFst_apply (u : ℤ × ℤ) : equivNegFst u = (-u.1, u.2) := by rfl
@[simp] lemma equivNegSnd_apply (u : ℤ × ℤ) : equivNegSnd u = (u.1, -u.2) := by rfl
@[simp] lemma equivNegFstNegSnd_apply (u : ℤ × ℤ) : equivNegFstNegSnd u = (-u.1, -u.2) := by rfl

lemma negFstCfg_eq_comp (ξ : (ℤ × ℤ) → SiteState) :
    negFstCfg ξ = fun u ↦ ξ (equivNegFst u) := by
  ext u; simp [negFstCfg_apply, equivNegFst_apply]

lemma negSndCfg_eq_comp (ξ : (ℤ × ℤ) → SiteState) :
    negSndCfg ξ = fun u ↦ ξ (equivNegSnd u) := by
  ext u; simp [negSndCfg_apply, equivNegSnd_apply]

lemma negFstNegSndCfg_eq_comp_equiv (ξ : (ℤ × ℤ) → SiteState) :
    negFstNegSndCfg ξ = fun u ↦ ξ (equivNegFstNegSnd u) := by
  ext u; simp [negFstNegSndCfg_apply, equivNegFstNegSnd_apply]

lemma negSndCfg_negFstCfg_eq (ξ : (ℤ × ℤ) → SiteState) :
    negSndCfg (negFstCfg ξ) = negFstNegSndCfg ξ := by
  ext u; simp [negSndCfg_apply, negFstCfg_apply, negFstNegSndCfg_apply]

lemma pollutedMeasure_real_preimage_equiv (p q : ℝ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    {E : Set ((ℤ × ℤ) → SiteState)} (hE : MeasurableSet E) :
    (pollutedMeasure p q).real {ξ | (fun u ↦ ξ (e u)) ∈ E} = (pollutedMeasure p q).real E := by
  have hm : Measurable (fun (ξ : (ℤ × ℤ) → SiteState) u ↦ ξ (e u)) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (e u)
  have hset : (fun (ξ : (ℤ × ℤ) → SiteState) u ↦ ξ (e u)) ⁻¹' E =
      {ξ | (fun u ↦ ξ (e u)) ∈ E} := rfl
  rw [← hset, ← map_measureReal_apply hm hE, pollutedMeasure_map_equiv p q e]

/-! ### Elementary real inequalities for Theorem 1.1 asymptotics -/

lemma real_exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hprod : 1 ≤ (1 - x / 2) * (1 + x) := by
    nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - x by linarith)]
  have hmul : 1 ≤ (1 - x / 2) * Real.exp x :=
    hprod.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-x)).le
  have hcancel : (1 - x / 2) * Real.exp x * Real.exp (-x) = 1 - x / 2 := by
    rw [mul_assoc, ← Real.exp_add]; simp
  linarith

lemma real_exp_neg_le_pow6 {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ (6 / x) ^ 6 := by
  have h1 : x / 6 ≤ Real.exp (x / 6) := by linarith [Real.add_one_le_exp (x / 6)]
  have hpow : (x / 6) ^ 6 ≤ Real.exp x := by
    calc (x / 6) ^ 6 ≤ (Real.exp (x / 6)) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
      _ = Real.exp ((6 : ℕ) * (x / 6)) := (Real.exp_nat_mul (x / 6) 6).symm
      _ = Real.exp x := by ring_nf
  have hinv : (Real.exp x)⁻¹ ≤ ((x / 6) ^ 6)⁻¹ := inv_anti₀ (by positivity) hpow
  rw [← Real.exp_neg] at hinv
  calc Real.exp (-x) ≤ ((x / 6) ^ 6)⁻¹ := hinv
    _ = (6 / x) ^ 6 := by rw [← inv_pow, inv_div]

lemma real_log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
  have hexp1 : Real.exp 1 < 4 := by
    have hinv : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]
      linarith [show (1 / 4 : ℝ) < (5 / 6 : ℝ) ^ 6 by norm_num]
    have hmul := mul_lt_mul_of_pos_right hinv (Real.exp_pos 1)
    rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp1

lemma real_log_inv_le_16_pow {p : ℝ} (hp0 : 0 < p) :
    Real.log (1 / p) ≤ 16 * Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (1 / p)))) := by
  let y₁ := Real.sqrt (1 / p)
  let y₂ := Real.sqrt y₁
  let y₃ := Real.sqrt y₂
  let y₄ := Real.sqrt y₃
  have hy4_pos : 0 < y₄ := by positivity
  have hsq4 : y₄ ^ 2 = y₃ := Real.sq_sqrt (by positivity)
  have hsq3 : y₃ ^ 2 = y₂ := Real.sq_sqrt (by positivity)
  have hsq2 : y₂ ^ 2 = y₁ := Real.sq_sqrt (by positivity)
  have hsq1 : y₁ ^ 2 = 1 / p := Real.sq_sqrt (by positivity)
  have hpow16 : y₄ ^ 16 = 1 / p := by
    calc y₄ ^ 16 = (((y₄ ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = 1 / p := by rw [hsq4, hsq3, hsq2, hsq1]
  conv_lhs => rw [← hpow16, Real.log_pow]
  have hlog_le : Real.log y₄ ≤ y₄ := (Real.log_le_sub_one_of_pos hy4_pos).trans (by linarith)
  push_cast
  exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

lemma real_sqrt16_inv_sq_mul_le {p : ℝ} (hp0 : 0 < p) :
    p * (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (1 / p))))) ^ 8 ≤
      Real.sqrt p := by
  let r := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (1 / p))))
  have hr8 : r ^ 8 = Real.sqrt (1 / p) := by
    calc r ^ 8 = ((r ^ 2) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (1 / p) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
  change p * r ^ 8 ≤ Real.sqrt p
  rw [hr8, one_div, Real.sqrt_inv]
  exact le_of_eq (calc
    p * (Real.sqrt p)⁻¹ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt p)⁻¹ := by
      rw [Real.mul_self_sqrt hp0.le]
    _ = Real.sqrt p := by field_simp [(Real.sqrt_pos.mpr hp0).ne'])

lemma real_four_cube_le_of_regime {C p q : ℝ} (hp0 : 0 < p) (_hq0 : 0 < q) (hpq : p + q ≤ 1)
    (hC4 : 4 ≤ C) (hqC : C * p ^ 2 / Real.log (1 / p) ≤ q) :
    4 * p ^ 3 ≤ q := by
  have hp_lt1 : p < 1 := by linarith
  have hinv_gt1 : 1 < 1 / p := (one_lt_div hp0).mpr hp_lt1
  have hlog_pos : 0 < Real.log (1 / p) := Real.log_pos hinv_gt1
  have hlog_le : Real.log (1 / p) ≤ 1 / p :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc 4 * p ^ 3 ≤ C * p ^ 3 := by nlinarith [pow_pos hp0 3]
    _ = C * p ^ 2 / (1 / p) := by field_simp [hp0.ne']
    _ ≤ C * p ^ 2 / Real.log (1 / p) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
    _ ≤ q := hqC

lemma real_one_sub_pow_sdiff_ge {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p + q ≤ 1) (N : ℕ) :
    (1 - p) ^ N * (1 - (1 - q) ^ N) ≤ (1 - p) ^ N - (1 - p - q) ^ N := by
  have hmul : 1 - p - q ≤ (1 - p) * (1 - q) := by
    have : (1 - p) * (1 - q) - (1 - p - q) = p * q := by ring
    linarith [mul_nonneg hp0 hq0]
  have hpow : (1 - p - q) ^ N ≤ (1 - p) ^ N * (1 - q) ^ N := by
    calc (1 - p - q) ^ N ≤ ((1 - p) * (1 - q)) ^ N := pow_le_pow_left₀ (by linarith) hmul N
      _ = (1 - p) ^ N * (1 - q) ^ N := mul_pow _ _ N
  linarith

private lemma prod_range_le_pow {f : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hf0 : ∀ i < n, 0 ≤ f i) (hfc : ∀ i < n, f i ≤ c) :
    ∏ i ∈ Finset.range n, f i ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hc : 0 ≤ c := (hf0 n (Nat.lt_succ_self n)).trans (hfc n (Nat.lt_succ_self n))
    exact mul_le_mul
      (ih (fun i hi ↦ hf0 i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hfc i (Nat.lt_succ_of_lt hi)))
      (hfc n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n)) (pow_nonneg hc n)

/-! ### Vertical side-bar column event and independent diamond trials -/

/-- Upper vertical target interval `{x_col} × [5 N, 6 N)` on column `x_col` (`N` sites). -/
def barTopCol (N : ℕ) (x_col : ℤ) : Finset (ℤ × ℤ) :=
  rectFinset x_col (5 * (N : ℤ)) 1 N

lemma barTopCol_def (N : ℕ) (x_col : ℤ) :
    barTopCol N x_col = rectFinset x_col (5 * (N : ℤ)) 1 N := by rfl

/-- Lower vertical target interval `{x_col} × [-6 N + 1, -5 N]` on column `x_col` (`N` sites). -/
def barBotCol (N : ℕ) (x_col : ℤ) : Finset (ℤ × ℤ) :=
  rectFinset x_col (-(6 * (N : ℤ)) + 1) 1 N

lemma barBotCol_def (N : ℕ) (x_col : ℤ) :
    barBotCol N x_col = rectFinset x_col (-(6 * (N : ℤ)) + 1) 1 N := by rfl

/-- Full `19 × 12 N` vertical protective bar strip `[x_col, x_col + 18] × [-6 N + 1, 6 N]`. -/
def barFullStrip (N : ℕ) (x_col : ℤ) : Finset (ℤ × ℤ) :=
  rectFinset x_col (-(6 * (N : ℤ)) + 1) 19 (12 * N)

lemma barFullStrip_def (N : ℕ) (x_col : ℤ) :
    barFullStrip N x_col = rectFinset x_col (-(6 * (N : ℤ)) + 1) 19 (12 * N) := by rfl

/-- Remaining sites of `barFullStrip N x_col` outside `barTopCol` and `barBotCol`. -/
def barRest (N : ℕ) (x_col : ℤ) : Finset (ℤ × ℤ) :=
  barFullStrip N x_col \ (barTopCol N x_col ∪ barBotCol N x_col)

lemma barRest_def (N : ℕ) (x_col : ℤ) :
    barRest N x_col = barFullStrip N x_col \ (barTopCol N x_col ∪ barBotCol N x_col) := by rfl

lemma barTopCol_subset_barFullStrip (N : ℕ) (x_col : ℤ) :
    barTopCol N x_col ⊆ barFullStrip N x_col := by
  intro w hw
  rw [barTopCol, mem_rectFinset_iff] at hw
  rw [barFullStrip, mem_rectFinset_iff]
  push_cast at hw ⊢
  omega

lemma barBotCol_subset_barFullStrip (N : ℕ) (x_col : ℤ) :
    barBotCol N x_col ⊆ barFullStrip N x_col := by
  intro w hw
  rw [barBotCol, mem_rectFinset_iff] at hw
  rw [barFullStrip, mem_rectFinset_iff]
  push_cast at hw ⊢
  omega

lemma disjoint_barTopCol_barBotCol (N : ℕ) (x_col : ℤ) :
    Disjoint (barTopCol N x_col) (barBotCol N x_col) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [barTopCol, mem_rectFinset_iff] at h1
  rw [barBotCol, mem_rectFinset_iff] at h2
  omega

/-- A `19 × 12 N` vertical bar starting at `x_col` is good when it contains no occupied sites and
has at least one closed site in both `barTopCol` and `barBotCol`. -/
def SideBarColGood (N : ℕ) (x_col : ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  (∃ u ∈ barTopCol N x_col, ξ u = .closed) ∧
  (∀ u ∈ barTopCol N x_col, ξ u ≠ .occupied) ∧
  (∃ u ∈ barBotCol N x_col, ξ u = .closed) ∧
  (∀ u ∈ barBotCol N x_col, ξ u ≠ .occupied) ∧
  (∀ u ∈ barRest N x_col, ξ u ≠ .occupied)

lemma sideBarColGood_iff (N : ℕ) (x_col : ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    SideBarColGood N x_col ξ ↔
      (∃ u ∈ barTopCol N x_col, ξ u = .closed) ∧
      (∀ u ∈ barTopCol N x_col, ξ u ≠ .occupied) ∧
      (∃ u ∈ barBotCol N x_col, ξ u = .closed) ∧
      (∀ u ∈ barBotCol N x_col, ξ u ≠ .occupied) ∧
      (∀ u ∈ barRest N x_col, ξ u ≠ .occupied) := by rfl

private lemma measurableSet_blockSigma_all_ne_occ (F : Finset (ℤ × ℤ)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F : Set (ℤ × ℤ))]
      {ξ | ∀ u ∈ F, ξ u ≠ .occupied} := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | ∀ u ∈ F, ξ u ≠ .occupied} =
      ⋂ u ∈ F, {ξ | ξ u ≠ .occupied} := by ext ξ; simp
  rw [heq]
  refine Finset.measurableSet_biInter _ fun u hu ↦ ?_
  have hm_u : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F : Set (ℤ × ℤ))]
      (fun ξ : (ℤ × ℤ) → SiteState ↦ ξ u) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (Finset.mem_coe.mpr hu)
  exact (MeasurableSpace.measurableSet_top
    (s := ({SiteState.occupied}ᶜ : Set SiteState))).preimage hm_u

private lemma measurableSet_blockSigma_exists_closed_all_ne_occ (F : Finset (ℤ × ℤ)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F : Set (ℤ × ℤ))]
      {ξ | (∃ u ∈ F, ξ u = .closed) ∧ (∀ u ∈ F, ξ u ≠ .occupied)} := by
  have heq : {ξ : (ℤ × ℤ) → SiteState |
      (∃ u ∈ F, ξ u = .closed) ∧ (∀ u ∈ F, ξ u ≠ .occupied)} =
      (⋃ u ∈ F, {ξ | ξ u = .closed}) ∩ {ξ | ∀ u ∈ F, ξ u ≠ .occupied} := by
    ext ξ; simp
  rw [heq]
  refine (Finset.measurableSet_biUnion _ fun u hu ↦ ?_).inter
    (measurableSet_blockSigma_all_ne_occ F)
  have hm_u : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F : Set (ℤ × ℤ))]
      (fun ξ : (ℤ × ℤ) → SiteState ↦ ξ u) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (Finset.mem_coe.mpr hu)
  exact (MeasurableSpace.measurableSet_top
    (s := ({SiteState.closed} : Set SiteState))).preimage hm_u

lemma measurableSet_blockSigma_sideBarColGood (N : ℕ) (x_col : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (barFullStrip N x_col : Set (ℤ × ℤ))]
      {ξ | SideBarColGood N x_col ξ} := by
  have h1 := TauCeti.Probability.blockSigma_mono
    (Finset.coe_subset.mpr (barTopCol_subset_barFullStrip N x_col)) _
    (measurableSet_blockSigma_exists_closed_all_ne_occ (barTopCol N x_col))
  have h2 := TauCeti.Probability.blockSigma_mono
    (Finset.coe_subset.mpr (barBotCol_subset_barFullStrip N x_col)) _
    (measurableSet_blockSigma_exists_closed_all_ne_occ (barBotCol N x_col))
  have h3 := TauCeti.Probability.blockSigma_mono
    (Finset.coe_subset.mpr (Finset.sdiff_subset : barRest N x_col ⊆ barFullStrip N x_col)) _
    (measurableSet_blockSigma_all_ne_occ (barRest N x_col))
  have heq : {ξ | SideBarColGood N x_col ξ} =
      {ξ | (∃ u ∈ barTopCol N x_col, ξ u = .closed) ∧
        (∀ u ∈ barTopCol N x_col, ξ u ≠ .occupied)} ∩
      {ξ | (∃ u ∈ barBotCol N x_col, ξ u = .closed) ∧
        (∀ u ∈ barBotCol N x_col, ξ u ≠ .occupied)} ∩
      {ξ | ∀ u ∈ barRest N x_col, ξ u ≠ .occupied} := by
    ext ξ; simp [SideBarColGood, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

private lemma prob_colClosedAndUnocc_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (S : Finset (ℤ × ℤ)) :
    (pollutedMeasure p q).real {ξ | (∃ u ∈ S, ξ u = .closed) ∧ (∀ u ∈ S, ξ u ≠ .occupied)} =
      (1 - p) ^ S.card - (1 - p - q) ^ S.card := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | (∃ u ∈ S, ξ u = .closed) ∧ (∀ u ∈ S, ξ u ≠ .occupied)} =
      {ξ | ∀ u ∈ S, ξ u ≠ .occupied} \ {ξ | ∀ u ∈ S, ξ u = .openSite} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_forall]
    constructor
    · rintro ⟨⟨u, hu, huc⟩, hno⟩
      refine ⟨hno, u, hu, fun h ↦ by rw [h] at huc; exact absurd huc (by decide)⟩
    · rintro ⟨hno, u, hu, huo⟩
      refine ⟨⟨u, hu, ?_⟩, hno⟩
      have hnu := hno u hu
      rcases hs : ξ u with _ | _ | _
      · rfl
      · exact absurd hs huo
      · exact absurd hs hnu
  have hsub : {ξ : (ℤ × ℤ) → SiteState | ∀ u ∈ S, ξ u = .openSite} ⊆
      {ξ | ∀ u ∈ S, ξ u ≠ .occupied} := fun ξ h u hu ↦ by
    rw [h u hu]; decide
  have hm_open : MeasurableSet {ξ : (ℤ × ℤ) → SiteState | ∀ u ∈ S, ξ u = .openSite} := by
    have : {ξ : (ℤ × ℤ) → SiteState | ∀ u ∈ S, ξ u = .openSite} =
        ⋂ u ∈ S, {ξ | ξ u = .openSite} := by ext ξ; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun u _ ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply u)
  rw [heq, measureReal_sdiff hsub hm_open (measure_ne_top _ _),
    pollutedMeasure_real_all_not_occupied hp hq hpq S]
  have hopen : (pollutedMeasure p q).real {ξ | ∀ u ∈ S, ξ u = .openSite} =
      (1 - p - q) ^ S.card := by
    simpa [Set.mem_singleton_iff, pollutedSiteMeasure_real_openSite hp hq hpq] using
      pollutedMeasure_real_cylinder p q S (fun _ ↦ ({.openSite} : Set SiteState))
  rw [hopen]

lemma prob_sideBarColGood_ge {p q : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p + q ≤ 1) (N : ℕ) (x_col : ℤ) :
    (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2 ≤
      (pollutedMeasure p q).real {ξ | SideBarColGood N x_col ξ} := by
  let E0 := {ξ : (ℤ × ℤ) → SiteState | (∃ u ∈ barTopCol N x_col, ξ u = .closed) ∧
    (∀ u ∈ barTopCol N x_col, ξ u ≠ .occupied)}
  let E1 := {ξ : (ℤ × ℤ) → SiteState | (∃ u ∈ barBotCol N x_col, ξ u = .closed) ∧
    (∀ u ∈ barBotCol N x_col, ξ u ≠ .occupied)}
  let E2 := {ξ : (ℤ × ℤ) → SiteState | ∀ u ∈ barRest N x_col, ξ u ≠ .occupied}
  let F : Fin 3 → Set (ℤ × ℤ)
    | 0 => (barTopCol N x_col : Set (ℤ × ℤ))
    | 1 => (barBotCol N x_col : Set (ℤ × ℤ))
    | 2 => (barRest N x_col : Set (ℤ × ℤ))
  let E : Fin 3 → Set ((ℤ × ℤ) → SiteState)
    | 0 => E0
    | 1 => E1
    | 2 => E2
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise
      (Function.onFun Disjoint F) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro w ha hb
    fin_cases a <;> fin_cases b <;> simp at hab
    · dsimp only [F] at ha hb
      exact Finset.disjoint_left.mp (disjoint_barTopCol_barBotCol N x_col) ha hb
    · dsimp only [F] at ha hb
      rw [barRest, Finset.coe_sdiff, Finset.coe_union] at hb; exact hb.2 (Or.inl ha)
    · dsimp only [F] at ha hb
      exact Finset.disjoint_left.mp (disjoint_barTopCol_barBotCol N x_col).symm ha hb
    · dsimp only [F] at ha hb
      rw [barRest, Finset.coe_sdiff, Finset.coe_union] at hb; exact hb.2 (Or.inr ha)
    · dsimp only [F] at ha hb
      rw [barRest, Finset.coe_sdiff, Finset.coe_union] at ha; exact ha.2 (Or.inl hb)
    · dsimp only [F] at ha hb
      rw [barRest, Finset.coe_sdiff, Finset.coe_union] at ha; exact ha.2 (Or.inr hb)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun j (ξ : (ℤ × ℤ) → SiteState) ↦ ξ j) (F i)] (E i) := by
    intro i _
    fin_cases i
    · exact measurableSet_blockSigma_exists_closed_all_ne_occ (barTopCol N x_col)
    · exact measurableSet_blockSigma_exists_closed_all_ne_occ (barBotCol N x_col)
    · exact measurableSet_blockSigma_all_ne_occ (barRest N x_col)
  have hinter : {ξ : (ℤ × ℤ) → SiteState | SideBarColGood N x_col ξ} =
      ⋂ i ∈ (Finset.univ : Finset (Fin 3)), E i := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      E, E0, E1, E2, SideBarColGood]
    constructor
    · rintro ⟨h0a, h0b, h1a, h1b, h2⟩ i
      fin_cases i
      · exact ⟨h0a, h0b⟩
      · exact ⟨h1a, h1b⟩
      · exact h2
    · intro h
      exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2, h 2⟩
  rw [hinter, pollutedMeasure_def, infinitePi_measureReal_biInter_eq_prod _ hdisj hmeas,
    ← pollutedMeasure_def, Fin.prod_univ_three]
  dsimp only [E, E0, E1, E2]
  rw [prob_colClosedAndUnocc_eq hp0 hq0 hpq (barTopCol N x_col),
    prob_colClosedAndUnocc_eq hp0 hq0 hpq (barBotCol N x_col),
    pollutedMeasure_real_all_not_occupied hp0 hq0 hpq (barRest N x_col)]
  have hc_top : (barTopCol N x_col).card = N := by
    rw [barTopCol, card_rectFinset, one_mul]
  have hc_bot : (barBotCol N x_col).card = N := by
    rw [barBotCol, card_rectFinset, one_mul]
  have hc_rest : (barRest N x_col).card + 2 * N = 19 * 12 * N := by
    have hsub : barTopCol N x_col ∪ barBotCol N x_col ⊆ barFullStrip N x_col :=
      Finset.union_subset (barTopCol_subset_barFullStrip N x_col)
        (barBotCol_subset_barFullStrip N x_col)
    have hcu := Finset.card_union_of_disjoint (disjoint_barTopCol_barBotCol N x_col)
    have hfull : (barFullStrip N x_col).card = 19 * 12 * N := by
      rw [barFullStrip, card_rectFinset, mul_assoc]
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [hcu, hc_top, hc_bot, hfull] at hsdiff
    change (barRest N x_col).card + (N + N) = 19 * 12 * N at hsdiff
    omega
  rw [hc_top, hc_bot]
  have hs_ge := real_one_sub_pow_sdiff_ge hp0 hq0 hpq N
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have h1q_nn : 0 ≤ 1 - (1 - q) ^ N := by
    have : (1 - q) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hdiff_nn : 0 ≤ (1 - p) ^ N - (1 - p - q) ^ N :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) N)
  have hprod_le : ((1 - p) ^ N * (1 - (1 - q) ^ N)) * ((1 - p) ^ N * (1 - (1 - q) ^ N)) *
      (1 - p) ^ (barRest N x_col).card ≤
      ((1 - p) ^ N - (1 - p - q) ^ N) * ((1 - p) ^ N - (1 - p - q) ^ N) *
      (1 - p) ^ (barRest N x_col).card := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul hs_ge hs_ge (mul_nonneg (pow_nonneg h1p_nn N) h1q_nn) hdiff_nn)
      (pow_nonneg h1p_nn _)
  calc (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2
      = (1 - p) ^ ((barRest N x_col).card + 2 * N) * (1 - (1 - q) ^ N) ^ 2 := by
        rw [hc_rest]
    _ = ((1 - p) ^ N * (1 - (1 - q) ^ N)) * ((1 - p) ^ N * (1 - (1 - q) ^ N)) *
        (1 - p) ^ (barRest N x_col).card := by
        rw [pow_add, two_mul, pow_add]; ring
    _ ≤ _ := hprod_le

/-- Block-column search for a good `19 × 12 N` vertical side-bar strip just left of macro-column
`X`. -/
def LeftBarBlockGood (N M : ℕ) (X : ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  ∃ i ∈ Finset.range (M / 19), SideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) ξ

lemma leftBarBlockGood_iff (N M : ℕ) (X : ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    LeftBarBlockGood N M X ξ ↔
      ∃ i ∈ Finset.range (M / 19), SideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) ξ := by
  rfl

/-- Combined independent left-side trial at macro-column `X`: a good vertical side bar just left
of `M * X`, together with no local bad contours for both NW (`equivId`) and SW (`equivNegSnd`). -/
def LeftDiamondTrial (ε δ p : ℝ) (L_loc : ℕ) (X : ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  LeftBarBlockGood (blockHeight ubOddM ε p) (blockWidth δ p) X ξ ∧
  ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ) L_loc ∧
  ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ) L_loc

lemma leftDiamondTrial_iff (ε δ p : ℝ) (L_loc : ℕ) (X : ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    LeftDiamondTrial ε δ p L_loc X ξ ↔
      LeftBarBlockGood (blockHeight ubOddM ε p) (blockWidth δ p) X ξ ∧
      ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ) L_loc ∧
      ¬ isBadLocalContour
        (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ) L_loc := by
  rfl

/-- Coordinate footprint of `LeftDiamondTrial` at macro-column `X`. -/
noncomputable def leftTrialFootprint (ε δ p : ℝ) (L_loc : ℕ) (X : ℤ) : Set (ℤ × ℤ) :=
  (rectFinset ((blockWidth δ p : ℤ) * (X - 1))
    (-(6 * (blockHeight ubOddM ε p : ℤ)) + 1) (blockWidth δ p) (12 * blockHeight ubOddM ε p) :
    Set (ℤ × ℤ)) ∪
  ((localMacroBox ε δ p (X, 4) L_loc).image equivId : Set (ℤ × ℤ)) ∪
  ((localMacroBox ε δ p (X, 4) L_loc).image equivNegSnd : Set (ℤ × ℤ))

private lemma barFullStrip_subset_barBox {N M : ℕ} {X : ℤ} {i : ℕ}
    (hi : i ∈ Finset.range (M / 19)) :
    barFullStrip N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) ⊆
      rectFinset ((M : ℤ) * (X - 1)) (-(6 * (N : ℤ)) + 1) M (12 * N) := by
  rw [Finset.mem_range] at hi
  have h19 : 19 * i + 19 ≤ M := by omega
  intro w hw
  rw [barFullStrip, mem_rectFinset_iff] at hw
  rw [mem_rectFinset_iff]
  omega

private lemma leftTrial_sub_footprints_disjoint {ε δ p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_eps : p ≤ ε / 222) (L_loc : ℕ) (X : ℤ) :
    let N := blockHeight ubOddM ε p
    let M := blockWidth δ p
    let F0 : Set (ℤ × ℤ) := (rectFinset ((M : ℤ) * (X - 1)) (-(6 * (N : ℤ)) + 1) M (12 * N) :
      Set (ℤ × ℤ))
    let F1 : Set (ℤ × ℤ) := ((localMacroBox ε δ p (X, 4) L_loc).image equivId : Set (ℤ × ℤ))
    let F2 : Set (ℤ × ℤ) := ((localMacroBox ε δ p (X, 4) L_loc).image equivNegSnd : Set (ℤ × ℤ))
    Disjoint F0 F1 ∧ Disjoint F0 F2 ∧ Disjoint F1 F2 := by
  have hb := blockHeight_vertProtHeight_bounds hε hp hp_eps
  have hN1 : 1 ≤ blockHeight ubOddM ε p := by omega
  intro N M F0 F1 F2
  have hF1_y : ∀ w ∈ F1, 1 ≤ w.2 := by
    intro w hw
    simp only [F1, Finset.mem_coe, Finset.mem_image, equivId_apply] at hw
    rcases hw with ⟨v, hv, rfl⟩
    rw [localMacroBox_def, mem_rectFinset_iff] at hv
    dsimp only at hv
    omega
  have hF2_y : ∀ w ∈ F2, w.2 ≤ -1 := by
    intro w hw
    simp only [F2, Finset.mem_coe, Finset.mem_image, equivNegSnd_apply] at hw
    rcases hw with ⟨v, hv, rfl⟩
    rw [localMacroBox_def, mem_rectFinset_iff] at hv
    dsimp only at hv
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;> intro w h1 h2
  · simp only [F0, Finset.mem_coe, mem_rectFinset_iff] at h1
    simp only [F1, Finset.mem_coe, Finset.mem_image, equivId_apply] at h2
    rcases h2 with ⟨v, hv, rfl⟩
    rw [localMacroBox_def, mem_rectFinset_iff] at hv
    dsimp only [M] at h1 hv
    have : (blockWidth δ p : ℤ) * (X - 1) + (blockWidth δ p : ℤ) =
        (blockWidth δ p : ℤ) * X := by ring
    omega
  · simp only [F0, Finset.mem_coe, mem_rectFinset_iff] at h1
    simp only [F2, Finset.mem_coe, Finset.mem_image, equivNegSnd_apply] at h2
    rcases h2 with ⟨v, hv, rfl⟩
    rw [localMacroBox_def, mem_rectFinset_iff] at hv
    dsimp only [M] at h1 hv
    have : (blockWidth δ p : ℤ) * (X - 1) + (blockWidth δ p : ℤ) =
        (blockWidth δ p : ℤ) * X := by ring
    omega
  · have := hF1_y w h1
    have := hF2_y w h2
    omega

lemma disjoint_leftTrialFootprint {ε δ p : ℝ} (L_loc : ℕ) {X₁ X₂ : ℤ}
    (hsep : 6 * (L_loc : ℤ) + 12 ≤ (X₁ - X₂).natAbs) :
    Disjoint (leftTrialFootprint ε δ p L_loc X₁) (leftTrialFootprint ε δ p L_loc X₂) := by
  have hx_range : ∀ X : ℤ, ∀ w ∈ leftTrialFootprint ε δ p L_loc X,
      (blockWidth δ p : ℤ) * (X - 1) ≤ w.1 ∧
      w.1 < (blockWidth δ p : ℤ) * (X + 6 * (L_loc : ℤ) + 10) := by
    intro X w hw
    rcases hw with (h0 | h1) | h2
    · simp only [Finset.mem_coe, mem_rectFinset_iff] at h0
      have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
      have hm1 : (blockWidth δ p : ℤ) * (X - 1) + (blockWidth δ p : ℤ) ≤
          (blockWidth δ p : ℤ) * (X + 6 * (L_loc : ℤ) + 10) := by
        rw [show (blockWidth δ p : ℤ) * (X - 1) + (blockWidth δ p : ℤ) =
            (blockWidth δ p : ℤ) * X by ring]
        exact mul_le_mul_of_nonneg_left (by omega) hM0
      omega
    · simp only [Finset.mem_coe, Finset.mem_image, equivId_apply] at h1
      rcases h1 with ⟨v, hv, rfl⟩
      rw [localMacroBox_def, mem_rectFinset_iff] at hv
      dsimp only at hv
      have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
      have hm1 : (blockWidth δ p : ℤ) * (X - 1) ≤ (blockWidth δ p : ℤ) * X :=
        mul_le_mul_of_nonneg_left (by omega) hM0
      have hmul : (blockWidth δ p : ℤ) * X + (((6 * L_loc + 10) * blockWidth δ p : ℕ) : ℤ) =
          (blockWidth δ p : ℤ) * (X + 6 * (L_loc : ℤ) + 10) := by push_cast; ring
      omega
    · simp only [Finset.mem_coe, Finset.mem_image, equivNegSnd_apply] at h2
      rcases h2 with ⟨v, hv, rfl⟩
      rw [localMacroBox_def, mem_rectFinset_iff] at hv
      dsimp only at hv
      have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
      have hm1 : (blockWidth δ p : ℤ) * (X - 1) ≤ (blockWidth δ p : ℤ) * X :=
        mul_le_mul_of_nonneg_left (by omega) hM0
      have hmul : (blockWidth δ p : ℤ) * X + (((6 * L_loc + 10) * blockWidth δ p : ℕ) : ℤ) =
          (blockWidth δ p : ℤ) * (X + 6 * (L_loc : ℤ) + 10) := by push_cast; ring
      omega
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have r1 := hx_range X₁ w hw1
  have r2 := hx_range X₂ w hw2
  have hM0 : (0 : ℤ) ≤ blockWidth δ p := Nat.cast_nonneg _
  rcases le_or_gt X₁ X₂ with hle | hgt
  · have hdiff : X₁ + 6 * (L_loc : ℤ) + 10 ≤ X₂ - 1 := by omega
    have hmul : (blockWidth δ p : ℤ) * (X₁ + 6 * (L_loc : ℤ) + 10) ≤
        (blockWidth δ p : ℤ) * (X₂ - 1) := mul_le_mul_of_nonneg_left hdiff hM0
    omega
  · have hdiff : X₂ + 6 * (L_loc : ℤ) + 10 ≤ X₁ - 1 := by omega
    have hmul : (blockWidth δ p : ℤ) * (X₂ + 6 * (L_loc : ℤ) + 10) ≤
        (blockWidth δ p : ℤ) * (X₁ - 1) := mul_le_mul_of_nonneg_left hdiff hM0
    omega

lemma measurableSet_blockSigma_leftDiamondTrial {ε δ p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_eps : p ≤ ε / 222) (L_loc : ℕ) (X : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (leftTrialFootprint ε δ p L_loc X)]
      {ξ | LeftDiamondTrial ε δ p L_loc X ξ} := by
  let N := blockHeight ubOddM ε p
  let M := blockWidth δ p
  let F0 : Set (ℤ × ℤ) := (rectFinset ((M : ℤ) * (X - 1)) (-(6 * (N : ℤ)) + 1) M (12 * N) :
    Set (ℤ × ℤ))
  let F1 : Set (ℤ × ℤ) := ((localMacroBox ε δ p (X, 4) L_loc).image equivId : Set (ℤ × ℤ))
  let F2 : Set (ℤ × ℤ) := ((localMacroBox ε δ p (X, 4) L_loc).image equivNegSnd : Set (ℤ × ℤ))
  have hm_bar : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) F0]
      {ξ | LeftBarBlockGood N M X ξ} := by
    have heq : {ξ : (ℤ × ℤ) → SiteState | LeftBarBlockGood N M X ξ} =
        ⋃ i ∈ Finset.range (M / 19),
          {ξ | SideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) ξ} := by
      ext ξ; simp [LeftBarBlockGood]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun i hi ↦ ?_
    exact TauCeti.Probability.blockSigma_mono
      (Finset.coe_subset.mpr (barFullStrip_subset_barBox hi)) _
      (measurableSet_blockSigma_sideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)))
  have hm_nw : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) F1]
      {ξ | ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ)
        L_loc} :=
    (measurableSet_blockSigma_isBadLocalContour hε hp hp_eps (X, 4) equivId L_loc).compl
  have hm_sw : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) F2]
      {ξ | ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ)
        L_loc} :=
    (measurableSet_blockSigma_isBadLocalContour hε hp hp_eps (X, 4) equivNegSnd L_loc).compl
  have hsub0 : F0 ⊆ leftTrialFootprint ε δ p L_loc X :=
    Set.subset_union_left.trans Set.subset_union_left
  have hsub1 : F1 ⊆ leftTrialFootprint ε δ p L_loc X :=
    Set.subset_union_right.trans Set.subset_union_left
  have hsub2 : F2 ⊆ leftTrialFootprint ε δ p L_loc X := Set.subset_union_right
  have heq : {ξ : (ℤ × ℤ) → SiteState | LeftDiamondTrial ε δ p L_loc X ξ} =
      {ξ | LeftBarBlockGood N M X ξ} ∩
      {ξ | ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ)
        L_loc} ∩
      {ξ | ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ)
        L_loc} := by
    ext ξ; simp [LeftDiamondTrial, N, M, and_assoc]
  rw [heq]
  exact ((TauCeti.Probability.blockSigma_mono hsub0 _ hm_bar).inter
      (TauCeti.Probability.blockSigma_mono hsub1 _ hm_nw)).inter
    (TauCeti.Probability.blockSigma_mono hsub2 _ hm_sw)

private lemma prob_leftBarBlockGood_ge {ε δ p q : ℝ} (hp : 0 < p) (_hp_half : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p + q ≤ 1) (X : ℤ) :
    let N := blockHeight ubOddM ε p
    let M := blockWidth δ p
    (1 - (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19)) ≤
      (pollutedMeasure p q).real {ξ | LeftBarBlockGood N M X ξ} := by
  intro N M
  let colEv : ℕ → Set ((ℤ × ℤ) → SiteState) := fun i ↦
    {ξ | SideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) ξ}
  let colF : ℕ → Set (ℤ × ℤ) := fun i ↦
    (barFullStrip N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) : Set (ℤ × ℤ))
  have hdisj : (Finset.range (M / 19) : Set ℕ).Pairwise (Function.onFun Disjoint colF) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro w h1 h2
    simp only [colF, Finset.mem_coe, barFullStrip, mem_rectFinset_iff] at h1 h2
    omega
  have hmeas_F : ∀ i ∈ Finset.range (M / 19),
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun j (ξ : (ℤ × ℤ) → SiteState) ↦ ξ j) (colF i)] (colEv i) := fun i _ ↦
    measurableSet_blockSigma_sideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ))
  have hmeas_amb : MeasurableSet {ξ : (ℤ × ℤ) → SiteState | LeftBarBlockGood N M X ξ} := by
    have heq : {ξ : (ℤ × ℤ) → SiteState | LeftBarBlockGood N M X ξ} =
        ⋃ i ∈ Finset.range (M / 19), colEv i := by
      ext ξ; simp [LeftBarBlockGood, colEv]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun i hi ↦
      TauCeti.Probability.blockSigma_le _ (fun j _ ↦ measurable_pi_apply j) _ (hmeas_F i hi)
  have hcompl_eq : {ξ : (ℤ × ℤ) → SiteState | LeftBarBlockGood N M X ξ}ᶜ =
      ⋂ i ∈ Finset.range (M / 19), (colEv i)ᶜ := by
    ext ξ; simp [LeftBarBlockGood, colEv]
  have hprod : (pollutedMeasure p q).real {ξ | LeftBarBlockGood N M X ξ}ᶜ =
      ∏ i ∈ Finset.range (M / 19), (1 - (pollutedMeasure p q).real (colEv i)) := by
    rw [hcompl_eq, pollutedMeasure_def,
      infinitePi_measureReal_biInter_compl_eq_prod _ hdisj hmeas_F, ← pollutedMeasure_def]
  have hcol_ub : ∀ i ∈ Finset.range (M / 19),
      1 - (pollutedMeasure p q).real (colEv i) ≤
        1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2 := fun i _ ↦ by
    linarith [prob_sideBarColGood_ge hp.le (by linarith) hq0 hq1 hpq N
      ((M : ℤ) * (X - 1) + 19 * (i : ℤ))]
  have hprod_ub : (pollutedMeasure p q).real {ξ | LeftBarBlockGood N M X ξ}ᶜ ≤
      (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19) := by
    rw [hprod]
    exact prod_range_le_pow
      (fun i _ ↦ sub_nonneg.mpr measureReal_le_one)
      (fun i hi ↦ hcol_ub i (Finset.mem_range.mpr hi))
  linarith [probReal_compl_eq_one_sub hmeas_amb (μ := pollutedMeasure p q)]

lemma prob_leftDiamondTrial_ge {ε δ p q : ℝ} (hε : 0 < ε) (hp : 0 < p) (hp_half : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p + q ≤ 1) (hp_eps : p ≤ ε / 222)
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (L_loc : ℕ) (X : ℤ) :
    let N := blockHeight ubOddM ε p
    let M := blockWidth δ p
    let p_bar := 1 - (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19)
    p_bar * (15 / 16 : ℝ) ^ 2 ≤
      (pollutedMeasure p q).real {ξ | LeftDiamondTrial ε δ p L_loc X ξ} := by
  intro N M p_bar
  have hdisj_triple := leftTrial_sub_footprints_disjoint hε hp hp_eps L_loc X (δ := δ)
  let F : Fin 3 → Set (ℤ × ℤ)
    | 0 => (rectFinset ((M : ℤ) * (X - 1)) (-(6 * (N : ℤ)) + 1) M (12 * N) : Set (ℤ × ℤ))
    | 1 => ((localMacroBox ε δ p (X, 4) L_loc).image equivId : Set (ℤ × ℤ))
    | 2 => ((localMacroBox ε δ p (X, 4) L_loc).image equivNegSnd : Set (ℤ × ℤ))
  let E : Fin 3 → Set ((ℤ × ℤ) → SiteState)
    | 0 => {ξ | LeftBarBlockGood N M X ξ}
    | 1 => {ξ | ¬ isBadLocalContour
        (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ) L_loc}
    | 2 => {ξ | ¬ isBadLocalContour
        (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ) L_loc}
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise
      (Function.onFun Disjoint F) := by
    intro a _ b _ hab
    rw [Function.onFun]
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact hdisj_triple.1
    · exact hdisj_triple.2.1
    · exact hdisj_triple.1.symm
    · exact hdisj_triple.2.2
    · exact hdisj_triple.2.1.symm
    · exact hdisj_triple.2.2.symm
  have hm0 : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F 0)] (E 0) := by
    have heq : E 0 = ⋃ i ∈ Finset.range (M / 19),
        {ξ | SideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)) ξ} := by
      ext ξ; simp [E, LeftBarBlockGood]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun i hi ↦
      TauCeti.Probability.blockSigma_mono
        (Finset.coe_subset.mpr (barFullStrip_subset_barBox hi)) _
        (measurableSet_blockSigma_sideBarColGood N ((M : ℤ) * (X - 1) + 19 * (i : ℤ)))
  have hm1 : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F 1)] (E 1) :=
    (measurableSet_blockSigma_isBadLocalContour hε hp hp_eps (X, 4) equivId L_loc).compl
  have hm2 : MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F 2)] (E 2) :=
    (measurableSet_blockSigma_isBadLocalContour hε hp hp_eps (X, 4) equivNegSnd L_loc).compl
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun j (ξ : (ℤ × ℤ) → SiteState) ↦ ξ j) (F i)] (E i) := by
    intro i _; fin_cases i <;> [exact hm0; exact hm1; exact hm2]
  have hinter : {ξ : (ℤ × ℤ) → SiteState | LeftDiamondTrial ε δ p L_loc X ξ} =
      ⋂ i ∈ (Finset.univ : Finset (Fin 3)), E i := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      E, LeftDiamondTrial, N, M]
    constructor
    · intro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hinter, pollutedMeasure_def, infinitePi_measureReal_biInter_eq_prod _ hdisj hmeas,
    ← pollutedMeasure_def, Fin.prod_univ_three]
  have hp0 : p_bar ≤ (pollutedMeasure p q).real (E 0) :=
    prob_leftBarBlockGood_ge hp hp_half hq0 hq1 hpq X
  have h1m : MeasurableSet {ξ : (ℤ × ℤ) → SiteState |
      isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ) L_loc} :=
    TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
      (measurableSet_blockSigma_isBadLocalContour hε hp hp_eps (X, 4) equivId L_loc)
  have h2m : MeasurableSet {ξ : (ℤ × ℤ) → SiteState |
      isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ) L_loc} :=
    TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
      (measurableSet_blockSigma_isBadLocalContour hε hp hp_eps (X, 4) equivNegSnd L_loc)
  have hp1 : (15 / 16 : ℝ) ≤ (pollutedMeasure p q).real (E 1) := by
    change (15 / 16 : ℝ) ≤ (pollutedMeasure p q).real
      {ξ | isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivId ξ) L_loc}ᶜ
    rw [probReal_compl_eq_one_sub h1m]
    linarith [prob_isBadLocalContour_le hε hp hp_eps hsafe (X, 4) equivId L_loc]
  have hp2 : (15 / 16 : ℝ) ≤ (pollutedMeasure p q).real (E 2) := by
    change (15 / 16 : ℝ) ≤ (pollutedMeasure p q).real
      {ξ | isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X, 4) equivNegSnd ξ)
        L_loc}ᶜ
    rw [probReal_compl_eq_one_sub h2m]
    linarith [prob_isBadLocalContour_le hε hp hp_eps hsafe (X, 4) equivNegSnd L_loc]
  have hp_bar_nn : 0 ≤ p_bar := by
    have hpow : (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19) ≤ 1 := by
      refine pow_le_one₀ ?_ ?_
      · have : (1 - p) ^ (19 * 12 * N) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h1q0 : 0 ≤ (1 - q) ^ N := pow_nonneg (by linarith) _
        have h1q1 : (1 - q) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have : (1 - (1 - q) ^ N) ^ 2 ≤ 1 := by nlinarith
        nlinarith [pow_nonneg (show 0 ≤ 1 - p by linarith) (19 * 12 * N)]
      · have : 0 ≤ (1 - p) ^ (19 * 12 * N) := pow_nonneg (by linarith) _
        have : 0 ≤ (1 - (1 - q) ^ N) ^ 2 := sq_nonneg _
        nlinarith
    linarith
  calc p_bar * (15 / 16 : ℝ) ^ 2 = p_bar * (15 / 16) * (15 / 16) := by ring
    _ ≤ (pollutedMeasure p q).real (E 0) * (pollutedMeasure p q).real (E 1) *
        (pollutedMeasure p q).real (E 2) := by gcongr

/-- Lower bound on `(pollutedMeasure p q).real {ξ | ∃ j ∈ range J, LeftDiamondTrial ...}`
expressed as `1 - (1 - p_trial) ^ J`. -/
lemma prob_not_exists_leftDiamondTrial_le {ε δ p q : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hp_half : p ≤ 1 / 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p + q ≤ 1) (hp_eps : p ≤ ε / 222)
    (hsafe : ∀ z : ℤ × ℤ,
      1 - ubEta ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε δ p z ξ})
    (L_loc J : ℕ) (D : ℤ) :
    let N := blockHeight ubOddM ε p
    let M := blockWidth δ p
    let p_bar := 1 - (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19)
    let p_trial := p_bar * (15 / 16 : ℝ) ^ 2
    let X : ℕ → ℤ := fun j ↦ -D + (j : ℤ) * (6 * (L_loc : ℤ) + 12)
    (pollutedMeasure p q).real {ξ | ¬ ∃ j ∈ Finset.range J, LeftDiamondTrial ε δ p L_loc (X j) ξ} ≤
      (1 - p_trial) ^ J := by
  intro N M p_bar p_trial X
  let F : ℕ → Set (ℤ × ℤ) := fun j ↦ leftTrialFootprint ε δ p L_loc (X j)
  let E : ℕ → Set ((ℤ × ℤ) → SiteState) := fun j ↦ {ξ | LeftDiamondTrial ε δ p L_loc (X j) ξ}
  have hdisj : (Finset.range J : Set ℕ).Pairwise (Function.onFun Disjoint F) := by
    intro a _ b _ hab
    rw [Function.onFun]
    apply disjoint_leftTrialFootprint
    have hdiff_eq : X a - X b = (6 * (L_loc : ℤ) + 12) * ((a : ℤ) - b) := by
      dsimp only [X]; ring
    have hna : (X a - X b).natAbs = (6 * L_loc + 12) * ((a : ℤ) - b).natAbs := by
      rw [hdiff_eq, Int.natAbs_mul,
        show (6 * (L_loc : ℤ) + 12).natAbs = 6 * L_loc + 12 by omega]
    have ha_b : 1 ≤ ((a : ℤ) - b).natAbs := by omega
    have hle : 6 * L_loc + 12 ≤ (X a - X b).natAbs := by
      rw [hna]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast hle
  have hmeas : ∀ j ∈ Finset.range J,
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (F j)] (E j) := fun j _ ↦
    measurableSet_blockSigma_leftDiamondTrial hε hp hp_eps L_loc (X j)
  have heq : {ξ : (ℤ × ℤ) → SiteState | ¬ ∃ j ∈ Finset.range J,
      LeftDiamondTrial ε δ p L_loc (X j) ξ} = ⋂ j ∈ Finset.range J, (E j)ᶜ := by
    ext ξ; simp [E]
  rw [heq, pollutedMeasure_def, infinitePi_measureReal_biInter_compl_eq_prod _ hdisj hmeas,
    ← pollutedMeasure_def]
  have hbound : ∀ j < J, 1 - (pollutedMeasure p q).real (E j) ≤ 1 - p_trial := by
    intro j _
    have htr := prob_leftDiamondTrial_ge hε hp hp_half hq0 hq1 hpq hp_eps hsafe L_loc (X j)
    dsimp only [E, N, M, p_bar, p_trial] at htr ⊢
    linarith
  exact prod_range_le_pow (fun j _ ↦ sub_nonneg.mpr measureReal_le_one) hbound

/-! ### Initial horizontal strip, 19 × 19 droplet-six, and center bounds -/

/-- Horizontal initial-strip condition for a safe start at macro-column `X`: some height `y_init`
in `[2 N + 18, 4 N + N / 2)` has no occupied site in
`[M * (X - 1) - 18, M * (X + 2) - 1] × [y_init - 18, y_init + 18]`. -/
def InitStripGood (ε δ p : ℝ) (X : ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  let N := blockHeight ubOddM ε p
  let M := blockWidth δ p
  let T := 4 * ⌈ε / (37 * p)⌉₊
  ∃ t ∈ Finset.range T,
    ∀ w ∈ rectFinset ((M : ℤ) * (X - 1) - 18) (2 * (N : ℤ) + 18 + 37 * (t : ℤ))
      (3 * M + 18) 37, ξ w ≠ .occupied

lemma initStripGood_iff (ε δ p : ℝ) (X : ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    InitStripGood ε δ p X ξ ↔
      ∃ t ∈ Finset.range (4 * ⌈ε / (37 * p)⌉₊),
        ∀ w ∈ rectFinset ((blockWidth δ p : ℤ) * (X - 1) - 18)
          (2 * (blockHeight ubOddM ε p : ℤ) + 18 + 37 * (t : ℤ))
          (3 * blockWidth δ p + 18) 37, ξ w ≠ .occupied := by rfl

lemma initStripGood_yields_y_init {ε δ p : ℝ} {X : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (h : InitStripGood ε δ p X ξ) :
    let N := blockHeight ubOddM ε p
    let M := blockWidth δ p
    ∃ y_init : ℤ,
      (N : ℤ) * (4 - 2) + (ubOddM / 2 : ℕ) ≤ y_init ∧
      y_init < (N : ℤ) * 4 ∧
      ∀ w : ℤ × ℤ, (M : ℤ) * (X - 1) - 18 ≤ w.1 → w.1 ≤ (M : ℤ) * (X + 2) - 1 →
        (w.2 - y_init).natAbs ≤ 18 → ξ w ≠ .occupied := by
  intro N M
  obtain ⟨t, ht, hstrip⟩ := h
  rw [Finset.mem_range] at ht
  have hm37 : ubOddM = 37 := ubOddM_def
  refine ⟨2 * (N : ℤ) + 36 + 37 * (t : ℤ), ?_, ?_, ?_⟩
  · have : (ubOddM / 2 : ℕ) = 18 := by rw [hm37]
    rw [this]; omega
  · have hN_def : N = 2 * 37 * ⌈ε / (37 * p)⌉₊ := by
      change blockHeight ubOddM ε p = _; rw [blockHeight_def, hm37]; norm_num
    omega
  · intro w hw1 hw2 hwy
    refine hstrip w ?_
    rw [mem_rectFinset_iff]
    have h3M : (M : ℤ) * (X - 1) - 18 + ((3 * M + 18 : ℕ) : ℤ) = (M : ℤ) * (X + 2) := by
      push_cast; ring
    dsimp only [M] at hw1 hw2 h3M
    omega

lemma prob_not_initStripGood_le {ε p q : ℝ} (hp : 0 < p) (hp_half : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (hM60 : 60 ≤ blockWidth (1 / 1036) p) (X : ℤ) :
    let δ : ℝ := 1 / 1036
    let T := 4 * ⌈ε / (37 * p)⌉₊
    (pollutedMeasure p q).real {ξ | ¬ InitStripGood ε δ p X ξ} ≤
      Real.exp (-((T : ℝ) * Real.sqrt p)) := by
  intro δ T
  let N := blockHeight ubOddM ε p
  let M := blockWidth δ p
  let S : ℕ → Finset (ℤ × ℤ) := fun t ↦
    rectFinset ((M : ℤ) * (X - 1) - 18) (2 * (N : ℤ) + 18 + 37 * (t : ℤ)) (3 * M + 18) 37
  let E : ℕ → Set ((ℤ × ℤ) → SiteState) := fun t ↦ {ξ | ∀ w ∈ S t, ξ w ≠ .occupied}
  have hdisj : (Finset.range T : Set ℕ).Pairwise
      (Function.onFun Disjoint fun t ↦ (S t : Set (ℤ × ℤ))) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro w ha hb
    simp only [Finset.mem_coe, S, mem_rectFinset_iff] at ha hb
    omega
  have hmeas : ∀ t ∈ Finset.range T,
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (S t : Set (ℤ × ℤ))] (E t) := fun t _ ↦
    measurableSet_blockSigma_all_ne_occ (S t)
  have heq : {ξ : (ℤ × ℤ) → SiteState | ¬ InitStripGood ε δ p X ξ} =
      ⋂ t ∈ Finset.range T, (E t)ᶜ := by
    ext ξ
    simp only [InitStripGood, E, S, T, N, M, δ, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_compl_iff, Finset.mem_range, not_exists, not_and]
  rw [heq, pollutedMeasure_def, infinitePi_measureReal_biInter_compl_eq_prod _ hdisj hmeas,
    ← pollutedMeasure_def]
  have hlog_nn : 0 ≤ Real.log p⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hp]; linarith)
  have hM_ub : (M : ℝ) ≤ δ * p⁻¹ * Real.log p⁻¹ := by
    change (blockWidth δ p : ℝ) ≤ _; rw [blockWidth_def]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp.le)) hlog_nn)
  have hcard : ∀ t, ((S t).card : ℝ) ≤ 148 * (δ * p⁻¹ * Real.log p⁻¹) := fun t ↦ by
    have h3M : 3 * M + 18 ≤ 4 * M := by dsimp only [M, δ] at *; omega
    have hcard_le : (S t).card ≤ 148 * M := by
      dsimp only [S]; rw [card_rectFinset]; omega
    calc ((S t).card : ℝ) ≤ ((148 * M : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ = 148 * (M : ℝ) := by push_cast; ring
      _ ≤ 148 * (δ * p⁻¹ * Real.log p⁻¹) := by gcongr
  have hsqrt_le : ∀ t, Real.sqrt p ≤ (1 - p) ^ (S t).card := fun t ↦ by
    have hexp_pow : Real.exp (-(2 * p * ((S t).card : ℝ))) ≤ (1 - p) ^ (S t).card := by
      have h1 : Real.exp (-(2 * p)) ≤ 1 - p := by
        have hp2 : p ^ 2 ≤ p / 2 := by nlinarith
        have hsq : (1 + p) ^ 2 ≤ Real.exp (2 * p) := by
          calc (1 + p) ^ 2 ≤ (Real.exp p) ^ 2 :=
                sq_le_sq' (by linarith [Real.exp_pos p]) (by linarith [Real.add_one_le_exp p])
            _ = Real.exp ((2 : ℕ) * p) := (Real.exp_nat_mul p 2).symm
            _ = Real.exp (2 * p) := by ring_nf
        have hpoly : 1 ≤ (1 - p) * (1 + p) ^ 2 := by
          have : (1 - p) * (1 + p) ^ 2 = 1 + p * (1 - p - p ^ 2) := by ring
          linarith [mul_nonneg hp.le (show 0 ≤ 1 - p - p ^ 2 by linarith)]
        have hprod : 1 ≤ (1 - p) * Real.exp (2 * p) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
        have hexp := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(2 * p))).le
        have hcancel : (1 - p) * Real.exp (2 * p) * Real.exp (-(2 * p)) = 1 - p := by
          rw [mul_assoc, ← Real.exp_add]; simp
        linarith
      calc Real.exp (-(2 * p * ((S t).card : ℝ)))
          = (Real.exp (-(2 * p))) ^ (S t).card := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 - p) ^ (S t).card := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    have harg : 2 * p * ((S t).card : ℝ) ≤ (1 / 2 : ℝ) * Real.log p⁻¹ := by
      calc 2 * p * ((S t).card : ℝ)
          ≤ 2 * p * (148 * (δ * p⁻¹ * Real.log p⁻¹)) := by gcongr; exact hcard t
        _ = (2 * 148 * δ) * Real.log p⁻¹ := by field_simp [hp.ne']
        _ ≤ (1 / 2 : ℝ) * Real.log p⁻¹ := by
            have hcoef : (2 : ℝ) * 148 * δ ≤ 1 / 2 := by norm_num [δ]
            exact mul_le_mul_of_nonneg_right hcoef hlog_nn
    have hsqrt_eq : Real.sqrt p = Real.exp (-((1 / 2 : ℝ) * Real.log p⁻¹)) := by
      have : -((1 / 2 : ℝ) * Real.log p⁻¹) = Real.log (Real.sqrt p) := by
        rw [Real.log_inv, Real.log_sqrt hp.le]; ring
      rw [this, Real.exp_log (Real.sqrt_pos.mpr hp)]
    calc Real.sqrt p = Real.exp (-((1 / 2 : ℝ) * Real.log p⁻¹)) := hsqrt_eq
      _ ≤ Real.exp (-(2 * p * ((S t).card : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 - p) ^ (S t).card := hexp_pow
  have hterm : ∀ t < T,
      1 - (pollutedMeasure p q).real (E t) ≤ Real.exp (-Real.sqrt p) := by
    intro t _
    dsimp only [E]
    rw [pollutedMeasure_real_all_not_occupied hp.le hq0 hpq (S t)]
    have h1 : 1 - (1 - p) ^ (S t).card ≤ 1 - Real.sqrt p := by linarith [hsqrt_le t]
    exact h1.trans (by linarith [Real.add_one_le_exp (-Real.sqrt p)])
  calc ∏ t ∈ Finset.range T, (1 - (pollutedMeasure p q).real (E t))
      ≤ (Real.exp (-Real.sqrt p)) ^ T :=
        prod_range_le_pow (fun t _ ↦ sub_nonneg.mpr measureReal_le_one) hterm
    _ = Real.exp (-((T : ℝ) * Real.sqrt p)) := by rw [← Real.exp_nat_mul]; ring_nf

lemma prob_six_occupied_in_square_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (x₀ y₀ : ℤ) :
    (pollutedMeasure p q).real
        {ξ | 6 ≤ ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied).card} ≤
      (361 ^ 6 : ℝ) * p ^ 6 := by
  let S := rectFinset x₀ y₀ 19 19
  have hcov : {ξ : (ℤ × ℤ) → SiteState |
      6 ≤ (S.filter fun w ↦ ξ w = .occupied).card} ⊆
      ⋃ A ∈ S.powersetCard 6, {ξ | ∀ w ∈ A, ξ w = .occupied} := by
    intro ξ hcard
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcard
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hA_sub.trans (Finset.filter_subset _ _),
      hA_card⟩) fun w hw ↦ (Finset.mem_filter.mp (hA_sub hw)).2
  have hScard : S.card = 361 := by rw [card_rectFinset]
  have hpow_card : (S.powersetCard 6).card ≤ 361 ^ 6 := by
    rw [Finset.card_powersetCard, hScard]
    exact Nat.choose_le_pow 361 6
  calc (pollutedMeasure p q).real {ξ | 6 ≤ (S.filter fun w ↦ ξ w = .occupied).card}
      ≤ (pollutedMeasure p q).real (⋃ A ∈ S.powersetCard 6, {ξ | ∀ w ∈ A, ξ w = .occupied}) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ A ∈ S.powersetCard 6, (pollutedMeasure p q).real {ξ | ∀ w ∈ A, ξ w = .occupied} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ A ∈ S.powersetCard 6, p ^ 6 := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        rw [pollutedMeasure_real_all_occupied hp hq hpq A, (Finset.mem_powersetCard.mp hA).2]
    _ = ((S.powersetCard 6).card : ℝ) * p ^ 6 := by simp
    _ ≤ (361 ^ 6 : ℝ) * p ^ 6 := by gcongr; exact_mod_cast hpow_card

lemma prob_union_six_occupied_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (x₀ y₀ : ℤ) (W H : ℕ) :
    (pollutedMeasure p q).real
        {ξ | ∃ u ∈ rectFinset x₀ y₀ W H,
          6 ≤ ((rectFinset u.1 u.2 19 19).filter fun w ↦ ξ w = .occupied).card} ≤
      (W : ℝ) * (H : ℝ) * (361 ^ 6 : ℝ) * p ^ 6 := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | ∃ u ∈ rectFinset x₀ y₀ W H,
      6 ≤ ((rectFinset u.1 u.2 19 19).filter fun w ↦ ξ w = .occupied).card} =
      ⋃ u ∈ rectFinset x₀ y₀ W H,
        {ξ | 6 ≤ ((rectFinset u.1 u.2 19 19).filter fun w ↦ ξ w = .occupied).card} := by
    ext ξ; simp
  rw [heq]
  calc (pollutedMeasure p q).real _
      ≤ ∑ u ∈ rectFinset x₀ y₀ W H,
          (pollutedMeasure p q).real
            {ξ | 6 ≤ ((rectFinset u.1 u.2 19 19).filter fun w ↦ ξ w = .occupied).card} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ rectFinset x₀ y₀ W H, (361 ^ 6 : ℝ) * p ^ 6 :=
        Finset.sum_le_sum fun u _ ↦ prob_six_occupied_in_square_le hp hq hpq u.1 u.2
    _ = ((W * H : ℕ) : ℝ) * ((361 ^ 6 : ℝ) * p ^ 6) := by simp [card_rectFinset]
    _ = (W : ℝ) * (H : ℝ) * (361 ^ 6 : ℝ) * p ^ 6 := by push_cast; ring

lemma prob_center_occupied_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real
        {ξ | ∃ u : ℤ × ℤ, lInfDistZ2 (0, 0) u ≤ 8 ∧ ξ u = .occupied} ≤ 289 * p := by
  have hsub : {ξ : (ℤ × ℤ) → SiteState |
      ∃ u : ℤ × ℤ, lInfDistZ2 (0, 0) u ≤ 8 ∧ ξ u = .occupied} ⊆
      ⋃ u ∈ rectFinset (-8) (-8) 17 17, {ξ | ξ u = .occupied} := by
    rintro ξ ⟨u, hdu, huo⟩
    refine Set.mem_biUnion ?_ huo
    rw [lInfDistZ2_le_iff] at hdu
    rw [Finset.mem_coe, mem_rectFinset_iff]
    omega
  calc (pollutedMeasure p q).real _
      ≤ (pollutedMeasure p q).real (⋃ u ∈ rectFinset (-8) (-8) 17 17, {ξ | ξ u = .occupied}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ rectFinset (-8) (-8) 17 17, (pollutedMeasure p q).real {ξ | ξ u = .occupied} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _u ∈ rectFinset (-8) (-8) 17 17, p := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have := pollutedMeasure_real_eval (p := p) (q := q) u ({.occupied} : Set SiteState)
        simpa [pollutedSiteMeasure_real_occupied hp hq hpq] using this
    _ = 289 * p := by simp [card_rectFinset]

end Papers.arxiv_2503_15746

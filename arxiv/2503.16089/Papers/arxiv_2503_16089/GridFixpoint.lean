module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.DeterministicOracle
public import Papers.arxiv_2503_16089.CenterpointTightness
public import Papers.arxiv_2503_16089.ContractionStep
public import Papers.arxiv_2503_16089.Defs

import Papers.arxiv_2503_16089.Centerpoint

/-!
# Query-Efficient Discrete $\ell_1$ Grid Fixpoint Algorithm

Discrete $\ell_1$ black-box oracle query algorithm on $G^d_b$ and complexity bounds for
*Query-Efficient Fixpoints of $\ell_p$-Contractions* (Haslebacher, Lill, Schnider, Weber,
TheoretiCS 2026):

1. **Subgrid precision and rounded Picard regime**: `gridSubprecision` selects $b_0 = \min(b,
   \lceil \max(0, \log_2(\frac{2d}{\epsilon}\frac{1+\lambda}{1-\lambda})) \rceil)$;
   `iterGridSearchAlg` (via `iterGridStep`) executes early-stopping rounded Picard iteration via
   `Cslib.OracleComp.iterate` when $\max(1/\epsilon, 1/(1-\lambda)) \le d$ or
   $(1/\epsilon)(1/(1-\lambda)) \le d$.
2. **Discrete $\ell_1$-centerpoint cutting-plane algorithm**: `gridCenterpoint`,
   `cuttingPlaneStep`, and `cuttingPlaneAlg` maintain $M \subseteq G^d_{b_0}$ from
   `dyadicGridFinset d b₀`, querying a discrete $\ell_1$-centerpoint $c \in G^d_{b_0}$ and
   discarding `bisectorHalfspace 1 c.1 (f c).1`, terminating within $K = d(d(b_0 + 1) + 1)$
   queries by fixpoint-ball invariance and $d/(d+1)$ cardinality decay.
3. **Black-box algorithm and query bounds**: `gridFixpointAlg d b eps lam` depends only on
   `(d, b, eps, lam)`, proving `gridFixpointAlg_isGridLpApproxFixpoint`,
   `gridFixpointAlg_queries_le`, `exists_gridFixpointAlg_query_bound`,
   `exists_gridFixpointAlg_query_bound_of_small`, and
   `not_exists_gridFixpointAlg_query_bound_of_small_unrestricted`.
4. **Intended-domain joint non-vacuity**: `gridFixpoint_intended_domain_witness` constructs a
   coupled non-constant $\ell_1$-contraction grid-map on $G^2_{10}$ ($\epsilon = 1/4$,
   $\lambda = 1/2$) satisfying all main-theorem hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2503_16089.gridSubprecision`, `Papers.arxiv_2503_16089.gridSubprecision_def`,
  `Papers.arxiv_2503_16089.iterGridStep`, `Papers.arxiv_2503_16089.iterGridStep_def`,
  `Papers.arxiv_2503_16089.iterGridSearchAlg`,
  `Papers.arxiv_2503_16089.iterGridSearchAlg_def`.
* `Papers.arxiv_2503_16089.gridCenterpoint`, `Papers.arxiv_2503_16089.gridCenterpoint_def`,
  `Papers.arxiv_2503_16089.cuttingPlaneStep`, `Papers.arxiv_2503_16089.cuttingPlaneStep_def`,
  `Papers.arxiv_2503_16089.cuttingPlaneAlg`, `Papers.arxiv_2503_16089.cuttingPlaneAlg_def`.
* `Papers.arxiv_2503_16089.gridFixpointAlg`, `Papers.arxiv_2503_16089.gridFixpointAlg_def`,
  `Papers.arxiv_2503_16089.gridFixpointAlg_isGridLpApproxFixpoint`,
  `Papers.arxiv_2503_16089.gridFixpointAlg_queries_le`,
  `Papers.arxiv_2503_16089.exists_gridFixpointAlg_query_bound`,
  `Papers.arxiv_2503_16089.exists_gridFixpointAlg_query_bound_of_small`,
  `Papers.arxiv_2503_16089.not_exists_gridFixpointAlg_query_bound_of_small_unrestricted`,
  `Papers.arxiv_2503_16089.gridFixpoint_intended_domain_witness`.

## Source correspondence

`paper.tex` (`arXiv:2503.16089`), Sec. 4.2, Theorem 4.3
(`\label{thm:mainGridtogrid}`, lines 559–588).
-/

public section

noncomputable section

open Filter Set PaperLib.QueryComplexity
open scoped ENNReal

namespace Papers.arxiv_2503_16089

/-! ### 1. Subgrid Precision and Rounded Picard Iteration -/

section SubprecisionAndIteration

/-- Coarsest dyadic subgrid precision $b_0 \in \mathbb{N}$ whose mesh size resolves the invariant
$\ell_1$-fixpoint ball of radius `fixpointBallRadius eps lam`. -/
def gridSubprecision (eps lam : ℝ) (d : ℕ) : ℕ :=
  Nat.ceil (max 0 (Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)))))

/-- Definitional unfolding of `gridSubprecision`. -/
lemma gridSubprecision_def (eps lam : ℝ) (d : ℕ) :
    gridSubprecision eps lam d =
      Nat.ceil (max 0 (Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))))) := by rfl

private lemma logb_le_min_gridSubprecision {d b : ℕ} {eps lam : ℝ}
    (hb : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ (b : ℝ)) :
    Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤
      ((min b (gridSubprecision eps lam d) : ℕ) : ℝ) := by
  have hle : gridSubprecision eps lam d ≤ b := Nat.ceil_le.mpr (max_le (Nat.cast_nonneg b) hb)
  rw [min_eq_right hle, gridSubprecision_def]
  exact (le_max_right _ _).trans (Nat.le_ceil _)

private lemma min_gridSubprecision_lt {d b : ℕ} {eps lam : ℝ} :
    ((min b (gridSubprecision eps lam d) : ℕ) : ℝ) <
      max 0 (Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)))) + 1 := by
  have hle : ((min b (gridSubprecision eps lam d) : ℕ) : ℝ) ≤ (gridSubprecision eps lam d : ℝ) :=
    Nat.cast_le.mpr (Nat.min_le_right b (gridSubprecision eps lam d))
  rw [gridSubprecision_def] at hle
  exact hle.trans_lt (Nat.ceil_lt_add_one (le_max_left _ _))

/-- One step of early-stopping rounded Picard iteration on `dyadicGrid d b`. -/
def iterGridStep (d b : ℕ) (eps : ℝ) (st : dyadicGrid d b × Option (dyadicGrid d b)) :
    Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d)
      (dyadicGrid d b × Option (dyadicGrid d b)) :=
  match st.2 with
  | some z => pure (st.1, some z)
  | none =>
    (fun y : unitCube d ↦
      @ite _ (lpNorm 1 (st.1.1 - y.1) ≤ eps) (Classical.propDecidable _) (st.1, some st.1)
        (⟨roundToDyadicGrid d b y.1, roundToDyadicGrid_mem d b y.1⟩, none)) <$>
      Cslib.OracleComp.query (spec := fun _ : dyadicGrid d b ↦ unitCube d) st.1

/-- Definitional unfolding of `iterGridStep`. -/
lemma iterGridStep_def (d b : ℕ) (eps : ℝ) (st : dyadicGrid d b × Option (dyadicGrid d b)) :
    iterGridStep d b eps st = match st.2 with
      | some z => pure (st.1, some z)
      | none =>
        (fun y : unitCube d ↦
          @ite _ (lpNorm 1 (st.1.1 - y.1) ≤ eps) (Classical.propDecidable _) (st.1, some st.1)
            (⟨roundToDyadicGrid d b y.1, roundToDyadicGrid_mem d b y.1⟩, none)) <$>
          Cslib.OracleComp.query (spec := fun _ : dyadicGrid d b ↦ unitCube d) st.1 := by rfl

/-- Early-stopping rounded Picard iteration on `dyadicGrid d b` executed as a black-box oracle
algorithm via `Cslib.OracleComp.iterate` for at most `N` oracle queries. -/
def iterGridSearchAlg (d b N : ℕ) (eps : ℝ) :
    Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d) (dyadicGrid d b) :=
  (fun st ↦ st.2.getD st.1) <$>
    Cslib.OracleComp.iterate N (iterGridStep d b eps) (⟨0, zero_mem_dyadicGrid d b⟩, none)

/-- Definitional unfolding of `iterGridSearchAlg`. -/
lemma iterGridSearchAlg_def (d b N : ℕ) (eps : ℝ) :
    iterGridSearchAlg d b N eps =
      (fun st ↦ st.2.getD st.1) <$>
        Cslib.OracleComp.iterate N (iterGridStep d b eps)
          (⟨0, zero_mem_dyadicGrid d b⟩, none) := by rfl

private def iterGridPureStep (d b : ℕ) (eps : ℝ) (f : dyadicGrid d b → unitCube d)
    (st : dyadicGrid d b × Option (dyadicGrid d b)) :
    dyadicGrid d b × Option (dyadicGrid d b) :=
  match st.2 with
  | some z => (st.1, some z)
  | none =>
    let y := f st.1
    @ite _ (lpNorm 1 (st.1.1 - y.1) ≤ eps) (Classical.propDecidable _)
      (st.1, some st.1) (⟨roundToDyadicGrid d b y.1, roundToDyadicGrid_mem d b y.1⟩, none)

private lemma iterGridPureStep_of_some {d b : ℕ} {eps : ℝ} {f : dyadicGrid d b → unitCube d}
    {st : dyadicGrid d b × Option (dyadicGrid d b)} {z : dyadicGrid d b} (hz : st.2 = some z) :
    iterGridPureStep d b eps f st = (st.1, some z) := by
  rcases st with ⟨x, w⟩; dsimp only at hz; subst hz; rfl

private lemma iterGridPureStep_of_none {d b : ℕ} {eps : ℝ} {f : dyadicGrid d b → unitCube d}
    {st : dyadicGrid d b × Option (dyadicGrid d b)} (hn : st.2 = none) :
    iterGridPureStep d b eps f st =
      @ite _ (lpNorm 1 (st.1.1 - (f st.1).1) ≤ eps) (Classical.propDecidable _)
        (st.1, some st.1)
        (⟨roundToDyadicGrid d b (f st.1).1, roundToDyadicGrid_mem d b (f st.1).1⟩, none) := by
  rcases st with ⟨x, w⟩; dsimp only at hn; subst hn; rfl

private lemma iterGridSearchAlg_queries_le (d b N : ℕ) (eps : ℝ)
    (f : dyadicGrid d b → unitCube d) : queryCount f (iterGridSearchAlg d b N eps) ≤ N := by
  rw [iterGridSearchAlg_def, queryCount_map]
  refine (queryCount_iterate_le f _ _ _ (b := 1) fun st ↦ ?_).trans_eq (mul_one N)
  rw [iterGridStep_def]; rcases st with ⟨x, _ | z⟩
  · simp only [queryCount_map, queryCount_query, le_rfl]
  · simp only [queryCount_pure, Nat.zero_le]

private lemma iterGridSearchAlg_run_isGridLpApproxFixpoint {d b N : ℕ} {eps : ℝ}
    {f : dyadicGrid d b → unitCube d}
    (hex : ∃ N₀ ≤ N,
      IsGridLpApproxFixpoint 1 eps f (iterGridContraction f ⟨0, zero_mem_dyadicGrid d b⟩ N₀)) :
    IsGridLpApproxFixpoint 1 eps f (evalDet f (iterGridSearchAlg d b N eps)) := by
  let x₀ : dyadicGrid d b := ⟨0, zero_mem_dyadicGrid d b⟩
  have hstep_run : (fun st ↦ evalDet f (iterGridStep d b eps st)) = iterGridPureStep d b eps f :=
    funext fun ⟨x, w⟩ ↦ by
      cases w
      · rw [iterGridStep_def, evalDet_map, evalDet_query]; rfl
      · rw [iterGridStep_def, evalDet_pure]; rfl
  have hinv : ∀ k : ℕ,
      (fun st ↦ (∃ z, st.2 = some z ∧ IsGridLpApproxFixpoint 1 eps f z) ∨
        (st.2 = none ∧ st.1 = iterGridContraction f x₀ k ∧
          ∀ j < k, ¬ IsGridLpApproxFixpoint 1 eps f (iterGridContraction f x₀ j)))
        ((iterGridPureStep d b eps f)^[k] (x₀, none)) := by
    intro k; induction k with
    | zero =>
      rw [Function.iterate_zero, id_eq]
      exact Or.inr ⟨rfl, (iterGridContraction_zero f x₀).symm,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨z, hz_eq, hz_fix⟩ | ⟨hnone, hx_eq, hno⟩
      · left; exact ⟨z, by rw [iterGridPureStep_of_some hz_eq], hz_fix⟩
      · rw [iterGridPureStep_of_none hnone]
        by_cases hfix : lpNorm 1 (((iterGridPureStep d b eps f)^[k] (x₀, none)).1.1 -
            (f ((iterGridPureStep d b eps f)^[k] (x₀, none)).1).1) ≤ eps
        · left; rw [ite_eq_left hfix]; exact ⟨_, rfl, isGridLpApproxFixpoint_iff.mpr hfix⟩
        · right; rw [ite_eq_right hfix]
          refine ⟨rfl, by rw [hx_eq, iterGridContraction_succ], fun j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
          · exact hno j hj_lt
          · rw [← hx_eq]; exact fun hbad ↦ hfix (isGridLpApproxFixpoint_iff.mp hbad)
  rw [iterGridSearchAlg_def, evalDet_map, evalDet_iterate, hstep_run]
  rcases hinv N with ⟨z, hz_eq, hz_fix⟩ | ⟨hnone, hx_eq, hno⟩
  · dsimp only [x₀] at hz_eq; rw [hz_eq, Option.getD_some]; exact hz_fix
  · obtain ⟨N₀, hN₀_le, hN₀_fix⟩ := hex
    rcases Nat.lt_or_eq_of_le hN₀_le with hlt | rfl
    · exact False.elim (hno N₀ hlt hN₀_fix)
    · dsimp only [x₀] at hnone hx_eq; rw [hnone, Option.getD_none, hx_eq]; exact hN₀_fix

private lemma isGridLpApproxFixpoint_iterGridContraction_four_mul_sq
    {d b : ℕ} (hd : 0 < d) {eps lam : ℝ} (heps : 0 < eps)
    {f : dyadicGrid d b → unitCube d} (hf : IsGridLpContraction 1 lam f)
    (hb : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ (b : ℝ))
    (hprod : (1 / eps) * (1 / (1 - lam)) ≤ (d : ℝ)) :
    IsGridLpApproxFixpoint 1 eps f
      (iterGridContraction f ⟨0, zero_mem_dyadicGrid d b⟩ (4 * d ^ 2)) := by
  obtain ⟨f', hf', hagree⟩ := hf
  have hlam0 := hf'.1; have hlam1 := hf'.2.1; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  let N : ℕ := 4 * d ^ 2
  have h4d_eps_pos : 0 < 4 * (d : ℝ) / eps := by positivity
  have hlog_le : Real.log (4 * (d : ℝ) / eps) ≤ (N : ℝ) * (1 - lam) := by
    have h1 : 1 / eps ≤ (d : ℝ) * (1 - lam) :=
      (div_le_iff₀ h1msub_pos).mp (by simpa [div_eq_mul_inv, mul_comm] using hprod)
    have hprod_mul : 4 * (d : ℝ) / eps ≤ 4 * (d : ℝ) ^ 2 * (1 - lam) := by
      calc 4 * (d : ℝ) / eps = 4 * (d : ℝ) * (1 / eps) := by ring
        _ ≤ 4 * (d : ℝ) * ((d : ℝ) * (1 - lam)) := by gcongr
        _ = 4 * (d : ℝ) ^ 2 * (1 - lam) := by ring
    have hN_cast : (N : ℝ) = 4 * (d : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
    rw [hN_cast]; linarith [Real.log_le_sub_one_of_pos h4d_eps_pos]
  have hlam_pow : lam ^ N ≤ eps / (4 * (d : ℝ)) := by
    have hexp_le : Real.exp (-((N : ℝ) * (1 - lam))) ≤ eps / (4 * (d : ℝ)) := by
      have h1 : 4 * (d : ℝ) / eps ≤ Real.exp ((N : ℝ) * (1 - lam)) := by
        simpa [Real.exp_log h4d_eps_pos] using Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith [(div_le_iff₀ heps).mp h1]
    calc lam ^ N ≤ (Real.exp (-(1 - lam))) ^ N :=
          pow_le_pow_left₀ hlam0 (by linarith [Real.add_one_le_exp (-(1 - lam))]) N
      _ = Real.exp (-((N : ℝ) * (1 - lam))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ eps / (4 * (d : ℝ)) := hexp_le
  have h2b_ge : (2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam)) ≤ (2 ^ b : ℝ) := by
    simpa [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hb
  have hgrid_err : ((d : ℝ) / (2 * (2 ^ b : ℝ))) / (1 - lam) ≤ eps / (4 * (1 + lam)) := by
    have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
    have h1 := (div_le_iff₀ (mul_pos heps h1msub_pos)).mp (by
      simpa only [div_mul_div_comm] using h2b_ge)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  let xStar : unitCube d := cubeFixedPoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
  let xN := iterGridContraction f ⟨0, zero_mem_dyadicGrid d b⟩ N
  have hxN_dist := lpNorm_one_iterGridContraction_sub_cubeFixedPoint_le hf' hagree
    ⟨0, zero_mem_dyadicGrid d b⟩ N
  have hxN_res : lpNorm 1 (xN.1 - (f xN).1) ≤ (1 + lam) * lpNorm 1 (xN.1 - xStar.1) := by
    rw [hagree xN]
    have hfix : f' xStar = xStar := cubeFixedPoint_spec (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
    calc lpNorm 1 (xN.1 - (f' ⟨xN.1, dyadicGrid_subset_unitCube d b xN.2⟩).1)
        ≤ lpNorm 1 (xN.1 - xStar.1) +
            lpNorm 1 (xStar.1 - (f' ⟨xN.1, dyadicGrid_subset_unitCube d b xN.2⟩).1) :=
          lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (le_rfl : (1 : ℝ≥0∞) ≤ 1) _ _ _
      _ ≤ lpNorm 1 (xN.1 - xStar.1) + lam * lpNorm 1 (xStar.1 - xN.1) :=
          add_le_add le_rfl (by simpa only [hfix] using hf'.2.2 xStar _)
      _ = (1 + lam) * lpNorm 1 (xN.1 - xStar.1) := by rw [lpNorm_sub_comm 1 xStar.1 xN.1]; ring
  have h1lam_le2 : 1 + lam ≤ 2 := by linarith
  rw [isGridLpApproxFixpoint_iff]
  calc lpNorm 1 (xN.1 - (f xN).1) ≤ (1 + lam) * lpNorm 1 (xN.1 - xStar.1) := hxN_res
    _ ≤ (1 + lam) * (lam ^ N * d + ((d : ℝ) / (2 * (2 ^ b : ℝ))) / (1 - lam)) := by gcongr
    _ ≤ (1 + lam) * ((eps / (4 * (d : ℝ))) * d + eps / (4 * (1 + lam))) := by gcongr
    _ = (1 + lam) * eps / 4 + eps / 4 := by field_simp [hd_pos.ne', h1lam_pos.ne']
    _ ≤ 2 * eps / 4 + eps / 4 := by gcongr
    _ ≤ eps := by linarith

end SubprecisionAndIteration

/-! ### 2. Discrete $\ell_1$-Centerpoint Cutting-Plane Algorithm -/

section CuttingPlane

/-- Select a discrete $\ell_1$-centerpoint of `M` lying on `dyadicGrid d b` when
`(M : Set _) ⊆ dyadicGrid d b`, defaulting to `0` otherwise. -/
def gridCenterpoint (d b : ℕ) (M : Finset (EuclideanSpace ℝ (Fin d))) : dyadicGrid d b :=
  @dite _ ((M : Set (EuclideanSpace ℝ (Fin d))) ⊆ dyadicGrid d b) (Classical.propDecidable _)
    (fun hM ↦ ⟨Classical.choose (exists_mem_dyadicGrid_isDiscreteCenterpoint_one hM),
      (Classical.choose_spec (exists_mem_dyadicGrid_isDiscreteCenterpoint_one hM)).1⟩)
    (fun _ ↦ ⟨0, zero_mem_dyadicGrid d b⟩)

/-- Definitional unfolding of `gridCenterpoint`. -/
lemma gridCenterpoint_def (d b : ℕ) (M : Finset (EuclideanSpace ℝ (Fin d))) :
    gridCenterpoint d b M =
      @dite _ ((M : Set (EuclideanSpace ℝ (Fin d))) ⊆ dyadicGrid d b) (Classical.propDecidable _)
        (fun hM ↦ ⟨Classical.choose (exists_mem_dyadicGrid_isDiscreteCenterpoint_one hM),
          (Classical.choose_spec (exists_mem_dyadicGrid_isDiscreteCenterpoint_one hM)).1⟩)
        (fun _ ↦ ⟨0, zero_mem_dyadicGrid d b⟩) := by rfl

private lemma isDiscreteCenterpoint_gridCenterpoint {d b : ℕ}
    {M : Finset (EuclideanSpace ℝ (Fin d))}
    (hM : (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ dyadicGrid d b) :
    IsDiscreteCenterpoint 1 M (gridCenterpoint d b M).1 := by
  rw [gridCenterpoint_def, dite_eq_left hM]
  exact (Classical.choose_spec (exists_mem_dyadicGrid_isDiscreteCenterpoint_one hM)).2

/-- One step of the discrete $\ell_1$-centerpoint cutting-plane loop on candidate finset
`M ⊆ dyadicGrid d b₀` with optional found approximate fixpoint. -/
def cuttingPlaneStep (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (st : Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b)) :
    Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d)
      (Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b)) :=
  match st.2 with
  | some x => pure (st.1, some x)
  | none =>
    let c : dyadicGrid d b :=
      ⟨(gridCenterpoint d b₀ st.1).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ st.1).2⟩
    (fun y : unitCube d ↦
      @ite _ (lpNorm 1 (c.1 - y.1) ≤ eps) (Classical.propDecidable _) (st.1, some c)
        (@Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 y.1) (Classical.decPred _) st.1, none)) <$>
      Cslib.OracleComp.query (spec := fun _ : dyadicGrid d b ↦ unitCube d) c

/-- Definitional unfolding of `cuttingPlaneStep`. -/
lemma cuttingPlaneStep_def (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (st : Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b)) :
    cuttingPlaneStep d b b₀ hb₀ eps st = match st.2 with
      | some x => pure (st.1, some x)
      | none =>
        let c : dyadicGrid d b :=
          ⟨(gridCenterpoint d b₀ st.1).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ st.1).2⟩
        (fun y : unitCube d ↦
          @ite _ (lpNorm 1 (c.1 - y.1) ≤ eps) (Classical.propDecidable _) (st.1, some c)
            (@Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 y.1) (Classical.decPred _) st.1,
              none)) <$>
          Cslib.OracleComp.query (spec := fun _ : dyadicGrid d b ↦ unitCube d) c := by rfl

private def cuttingPlanePureStep (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (f : dyadicGrid d b → unitCube d)
    (st : Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b)) :
    Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b) :=
  match st.2 with
  | some x => (st.1, some x)
  | none =>
    let c : dyadicGrid d b :=
      ⟨(gridCenterpoint d b₀ st.1).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ st.1).2⟩
    let y := f c
    @ite _ (lpNorm 1 (c.1 - y.1) ≤ eps) (Classical.propDecidable _) (st.1, some c)
      (@Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 y.1) (Classical.decPred _) st.1, none)

private lemma cuttingPlaneStep_queries_le (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (st : Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b))
    (f : dyadicGrid d b → unitCube d) :
    queryCount f (cuttingPlaneStep d b b₀ hb₀ eps st) ≤ 1 := by
  rw [cuttingPlaneStep_def]; rcases st with ⟨M, _ | x⟩
  · simp only [queryCount_map, queryCount_query, le_rfl]
  · simp only [queryCount_pure, Nat.zero_le]

/-- Discrete $\ell_1$-centerpoint cutting-plane algorithm running for at most
`d * (d * (b₀ + 1) + 1)` oracle queries on `dyadicGrid d b`. -/
def cuttingPlaneAlg (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ) :
    Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d) (dyadicGrid d b) :=
  (fun st ↦ st.2.getD ⟨0, zero_mem_dyadicGrid d b⟩) <$>
    Cslib.OracleComp.iterate (d * (d * (b₀ + 1) + 1))
      (cuttingPlaneStep d b b₀ hb₀ eps) (dyadicGridFinset d b₀, none)

/-- Definitional unfolding of `cuttingPlaneAlg`. -/
lemma cuttingPlaneAlg_def (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ) :
    cuttingPlaneAlg d b b₀ hb₀ eps =
      (fun st ↦ st.2.getD ⟨0, zero_mem_dyadicGrid d b⟩) <$>
        Cslib.OracleComp.iterate (d * (d * (b₀ + 1) + 1))
          (cuttingPlaneStep d b b₀ hb₀ eps) (dyadicGridFinset d b₀, none) := by rfl

private lemma cuttingPlaneAlg_queries_le (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (f : dyadicGrid d b → unitCube d) :
    queryCount f (cuttingPlaneAlg d b b₀ hb₀ eps) ≤ d * (d * (b₀ + 1) + 1) := by
  rw [cuttingPlaneAlg_def, queryCount_map]
  exact (queryCount_iterate_le f _ _ _ (b := 1) fun st ↦
    cuttingPlaneStep_queries_le d b b₀ hb₀ eps st f).trans_eq (mul_one _)

private lemma cuttingPlane_step_card_le {d b b₀ : ℕ} (hb₀ : b₀ ≤ b)
    {eps : ℝ} (heps : 0 < eps) {f : dyadicGrid d b → unitCube d}
    {M : Finset (EuclideanSpace ℝ (Fin d))}
    (hM : (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ dyadicGrid d b₀)
    (hnot : ¬ lpNorm 1 ((gridCenterpoint d b₀ M).1 -
      (f ⟨(gridCenterpoint d b₀ M).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ M).2⟩).1) ≤
      eps) :
    (d + 1) * (@Finset.filter _ (· ∉ bisectorHalfspace 1 (gridCenterpoint d b₀ M).1
        (f ⟨(gridCenterpoint d b₀ M).1,
          dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ M).2⟩).1)
      (Classical.decPred _) M).card ≤ d * M.card := by
  classical
  let c : dyadicGrid d b :=
    ⟨(gridCenterpoint d b₀ M).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ M).2⟩
  let y := f c
  have hlt : eps < lpNorm 1 (c.1 - y.1) := lt_of_not_ge hnot
  have hsub_ne : c.1 - y.1 ≠ 0 := fun h0 ↦ by
    have hnorm0 : lpNorm 1 (c.1 - y.1) = 0 := by rw [h0, lpNorm_zero]
    linarith
  have hnorm_pos : 0 < ‖c.1 - y.1‖ := norm_pos_iff.mpr hsub_ne
  let w : EuclideanSpace ℝ (Fin d) := ‖c.1 - y.1‖⁻¹ • (c.1 - y.1)
  have hw_sph : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hcw_eq : c.1 - ‖c.1 - y.1‖ • w = y.1 := by
    dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]; abel
  have hlimit_sub : limitHalfspace 1 c.1 w ⊆ bisectorHalfspace 1 c.1 y.1 := by
    rw [← hcw_eq]; exact limitHalfspace_subset_bisectorHalfspace 1 c.1 w hnorm_pos
  let M_lim := @Finset.filter _ (· ∈ limitHalfspace 1 c.1 w) (Classical.decPred _) M
  let M_bis := @Finset.filter _ (· ∈ bisectorHalfspace 1 c.1 y.1) (Classical.decPred _) M
  let M' := @Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 y.1) (Classical.decPred _) M
  have hlim_le_bis : M_lim.card ≤ M_bis.card := Finset.card_le_card fun z hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hlimit_sub (Finset.mem_filter.mp hz).2⟩
  have hcard_bis : M.card ≤ (d + 1) * M_bis.card :=
    (isDiscreteCenterpoint_iff_mul_le.mp (isDiscreteCenterpoint_gridCenterpoint hM) w hw_sph).trans
      (Nat.mul_le_mul_left (d + 1) hlim_le_bis)
  have hsum_card : M'.card + M_bis.card = M.card := by
    simp only [M', M_bis, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _z ∈ M, 1
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ bisectorHalfspace 1 c.1 y.1
      · rw [ite_eq_right (not_not.mpr hz), ite_eq_left hz, zero_add]
      · rw [ite_eq_left hz, ite_eq_right hz, add_zero]
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
  calc (d + 1) * M'.card = (d + 1) * M'.card + M.card - M.card := (Nat.add_sub_cancel _ _).symm
    _ ≤ (d + 1) * M'.card + (d + 1) * M_bis.card - M.card :=
        Nat.sub_le_sub_right (Nat.add_le_add_left hcard_bis _) _
    _ = d * M.card := by
        rw [← Nat.mul_add, hsum_card, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]

private lemma cuttingPlane_pow_lt {d b₀ : ℕ} (hd : 0 < d) :
    d ^ (d * (d * (b₀ + 1) + 1)) * (2 ^ b₀ + 1) ^ d <
      (d + 1) ^ (d * (d * (b₀ + 1) + 1)) := by
  have h2d_le : 2 * d ^ d ≤ (d + 1) ^ d := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hbern := one_add_mul_le_pow
      (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))) d
    have hid : 1 + 1 / (d : ℝ) = ((d : ℝ) + 1) / (d : ℝ) := by field_simp [hd_pos.ne']
    rw [mul_one_div_cancel hd_pos.ne', one_add_one_eq_two, hid, div_pow] at hbern
    exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ d)).mp hbern
  let m : ℕ := d * (b₀ + 1) + 1; let K : ℕ := d * m
  have h2b_le : (2 ^ b₀ + 1) ^ d ≤ 2 ^ (d * (b₀ + 1)) := by
    have h1 : 2 ^ b₀ + 1 ≤ 2 ^ (b₀ + 1) := by
      have hpos : 1 ≤ 2 ^ b₀ := Nat.one_le_two_pow; rw [pow_succ']; omega
    calc (2 ^ b₀ + 1) ^ d ≤ (2 ^ (b₀ + 1)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ (d * (b₀ + 1)) := by rw [← pow_mul, mul_comm (b₀ + 1) d]
  have hpow_le : 2 ^ m * d ^ K ≤ (d + 1) ^ K := by
    calc 2 ^ m * d ^ K = (2 * d ^ d) ^ m := by dsimp only [K]; rw [pow_mul, mul_pow]
      _ ≤ ((d + 1) ^ d) ^ m := Nat.pow_le_pow_left h2d_le m
      _ = (d + 1) ^ K := by dsimp only [K]; rw [← pow_mul]
  have hpos_rhs : 0 < d ^ K * 2 ^ (d * (b₀ + 1)) :=
    Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos Nat.two_pos)
  calc d ^ K * (2 ^ b₀ + 1) ^ d ≤ d ^ K * 2 ^ (d * (b₀ + 1)) := Nat.mul_le_mul_left _ h2b_le
    _ < 2 * (d ^ K * 2 ^ (d * (b₀ + 1))) := by omega
    _ = 2 ^ m * d ^ K := by dsimp only [m]; rw [pow_succ']; ring
    _ ≤ (d + 1) ^ K := hpow_le

private lemma cuttingPlanePureStep_some (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (f : dyadicGrid d b → unitCube d) (M : Finset (EuclideanSpace ℝ (Fin d)))
    (z : dyadicGrid d b) : cuttingPlanePureStep d b b₀ hb₀ eps f (M, some z) = (M, some z) := by rfl

private lemma cuttingPlanePureStep_none (d b b₀ : ℕ) (hb₀ : b₀ ≤ b) (eps : ℝ)
    (f : dyadicGrid d b → unitCube d) (M : Finset (EuclideanSpace ℝ (Fin d))) :
    cuttingPlanePureStep d b b₀ hb₀ eps f (M, none) =
      let c : dyadicGrid d b :=
        ⟨(gridCenterpoint d b₀ M).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ M).2⟩
      @ite _ (lpNorm 1 (c.1 - (f c).1) ≤ eps) (Classical.propDecidable _) (M, some c)
        (@Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 (f c).1) (Classical.decPred _) M,
          none) := by rfl

private lemma cuttingPlaneAlg_run_isGridLpApproxFixpoint {d b b₀ : ℕ} (hb₀ : b₀ ≤ b)
    (hd : 0 < d) {eps lam : ℝ} (heps : 0 < eps) {f : dyadicGrid d b → unitCube d}
    (hf : IsGridLpContraction 1 lam f)
    (hb₀_log : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ (b₀ : ℝ)) :
    IsGridLpApproxFixpoint 1 eps f (evalDet f (cuttingPlaneAlg d b b₀ hb₀ eps)) := by
  obtain ⟨f', hf', hagree⟩ := hf
  let xStar : unitCube d := cubeFixedPoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
  let K : ℕ := d * (d * (b₀ + 1) + 1)
  let step := cuttingPlanePureStep d b b₀ hb₀ eps f
  have hstep_run : (fun st ↦ evalDet f (cuttingPlaneStep d b b₀ hb₀ eps st)) = step :=
    funext fun ⟨M, w⟩ ↦ by
      cases w
      · rw [cuttingPlaneStep_def, evalDet_map, evalDet_query]; rfl
      · rw [cuttingPlaneStep_def, evalDet_pure]; rfl
  let Inv : ℕ → Finset (EuclideanSpace ℝ (Fin d)) × Option (dyadicGrid d b) → Prop :=
    fun k st ↦ (st.1 : Set (EuclideanSpace ℝ (Fin d))) ⊆ dyadicGrid d b₀ ∧
      match st.2 with
      | some z => IsGridLpApproxFixpoint 1 eps f z
      | none => dyadicGrid d b₀ ∩ lpClosedBall 1 xStar.1 (fixpointBallRadius eps lam) ⊆
          (st.1 : Set (EuclideanSpace ℝ (Fin d))) ∧
          (d + 1) ^ k * st.1.card ≤ d ^ k * (dyadicGridFinset d b₀).card
  have hinv : ∀ k : ℕ, Inv k (step^[k] (dyadicGridFinset d b₀, none)) := by
    intro k; induction k with
    | zero =>
      rw [Function.iterate_zero, id_eq]
      exact ⟨by rw [coe_dyadicGridFinset],
        by rw [coe_dyadicGridFinset]; exact Set.inter_subset_left, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let prev := step^[k] (dyadicGridFinset d b₀, none)
      change Inv (k + 1) (cuttingPlanePureStep d b b₀ hb₀ eps f prev)
      rcases ih with ⟨hsub, hrest⟩; rcases hmatch : prev.2 with _ | z
      · rw [hmatch] at hrest; rcases hrest with ⟨hball_sub, hcard_le⟩
        have hprev : prev = (prev.1, none) := Prod.ext rfl hmatch
        rw [hprev, cuttingPlanePureStep_none]
        let c : dyadicGrid d b :=
          ⟨(gridCenterpoint d b₀ prev.1).1, dyadicGrid_mono d hb₀ (gridCenterpoint d b₀ prev.1).2⟩
        let y := f c
        by_cases hfix : lpNorm 1 (c.1 - y.1) ≤ eps
        · rw [ite_eq_left hfix]; exact ⟨hsub, isGridLpApproxFixpoint_iff.mpr hfix⟩
        · rw [ite_eq_right hfix]
          refine ⟨(Finset.coe_subset.mpr (@Finset.filter_subset _ _ (Classical.decPred _) _)).trans
            hsub, ?_, ?_⟩
          · intro w ⟨hw_grid, hw_ball⟩
            rw [Finset.mem_coe, @Finset.mem_filter _ _ (Classical.decPred _)]
            refine ⟨Finset.mem_coe.mp (hball_sub ⟨hw_grid, hw_ball⟩), ?_⟩
            have hc_not : ¬ IsGridLpApproxFixpoint 1 eps f c :=
              fun happrox ↦ hfix (isGridLpApproxFixpoint_iff.mp happrox)
            exact Set.disjoint_left.mp (dyadicGrid_inter_lpClosedBall_disjoint_bisectorHalfspace
              (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf' hagree hc_not) hw_ball
          · have hdrop := cuttingPlane_step_card_le hb₀ heps hsub hfix
            calc (d + 1) ^ (k + 1) * (@Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 y.1)
                  (Classical.decPred _) prev.1).card
                = (d + 1) ^ k * ((d + 1) * (@Finset.filter _ (· ∉ bisectorHalfspace 1 c.1 y.1)
                    (Classical.decPred _) prev.1).card) := by rw [pow_succ]; ring
              _ ≤ (d + 1) ^ k * (d * prev.1.card) := Nat.mul_le_mul_left _ hdrop
              _ = d * ((d + 1) ^ k * prev.1.card) := by ring
              _ ≤ d * (d ^ k * (dyadicGridFinset d b₀).card) := Nat.mul_le_mul_left _ hcard_le
              _ = d ^ (k + 1) * (dyadicGridFinset d b₀).card := by rw [pow_succ]; ring
      · rw [hmatch] at hrest
        have hprev : prev = (prev.1, some z) := Prod.ext rfl hmatch
        rw [hprev, cuttingPlanePureStep_some]; exact ⟨hsub, hrest⟩
  rw [cuttingPlaneAlg_def, evalDet_map, evalDet_iterate, hstep_run]
  have hK := hinv K
  rcases hmatch : (step^[K] (dyadicGridFinset d b₀, none)).2 with _ | z
  · exfalso; have hrest := hK.2; rw [hmatch] at hrest; rcases hrest with ⟨hball_sub, hcard_le⟩
    obtain ⟨w, hw⟩ := exists_mem_dyadicGrid_inter_lpClosedBall_fixpointBallRadius
      (le_rfl : (1 : ℝ≥0∞) ≤ 1) hd xStar.2 heps hf'.1 hf'.2.1 hb₀_log
    have hle1 := Nat.le_mul_of_pos_right ((d + 1) ^ K) (Finset.card_pos.mpr
      ⟨w, Finset.mem_coe.mp (hball_sub hw)⟩)
    rw [card_dyadicGridFinset] at hcard_le
    exact (hle1.trans hcard_le).not_gt (cuttingPlane_pow_lt (b₀ := b₀) hd)
  · have hfix := hK.2; rw [hmatch] at hfix; simpa [hmatch] using hfix

end CuttingPlane

/-! ### 3. Main Discrete $\ell_1$ Grid Algorithm and Query Complexity Theorems -/

section MainAlgorithm

/-- Black-box oracle query algorithm finding an $\epsilon$-approximate $\ell_1$-fixpoint on
`dyadicGrid d b` for any $\lambda$-contraction grid-map `f : dyadicGrid d b → unitCube d`.
Depends solely on `(d, b, eps, lam)` and never on `f`. -/
def gridFixpointAlg (d b : ℕ) (eps lam : ℝ) :
    Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d) (dyadicGrid d b) :=
  @dite _ (d = 0) (Classical.propDecidable _)
    (fun _ ↦ pure ⟨0, zero_mem_dyadicGrid d b⟩)
    (fun _ ↦ @dite _ (max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)) (Classical.propDecidable _)
      (fun _ ↦ iterGridSearchAlg d b (4 * d * (Nat.log 2 d + 2)) eps)
      (fun _ ↦ @dite _ ((d : ℝ) ≤ eps) (Classical.propDecidable _)
        (fun _ ↦ pure ⟨0, zero_mem_dyadicGrid d b⟩)
        (fun _ ↦ @dite _ ((1 / eps) * (1 / (1 - lam)) ≤ (d : ℝ)) (Classical.propDecidable _)
          (fun _ ↦ iterGridSearchAlg d b (4 * d ^ 2) eps)
          (fun _ ↦ cuttingPlaneAlg d b (min b (gridSubprecision eps lam d))
            (Nat.min_le_left b (gridSubprecision eps lam d)) eps))))

/-- Definitional unfolding of `gridFixpointAlg`. -/
lemma gridFixpointAlg_def (d b : ℕ) (eps lam : ℝ) :
    gridFixpointAlg d b eps lam = @dite _ (d = 0) (Classical.propDecidable _)
      (fun _ ↦ pure ⟨0, zero_mem_dyadicGrid d b⟩)
      (fun _ ↦ @dite _ (max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)) (Classical.propDecidable _)
        (fun _ ↦ iterGridSearchAlg d b (4 * d * (Nat.log 2 d + 2)) eps)
        (fun _ ↦ @dite _ ((d : ℝ) ≤ eps) (Classical.propDecidable _)
          (fun _ ↦ pure ⟨0, zero_mem_dyadicGrid d b⟩)
          (fun _ ↦ @dite _ ((1 / eps) * (1 / (1 - lam)) ≤ (d : ℝ)) (Classical.propDecidable _)
            (fun _ ↦ iterGridSearchAlg d b (4 * d ^ 2) eps)
            (fun _ ↦ cuttingPlaneAlg d b (min b (gridSubprecision eps lam d))
              (Nat.min_le_left b (gridSubprecision eps lam d)) eps)))) := by rfl

/-- Correctness of `gridFixpointAlg`: whenever `0 < eps`, `b ≥ log₂((2d / eps) * ((1 + lam) /
(1 - lam)))`, and `f : dyadicGrid d b → unitCube d` is a $\lambda$-contraction grid-map in
$\ell_1$, `evalDet f (gridFixpointAlg d b eps lam)` is an $\epsilon$-approximate fixpoint of `f`.
-/
theorem gridFixpointAlg_isGridLpApproxFixpoint {d b : ℕ} {eps lam : ℝ}
    (heps : 0 < eps) (hb : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ (b : ℝ))
    {f : dyadicGrid d b → unitCube d} (hf : IsGridLpContraction 1 lam f) :
    IsGridLpApproxFixpoint 1 eps f (evalDet f (gridFixpointAlg d b eps lam)) := by
  rw [gridFixpointAlg_def]
  by_cases hd0 : d = 0
  · subst hd0; rw [dite_eq_left rfl, evalDet_pure, isGridLpApproxFixpoint_iff]
    rw [show (⟨0, zero_mem_dyadicGrid 0 b⟩ : dyadicGrid 0 b).1 -
      (f ⟨0, zero_mem_dyadicGrid 0 b⟩).1 = 0 from Subsingleton.elim _ 0, lpNorm_zero]; exact heps.le
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0; rw [dite_eq_right hd0]
    by_cases hmax : max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)
    · rw [dite_eq_left hmax]
      exact iterGridSearchAlg_run_isGridLpApproxFixpoint
        (exists_iterGridContraction_isGridLpApproxFixpoint hd heps hf hb hmax
          ⟨0, zero_mem_dyadicGrid d b⟩)
    · rw [dite_eq_right hmax]
      by_cases heps_d : (d : ℝ) ≤ eps
      · rw [dite_eq_left heps_d, evalDet_pure, isGridLpApproxFixpoint_iff]
        exact (lpNorm_sub_le_of_mem_unitCube (le_rfl : (1 : ℝ≥0∞) ≤ 1)
          (dyadicGrid_subset_unitCube d b (zero_mem_dyadicGrid d b))
          (f ⟨0, zero_mem_dyadicGrid d b⟩).2).trans heps_d
      · rw [dite_eq_right heps_d]
        by_cases hprod : (1 / eps) * (1 / (1 - lam)) ≤ (d : ℝ)
        · rw [dite_eq_left hprod]
          exact iterGridSearchAlg_run_isGridLpApproxFixpoint
            ⟨4 * d ^ 2, le_rfl,
              isGridLpApproxFixpoint_iterGridContraction_four_mul_sq hd heps hf hb hprod⟩
        · rw [dite_eq_right hprod]
          exact cuttingPlaneAlg_run_isGridLpApproxFixpoint
            (Nat.min_le_left b (gridSubprecision eps lam d)) hd heps hf
            (logb_le_min_gridSubprecision hb)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h4_lt : Real.exp 1 < 4 := by
    have hbd := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd; linarith [(abs_le.mp hbd).2]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.lt_log_iff_exp_lt two_pos).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])

private lemma cuttingPlane_query_bound {d b : ℕ} (hd : 0 < d) {eps lam : ℝ}
    (heps : 0 < eps) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hprod : ¬ (1 / eps) * (1 / (1 - lam)) ≤ (d : ℝ)) :
    (d : ℝ) * ((d : ℝ) * (((min b (gridSubprecision eps lam d) : ℕ) : ℝ) + 1) + 1) ≤
      10 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  let L : ℝ := Real.log (1 / eps) + Real.log (1 / (1 - lam)); let M : ℝ := max 1 L
  have h1_le_M : 1 ≤ M := le_max_left 1 L; have hL_le_M : L ≤ M := le_max_right 1 L
  let P : ℝ := (1 / eps) * (1 / (1 - lam))
  have hd_lt_P : (d : ℝ) < P := lt_of_not_ge hprod
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlogP_eq : Real.log P = L := by
    dsimp only [P, L]; exact Real.log_mul (by positivity) (by positivity)
  let A : ℝ := (2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))
  have hA_pos : 0 < A := by positivity
  have hA_le : A ≤ 4 * P ^ 2 := by
    have h1lam_le : 1 + lam ≤ 2 := by linarith
    calc A = 2 * (1 + lam) * (d : ℝ) * P := by dsimp only [A, P]; ring
      _ ≤ 2 * 2 * P * P := by gcongr
      _ = 4 * P ^ 2 := by ring
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
  have hdiv_log2 : 2 / Real.log 2 < 4 := by
    rw [div_lt_iff₀ hlog2_pos]; linarith [half_lt_log_two]
  have hlogb_le : Real.logb 2 A ≤ 2 + (2 / Real.log 2) * L := by
    rw [Real.logb]
    have hlog4P : Real.log (4 * P ^ 2) = 2 * Real.log 2 + 2 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, hlogP_eq]
      push_cast; ring
    calc Real.log A / Real.log 2 ≤ (2 * Real.log 2 + 2 * L) / Real.log 2 := by
          gcongr; linarith [Real.log_le_log hA_pos hA_le, hlog4P]
      _ = 2 + (2 / Real.log 2) * L := by field_simp [hlog2_pos.ne']
  have hb₀_lt : ((min b (gridSubprecision eps lam d) : ℕ) : ℝ) < 3 + 4 * M := by
    have h1 := min_gridSubprecision_lt (d := d) (b := b) (eps := eps) (lam := lam)
    have hL_pos : 0 < L := by
      rw [← hlogP_eq]; exact Real.log_pos (lt_of_le_of_lt (by exact_mod_cast hd) hd_lt_P)
    have hmax_le : max 0 (Real.logb 2 A) ≤ 2 + 4 * M := max_le (by positivity) (by
      linarith [(mul_le_mul_of_nonneg_right hdiv_log2.le hL_pos.le).trans
        (by gcongr : 4 * L ≤ 4 * M)])
    dsimp only [A] at hmax_le; linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) * (((min b (gridSubprecision eps lam d) : ℕ) : ℝ) + 1) + 1 ≤
      (d : ℝ) * (5 + 4 * M) := by nlinarith
  calc (d : ℝ) * ((d : ℝ) * (((min b (gridSubprecision eps lam d) : ℕ) : ℝ) + 1) + 1)
      ≤ (d : ℝ) * ((d : ℝ) * (5 + 4 * M)) := by gcongr
    _ = (d : ℝ) ^ 2 * (5 + 4 * M) := by ring
    _ ≤ (d : ℝ) ^ 2 * (6 * M + 4 * M) := by gcongr; linarith
    _ = 10 * (d : ℝ) ^ 2 * M := by ring

/-- Explicit worst-case oracle query bound for `gridFixpointAlg`: for every `d b : ℕ`, `0 < eps`,
`0 ≤ lam < 1`, and ANY map `f : dyadicGrid d b → unitCube d`,
`queryCount f (gridFixpointAlg d b eps lam)` is bounded by
`10 * d^2 * max 1 (log (1 / eps) + log (1 / (1 - lam)))`. -/
theorem gridFixpointAlg_queries_le {d b : ℕ} {eps lam : ℝ}
    (heps : 0 < eps) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (f : dyadicGrid d b → unitCube d) :
    (queryCount f (gridFixpointAlg d b eps lam) : ℝ) ≤
      10 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  let M : ℝ := max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam)))
  have h1_le_M : 1 ≤ M := le_max_left 1 _; have hM_nonneg : 0 ≤ M := by positivity
  rw [gridFixpointAlg_def]
  by_cases hd0 : d = 0
  · subst hd0; rw [dite_eq_left rfl, queryCount_pure]; simp
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0; rw [dite_eq_right hd0]
    by_cases hmax : max (1 / eps) (1 / (1 - lam)) ≤ (d : ℝ)
    · rw [dite_eq_left hmax]
      have hq := iterGridSearchAlg_queries_le d b (4 * d * (Nat.log 2 d + 2)) eps f
      have hlog_lt : Nat.log 2 d < d :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 hd0)
      have hnat_le : 4 * d * (Nat.log 2 d + 2) ≤ 8 * d ^ 2 := by
        calc 4 * d * (Nat.log 2 d + 2) ≤ 4 * d * (2 * d) := Nat.mul_le_mul_left _ (by omega)
          _ = 8 * d ^ 2 := by ring
      have hreal_le : (queryCount f (iterGridSearchAlg d b (4 * d * (Nat.log 2 d + 2)) eps) : ℝ) ≤
          8 * (d : ℝ) ^ 2 := by exact_mod_cast hq.trans hnat_le
      nlinarith
    · rw [dite_eq_right hmax]
      by_cases heps_d : (d : ℝ) ≤ eps
      · rw [dite_eq_left heps_d, queryCount_pure, Nat.cast_zero]
        exact mul_nonneg (by positivity) hM_nonneg
      · rw [dite_eq_right heps_d]
        by_cases hprod : (1 / eps) * (1 / (1 - lam)) ≤ (d : ℝ)
        · rw [dite_eq_left hprod]
          have hq : (queryCount f (iterGridSearchAlg d b (4 * d ^ 2) eps) : ℝ) ≤
              4 * (d : ℝ) ^ 2 := by
            exact_mod_cast iterGridSearchAlg_queries_le d b (4 * d ^ 2) eps f
          nlinarith
        · rw [dite_eq_right hprod]
          have hq : (queryCount f (cuttingPlaneAlg d b (min b (gridSubprecision eps lam d))
                (Nat.min_le_left b (gridSubprecision eps lam d)) eps) : ℝ) ≤
              (d : ℝ) * ((d : ℝ) * (((min b (gridSubprecision eps lam d) : ℕ) : ℝ) + 1) + 1) := by
            exact_mod_cast cuttingPlaneAlg_queries_le d b (min b (gridSubprecision eps lam d))
              (Nat.min_le_left b (gridSubprecision eps lam d)) eps f
          exact hq.trans (cuttingPlane_query_bound hd heps hlam0 hlam1 hprod)

/-- Main existential discrete grid query-complexity theorem: there is a universal constant $C > 0$
such that for all $d, b \in \mathbb{N}$, $\epsilon > 0$, $\lambda \in [0, 1)$ with
$b \ge \log_2(\frac{2d}{\epsilon}\cdot \frac{1+\lambda}{1-\lambda})$, there exists a black-box
oracle algorithm making at most $C d^2 \max(1, \log(1/\epsilon) + \log(1/(1-\lambda)))$ queries
that outputs an $\epsilon$-approximate $\ell_1$-fixpoint for every $\lambda$-contraction grid-map
$f : G^d_b \to [0, 1]^d$. -/
theorem exists_gridFixpointAlg_query_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d b : ℕ) (eps lam : ℝ) (_ : 0 < eps) (_ : 0 ≤ lam) (_ : lam < 1)
        (_ : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ b),
        ∃ alg : Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d) (dyadicGrid d b),
          ∀ f : dyadicGrid d b → unitCube d, IsGridLpContraction 1 lam f →
            IsGridLpApproxFixpoint 1 eps f (evalDet f alg) ∧
              (queryCount f alg : ℝ) ≤
                C * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) :=
  ⟨10, by norm_num, fun d b eps lam heps hlam0 hlam1 hb ↦
    ⟨gridFixpointAlg d b eps lam, fun f hf ↦
      ⟨gridFixpointAlg_isGridLpApproxFixpoint heps hb hf,
        gridFixpointAlg_queries_le heps hlam0 hlam1 f⟩⟩⟩

/-- Exact `C * d^2 * (log (1 / eps) + log (1 / (1 - lam)))` query bound without `max 1` when
`eps ≤ 1` and `eps ≤ 1 / 2 ∨ 1 / 2 ≤ lam`. -/
theorem exists_gridFixpointAlg_query_bound_of_small :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d b : ℕ) (eps lam : ℝ) (_ : 0 < eps) (_ : eps ≤ 1) (_ : 0 ≤ lam) (_ : lam < 1)
        (_ : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ b)
        (_ : eps ≤ 1 / 2 ∨ 1 / 2 ≤ lam),
        ∃ alg : Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d) (dyadicGrid d b),
          ∀ f : dyadicGrid d b → unitCube d, IsGridLpContraction 1 lam f →
            IsGridLpApproxFixpoint 1 eps f (evalDet f alg) ∧
              (queryCount f alg : ℝ) ≤
                C * (d : ℝ) ^ 2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  refine ⟨20, by norm_num, fun d b eps lam heps heps1 hlam0 hlam1 hb hsmall ↦
    ⟨gridFixpointAlg d b eps lam, fun f hf ↦
      ⟨gridFixpointAlg_isGridLpApproxFixpoint heps hb hf, ?_⟩⟩⟩
  have hq := gridFixpointAlg_queries_le heps hlam0 hlam1 f
  have h1msub_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlog_eps_nn : 0 ≤ Real.log (1 / eps) := Real.log_nonneg ((one_le_div heps).mpr heps1)
  have hlog_lam_nn : 0 ≤ Real.log (1 / (1 - lam)) :=
    Real.log_nonneg ((one_le_div h1msub_pos).mpr (by linarith))
  have hlog2_le : Real.log 2 ≤ Real.log (1 / eps) + Real.log (1 / (1 - lam)) := by
    rcases hsmall with heps_half | hlam_half
    · linarith [Real.log_le_log (by norm_num)
        ((le_div_iff₀ heps).mpr (by linarith) : (2 : ℝ) ≤ 1 / eps)]
    · linarith [Real.log_le_log (by norm_num)
        ((le_div_iff₀ h1msub_pos).mpr (by linarith) : (2 : ℝ) ≤ 1 / (1 - lam))]
  have hmax_le : max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) ≤
      2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) :=
    max_le (by linarith [half_lt_log_two]) (by linarith)
  calc (queryCount f (gridFixpointAlg d b eps lam) : ℝ)
      ≤ 10 * (d : ℝ) ^ 2 * max 1 (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := hq
    _ ≤ 10 * (d : ℝ) ^ 2 * (2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam)))) := by gcongr
    _ = 20 * (d : ℝ) ^ 2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by ring

/-- Counterexample showing `eps ≤ 1` cannot be omitted in
`exists_gridFixpointAlg_query_bound_of_small`: at `d = 1, b = 10, eps = 3, lam = 1 / 2`, we have
`1 / 2 ≤ lam`, yet `log (1 / 3) + log 2 < 0` makes any `C * d^2 * (log (1 / eps) + log (1 / (1 -
lam)))` upper bound strictly negative. -/
theorem not_exists_gridFixpointAlg_query_bound_of_small_unrestricted :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (d b : ℕ) (eps lam : ℝ) (_ : 0 < eps) (_ : 0 ≤ lam) (_ : lam < 1)
        (_ : Real.logb 2 ((2 * (d : ℝ) / eps) * ((1 + lam) / (1 - lam))) ≤ b)
        (_ : eps ≤ 1 / 2 ∨ 1 / 2 ≤ lam),
        ∃ alg : Cslib.OracleComp (fun _ : dyadicGrid d b ↦ unitCube d) (dyadicGrid d b),
          ∀ f : dyadicGrid d b → unitCube d, IsGridLpContraction 1 lam f →
            IsGridLpApproxFixpoint 1 eps f (evalDet f alg) ∧
              (queryCount f alg : ℝ) ≤
                C * (d : ℝ) ^ 2 * (Real.log (1 / eps) + Real.log (1 / (1 - lam))) := by
  rintro ⟨C, hC_pos, hbound⟩
  have hb : Real.logb 2 ((2 * ((1 : ℕ) : ℝ) / 3) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2))) ≤
      ((10 : ℕ) : ℝ) := by
    rw [show (2 * ((1 : ℕ) : ℝ) / 3) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) = 2 by norm_num]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr (by norm_num)
  obtain ⟨alg, halg⟩ := hbound 1 10 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num) hb
    (Or.inr le_rfl)
  let f : dyadicGrid 1 10 → unitCube 1 := fun _ ↦ ⟨0, zero_mem_unitCube 1⟩
  have hf : IsGridLpContraction 1 (1 / 2) f := by
    refine isGridLpContraction_iff.mpr ⟨fun _ ↦ ⟨0, zero_mem_unitCube 1⟩, ?_, fun _ ↦ rfl⟩
    exact isCubeLpContraction_iff.mpr ⟨by norm_num, by norm_num, fun _ _ ↦ by
      rw [sub_self, lpNorm_zero]; exact mul_nonneg (by norm_num) (lpNorm_nonneg 1 _)⟩
  have hlog_neg : Real.log (1 / 3 : ℝ) + Real.log (1 / (1 - 1 / 2 : ℝ)) < 0 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; exact Real.log_neg (by norm_num) (by norm_num)
  have hrhs_neg : C * ((1 : ℕ) : ℝ) ^ 2 *
      (Real.log (1 / 3 : ℝ) + Real.log (1 / (1 - 1 / 2 : ℝ))) < 0 := by
    simpa using mul_neg_of_pos_of_neg hC_pos hlog_neg
  linarith [(halg f hf).2, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (queryCount f alg : ℝ))]

end MainAlgorithm

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Intended-domain joint non-vacuity witness for `exists_gridFixpointAlg_query_bound`: in dimension
`d = 2` with bit-precision `b = 10`, target residual `eps = 1 / 4`, and contraction factor
`lam = 1 / 2`, the explicit coupled non-constant grid-map extending
`f'(x₀, x₁) = (1 / 4 + x₁ / 4, 1 / 3 + x₀ / 4)` satisfies all hypotheses and conclusions of
`gridFixpointAlg_isGridLpApproxFixpoint` and `gridFixpointAlg_queries_le` jointly. -/
theorem gridFixpoint_intended_domain_witness :
    ∃ f : dyadicGrid 2 10 → unitCube 2,
      (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      Real.logb 2 ((2 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ)) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2))) ≤
        ((10 : ℕ) : ℝ) ∧
      IsGridLpContraction 1 (1 / 2) f ∧ (∃ x y : dyadicGrid 2 10, f x ≠ f y) ∧
      IsGridLpApproxFixpoint 1 (1 / 4) f (evalDet f (gridFixpointAlg 2 10 (1 / 4) (1 / 2))) ∧
      (queryCount f (gridFixpointAlg 2 10 (1 / 4) (1 / 2)) : ℝ) ≤
        10 * ((2 : ℕ) : ℝ) ^ 2 *
          max 1 (Real.log (1 / (1 / 4 : ℝ)) + Real.log (1 / (1 - (1 / 2 : ℝ)))) := by
  let f' : unitCube 2 → unitCube 2 := fun x ↦
    ⟨WithLp.toLp 2 (fun i : Fin 2 ↦
      if i.1 = 0 then 1 / 4 + x.1.ofLp 1 / 4 else 1 / 3 + x.1.ofLp 0 / 4), by
      rw [mem_unitCube_iff]; intro i
      have hx0 := mem_unitCube_iff.mp x.2 0; have hx1 := mem_unitCube_iff.mp x.2 1
      fin_cases i <;> simp only [Set.mem_Icc, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2]⟩
  have hf' : IsCubeLpContraction 1 (1 / 2) f' := by
    refine isCubeLpContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    rw [lpNorm_one_eq_sum_abs, lpNorm_one_eq_sum_abs, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : |(f' x).1.ofLp 0 - (f' y).1.ofLp 0| = (1 / 4 : ℝ) * |x.1.ofLp 1 - y.1.ofLp 1| := by
      change |(1 / 4 + x.1.ofLp 1 / 4) - (1 / 4 + y.1.ofLp 1 / 4)| = _
      rw [show (1 / 4 + x.1.ofLp 1 / 4) - (1 / 4 + y.1.ofLp 1 / 4) =
          (1 / 4 : ℝ) * (x.1.ofLp 1 - y.1.ofLp 1) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 : |(f' x).1.ofLp 1 - (f' y).1.ofLp 1| = (1 / 4 : ℝ) * |x.1.ofLp 0 - y.1.ofLp 0| := by
      change |(1 / 3 + x.1.ofLp 0 / 4) - (1 / 3 + y.1.ofLp 0 / 4)| = _
      rw [show (1 / 3 + x.1.ofLp 0 / 4) - (1 / 3 + y.1.ofLp 0 / 4) =
          (1 / 4 : ℝ) * (x.1.ofLp 0 - y.1.ofLp 0) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    simp only [PiLp.sub_apply]
    rw [h0, h1]
    linarith [abs_nonneg (x.1.ofLp 0 - y.1.ofLp 0), abs_nonneg (x.1.ofLp 1 - y.1.ofLp 1)]
  let f : dyadicGrid 2 10 → unitCube 2 := fun x ↦ f' ⟨x.1, dyadicGrid_subset_unitCube 2 10 x.2⟩
  have hf : IsGridLpContraction 1 (1 / 2) f := isGridLpContraction_iff.mpr ⟨f', hf', fun _ ↦ rfl⟩
  have hb : Real.logb 2 ((2 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ)) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2))) ≤
      ((10 : ℕ) : ℝ) := by
    rw [show (2 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ)) * ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) = 48 by norm_num]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr (by norm_num)
  have hnonconst : ∃ x y : dyadicGrid 2 10, f x ≠ f y := by
    refine ⟨⟨0, zero_mem_dyadicGrid 2 10⟩, ⟨WithLp.toLp 2 (fun _ ↦ 1),
      mem_dyadicGrid_iff.mpr fun _ ↦ ⟨2 ^ 10, le_rfl, by norm_num⟩⟩, fun h ↦ ?_⟩
    have h0 := congrArg (fun z : unitCube 2 ↦ z.1.ofLp 0) h
    change (1 / 4 + (0 : ℝ) / 4 : ℝ) = 1 / 4 + (1 : ℝ) / 4 at h0
    norm_num at h0
  exact ⟨f, by norm_num, by norm_num, by norm_num, hb, hf, hnonconst,
    gridFixpointAlg_isGridLpApproxFixpoint (by norm_num) hb hf,
    gridFixpointAlg_queries_le (by norm_num) (by norm_num) (by norm_num) f⟩

end NonVacuityWitness

end Papers.arxiv_2503_16089

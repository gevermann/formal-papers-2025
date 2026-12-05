module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Circular.Defs
public import Papers.arxiv_2504_00301.FrontSpeed
public import Papers.arxiv_2504_00301.StationaryEvolution

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_00301.BoundaryWeights

/-!
# Cursor Jump Cyclic Orders and the Reconstruction Map $F_N$

This module formalizes the first half of Subsection 1.3 (`main.tex` lines 293–315) of
`arXiv:2504.00301v2` under standard Lean axioms:

1. **Cursor jump phases, connected distinct-jump domain $Q^{2N}$, and cyclic orders**:
   `jumpPhase`, exact cursor-jump formula `binCursor_canonicalStationaryBinEvol`,
   `HasDistinctJumpPhases`, the connected distinct-jump parameter domain $Q^{2N}$
   (`connectedParamSpace`, `main.tex:304`), explicit simultaneous-jump sharpness witnesses on the
   boundary ($N = 3$) and in the interior ($N = 4$) showing that `HasDistinctJumpPhases` can fail
   on connected parameter regions $P_G$ (so these witnesses lie outside $Q^{2N}$), the phase-only
   cyclic order `strictJumpCyclicOrder`, and the tie-broken total cyclic jump order
   `jumpCyclicOrder`.
2. **Reconstruction map $F_N$, Proposition 1.7, and
   surjectivity**:
   `IsZChain`, `intervalList`, `betaZ`, `circularDCGraph` ($F_N$),
   `circularDCGraph_jumpCyclicOrder_eq_of_isConnected`, `circularDCGraph_jumpCyclicOrder_eq`,
   `circularDCGraph_strictJumpCyclicOrder_eq`,
   `exists_mem_connectedParamSpace_and_mem_paramRegion`, `surjective_circularDCGraph`, and
   `surjective_circularDCGraph_strict`.

## Main declarations

- `Papers.arxiv_2504_00301.jumpPhase`,
  `Papers.arxiv_2504_00301.binCursor_canonicalStationaryBinEvol`,
  `Papers.arxiv_2504_00301.HasDistinctJumpPhases`,
  `Papers.arxiv_2504_00301.connectedParamSpace`,
  `Papers.arxiv_2504_00301.paramRegion_inter_distinctJump_subset_connectedParamSpace`,
  `Papers.arxiv_2504_00301.boundaryThreeParam`,
  `Papers.arxiv_2504_00301.interiorFourParam`,
  `Papers.arxiv_2504_00301.strictJumpCyclicOrder`,
  `Papers.arxiv_2504_00301.jumpCyclicOrder`
- `Papers.arxiv_2504_00301.IsZChain`, `Papers.arxiv_2504_00301.intervalList`,
  `Papers.arxiv_2504_00301.betaZ`, `Papers.arxiv_2504_00301.circularDCGraph`,
  `Papers.arxiv_2504_00301.circularDCGraph_jumpCyclicOrder_eq_of_isConnected`,
  `Papers.arxiv_2504_00301.circularDCGraph_jumpCyclicOrder_eq`,
  `Papers.arxiv_2504_00301.circularDCGraph_strictJumpCyclicOrder_eq`,
  `Papers.arxiv_2504_00301.exists_mem_connectedParamSpace_and_mem_paramRegion`,
  `Papers.arxiv_2504_00301.surjective_circularDCGraph`,
  `Papers.arxiv_2504_00301.surjective_circularDCGraph_strict`

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`, Subsection 1.3, lines 293–327):
  - Connected distinct-jump region $Q^{2N}$ and cursor jump cyclic order (line 304):
    `jumpPhase`, `binCursor_canonicalStationaryBinEvol`, `HasDistinctJumpPhases`,
    `connectedParamSpace`, `strictJumpCyclicOrder`, `jumpCyclicOrder`.
  - `\label{prop:mapfactorialCatalan}` (lines 306–313) and surjectivity of $F_N$ (line 315):
    `IsZChain`, `betaZ`, `circularDCGraph`, `circularDCGraph_strictJumpCyclicOrder_eq`,
    `circularDCGraph_jumpCyclicOrder_eq`, `exists_mem_connectedParamSpace_and_mem_paramRegion`,
    `surjective_circularDCGraph`, `surjective_circularDCGraph_strict`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set Topology

/-! ### 1. Cursor jumps, connected distinct-jump domain $Q^{2N}$, and cyclic orders -/

section ConnectedParamAndJumpOrder

/-- Normalized cursor jump phase $\varphi_i(w) = \{\widetilde{t}_\infty(a_i) / T\} \in [0, 1)$
in a stationary cycle of period $T = \widetilde{t}_\infty(a_1)$. -/
noncomputable def jumpPhase {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) : ℝ :=
  Int.fract (stationaryInv w hN (w.loc i) / stationaryPeriod w hN)

/-- Definitional formula for `jumpPhase`. -/
theorem jumpPhase_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    jumpPhase w hN = fun i : Fin N ↦
      Int.fract (stationaryInv w hN (w.loc i) / stationaryPeriod w hN) := by
  unfold jumpPhase; rfl

/-- Coordinate evaluation of `jumpPhase`. -/
@[simp, grind =]
theorem jumpPhase_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    jumpPhase w hN i = Int.fract (stationaryInv w hN (w.loc i) / stationaryPeriod w hN) := by
  rw [jumpPhase_def]

/-- Every jump phase lies in the half-open unit interval $[0, 1)$. -/
theorem jumpPhase_mem_Ico {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) :
    jumpPhase w hN i ∈ Ico (0 : ℝ) 1 := by
  rw [jumpPhase_apply]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The first cursor ($i = 0$) has jump phase $0$. -/
@[grind =]
theorem jumpPhase_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    jumpPhase w hN ⟨0, hN⟩ = 0 := by
  rw [jumpPhase_apply, ← stationaryPeriod_def w hN,
    div_self (stationaryPeriod_pos w hN).ne', Int.fract_one]

/-- Positive location scaling leaves `jumpPhase` invariant. -/
@[grind =]
theorem jumpPhase_scaleLoc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (c : ℝ) (hc : 0 < c)
    (i : Fin N) :
    jumpPhase (w.scaleLoc c hc) hN i = jumpPhase w hN i := by
  simp only [jumpPhase_apply, ParamSpace.scaleLoc_loc, Pi.smul_apply, smul_eq_mul,
    stationaryInv_scaleLoc w hN c hc, stationaryPeriod_scaleLoc w hN c hc,
    mul_div_mul_left _ _ hc.ne']

/-- Exact formula for the $i$-th liquid bin cursor along the canonical eternal stationary
evolution $\widetilde{x}_\infty^{\mathrm{can}}(t)$:
$c_i(\widetilde{x}_\infty^{\mathrm{can}}(t)) = \lfloor (t - \widetilde{t}_\infty(a_i)) / T
\rfloor$. -/
theorem binCursor_canonicalStationaryBinEvol {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (t : ℝ) (i : Fin N) :
    binCursor w (canonicalStationaryBinEvol w hN t) i =
      ⌊(t - stationaryInv w hN (w.loc i)) / stationaryPeriod w hN⌋ := by
  let T := stationaryPeriod w hN
  let τ := stationaryInv w hN (w.loc i)
  have hT : 0 < T := stationaryPeriod_pos w hN
  have hτ_nn : 0 ≤ τ := stationaryInv_nonneg w hN _
  have hcar := isCarTrajectory_stationaryTraj w hN
  refine (binCursor_eq_iff w (canonicalStationaryBinEvol w hN t) i).mpr ⟨?_, ?_⟩
  · rw [tailSum_canonicalStationaryBinEvol]
    have hlt_floor : (t - τ) / T < (⌊(t - τ) / T⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have harg_lt : t - (((⌊(t - τ) / T⌋ + 1 : ℤ) : ℝ)) * T < τ := by
      have hmul := (div_lt_iff₀ hT).mp hlt_floor
      push_cast at hmul ⊢
      linarith
    rcases le_or_gt (t - (((⌊(t - τ) / T⌋ + 1 : ℤ) : ℝ)) * T) 0 with hle0 | hpos0
    · rw [stationaryTraj_of_nonpos w hN hle0]
      exact w.loc_pos i
    · conv_rhs => rw [← stationaryTraj_stationaryInv w hN (w.loc_pos i).le]
      exact hcar.strictMonoOn hpos0.le hτ_nn harg_lt
  · rw [tailSum_canonicalStationaryBinEvol]
    have hle_floor : (⌊(t - τ) / T⌋ : ℝ) ≤ (t - τ) / T := Int.floor_le _
    have hτ_le : τ ≤ t - (⌊(t - τ) / T⌋ : ℝ) * T := by
      have hmul := (le_div_iff₀ hT).mp hle_floor
      linarith
    conv_lhs => rw [← stationaryTraj_stationaryInv w hN (w.loc_pos i).le]
    exact hcar.monotoneOn hτ_nn (hτ_nn.trans hτ_le) hτ_le

/-- Cursor $i$ jumps at time $t$ along the canonical eternal stationary bin evolution if its bin
index increases strictly across $(t - \delta, t]$ for all $\delta \in (0, T)$. -/
def cursorJumpsAt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) (t : ℝ) : Prop :=
  ∀ δ ∈ Ioo 0 (stationaryPeriod w hN),
    binCursor w (canonicalStationaryBinEvol w hN (t - δ)) i <
      binCursor w (canonicalStationaryBinEvol w hN t) i

/-- Definitional characterization of `cursorJumpsAt`. -/
theorem cursorJumpsAt_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (i : Fin N) (t : ℝ) :
    cursorJumpsAt w hN i t =
      ∀ δ ∈ Ioo 0 (stationaryPeriod w hN),
        binCursor w (canonicalStationaryBinEvol w hN (t - δ)) i <
          binCursor w (canonicalStationaryBinEvol w hN t) i := by
  unfold cursorJumpsAt; rfl

/-- Cursor $i$ jumps at time $t$ along $\widetilde{x}_\infty^{\mathrm{can}}$ if and only if
$\{t / T\} = \varphi_i(w)$. -/
@[simp, grind =]
theorem cursorJumpsAt_iff_fract_eq {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (i : Fin N) (t : ℝ) :
    cursorJumpsAt w hN i t ↔ Int.fract (t / stationaryPeriod w hN) = jumpPhase w hN i := by
  let T := stationaryPeriod w hN
  let τ := stationaryInv w hN (w.loc i)
  have hT : 0 < T := stationaryPeriod_pos w hN
  let u := (t - τ) / T
  have hu_eq : u = t / T - τ / T := by dsimp [u, T, τ]; ring
  have hfract_iff : Int.fract (t / T) = Int.fract (τ / T) ↔ Int.fract u = 0 := by
    rw [Int.fract_eq_fract, Int.fract_eq_zero_iff, hu_eq]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩
  rw [cursorJumpsAt_def, jumpPhase_apply, hfract_iff]
  simp_rw [binCursor_canonicalStationaryBinEvol]
  constructor
  · intro hjmp
    by_contra hne
    have hpos : 0 < Int.fract u := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm hne)
    let δ := min (T * Int.fract u / 2) (T / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_lt : δ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
    have hlt_floor := hjmp δ ⟨hδ_pos, hδ_lt⟩
    have hsub_ge : (⌊u⌋ : ℝ) ≤ (t - δ - τ) / T := by
      have h1 : (t - δ - τ) / T = u - δ / T := by dsimp [u]; ring
      have h2 : δ / T ≤ Int.fract u / 2 := (div_le_iff₀ hT).mpr (by
        calc δ ≤ T * Int.fract u / 2 := min_le_left _ _
          _ = Int.fract u / 2 * T := by ring)
      have h3 : (⌊u⌋ : ℝ) = u - Int.fract u := by
        linarith [Int.self_sub_floor u]
      linarith
    have hge_floor : ⌊u⌋ ≤ ⌊(t - δ - τ) / T⌋ := Int.le_floor.mpr hsub_ge
    exact (not_lt_of_ge hge_floor) hlt_floor
  · intro hzero δ hδ
    have hu_int : u = (⌊u⌋ : ℝ) := by linarith [Int.self_sub_floor u]
    have hlt_u : (t - δ - τ) / T < (⌊u⌋ : ℝ) := by
      have h1 : (t - δ - τ) / T = u - δ / T := by dsimp [u]; ring
      have h2 : 0 < δ / T := div_pos hδ.1 hT
      linarith
    exact Int.floor_lt.mpr hlt_u

/-- Two cursors have identical jump times along $\widetilde{x}_\infty^{\mathrm{can}}$ if and
only if they have the same jump phase. -/
theorem forall_cursorJumpsAt_iff_jumpPhase_eq {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (i j : Fin N) :
    (∀ t : ℝ, cursorJumpsAt w hN i t ↔ cursorJumpsAt w hN j t) ↔
      jumpPhase w hN i = jumpPhase w hN j := by
  simp_rw [cursorJumpsAt_iff_fract_eq]
  refine ⟨fun h ↦ ?_, fun h t ↦ by rw [h]⟩
  have hT : 0 < stationaryPeriod w hN := stationaryPeriod_pos w hN
  have hi := (h (jumpPhase w hN i * stationaryPeriod w hN)).mp (by
    rw [mul_div_cancel_right₀ _ hT.ne']
    exact Int.fract_eq_self.mpr (jumpPhase_mem_Ico w hN i))
  rwa [mul_div_cancel_right₀ _ hT.ne',
    Int.fract_eq_self.mpr (jumpPhase_mem_Ico w hN i)] at hi

/-- A parameter point $w \in P^{2N}$ has distinct jump phases if `jumpPhase w hN` is injective on
`Fin N` (equivalently, no two distinct cursors jump simultaneously). -/
def HasDistinctJumpPhases {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : Prop :=
  Function.Injective (jumpPhase w hN)

/-- Definitional characterization of `HasDistinctJumpPhases`. -/
theorem hasDistinctJumpPhases_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    HasDistinctJumpPhases w hN = Function.Injective (jumpPhase w hN) := by
  unfold HasDistinctJumpPhases; rfl

/-- Unfolding characterization of `HasDistinctJumpPhases`. -/
@[simp, grind =]
theorem hasDistinctJumpPhases_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} :
    HasDistinctJumpPhases w hN ↔ Function.Injective (jumpPhase w hN) := by
  rw [hasDistinctJumpPhases_def]

/-- Positive location scaling preserves `HasDistinctJumpPhases`. -/
@[grind =]
theorem hasDistinctJumpPhases_scaleLoc {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {c : ℝ} (hc : 0 < c) :
    HasDistinctJumpPhases (w.scaleLoc c hc) hN ↔ HasDistinctJumpPhases w hN := by
  simp only [hasDistinctJumpPhases_iff, Function.Injective, jumpPhase_scaleLoc]

/-- The connected distinct-jump parameter subset $Q^{2N} \subseteq P^{2N}$ (`main.tex:304`) of
parameters whose stationary downward closed graph $\mathrm{Gr}(\underline{a}, \underline{p})$ is
connected and whose stationary evolution has no simultaneous cursor jumps. -/
def connectedParamSpace (N : ℕ) (hN : 0 < N) : Set (ParamSpace N) :=
  { w : ParamSpace N | (stationaryDCGraph w hN).IsConnected ∧ HasDistinctJumpPhases w hN }

/-- Definitional characterization of `connectedParamSpace`. -/
theorem connectedParamSpace_def (N : ℕ) (hN : 0 < N) :
    connectedParamSpace N hN =
      { w : ParamSpace N | (stationaryDCGraph w hN).IsConnected ∧ HasDistinctJumpPhases w hN } := by
  unfold connectedParamSpace; rfl

/-- Membership characterization of `connectedParamSpace`. -/
@[simp, grind =]
theorem mem_connectedParamSpace_iff {N : ℕ} {hN : 0 < N} {w : ParamSpace N} :
    w ∈ connectedParamSpace N hN ↔
      (stationaryDCGraph w hN).IsConnected ∧ HasDistinctJumpPhases w hN := by
  rw [connectedParamSpace_def]; rfl

/-- Every parameter point in $P_G$ for a connected downward closed graph $G$ with distinct
cursor jump phases belongs to $Q^{2N}$. -/
theorem paramRegion_inter_distinctJump_subset_connectedParamSpace {N : ℕ} {G : DCGraph N}
    (hN : 0 < N) (hG : G.IsConnected) :
    paramRegion G hN ∩ { w : ParamSpace N | HasDistinctJumpPhases w hN } ⊆
      connectedParamSpace N hN := fun _ ⟨hw_reg, hw_dist⟩ ↦ by
  rw [mem_connectedParamSpace_iff, mem_paramRegion_iff.mp hw_reg]
  exact ⟨hG, hw_dist⟩

private lemma stationaryInv_loc_eq_of_fixed_point {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (tVec : Fin N → ℝ) (ht0 : 0 < tVec ⟨0, hN⟩) (ht_le : ∀ j : Fin N, tVec ⟨0, hN⟩ ≤ tVec j)
    (hfp : ∀ i : Fin N,
      w.loc i = ∑ j : Fin N, w.rate j * max (tVec i - tVec j + tVec ⟨0, hN⟩) 0)
    (i : Fin N) :
    stationaryInv w hN (w.loc i) = tVec i := by
  let yLim : ℝ → ℝ := rampStep w hN tVec
  have hcar : IsCarTrajectory yLim := isCarTrajectory_rampStep w hN ht_le
  have ht_inv : ∀ j : Fin N, trajInv yLim (w.loc j) = tVec j := fun j ↦
    (trajInv_eq_iff hcar (w.loc_pos j).le (ht0.trans_le (ht_le j)).le).mpr (by
      simpa only [yLim, rampStep_def] using (hfp j).symm)
  have hstat : IsStationaryTrajectory w hN yLim := by
    refine (isStationaryTrajectory_iff_isCarTrajectory w hN yLim).mpr ⟨hcar, fun t ht ↦ ?_⟩
    simp only [yLim, ht_inv]
  rw [stationaryInv_def]
  have hy_eq : EqOn yLim (stationaryTraj w hN) (Ici 0) := fun t ht ↦
    eq_stationaryTraj_of_isStationaryTrajectory hstat ht
  rw [← trajInv_congr hy_eq]
  exact ht_inv i

/-- Concrete $N = 3$ parameter point with $a = (1, 2, 3)$ and $p = (1, 1, 1)$ on the boundary of
$P_{L_3}$ outside $Q^6$, where cursors $0$ and $2$ jump simultaneously. -/
noncomputable def boundaryThreeParam : ParamSpace 3 :=
  ⟨(![1, 2, 3], ![1, 1, 1]), mem_paramSpace_iff.mpr ⟨
    fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩⟩

/-- Definitional formula for `boundaryThreeParam`. -/
theorem boundaryThreeParam_def :
    boundaryThreeParam =
      ⟨(![1, 2, 3], ![1, 1, 1]), mem_paramSpace_iff.mpr ⟨
        fun i ↦ by fin_cases i <;> norm_num,
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩⟩ := by
  unfold boundaryThreeParam; rfl

/-- Locations of `boundaryThreeParam`. -/
@[simp, grind =]
theorem boundaryThreeParam_loc (i : Fin 3) :
    boundaryThreeParam.loc i = (![1, 2, 3] : Fin 3 → ℝ) i := by
  rw [boundaryThreeParam_def, ParamSpace.mk_loc]

/-- Rates of `boundaryThreeParam`. -/
@[simp, grind =]
theorem boundaryThreeParam_rate (i : Fin 3) :
    boundaryThreeParam.rate i = (![1, 1, 1] : Fin 3 → ℝ) i := by
  rw [boundaryThreeParam_def, ParamSpace.mk_rate]

private lemma stationaryInv_boundaryThreeParam (i : Fin 3) :
    stationaryInv boundaryThreeParam (by omega) (boundaryThreeParam.loc i) =
      (![2 / 3, 1, 4 / 3] : Fin 3 → ℝ) i := by
  refine stationaryInv_loc_eq_of_fixed_point boundaryThreeParam (by omega)
    ![2 / 3, 1, 4 / 3] (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) (fun k ↦ ?_) i
  fin_cases k <;> simp [Fin.sum_univ_three]
  · norm_num
  · norm_num
  · norm_num

private noncomputable def boundaryThreePerturb (ε : ℝ) : ParamSpace 3 :=
  if h : 0 < ε ∧ ε < 1 / 2 then
    ⟨(![1, 2, 3 - ε], ![1, 1, 1]), mem_paramSpace_iff.mpr ⟨
      fun i ↦ by fin_cases i <;> norm_num; linarith [h.2],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | (dsimp; linarith [h.2]),
      fun i ↦ by fin_cases i <;> norm_num⟩⟩
  else boundaryThreeParam

private lemma stationaryInv_boundaryThreePerturb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (i : Fin 3) :
    stationaryInv (boundaryThreePerturb ε) (by omega) ((boundaryThreePerturb ε).loc i) =
      (![2 / 3 - ε / 9, 1 - ε / 9, 4 / 3 - 4 * ε / 9] : Fin 3 → ℝ) i := by
  have hw : boundaryThreePerturb ε =
      ⟨(![1, 2, 3 - ε], ![1, 1, 1]), mem_paramSpace_iff.mpr ⟨
        fun i ↦ by fin_cases i <;> norm_num; linarith,
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | (dsimp; linarith),
        fun i ↦ by fin_cases i <;> norm_num⟩⟩ := by
    dsimp [boundaryThreePerturb]
    rw [dite_eq_left ⟨hε0, hε1⟩]
  rw [hw]
  refine stationaryInv_loc_eq_of_fixed_point _ (by omega)
    ![2 / 3 - ε / 9, 1 - ε / 9, 4 / 3 - 4 * ε / 9] (by simp; linarith)
    (fun j ↦ by fin_cases j <;> simp <;> linarith) (fun k ↦ ?_) i
  fin_cases k <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ParamSpace.mk_loc, ParamSpace.mk_rate, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

/-- The $N = 3$ point `boundaryThreeParam` lies on the topological boundary of $P_{L_3}$ with
connected stationary graph, and cursors $0$ and $2$ share jump phase $0$, so
`HasDistinctJumpPhases` fails and `boundaryThreeParam ∉ Q^6`. -/
theorem boundaryThreeParam_mem_frontier_and_simultaneous_jump :
    boundaryThreeParam ∈ frontier (paramRegion (DCGraph.line 3) (by omega)) ∧
      (stationaryDCGraph boundaryThreeParam (by omega)).IsConnected ∧
      jumpPhase boundaryThreeParam (by omega) 0 = 0 ∧
      jumpPhase boundaryThreeParam (by omega) 2 = 0 ∧
      ¬ HasDistinctJumpPhases boundaryThreeParam (by omega) ∧
      boundaryThreeParam ∉ connectedParamSpace 3 (by omega) := by
  have hmem : boundaryThreeParam ∈ paramRegion (DCGraph.line 3) (by omega) := by
    rw [mem_paramRegion_iff]
    apply DCGraph.ext
    ext e
    rw [DCGraph.mem_edges_iff_adj, adj_stationaryDCGraph, DCGraph.mem_edges_line]
    have h012 : ∀ a b : Fin 3, a < b →
        ((stationaryInv boundaryThreeParam (by omega) (boundaryThreeParam.loc b) -
          stationaryInv boundaryThreeParam (by omega) (boundaryThreeParam.loc 0) <
          stationaryInv boundaryThreeParam (by omega) (boundaryThreeParam.loc a)) ↔
          b.val = a.val + 1) := by
      intro a b hab
      rw [stationaryInv_boundaryThreeParam, stationaryInv_boundaryThreeParam,
        stationaryInv_boundaryThreeParam]
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
    exact ⟨fun ⟨_, h⟩ ↦ (h012 e.src e.dst e.src_lt_dst).mp h,
      fun h ↦ ⟨e.src_lt_dst, (h012 e.src e.dst e.src_lt_dst).mpr h⟩⟩
  have hconn_line : (DCGraph.line 3).IsConnected := by
    rw [DCGraph.isConnected_iff_forall_adj_succ (by omega)]
    intro i hi
    rw [DCGraph.adj_line]
  have hconn : (stationaryDCGraph boundaryThreeParam (by omega)).IsConnected := by
    rw [mem_paramRegion_iff.mp hmem]
    exact hconn_line
  have hj0 : jumpPhase boundaryThreeParam (by omega) 0 = 0 := jumpPhase_zero _ _
  have hj2 : jumpPhase boundaryThreeParam (by omega) 2 = 0 := by
    rw [jumpPhase_apply, stationaryPeriod_def, stationaryInv_boundaryThreeParam 2,
      stationaryInv_boundaryThreeParam ⟨0, by omega⟩]
    norm_num [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num]
  have hnot_inj : ¬ HasDistinctJumpPhases boundaryThreeParam (by omega) := fun hinj ↦ by
    have h02 := hinj (hj0.trans hj2.symm)
    revert h02; decide
  have hnot_conn : boundaryThreeParam ∉ connectedParamSpace 3 (by omega) := fun hc ↦
    hnot_inj (mem_connectedParamSpace_iff.mp hc).2
  have hfront : boundaryThreeParam ∈ frontier (paramRegion (DCGraph.line 3) (by omega)) := by
    rw [frontier_eq_closure_inter_closure, mem_inter_iff]
    refine ⟨subset_closure hmem, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
    have ht : Tendsto (fun ε : ℝ ↦ (boundaryThreePerturb ε).val) (𝓝[>] 0)
        (𝓝 boundaryThreeParam.val) := by
      have heq : (fun ε : ℝ ↦ (boundaryThreePerturb ε).val) =ᶠ[𝓝[>] 0]
          fun ε : ℝ ↦ ((![1, 2, 3 - ε], ![1, 1, 1]) : (Fin 3 → ℝ) × (Fin 3 → ℝ)) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε h0 h1
        dsimp [boundaryThreePerturb]
        rw [dite_eq_left ⟨mem_Ioi.mp h0, mem_Iio.mp h1⟩]
      refine Tendsto.congr' heq.symm ?_
      have hloc : Continuous (fun ε : ℝ ↦ (![1, 2, 3 - ε] : Fin 3 → ℝ)) := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.sub continuous_id
      have hlim0 : (![1, 2, 3 - (0 : ℝ)] : Fin 3 → ℝ) = ![1, 2, 3] := by
        ext i; fin_cases i <;> norm_num
      have ht_loc : Tendsto (fun ε : ℝ ↦ (![1, 2, 3 - ε] : Fin 3 → ℝ)) (𝓝[>] 0)
          (𝓝 (![1, 2, 3] : Fin 3 → ℝ)) := by
        have h : Tendsto (fun ε : ℝ ↦ (![1, 2, 3 - ε] : Fin 3 → ℝ)) (𝓝[>] 0)
            (𝓝 (![1, 2, 3 - (0 : ℝ)] : Fin 3 → ℝ)) :=
          (hloc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        rwa [hlim0] at h
      rw [boundaryThreeParam_def, nhds_prod_eq]
      exact ht_loc.prodMk tendsto_const_nhds
    have hsub : Tendsto boundaryThreePerturb (𝓝[>] 0) (𝓝 boundaryThreeParam) :=
      tendsto_subtype_rng.mpr ht
    have h_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), boundaryThreePerturb ε ∈ U := hsub hU
    have h_exists := (h_mem.and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
    obtain ⟨ε, hεU, hε0, hε1⟩ := h_exists
    refine ⟨boundaryThreePerturb ε, hεU, fun hreg ↦ ?_⟩
    have hadj : (stationaryDCGraph (boundaryThreePerturb ε) (by omega)).adj 0 2 := by
      rw [adj_stationaryDCGraph]
      refine ⟨by decide, ?_⟩
      rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
        stationaryInv_boundaryThreePerturb hε0 hε1 2,
        stationaryInv_boundaryThreePerturb hε0 hε1 0]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]
      linarith [mem_Ioi.mp hε0]
    rw [mem_paramRegion_iff.mp hreg, DCGraph.adj_line] at hadj
    simp at hadj
  exact ⟨hfront, hconn, hj0, hj2, hnot_inj, hnot_conn⟩

/-- Concrete $N = 4$ parameter point with $a = (4/3, 3, 16/3, 8)$ and $p = (1, 1, 1, 1)$ in the
interior of $P_{L_4}$ with connected stationary graph, where cursors $0$ and $3$ jump
simultaneously. -/
noncomputable def interiorFourParam : ParamSpace 4 :=
  ⟨(![4 / 3, 3, 16 / 3, 8], ![1, 1, 1, 1]), mem_paramSpace_iff.mpr ⟨
    fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩⟩

/-- Definitional formula for `interiorFourParam`. -/
theorem interiorFourParam_def :
    interiorFourParam =
      ⟨(![4 / 3, 3, 16 / 3, 8], ![1, 1, 1, 1]), mem_paramSpace_iff.mpr ⟨
        fun i ↦ by fin_cases i <;> norm_num,
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩⟩ := by
  unfold interiorFourParam; rfl

/-- Locations of `interiorFourParam`. -/
@[simp, grind =]
theorem interiorFourParam_loc (i : Fin 4) :
    interiorFourParam.loc i = (![4 / 3, 3, 16 / 3, 8] : Fin 4 → ℝ) i := by
  rw [interiorFourParam_def, ParamSpace.mk_loc]

/-- Rates of `interiorFourParam`. -/
@[simp, grind =]
theorem interiorFourParam_rate (i : Fin 4) :
    interiorFourParam.rate i = (![1, 1, 1, 1] : Fin 4 → ℝ) i := by
  rw [interiorFourParam_def, ParamSpace.mk_rate]

private lemma stationaryInv_interiorFourParam (i : Fin 4) :
    stationaryInv interiorFourParam (by omega) (interiorFourParam.loc i) =
      (![1, 5 / 3, 7 / 3, 3] : Fin 4 → ℝ) i := by
  refine stationaryInv_loc_eq_of_fixed_point interiorFourParam (by omega)
    ![1, 5 / 3, 7 / 3, 3] (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) (fun k ↦ ?_) i
  fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num

/-- The $N = 4$ point `interiorFourParam` lies in the topological interior of $P_{L_4}$ with
connected stationary graph, yet cursors $0$ and $3$ share jump phase $0$, so
`HasDistinctJumpPhases` fails and `interiorFourParam ∉ Q^8`. -/
theorem interiorFourParam_mem_interior_and_simultaneous_jump :
    interiorFourParam ∈ interior (paramRegion (DCGraph.line 4) (by omega)) ∧
      (stationaryDCGraph interiorFourParam (by omega)).IsConnected ∧
      jumpPhase interiorFourParam (by omega) 0 = 0 ∧
      jumpPhase interiorFourParam (by omega) 3 = 0 ∧
      ¬ HasDistinctJumpPhases interiorFourParam (by omega) ∧
      interiorFourParam ∉ connectedParamSpace 4 (by omega) := by
  let U : Set (ParamSpace 4) :=
    (⋂ e : {e : DirectedEdge 4 // e ∈ (DCGraph.line 4).edges},
      { w : ParamSpace 4 |
        (∑ l : Fin 4 with e.1.src < l ∧ l ≤ e.1.dst, zParam w (by omega) l) <
          zParam w (by omega) ⟨0, by omega⟩ }) ∩
    (⋂ e : {e : DirectedEdge 4 // e ∉ (DCGraph.line 4).edges},
      { w : ParamSpace 4 |
        zParam w (by omega) ⟨0, by omega⟩ <
          ∑ l : Fin 4 with e.1.src < l ∧ l ≤ e.1.dst, zParam w (by omega) l })
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun e ↦ isOpen_lt
      (continuous_finsetSum _ fun l _ ↦ continuous_zParam_apply (by omega) l)
      (continuous_zParam_apply (by omega) ⟨0, by omega⟩)).inter
    (isOpen_iInter_of_finite fun e ↦ isOpen_lt
      (continuous_zParam_apply (by omega) ⟨0, by omega⟩)
      (continuous_finsetSum _ fun l _ ↦ continuous_zParam_apply (by omega) l))
  have hU_sub : U ⊆ paramRegion (DCGraph.line 4) (by omega) := by
    intro w ⟨h1, h2⟩
    rw [mem_iInter] at h1 h2
    rw [mem_paramRegion_iff]
    apply DCGraph.ext
    ext e
    rw [DCGraph.mem_edges_iff_adj, adj_stationaryDCGraph_iff_zParam, and_iff_right e.src_lt_dst]
    refine ⟨fun hlt ↦ ?_, fun he ↦ h1 ⟨e, he⟩⟩
    by_contra he
    exact absurd (lt_trans hlt (h2 ⟨e, he⟩)) (lt_irrefl _)
  have hz_val : ∀ l : Fin 4, zParam interiorFourParam (by omega) l =
      (![1, 2 / 3, 2 / 3, 2 / 3] : Fin 4 → ℝ) l := by
    intro l
    fin_cases l
    · rw [zParam_mk_zero, stationaryInv_interiorFourParam]; norm_num
    · rw [zParam_mk_succ _ _ 0 (by omega), stationaryInv_interiorFourParam,
        stationaryInv_interiorFourParam]; norm_num
    · rw [zParam_mk_succ _ _ 1 (by omega), stationaryInv_interiorFourParam,
        stationaryInv_interiorFourParam]; norm_num
    · rw [zParam_mk_succ _ _ 2 (by omega), stationaryInv_interiorFourParam,
        stationaryInv_interiorFourParam]; norm_num
  have h_in_U : interiorFourParam ∈ U := by
    refine ⟨mem_iInter.mpr fun ⟨⟨s, d, hsd⟩, he⟩ ↦ ?_,
      mem_iInter.mpr fun ⟨⟨s, d, hsd⟩, he⟩ ↦ ?_⟩
    · rw [DCGraph.mem_edges_line] at he
      dsimp only at he
      change (∑ l : Fin 4 with s < l ∧ l ≤ d, zParam interiorFourParam (by omega) l) <
        zParam interiorFourParam (by omega) ⟨0, by omega⟩
      simp_rw [hz_val]
      fin_cases s <;> fin_cases d <;>
        first | (dsimp only at he; exact absurd he (by decide)) |
          (simp only [Finset.sum_filter, Fin.sum_univ_four]; norm_num)
    · rw [DCGraph.mem_edges_line] at he
      dsimp only at he hsd
      change zParam interiorFourParam (by omega) ⟨0, by omega⟩ <
        ∑ l : Fin 4 with s < l ∧ l ≤ d, zParam interiorFourParam (by omega) l
      simp_rw [hz_val]
      fin_cases s <;> fin_cases d <;>
        first | (dsimp only at hsd; exact absurd hsd (by decide)) |
          (dsimp only at he; exact absurd he (by decide)) |
          (simp only [Finset.sum_filter, Fin.sum_univ_four]; norm_num)
  have hint : interiorFourParam ∈ interior (paramRegion (DCGraph.line 4) (by omega)) := by
    rw [← hU_open.interior_eq] at h_in_U
    exact interior_mono hU_sub h_in_U
  have hconn_line : (DCGraph.line 4).IsConnected := by
    rw [DCGraph.isConnected_iff_forall_adj_succ (by omega)]
    intro i hi
    rw [DCGraph.adj_line]
  have hconn : (stationaryDCGraph interiorFourParam (by omega)).IsConnected := by
    rw [mem_paramRegion_iff.mp (hU_sub h_in_U)]
    exact hconn_line
  have hj0 : jumpPhase interiorFourParam (by omega) 0 = 0 := jumpPhase_zero _ _
  have hj3 : jumpPhase interiorFourParam (by omega) 3 = 0 := by
    rw [jumpPhase_apply, stationaryPeriod_def, stationaryInv_interiorFourParam 3,
      stationaryInv_interiorFourParam ⟨0, by omega⟩]
    norm_num [show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num]
  have hnot_inj : ¬ HasDistinctJumpPhases interiorFourParam (by omega) := fun hinj ↦ by
    have h03 := hinj (hj0.trans hj3.symm)
    revert h03; decide
  have hnot_conn : interiorFourParam ∉ connectedParamSpace 4 (by omega) := fun hc ↦
    hnot_inj (mem_connectedParamSpace_iff.mp hc).2
  exact ⟨hint, hconn, hj0, hj3, hnot_inj, hnot_conn⟩

/-- Phase-only cyclic jump relation on `Fin N` attached to `w : ParamSpace N` (`0 < N`),
defined by pulling back `linearToCyclicRel` on `ℝ` along `jumpPhase w hN`. When
`HasDistinctJumpPhases w hN` holds (in particular for $w \in Q^{2N}$, `main.tex:304`), this is
the total cyclic order in which the cursors jump. -/
noncomputable def strictJumpCyclicOrder {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Fin N → Fin N → Fin N → Prop :=
  Order.Circular.comapRel (jumpPhase w hN) (Order.Circular.linearToCyclicRel (A := ℝ))

/-- Definitional formula for `strictJumpCyclicOrder`. -/
theorem strictJumpCyclicOrder_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    strictJumpCyclicOrder w hN =
      Order.Circular.comapRel (jumpPhase w hN) (Order.Circular.linearToCyclicRel (A := ℝ)) := by
  unfold strictJumpCyclicOrder; rfl

/-- Unfolding characterization of `strictJumpCyclicOrder`. -/
@[simp, grind =]
theorem strictJumpCyclicOrder_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {a b c : Fin N} :
    strictJumpCyclicOrder w hN a b c ↔
      Order.Circular.linearToCyclicRel
        (jumpPhase w hN a) (jumpPhase w hN b) (jumpPhase w hN c) := by
  rw [strictJumpCyclicOrder_def, Order.Circular.comapRel_iff]

/-- When `HasDistinctJumpPhases w hN` holds, `strictJumpCyclicOrder w hN` is a total cyclic
order on `Fin N`. -/
theorem HasDistinctJumpPhases.isTotalCyclicOrder_strictJumpCyclicOrder
    {N : ℕ} {w : ParamSpace N} {hN : 0 < N} (hd : HasDistinctJumpPhases w hN) :
    Order.Circular.IsTotalCyclicOrder (strictJumpCyclicOrder w hN) := by
  rw [strictJumpCyclicOrder_def]
  exact (Order.Circular.linearToCyclicRel_isTotalCyclicOrder ℝ).comap
    (hasDistinctJumpPhases_iff.mp hd)

/-- Tie-broken total cyclic jump order on `Fin N` attached to `w : ParamSpace N` (`0 < N`),
defined by pulling back `linearToCyclicRel` on the lexicographic linear order `ℝ ×ₗ Fin N`
along `i ↦ toLex (jumpPhase w hN i, i)`. -/
noncomputable def jumpCyclicOrder {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Fin N → Fin N → Fin N → Prop :=
  Order.Circular.comapRel (fun i : Fin N ↦ toLex (jumpPhase w hN i, i))
    (Order.Circular.linearToCyclicRel (A := ℝ ×ₗ Fin N))

/-- Definitional formula for `jumpCyclicOrder`. -/
theorem jumpCyclicOrder_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    jumpCyclicOrder w hN =
      Order.Circular.comapRel (fun i : Fin N ↦ toLex (jumpPhase w hN i, i))
        (Order.Circular.linearToCyclicRel (A := ℝ ×ₗ Fin N)) := by
  unfold jumpCyclicOrder; rfl

/-- Unfolding characterization of `jumpCyclicOrder`. -/
@[simp, grind =]
theorem jumpCyclicOrder_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {a b c : Fin N} :
    jumpCyclicOrder w hN a b c ↔
      Order.Circular.linearToCyclicRel
        (toLex (jumpPhase w hN a, a))
        (toLex (jumpPhase w hN b, b))
        (toLex (jumpPhase w hN c, c)) := by
  rw [jumpCyclicOrder_def, Order.Circular.comapRel_iff]

/-- `jumpCyclicOrder w hN` is always a total cyclic order on `Fin N` for every $w \in P^{2N}$,
even when cursor jumps coincide. -/
theorem isTotalCyclicOrder_jumpCyclicOrder {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Order.Circular.IsTotalCyclicOrder (jumpCyclicOrder w hN) := by
  have hinj : Function.Injective (fun i : Fin N ↦ toLex (jumpPhase w hN i, i)) := by
    intro i j hij
    exact congrArg (fun x : ℝ ×ₗ Fin N ↦ (ofLex x).2) hij
  exact (Order.Circular.linearToCyclicRel_isTotalCyclicOrder (ℝ ×ₗ Fin N)).comap hinj

/-- When `HasDistinctJumpPhases w hN` holds, `strictJumpCyclicOrder w hN` coincides with
`jumpCyclicOrder w hN`. -/
theorem HasDistinctJumpPhases.strictJumpCyclicOrder_eq_jumpCyclicOrder
    {N : ℕ} {w : ParamSpace N} {hN : 0 < N} (hd : HasDistinctJumpPhases w hN) :
    strictJumpCyclicOrder w hN = jumpCyclicOrder w hN := by
  ext a b c
  have hle_iff : ∀ u v : Fin N,
      toLex (jumpPhase w hN u, u) ≤ toLex (jumpPhase w hN v, v) ↔
        jumpPhase w hN u ≤ jumpPhase w hN v := fun u v ↦ by
    rw [Prod.Lex.le_iff]
    dsimp only [ofLex_toLex]
    refine ⟨fun h ↦ h.elim le_of_lt (fun ⟨heq, _⟩ ↦ le_of_eq heq), fun h ↦ ?_⟩
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (hd heq).le⟩
  simp only [strictJumpCyclicOrder_iff, jumpCyclicOrder_iff, Order.Circular.linearToCyclicRel_iff,
    hle_iff]

/-- When `HasDistinctJumpPhases w hN` holds, `jumpCyclicOrder w hN` coincides with the phase-only
pullback of `linearToCyclicRel` along `jumpPhase w hN`. -/
theorem jumpCyclicOrder_eq_comapRel_of_hasDistinctJumpPhases {N : ℕ} {w : ParamSpace N}
    {hN : 0 < N} (hd : HasDistinctJumpPhases w hN) :
    jumpCyclicOrder w hN =
      Order.Circular.comapRel (jumpPhase w hN) (Order.Circular.linearToCyclicRel (A := ℝ)) :=
  hd.strictJumpCyclicOrder_eq_jumpCyclicOrder.symm

end ConnectedParamAndJumpOrder

/-! ### 2. Reconstruction map $F_N$, Proposition 1.7, and surjectivity -/

section ReconstructionMap

/-- A list $l = (i_0, \ldots, i_{m-1})$ is a $Z$-chain if $Z(i_0, i_k, i_{k+1})$ holds for all
$1 \le k$ with $k + 1 < m$. By convention every list of length $\le 2$ is a $Z$-chain. -/
def IsZChain {X : Type*} (Z : X → X → X → Prop) (l : List X) : Prop :=
  ∀ k : ℕ, (hk0 : 1 ≤ k) → (hk1 : k + 1 < l.length) →
    Z (l[0]'(Nat.lt_of_lt_of_le (by omega) hk1.le))
      (l[k]'(Nat.lt_of_succ_lt hk1)) (l[k + 1]'hk1)

/-- Definitional characterization of `IsZChain`. -/
theorem isZChain_def {X : Type*} (Z : X → X → X → Prop) (l : List X) :
    IsZChain Z l =
      ∀ k : ℕ, (hk0 : 1 ≤ k) → (hk1 : k + 1 < l.length) →
        Z (l[0]'(Nat.lt_of_lt_of_le (by omega) hk1.le))
          (l[k]'(Nat.lt_of_succ_lt hk1)) (l[k + 1]'hk1) := by
  unfold IsZChain; rfl

/-- The empty list is vacuously a $Z$-chain. -/
@[simp]
theorem isZChain_nil {X : Type*} (Z : X → X → X → Prop) : IsZChain Z [] :=
  fun _ _ hk1 ↦ absurd hk1 (by simp)

/-- Every singleton list is vacuously a $Z$-chain. -/
@[simp]
theorem isZChain_singleton {X : Type*} (Z : X → X → X → Prop) (a : X) : IsZChain Z [a] :=
  fun _ _ hk1 ↦ absurd hk1 (by simp)

/-- Every pair list `[a, b]` is vacuously a $Z$-chain. -/
@[simp]
theorem isZChain_pair {X : Type*} (Z : X → X → X → Prop) (a b : X) : IsZChain Z [a, b] :=
  fun k hk0 hk1 ↦ by simp only [List.length_cons, List.length_nil] at hk1; omega

/-- A triple `[a, b, c]` is a $Z$-chain iff `Z a b c`. -/
@[simp]
theorem isZChain_three {X : Type*} (Z : X → X → X → Prop) (a b c : X) :
    IsZChain Z [a, b, c] ↔ Z a b c := by
  rw [isZChain_def]
  refine ⟨fun h ↦ h 1 le_rfl (by simp), fun h k hk0 hk1 ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hk1
  have hk : k = 1 := by omega
  subst hk
  exact h

/-- Taking a prefix preserves `IsZChain`. -/
theorem isZChain_take {X : Type*} {Z : X → X → X → Prop} {l : List X}
    (h : IsZChain Z l) (n : ℕ) : IsZChain Z (l.take n) := by
  rw [isZChain_def] at h ⊢
  intro k hk0 hk1
  rw [List.length_take] at hk1
  have hkn : k + 1 < n := lt_of_lt_of_le hk1 (min_le_left _ _)
  have hkl : k + 1 < l.length := lt_of_lt_of_le hk1 (min_le_right _ _)
  simpa only [List.getElem_take] using h k hk0 hkl

private lemma isPartialCyclicOrder_zChain_zero_lt {X : Type*} {Z : X → X → X → Prop}
    (hZ : Order.Circular.IsPartialCyclicOrder Z) {l : List X} (hl : l.Nodup)
    (hc : IsZChain Z l) :
    ∀ {s t : ℕ}, (hs : 0 < s) → (hst : s < t) → (ht : t < l.length) →
      Z (l[0]'(by omega)) (l[s]'(by omega)) (l[t]'ht) := by
  intro s t hs hst ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hst) with rfl | hst'
    · exact hc s hs ht
    · have ht' : t < l.length := Nat.lt_of_succ_lt ht
      have h1 := ih hst' ht'
      have h2 := hc t (by omega) ht
      have h0s : l[0] ≠ l[s] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl).mp h; omega
      have h0t : l[0] ≠ l[t] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl).mp h; omega
      have h0t1 : l[0] ≠ l[t + 1] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl).mp h; omega
      have hst_ne : l[s] ≠ l[t] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl).mp h; omega
      have hst1 : l[s] ≠ l[t + 1] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl).mp h; omega
      have htt1 : l[t] ≠ l[t + 1] := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl).mp h; omega
      exact (hZ.trans_distinct h0s h0t h0t1 hst_ne hst1 htt1 h1 h2).1

/-- Any three indices $r < s < t$ in a duplicate-free $Z$-chain under a partial cyclic order
satisfy $Z(l[r], l[s], l[t])$. -/
theorem isZChain_rel_of_lt {X : Type*} {Z : X → X → X → Prop}
    (hZ : Order.Circular.IsPartialCyclicOrder Z) {l : List X} (hl : l.Nodup)
    (hc : IsZChain Z l) {r s t : ℕ} (hrs : r < s) (hst : s < t) (ht : t < l.length) :
    Z (l[r]'(by omega)) (l[s]'(by omega)) (l[t]'ht) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
  · exact isPartialCyclicOrder_zChain_zero_lt hZ hl hc hrs hst ht
  · have h1 := isPartialCyclicOrder_zChain_zero_lt hZ hl hc hr hrs (by omega)
    have h2 := isPartialCyclicOrder_zChain_zero_lt hZ hl hc (hr.trans hrs) hst ht
    have h0r : l[0] ≠ l[r] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp h; omega
    have h0s : l[0] ≠ l[s] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp h; omega
    have h0t : l[0] ≠ l[t] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp h; omega
    have hrs_ne : l[r] ≠ l[s] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp h; omega
    have hrt_ne : l[r] ≠ l[t] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp h; omega
    have hst_ne : l[s] ≠ l[t] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp h; omega
    exact (hZ.trans_distinct h0r h0s h0t hrs_ne hrt_ne hst_ne h1 h2).2

/-- Dropping any prefix of a duplicate-free $Z$-chain yields a $Z$-chain under a partial cyclic
order. -/
theorem isZChain_drop {X : Type*} {Z : X → X → X → Prop}
    (hZ : Order.Circular.IsPartialCyclicOrder Z) {l : List X} (hl : l.Nodup)
    (hc : IsZChain Z l) (d : ℕ) : IsZChain Z (l.drop d) := by
  rw [isZChain_def]
  intro k hk0 hk1
  rw [List.length_drop] at hk1
  simp only [List.getElem_drop, Nat.add_zero]
  exact isZChain_rel_of_lt hZ hl hc (by omega) (by omega) (by omega)

/-- The consecutive vertex list `(i, i+1, ..., m)` in `Fin N`. -/
def intervalList (N : ℕ) (i m : Fin N) : List (Fin N) :=
  ((List.finRange N).drop i.val).take (m.val + 1 - i.val)

/-- Definitional formula for `intervalList`. -/
theorem intervalList_def (N : ℕ) (i m : Fin N) :
    intervalList N i m = ((List.finRange N).drop i.val).take (m.val + 1 - i.val) := by
  unfold intervalList; rfl

/-- Every `intervalList` is duplicate-free. -/
theorem nodup_intervalList (N : ℕ) (i m : Fin N) : (intervalList N i m).Nodup := by
  rw [intervalList_def]
  exact ((List.nodup_finRange N).drop).take

/-- Length of `intervalList N i m` when `i ≤ m`. -/
@[simp]
theorem length_intervalList {N : ℕ} {i m : Fin N} (him : i ≤ m) :
    (intervalList N i m).length = m.val + 1 - i.val := by
  rw [intervalList_def, List.length_take, List.length_drop, List.length_finRange]
  have hm := m.isLt
  have hi : i.val ≤ m.val := him
  omega

/-- Element lookup in `intervalList N i m`. -/
@[simp]
theorem getElem_intervalList {N : ℕ} {i m : Fin N} {k : ℕ}
    (hk : k < (intervalList N i m).length) :
    (intervalList N i m)[k] = ⟨i.val + k, by
      rw [intervalList_def, List.length_take, List.length_drop, List.length_finRange] at hk
      omega⟩ := by
  simp only [intervalList, List.getElem_take, List.getElem_drop, List.getElem_finRange]
  ext; rfl

private lemma intervalList_drop_eq {N : ℕ} {i i' m : Fin N} (hi : i ≤ i') (him : i' ≤ m) :
    (intervalList N i m).drop (i'.val - i.val) = intervalList N i' m := by
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · rw [List.length_drop, length_intervalList (hi.trans him), length_intervalList him]
    have h1 : i.val ≤ i'.val := hi
    have h2 : i'.val ≤ m.val := him
    omega
  · simp only [List.getElem_drop, getElem_intervalList]
    have h1 : i.val ≤ i'.val := hi
    ext; dsimp; omega

private lemma intervalList_take_eq {N : ℕ} {i m m' : Fin N} (him : i ≤ m) (hmm : m ≤ m') :
    (intervalList N i m').take (m.val + 1 - i.val) = intervalList N i m := by
  refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
  · rw [List.length_take, length_intervalList (him.trans hmm), length_intervalList him]
    have h1 : i.val ≤ m.val := him
    have h2 : m.val ≤ m'.val := hmm
    exact Nat.min_eq_left (by omega)
  · simp only [List.getElem_take, getElem_intervalList]

/-- Characterization of `IsZChain Z (intervalList N i m)` for `i ≤ m`. -/
theorem isZChain_intervalList_iff {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    {i m : Fin N} (him : i ≤ m) :
    IsZChain Z (intervalList N i m) ↔
      ∀ k : ℕ, (hk0 : i.val < k) → (hk1 : k + 1 ≤ m.val) →
        Z i ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  rw [isZChain_def]
  have hi : i.val ≤ m.val := him
  constructor
  · intro h k hk0 hk1
    have hlen : k - i.val + 1 < (intervalList N i m).length := by
      rw [length_intervalList him]; omega
    have hz := h (k - i.val) (by omega) hlen
    simp only [getElem_intervalList] at hz
    convert hz using 1
    · ext; dsimp; omega
    · ext; dsimp; omega
  · intro h d hd0 hd1
    rw [length_intervalList him] at hd1
    simp only [getElem_intervalList]
    have hi0 : (⟨i.val + 0, by omega⟩ : Fin N) = i := by ext; simp
    rw [hi0]
    exact h (i.val + d) (by omega) (by omega)

/-- For every `i : Fin N`, the singleton list `intervalList N i i` is a $Z$-chain. -/
theorem isZChain_intervalList_self {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop) (i : Fin N) :
    IsZChain Z (intervalList N i i) := by
  rw [isZChain_intervalList_iff Z le_rfl]
  intro k hk0 hk1; omega

/-- Every two-element interval `intervalList N i ⟨i.val + 1, hi⟩` is a $Z$-chain. -/
theorem isZChain_intervalList_succ {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    (i : Fin N) (hi : i.val + 1 < N) :
    IsZChain Z (intervalList N i ⟨i.val + 1, hi⟩) := by
  rw [isZChain_intervalList_iff Z (Fin.le_def.mpr (Nat.le_succ i.val))]
  intro k hk0 hk1; dsimp at hk1; omega

/-- $\beta_Z(i)$: the largest $m \in \{i, \ldots, N - 1\}$ such that $(i, i + 1, \ldots, m)$ is a
$Z$-chain. -/
noncomputable def betaZ {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop) (i : Fin N) : Fin N := by
  classical
  exact (Finset.univ.filter fun m : Fin N ↦
    i ≤ m ∧ IsZChain Z (intervalList N i m)).max'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, isZChain_intervalList_self Z i⟩⟩

/-- Definitional formula for `betaZ`. -/
theorem betaZ_def {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop) (i : Fin N) :
    betaZ Z i = by
      classical
      exact (Finset.univ.filter fun m : Fin N ↦
        i ≤ m ∧ IsZChain Z (intervalList N i m)).max'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, isZChain_intervalList_self Z i⟩⟩ := by
  unfold betaZ; rfl

/-- Always `i ≤ betaZ Z i`. -/
theorem le_betaZ {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop) (i : Fin N) :
    i ≤ betaZ Z i := by
  classical
  let S := Finset.univ.filter fun m : Fin N ↦ i ≤ m ∧ IsZChain Z (intervalList N i m)
  have hm := Finset.max'_mem S
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, isZChain_intervalList_self Z i⟩⟩
  rw [betaZ_def]
  exact (Finset.mem_filter.mp hm).2.1

/-- `intervalList N i (betaZ Z i)` is always a $Z$-chain. -/
theorem isZChain_intervalList_betaZ {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop) (i : Fin N) :
    IsZChain Z (intervalList N i (betaZ Z i)) := by
  classical
  let S := Finset.univ.filter fun m : Fin N ↦ i ≤ m ∧ IsZChain Z (intervalList N i m)
  have hm := Finset.max'_mem S
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, isZChain_intervalList_self Z i⟩⟩
  rw [betaZ_def]
  exact (Finset.mem_filter.mp hm).2.2

/-- Any $m \ge i$ whose interval forms a $Z$-chain satisfies $m \le \beta_Z(i)$. -/
theorem le_betaZ_of_isZChain {N : ℕ} {Z : Fin N → Fin N → Fin N → Prop} {i m : Fin N}
    (him : i ≤ m) (hc : IsZChain Z (intervalList N i m)) :
    m ≤ betaZ Z i := by
  classical
  rw [betaZ_def]
  exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, him, hc⟩)

/-- For $i \le m$, `intervalList N i m` is a $Z$-chain if and only if $m \le \beta_Z(i)$. -/
theorem isZChain_intervalList_iff_le_betaZ {N : ℕ} {Z : Fin N → Fin N → Fin N → Prop}
    {i m : Fin N} (him : i ≤ m) :
    IsZChain Z (intervalList N i m) ↔ m ≤ betaZ Z i := by
  refine ⟨le_betaZ_of_isZChain him, fun hmb ↦ ?_⟩
  rw [← intervalList_take_eq him hmb]
  exact isZChain_take (isZChain_intervalList_betaZ Z i) _

/-- Whenever `i.val + 1 < N`, `⟨i.val + 1, hi⟩ ≤ betaZ Z i`. -/
theorem succ_le_betaZ {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop) (i : Fin N)
    (hi : i.val + 1 < N) :
    ⟨i.val + 1, hi⟩ ≤ betaZ Z i :=
  le_betaZ_of_isZChain (Fin.le_def.mpr (Nat.le_succ i.val)) (isZChain_intervalList_succ Z i hi)

/-- For any partial cyclic order $Z$ on `Fin N`, `betaZ Z` is monotone. -/
theorem monotone_betaZ {N : ℕ} {Z : Fin N → Fin N → Fin N → Prop}
    (hZ : Order.Circular.IsPartialCyclicOrder Z) :
    Monotone (betaZ Z) := by
  intro i₁ i₂ hi
  rcases le_or_gt (betaZ Z i₁) i₂ with hle | hlt
  · exact hle.trans (le_betaZ Z i₂)
  · have hc := isZChain_drop hZ (nodup_intervalList N i₁ (betaZ Z i₁))
      (isZChain_intervalList_betaZ Z i₁) (i₂.val - i₁.val)
    rw [intervalList_drop_eq hi hlt.le] at hc
    exact le_betaZ_of_isZChain hlt.le hc

/-- Reconstruction map $F_N$: downward closed graph on `Fin N` associated with a total cyclic order
$Z$ via rightmost neighbor map `betaZ Z`. -/
noncomputable def circularDCGraph {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) : DCGraph N :=
  DCGraph.ofRightEnd (betaZ Z) (monotone_betaZ hZ.isPartialCyclicOrder) (le_betaZ Z)

/-- Definitional formula for `circularDCGraph`. -/
theorem circularDCGraph_def {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    circularDCGraph Z hZ =
      DCGraph.ofRightEnd (betaZ Z) (monotone_betaZ hZ.isPartialCyclicOrder) (le_betaZ Z) := by
  unfold circularDCGraph; rfl

/-- Rightmost neighbor map of `circularDCGraph Z hZ` is `betaZ Z`. -/
@[simp, grind =]
theorem rightEnd_circularDCGraph {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    (circularDCGraph Z hZ).rightEnd = betaZ Z := by
  rw [circularDCGraph_def, DCGraph.rightEnd_ofRightEnd]

/-- Adjacency characterization of `circularDCGraph Z hZ`. -/
@[simp, grind =]
theorem adj_circularDCGraph_iff {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (i j : Fin N) :
    (circularDCGraph Z hZ).adj i j ↔ i < j ∧ j ≤ betaZ Z i := by
  rw [circularDCGraph_def, DCGraph.adj_ofRightEnd]

/-- Every `circularDCGraph Z hZ` contains the path graph `DCGraph.line N`. -/
theorem line_le_circularDCGraph {N : ℕ} (Z : Fin N → Fin N → Fin N → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    DCGraph.line N ≤ circularDCGraph Z hZ := by
  rw [DCGraph.le_iff_rightEnd_le, rightEnd_circularDCGraph]
  intro i
  rw [DCGraph.rightEnd_line]
  split_ifs with hi
  · exact succ_le_betaZ Z i hi
  · exact le_betaZ Z i

/-- Every `circularDCGraph Z hZ` (`0 < N`) is connected. -/
theorem circularDCGraph_isConnected {N : ℕ} (hN : 0 < N)
    (Z : Fin N → Fin N → Fin N → Prop) (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    (circularDCGraph Z hZ).IsConnected := by
  rw [DCGraph.isConnected_iff_lt_rightEnd hN, rightEnd_circularDCGraph]
  intro i hi
  exact lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self i.val)) (succ_le_betaZ Z i hi)

/-- If `(i, ..., m)` is a $Z$-chain under a total cyclic order $Z$ and either `m` is the last
vertex or $Z(m, i, m + 1)$ wraps past $i$ with $i < m$, then $\beta_Z(i) = m$. -/
theorem betaZ_eq_of_wrap {N : ℕ} {Z : Fin N → Fin N → Fin N → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) {i m : Fin N} (him : i ≤ m)
    (hc : IsZChain Z (intervalList N i m))
    (hstop : m.val + 1 = N ∨ ∃ hm : m.val + 1 < N, i < m ∧ Z m i ⟨m.val + 1, hm⟩) :
    betaZ Z i = m := by
  refine le_antisymm ?_ (le_betaZ_of_isZChain him hc)
  rcases hstop with hlast | ⟨hm, him_lt, hwrap⟩
  · exact Fin.le_def.mpr (by have hb := (betaZ Z i).isLt; omega)
  · by_contra! hlt
    have hm1_le : ⟨m.val + 1, hm⟩ ≤ betaZ Z i := Fin.le_def.mpr hlt
    have hle1 : i ≤ ⟨m.val + 1, hm⟩ := him.trans (Fin.le_def.mpr (Nat.le_succ _))
    have hc1 := (isZChain_intervalList_iff_le_betaZ hle1).mpr hm1_le
    have hzm := (isZChain_intervalList_iff Z (Fin.le_def.mpr (by dsimp; omega))).mp hc1 m.val
      (Fin.lt_def.mp him_lt) le_rfl
    have hanti := hZ.isPartialCyclicOrder.antisymm hzm hwrap
    rcases hanti with h1 | h2 | h3
    · exact absurd h1 him_lt.ne
    · have := congrArg Fin.val h2; dsimp at this; omega
    · have := congrArg Fin.val h3; dsimp at this; omega

/-- Whenever $\beta_Z(i) + 1 < N$ for a total cyclic order $Z$, we have $i < \beta_Z(i)$ and the
wrapping triple $Z(\beta_Z(i), i, \beta_Z(i) + 1)$. -/
theorem betaZ_wrap {N : ℕ} {Z : Fin N → Fin N → Fin N → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (i : Fin N)
    (hm : (betaZ Z i).val + 1 < N) :
    i < betaZ Z i ∧ Z (betaZ Z i) i ⟨(betaZ Z i).val + 1, hm⟩ := by
  let m := betaZ Z i
  have hm_lt : i < m := by
    rcases eq_or_lt_of_le (le_betaZ Z i) with heq | hlt
    · exfalso
      have hsucc := Fin.le_def.mp (succ_le_betaZ Z i (by rw [← heq] at hm; exact hm))
      dsimp at hsucc
      change i.val + 1 ≤ m.val at hsucc
      have heqv : i.val = m.val := congrArg Fin.val heq
      omega
    · exact hlt
  refine ⟨hm_lt, ?_⟩
  by_contra hnot
  have hzm : Z i m ⟨m.val + 1, hm⟩ :=
    (hZ.total i m ⟨m.val + 1, hm⟩).resolve_right hnot
  have hc1 : IsZChain Z (intervalList N i ⟨m.val + 1, hm⟩) := by
    rw [isZChain_intervalList_iff Z ((le_betaZ Z i).trans (Fin.le_def.mpr (Nat.le_succ _)))]
    intro k hk0 hk1
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk1) with hk_eq | hk_lt
    · have hkm : (⟨k, by omega⟩ : Fin N) = m := by ext; exact hk_eq
      have hkm1 : (⟨k + 1, by omega⟩ : Fin N) = ⟨m.val + 1, hm⟩ := by ext; dsimp; omega
      rw [hkm, hkm1]
      exact hzm
    · exact (isZChain_intervalList_iff Z (le_betaZ Z i)).mp
        (isZChain_intervalList_betaZ Z i) k hk0 (Nat.succ_le_of_lt hk_lt)
  have hle := Fin.le_def.mp (le_betaZ_of_isZChain
    ((le_betaZ Z i).trans (Fin.le_def.mpr (Nat.le_succ _))) hc1)
  change m.val + 1 ≤ m.val at hle
  omega

private lemma strictMono_stationaryInv_loc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    StrictMono (fun i : Fin N ↦ stationaryInv w hN (w.loc i)) := by
  intro i j hij
  suffices ∀ d : ℕ, ∀ (a : Fin N) (ha : a.val + d + 1 < N),
      stationaryInv w hN (w.loc a) < stationaryInv w hN (w.loc ⟨a.val + d + 1, ha⟩) by
    have hijv : i.val < j.val := hij
    have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin N) = j := by
      ext; dsimp; omega
    simpa [hj_eq] using this (j.val - i.val - 1) i (by omega)
  intro d
  induction d with
  | zero =>
    intro a ha
    have hz := zParam_mk_succ w hN a.val ha
    have hpos := zParam_pos w hN ⟨a.val + 1, ha⟩
    have ha_eq : (⟨a.val, Nat.lt_of_succ_lt ha⟩ : Fin N) = a := by ext; rfl
    rw [ha_eq] at hz
    change stationaryInv w hN (w.loc a) < stationaryInv w hN (w.loc ⟨a.val + 1, ha⟩)
    linarith
  | succ d ih =>
    intro a ha
    have h1 := ih a (by omega)
    have hz := zParam_mk_succ w hN (a.val + d + 1) (by omega)
    have hpos := zParam_pos w hN ⟨a.val + d + 1 + 1, by omega⟩
    have ha1 : (⟨a.val + d + 1, Nat.lt_of_succ_lt ha⟩ : Fin N) = ⟨a.val + d + 1, by omega⟩ := rfl
    rw [ha1] at hz
    have h2 : stationaryInv w hN (w.loc ⟨a.val + d + 1, by omega⟩) <
        stationaryInv w hN (w.loc ⟨a.val + (d + 1) + 1, ha⟩) := by
      have heq : (⟨a.val + (d + 1) + 1, ha⟩ : Fin N) = ⟨a.val + d + 1 + 1, ha⟩ := by
        ext; dsimp; omega
      rw [heq]; linarith
    exact h1.trans h2

private lemma linearToCyclicRel_fract_lex {N : ℕ} {a b c : Fin N} {u v w : ℝ}
    (huv : u ≤ v) (hvw : v < w) (hwu : w < u + 1) (htie : u = v → a < b) :
    Order.Circular.linearToCyclicRel
      (toLex (Int.fract u, a)) (toLex (Int.fract v, b)) (toLex (Int.fract w, c)) := by
  let k : ℤ := ⌊u⌋
  have hku : (k : ℝ) ≤ u := Int.floor_le u
  have huk1 : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  have hfu : Int.fract u = u - (k : ℝ) := by
    rw [← Int.self_sub_floor u]
  have hle_lex : ∀ {p q : ℝ} {x y : Fin N}, p ≤ q → (p = q → x < y) →
      toLex (p, x) ≤ toLex (q, y) := fun hpq hxy ↦ by
    rw [Prod.Lex.le_iff]
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact Or.inr ⟨rfl, (hxy rfl).le⟩
    · exact Or.inl hlt
  have hlt_lex : ∀ {p q : ℝ} {x y : Fin N}, p < q → toLex (p, x) ≤ toLex (q, y) :=
    fun hpq ↦ Prod.Lex.le_iff.mpr (Or.inl hpq)
  rw [Order.Circular.linearToCyclicRel_iff]
  rcases lt_or_ge w ((k : ℝ) + 1) with hw1 | hw1
  · have hfv : Int.fract v = v - (k : ℝ) := by
      rw [← Int.self_sub_floor v, Int.floor_eq_iff.mpr ⟨hku.trans huv, hvw.trans hw1⟩]
    have hfw : Int.fract w = w - (k : ℝ) := by
      rw [← Int.self_sub_floor w, Int.floor_eq_iff.mpr ⟨hku.trans (huv.trans hvw.le), hw1⟩]
    refine Or.inl ⟨hle_lex (by linarith) (fun h ↦ htie (by linarith)), hlt_lex (by linarith)⟩
  · have hfw : Int.fract w = w - ((k + 1 : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor w, Int.floor_eq_iff.mpr]
      push_cast
      exact ⟨hw1, by linarith⟩
    rcases lt_or_ge v ((k : ℝ) + 1) with hv1 | hv1
    · have hfv : Int.fract v = v - (k : ℝ) := by
        rw [← Int.self_sub_floor v, Int.floor_eq_iff.mpr ⟨hku.trans huv, hv1⟩]
      refine Or.inr (Or.inr ⟨hlt_lex ?_, hle_lex (by linarith) (fun h ↦ htie (by linarith))⟩)
      push_cast at hfw
      linarith
    · have hfv : Int.fract v = v - ((k + 1 : ℤ) : ℝ) := by
        rw [← Int.self_sub_floor v, Int.floor_eq_iff.mpr]
        push_cast
        exact ⟨hv1, by linarith⟩
      refine Or.inr (Or.inl ⟨hlt_lex (by linarith), hlt_lex ?_⟩)
      push_cast at hfw
      linarith

/-- Proposition 1.7 for arbitrary parameters with connected
stationary graph: the reconstruction map $F_N$ sends the tie-broken cursor jump cyclic order
`jumpCyclicOrder w hN` back to `stationaryDCGraph w hN`, without requiring distinct jump phases. -/
theorem circularDCGraph_jumpCyclicOrder_eq_of_isConnected {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    (hw : (stationaryDCGraph w hN).IsConnected) :
    circularDCGraph (jumpCyclicOrder w hN) (isTotalCyclicOrder_jumpCyclicOrder w hN) =
      stationaryDCGraph w hN := by
  let G := stationaryDCGraph w hN
  let Z := jumpCyclicOrder w hN
  let hZ := isTotalCyclicOrder_jumpCyclicOrder w hN
  let T := stationaryPeriod w hN
  have hT : 0 < T := stationaryPeriod_pos w hN
  let x : Fin N → ℝ := fun i ↦ stationaryInv w hN (w.loc i) / T
  have hx_mono : StrictMono x := fun i j hij ↦
    div_lt_div_of_pos_right (strictMono_stationaryInv_loc w hN hij) hT
  have hx_adj : ∀ i j : Fin N, i < j → (G.adj i j ↔ x j < x i + 1) := fun i j hij ↦ by
    rw [adj_stationaryDCGraph, and_iff_right hij, ← stationaryPeriod_def w hN]
    dsimp only [x]
    constructor <;> intro h
    · have h1 := div_lt_div_of_pos_right h hT
      rw [sub_div, div_self hT.ne'] at h1
      linarith
    · have h1 : stationaryInv w hN (w.loc j) / T - stationaryInv w hN (w.loc i) / T < 1 := by
        linarith
      rw [← sub_div, div_lt_one hT] at h1
      linarith
  rw [← DCGraph.ofRightEnd_rightEnd (stationaryDCGraph w hN), circularDCGraph_def]
  congr 1
  funext i
  let j := G.rightEnd i
  have hj_ge : i ≤ j := G.le_rightEnd i
  have hxj : x j < x i + 1 := by
    rcases eq_or_lt_of_le hj_ge with heq | hlt
    · rw [← heq]; linarith
    · exact (hx_adj i j hlt).mp (DCGraph.adj_iff_lt_and_le_rightEnd.mpr ⟨hlt, le_rfl⟩)
  have hchain : IsZChain Z (intervalList N i j) := by
    rw [isZChain_intervalList_iff Z hj_ge]
    intro k hk0 hk1
    have h1 : x i < x ⟨k, by omega⟩ := hx_mono (Fin.lt_def.mpr hk0)
    have h2 : x ⟨k, by omega⟩ < x ⟨k + 1, by omega⟩ :=
      hx_mono (Fin.lt_def.mpr (Nat.lt_succ_self k))
    have h3 : x ⟨k + 1, by omega⟩ ≤ x j := hx_mono.monotone (Fin.le_def.mpr hk1)
    dsimp only [Z]
    rw [jumpCyclicOrder_iff, jumpPhase_apply, jumpPhase_apply, jumpPhase_apply]
    exact linearToCyclicRel_fract_lex h1.le h2 (h3.trans_lt hxj) (fun h ↦ absurd h h1.ne)
  refine betaZ_eq_of_wrap hZ hj_ge hchain ?_
  by_cases hjN : j.val + 1 = N
  · exact Or.inl hjN
  · have hjN' : j.val + 1 < N := by omega
    refine Or.inr ⟨hjN', ?_, ?_⟩
    · exact (DCGraph.isConnected_iff_lt_rightEnd hN).mp hw i (by
        have := Fin.le_def.mp hj_ge; omega)
    · let j₁ : Fin N := ⟨j.val + 1, hjN'⟩
      have hij_lt : i < j := (DCGraph.isConnected_iff_lt_rightEnd hN).mp hw i (by
        have := Fin.le_def.mp hj_ge; omega)
      have hij₁ : i < j₁ := hij_lt.trans (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
      have hnot_adj : ¬ G.adj i j₁ := fun hadj ↦ by
        have hle := Fin.le_def.mp (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2
        dsimp [j₁] at hle; change j.val + 1 ≤ j.val at hle; omega
      have hxi1 : x i + 1 ≤ x j₁ := by
        rwa [hx_adj i j₁ hij₁, not_lt] at hnot_adj
      have hadj_succ : G.adj j j₁ :=
        (DCGraph.isConnected_iff_forall_adj_succ hN).mp hw j hjN'
      have hxj1 : x j₁ < x j + 1 := (hx_adj j j₁ (Nat.lt_succ_self j.val)).mp hadj_succ
      have hfract : Int.fract (x j₁ - 1) = Int.fract (x j₁) :=
        Int.fract_eq_fract.mpr ⟨-1, by push_cast; ring⟩
      have hz_rot : Z i j₁ j := by
        dsimp only [Z]
        rw [jumpCyclicOrder_iff, jumpPhase_apply, jumpPhase_apply, jumpPhase_apply, ← hfract]
        exact linearToCyclicRel_fract_lex (by linarith) (by linarith) hxj
          (fun _ ↦ hij₁)
      exact hZ.isPartialCyclicOrder.cyclic_right hz_rot

/-- Proposition 1.7: for every $w \in Q^{2N}$, the
reconstruction map $F_N$ sends the tie-broken cursor jump cyclic order `jumpCyclicOrder w hN`
back to the stationary downward closed graph `stationaryDCGraph w hN`. -/
theorem circularDCGraph_jumpCyclicOrder_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    (hw : w ∈ connectedParamSpace N hN) :
    circularDCGraph (jumpCyclicOrder w hN) (isTotalCyclicOrder_jumpCyclicOrder w hN) =
      stationaryDCGraph w hN :=
  circularDCGraph_jumpCyclicOrder_eq_of_isConnected (mem_connectedParamSpace_iff.mp hw).1

/-- Proposition 1.7 (`\label{prop:mapfactorialCatalan}`, `main.tex:306-313`): for every
$w \in Q^{2N}$, the reconstruction map $F_N$ sends the strict cursor jump cyclic order
`strictJumpCyclicOrder w hN` back to the stationary downward closed graph
`stationaryDCGraph w hN`. -/
theorem circularDCGraph_strictJumpCyclicOrder_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    (hw : w ∈ connectedParamSpace N hN) :
    circularDCGraph (strictJumpCyclicOrder w hN)
        (mem_connectedParamSpace_iff.mp hw).2.isTotalCyclicOrder_strictJumpCyclicOrder =
      stationaryDCGraph w hN := by
  have heq : strictJumpCyclicOrder w hN = jumpCyclicOrder w hN :=
    (mem_connectedParamSpace_iff.mp hw).2.strictJumpCyclicOrder_eq_jumpCyclicOrder
  refine Eq.trans ?_ (circularDCGraph_jumpCyclicOrder_eq hw)
  apply DCGraph.ext
  ext e
  simp only [DCGraph.mem_edges_iff_adj, adj_circularDCGraph_iff, heq]

private lemma stepZeroUpdate_pos {N : ℕ} (hN : 0 < N) (w₀ : ParamSpace N) (t : ℝ)
    (k : Fin N) :
    0 < Function.update w₀.step ⟨0, hN⟩ (w₀.step ⟨0, hN⟩ + max t 0) k := by
  by_cases hk : k = ⟨0, hN⟩
  · subst hk; rw [Function.update_self]; linarith [w₀.step_pos ⟨0, hN⟩, le_max_right t 0]
  · rw [Function.update_of_ne hk]; exact w₀.step_pos k

private noncomputable def stepZeroPerturb {N : ℕ} (hN : 0 < N) (w₀ : ParamSpace N) (t : ℝ) :
    ParamSpace N :=
  ParamSpace.ofStepRate
    (Function.update w₀.step ⟨0, hN⟩ (w₀.step ⟨0, hN⟩ + max t 0))
    w₀.rate (stepZeroUpdate_pos hN w₀ t) w₀.rate_pos

private lemma stepZeroPerturb_zero {N : ℕ} (hN : 0 < N) (w₀ : ParamSpace N) :
    stepZeroPerturb hN w₀ 0 = w₀ := by
  apply ParamSpace.ext
  · rw [stepZeroPerturb, ParamSpace.ofStepRate_loc]
    have hupd : Function.update w₀.step ⟨0, hN⟩ (w₀.step ⟨0, hN⟩ + max (0 : ℝ) 0) =
        w₀.step := by
      ext k
      by_cases hk : k = ⟨0, hN⟩
      · subst hk; simp [Function.update_self]
      · rw [Function.update_of_ne hk]
    rw [hupd, w₀.partialSumDist_step]
  · rw [stepZeroPerturb, ParamSpace.ofStepRate_rate]

private lemma continuous_stepZeroPerturb {N : ℕ} (hN : 0 < N) (w₀ : ParamSpace N) :
    Continuous (stepZeroPerturb hN w₀) := by
  have hstep : Continuous (fun t : ℝ ↦
      Function.update w₀.step ⟨0, hN⟩ (w₀.step ⟨0, hN⟩ + max t 0)) := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = ⟨0, hN⟩
    · subst hk; simp only [Function.update_self]
      exact continuous_const.add (continuous_id.max continuous_const)
    · simp only [Function.update_of_ne hk]; exact continuous_const
  have hf_eq : stepZeroPerturb hN w₀ = fun t ↦
      ⟨(partialSumDist (Function.update w₀.step ⟨0, hN⟩ (w₀.step ⟨0, hN⟩ + max t 0)),
          w₀.rate),
        mem_paramSpace_iff_stepDist.mpr
          ⟨by simpa only [stepDist_partialSumDist] using stepZeroUpdate_pos hN w₀ t,
            w₀.rate_pos⟩⟩ :=
    funext fun t ↦ ParamSpace.ofStepRate_def _ _ _ _
  rw [hf_eq]
  exact ((continuous_partialSumDist.comp hstep).prodMk continuous_const).subtype_mk _

private lemma edge_sum_zParam_local {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {i j : Fin N}
    (hij : i < j) :
    (∑ l : Fin N with i < l ∧ l ≤ j, zParam w hN l) =
      stationaryInv w hN (w.loc j) - stationaryInv w hN (w.loc i) := by
  have hsub : (Finset.univ.filter fun l : Fin N ↦ l ≤ i) ⊆
      (Finset.univ.filter fun l : Fin N ↦ l ≤ j) := fun l hl ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.trans hij.le
  have hsdiff : (Finset.univ.filter fun l : Fin N ↦ l ≤ j) \
      (Finset.univ.filter fun l : Fin N ↦ l ≤ i) =
      (Finset.univ.filter fun l : Fin N ↦ i < l ∧ l ≤ j) := by
    ext l; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hadd := Finset.sum_sdiff hsub (f := zParam w hN)
  rw [hsdiff, sum_le_zParam_eq_stationaryInv w hN i,
    sum_le_zParam_eq_stationaryInv w hN j] at hadd
  linarith

private lemma phaseDiff_eq_of_mem_paramRegion {N : ℕ} {G : DCGraph N} {w : ParamSpace N}
    {hN : 0 < N} (hw : w ∈ paramRegion G hN) (e : DirectedEdge N) :
    (stationaryInv w hN (w.loc e.dst) - stationaryInv w hN (w.loc e.src)) /
        stationaryPeriod w hN =
      1 - tildeEdgeZDenom G w e +
        tildeEdgeZDenom G w e * (tildeEdgeZFormula G w hN e / zFormula G w hN ⟨0, hN⟩) := by
  have hnum : stationaryInv w hN (w.loc e.dst) - stationaryInv w hN (w.loc e.src) =
      edgeZFormula G w hN e := by
    rw [← edge_sum_zParam_local w hN e.src_lt_dst, edgeZFormula_eq_sum]
    exact Finset.sum_congr rfl fun l _ ↦ zParam_eq_zFormula_of_mem_paramRegion hw l
  have hden : stationaryPeriod w hN = zFormula G w hN ⟨0, hN⟩ := by
    rw [stationaryPeriod_def, ← zParam_mk_zero w hN, zParam_eq_zFormula_of_mem_paramRegion hw]
  have hz0 : zFormula G w hN ⟨0, hN⟩ ≠ 0 := (zFormula_zero_pos G w hN).ne'
  have hD : tildeEdgeZDenom G w e ≠ 0 := (tildeEdgeZDenom_pos G w e).ne'
  have hmul : (zFormula G w hN ⟨0, hN⟩ - tildeEdgeZFormula G w hN e) * tildeEdgeZDenom G w e =
      zFormula G w hN ⟨0, hN⟩ - edgeZFormula G w hN e := by
    have h1 := congrArg (· * tildeEdgeZDenom G w e) (zFormula_zero_sub_tildeEdgeZFormula G w hN e)
    rwa [div_mul_cancel₀ _ hD] at h1
  rw [hnum, hden]
  field_simp [hz0, hD]
  linarith

private lemma phaseDiff_lt_of_stepZero_lt {N : ℕ} {G : DCGraph N} {hN : 0 < N}
    {w₁ w₂ : ParamSpace N} (hw₁ : w₁ ∈ paramRegion G hN) (hw₂ : w₂ ∈ paramRegion G hN)
    (hrate : w₁.rate = w₂.rate) (hstep_ne : ∀ l : Fin N, l ≠ ⟨0, hN⟩ → w₁.step l = w₂.step l)
    (hstep_zero : w₁.step ⟨0, hN⟩ < w₂.step ⟨0, hN⟩) (e : DirectedEdge N) :
    (stationaryInv w₂ hN (w₂.loc e.dst) - stationaryInv w₂ hN (w₂.loc e.src)) /
        stationaryPeriod w₂ hN <
      (stationaryInv w₁ hN (w₁.loc e.dst) - stationaryInv w₁ hN (w₁.loc e.src)) /
        stationaryPeriod w₁ hN := by
  have hD_eq : tildeEdgeZDenom G w₁ e = tildeEdgeZDenom G w₂ e := by
    simp only [tildeEdgeZDenom_def, hrate]
  have hC_eq : tildeEdgeZFormula G w₁ hN e = tildeEdgeZFormula G w₂ hN e := by
    rw [tildeEdgeZFormula_eq_sum_fEdgeCoeff, tildeEdgeZFormula_eq_sum_fEdgeCoeff]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hl0 : l ≠ ⟨0, hN⟩ := fun h ↦ by
      have hlt := Fin.lt_def.mp hl; have hv : l.val = 0 := congrArg Fin.val h; omega
    rw [fEdgeCoeff_def, fEdgeCoeff_def, hrate, hstep_ne l hl0]
  have hC_pos : 0 < tildeEdgeZFormula G w₁ hN e := by
    rw [tildeEdgeZFormula_eq_sum_fEdgeCoeff]
    have hs_lt : e.src.val + 1 < N :=
      Nat.lt_of_le_of_lt (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt
    refine Finset.sum_pos'
      (fun l _ ↦ mul_nonneg (fEdgeCoeff_nonneg G w₁ e l) (w₁.step_pos l).le)
      ⟨⟨e.src.val + 1, hs_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩,
        mul_pos (fEdgeCoeff_succ_src_pos G w₁ e hs_lt) (w₁.step_pos _)⟩
  have hz0_lt : zFormula G w₁ hN ⟨0, hN⟩ < zFormula G w₂ hN ⟨0, hN⟩ := by
    rw [zFormula_zero_eq_sum_f1Coeff, zFormula_zero_eq_sum_f1Coeff]
    refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩
    · have hf : f1Coeff G w₁ hN l = f1Coeff G w₂ hN l := by
        rw [f1Coeff_def, f1Coeff_def, hrate]
      by_cases hl0 : l = ⟨0, hN⟩
      · subst hl0; rw [hf]
        exact mul_le_mul_of_nonneg_left hstep_zero.le (f1Coeff_nonneg G w₂ hN ⟨0, hN⟩)
      · rw [hf, hstep_ne l hl0]
    · rw [show f1Coeff G w₁ hN ⟨0, hN⟩ = f1Coeff G w₂ hN ⟨0, hN⟩ by
        rw [f1Coeff_def, f1Coeff_def, hrate]]
      exact mul_lt_mul_of_pos_left hstep_zero (f1Coeff_zero_pos G w₂ hN)
  rw [phaseDiff_eq_of_mem_paramRegion hw₁ e, phaseDiff_eq_of_mem_paramRegion hw₂ e,
    ← hD_eq, ← hC_eq]
  have hdiv : tildeEdgeZFormula G w₁ hN e / zFormula G w₂ hN ⟨0, hN⟩ <
      tildeEdgeZFormula G w₁ hN e / zFormula G w₁ hN ⟨0, hN⟩ :=
    div_lt_div_of_pos_left hC_pos (zFormula_zero_pos G w₁ hN) hz0_lt
  have hmul := mul_lt_mul_of_pos_left hdiv (tildeEdgeZDenom_pos G w₁ e)
  linarith

/-- For every connected downward closed graph $G \in \mathrm{DC}_N$ ($0 < N$), there exists a
parameter point $w \in P_G \cap Q^{2N}$ (with distinct cursor jump phases). -/
theorem exists_mem_connectedParamSpace_and_mem_paramRegion {N : ℕ} (hN : 0 < N)
    {G : DCGraph N} (hG : G.IsConnected) :
    ∃ w ∈ paramRegion G hN, w ∈ connectedParamSpace N hN := by
  obtain ⟨w₀, hw₀_int⟩ := nonempty_interior_paramRegion N hN G
  let w : ℝ → ParamSpace N := stepZeroPerturb hN w₀
  let U : Set ℝ := w ⁻¹' interior (paramRegion G hN)
  have hU_open : IsOpen U := isOpen_interior.preimage (continuous_stepZeroPerturb hN w₀)
  have h0_mem : (0 : ℝ) ∈ U := by
    change stepZeroPerturb hN w₀ 0 ∈ interior (paramRegion G hN)
    rwa [stepZeroPerturb_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hIcc_mem : ∀ t ∈ Icc (0 : ℝ) δ, w t ∈ paramRegion G hN := fun t ht ↦ by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  let φ : DirectedEdge N → ℝ → ℝ := fun e t ↦
    (stationaryInv (w t) hN ((w t).loc e.dst) - stationaryInv (w t) hN ((w t).loc e.src)) /
      stationaryPeriod (w t) hN
  have hφ_anti : ∀ e : DirectedEdge N, StrictAntiOn (φ e) (Icc (0 : ℝ) δ) := by
    intro e t₁ ht₁ t₂ ht₂ ht_lt
    refine phaseDiff_lt_of_stepZero_lt (hIcc_mem t₁ ht₁) (hIcc_mem t₂ ht₂) ?_ ?_ ?_ e
    · simp only [w, stepZeroPerturb, ParamSpace.ofStepRate_rate]
    · intro l hl
      simp only [w, stepZeroPerturb, ParamSpace.ofStepRate_step]
      rw [Function.update_of_ne hl, Function.update_of_ne hl]
    · simp only [w, stepZeroPerturb, ParamSpace.ofStepRate_step, Function.update_self,
        max_eq_left ht₁.1, max_eq_left ht₂.1]
      linarith
  let bad : Set ℝ := ⋃ (e : DirectedEdge N) (z : ℤ), { t ∈ Icc (0 : ℝ) δ | φ e t = (z : ℝ) }
  have hbad_count : bad.Countable := by
    refine Set.countable_iUnion fun e ↦ Set.countable_iUnion fun z ↦ ?_
    exact Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ ↦
      (hφ_anti e).injOn ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm)
  have hIcc_uncount : ¬ (Icc (0 : ℝ) δ).Countable := fun hc ↦ by
    have hle := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_Icc_real hδ] at hle
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
  have hex : ∃ t ∈ Icc (0 : ℝ) δ, t ∉ bad := by
    by_contra hnone; push Not at hnone; exact hIcc_uncount (hbad_count.mono hnone)
  obtain ⟨t, ht_Icc, ht_nbad⟩ := hex
  refine ⟨w t, hIcc_mem t ht_Icc, ?_⟩
  refine paramRegion_inter_distinctJump_subset_connectedParamSpace hN hG ⟨hIcc_mem t ht_Icc, ?_⟩
  have h_of_lt : ∀ {a b : Fin N}, a < b → jumpPhase (w t) hN a = jumpPhase (w t) hN b → False := by
    intro a b hab heq
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp (by simpa only [jumpPhase_apply] using heq.symm)
    have hφ_eq : φ (DirectedEdge.mk' a b hab) t = (z : ℝ) := by
      dsimp only [φ]
      rw [DirectedEdge.src_mk', DirectedEdge.dst_mk', sub_div]
      exact hz
    exact ht_nbad (Set.mem_iUnion.mpr ⟨DirectedEdge.mk' a b hab,
      Set.mem_iUnion.mpr ⟨z, ht_Icc, hφ_eq⟩⟩)
  intro a b heq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd heq (fun h ↦ h_of_lt hab h)
  · rfl
  · exact absurd heq.symm (fun h ↦ h_of_lt hba h)

/-- Surjectivity of $F_N$: every connected downward closed graph $G$ on `Fin N` ($0 < N$) lies
in the image of `circularDCGraph` (realized by a point in $P_G \cap Q^{2N}$). -/
theorem surjective_circularDCGraph {N : ℕ} (hN : 0 < N) {G : DCGraph N} (hG : G.IsConnected) :
    ∃ (Z : Fin N → Fin N → Fin N → Prop) (hZ : Order.Circular.IsTotalCyclicOrder Z),
      circularDCGraph Z hZ = G := by
  obtain ⟨w, hw_reg, hw_conn⟩ := exists_mem_connectedParamSpace_and_mem_paramRegion hN hG
  refine ⟨strictJumpCyclicOrder w hN,
    (mem_connectedParamSpace_iff.mp hw_conn).2.isTotalCyclicOrder_strictJumpCyclicOrder, ?_⟩
  rw [circularDCGraph_strictJumpCyclicOrder_eq hw_conn, mem_paramRegion_iff.mp hw_reg]

/-- Strict parameter-realization surjectivity of $F_N$ (`main.tex:315`): every connected
downward closed graph $G$ on `Fin N` ($0 < N$) arises from `strictJumpCyclicOrder w hN` for some
$w \in P_G \cap Q^{2N}$. -/
theorem surjective_circularDCGraph_strict {N : ℕ} (hN : 0 < N) {G : DCGraph N}
    (hG : G.IsConnected) :
    ∃ (w : ParamSpace N) (hw : w ∈ connectedParamSpace N hN),
      w ∈ paramRegion G hN ∧
        circularDCGraph (strictJumpCyclicOrder w hN)
            (mem_connectedParamSpace_iff.mp hw).2.isTotalCyclicOrder_strictJumpCyclicOrder =
          G := by
  obtain ⟨w, hw_reg, hw_conn⟩ := exists_mem_connectedParamSpace_and_mem_paramRegion hN hG
  exact ⟨w, hw_conn, hw_reg, by
    rw [circularDCGraph_strictJumpCyclicOrder_eq hw_conn, mem_paramRegion_iff.mp hw_reg]⟩

end ReconstructionMap

end Papers.arxiv_2504_00301

end

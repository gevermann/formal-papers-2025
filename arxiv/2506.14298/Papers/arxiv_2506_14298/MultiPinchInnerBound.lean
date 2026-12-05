module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.SinglePinchUplink
public import Papers.arxiv_2506_14298.ArrayGainAsymptotics

/-!
# Multiple-Pinch Uplink Capacity Inner Bound (`arXiv:2506.14298`)

Element-wise alternating optimization, uniform one-dimensional grid search, monotone coordinate
sweeps with convergence and finite-step stabilization, and the rate-profile uplink capacity inner
bound for a multiple-pinch pinching-antenna system (PASS) with $N$ activated pinching antennas,
covering the inner-bound part of Section III-D-1:

1. **Element-wise subproblem**: coordinate-update subproblem over
   $[q_0, q_{\max}] \setminus \text{spacing violations}$, equivalence with maximizing
   `elemUpdateMaxMinObj`, existence of optimal updates, and exact coordinate sweeps `algo1Sweep`
   with monotone convergence of the rate-profile objective.
2. **Uniform 1D grid search and grid-feasible sweeps**: discretization $\mathcal{Q}$ of
   $[q_0, q_{\max}]$, spacing-violation grid $\mathcal{Q}_n$, grid-feasible beamformers
   `IsGridFeasibleBeamformer`, discrete coordinate sweeps `algo1GridSweep`, monotone non-decrease,
   finite-step objective stabilization, and convergence as the iteration count tends to $\infty$.
3. **Capacity region inner bound**:
   $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}}
   \subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}$
   for general feasible families and Algorithm 1 iterates (`algo1Sweep` and `algo1GridSweep`),
   exactness $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}} =
   \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$
   when $N = 1$, and a concrete grid-feasible witness on `benchConfig` ($N = 2$, $Q = 10000$).

All proofs use standard Lean axioms.

## Main declarations

- `elemUpdateBeamformer`, `IsElemSubproblemCoordFeasible`,
  `isFeasibleBeamformer_elemUpdateBeamformer_iff`, `IsElemSubproblemFeasible`,
  `IsElemSubproblemOptimal`, `exists_isElemSubproblemOptimal`, `elemSubproblemOptPos`,
  `elemSubproblemOptPos_def` (in `Papers.arxiv_2506_14298`).
- `uniformGridPoint`, `uniformGridFinset`, `uniformGridSet`, `spacingViolationGrid`,
  `feasibleGridFinset`, `IsGridFeasibleBeamformer`, `mem_feasibleGridFinset_self`,
  `elemGridSearchObj`, `elemGridSearchPos`, `elemGridSearchPos_spec`,
  `elemGridSearchPos_spec_Icc`.
- `algo1SweepPrefix`, `algo1Sweep`, `rateProfileMaxMinObj_le_algo1Sweep`,
  `monotone_rateProfileMaxMinObj_algo1_iterate`,
  `exists_tendsto_rateProfileMaxMinObj_algo1_iterate`.
- `algo1GridSweepPrefix`, `algo1GridSweep`, `isGridFeasibleBeamformer_algo1GridSweep`,
  `elemGridSearchObj_le_algo1GridSweep`, `rateProfileMaxMinObj_le_algo1GridSweep`,
  `monotone_rateProfileMaxMinObj_algo1Grid_iterate`,
  `exists_stabilize_algo1Grid_iterate`,
  `exists_tendsto_rateProfileMaxMinObj_algo1Grid_iterate`.
- `uplinkInnerBoundOfBeamformers`, `uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion`,
  `algo1SweepInnerBound_subset_uplinkCapacityRegion`,
  `algo1GridInnerBound_subset_uplinkCapacityRegion`,
  `uplinkInnerBound_single_eq_uplinkCapacityRegion`, `benchConfig_gridFeasible_nonempty`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section III-D-1: element-wise
  subproblem, uniform grid search, Algorithm 1, and uplink capacity region inner bound.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology
open Filter

/-! ### Element-wise subproblem and uniform 1D grid search (Section III-D-1) -/

/-- Beamformer obtained from `q` by updating coordinate `n` to `x` while keeping all other
antenna coordinates fixed. -/
def elemUpdateBeamformer {N : ℕ} (q : Fin N → ℝ) (n : Fin N) (x : ℝ) : Fin N → ℝ :=
  Function.update q n x

/-- Definitional unfolding of `elemUpdateBeamformer`. -/
lemma elemUpdateBeamformer_def {N : ℕ} (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemUpdateBeamformer q n x = Function.update q n x := rfl

/-- Evaluating `elemUpdateBeamformer q n x` at `n` yields `x`. -/
@[simp] lemma elemUpdateBeamformer_self {N : ℕ} (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemUpdateBeamformer q n x n = x := by
  rw [elemUpdateBeamformer_def]
  exact Function.update_self n x q

/-- Evaluating `elemUpdateBeamformer q n x` at `i ≠ n` yields `q i`. -/
@[simp] lemma elemUpdateBeamformer_of_ne {N : ℕ} (q : Fin N → ℝ) {n i : Fin N} (h : i ≠ n)
    (x : ℝ) :
    elemUpdateBeamformer q n x i = q i := by
  rw [elemUpdateBeamformer_def]
  exact Function.update_of_ne h x q

/-- Updating coordinate `n` to its existing value `q n` leaves `q` unchanged. -/
@[simp] lemma elemUpdateBeamformer_eq_self {N : ℕ} (q : Fin N → ℝ) (n : Fin N) :
    elemUpdateBeamformer q n (q n) = q := by
  rw [elemUpdateBeamformer_def]
  exact Function.update_eq_self n q

/-- Continuity of `x ↦ elemUpdateBeamformer q n x`. -/
lemma continuous_elemUpdateBeamformer {N : ℕ} (q : Fin N → ℝ) (n : Fin N) :
    Continuous (elemUpdateBeamformer q n) := by
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i = n
  · subst hi
    simp only [elemUpdateBeamformer_self]
    exact continuous_id
  · simp only [elemUpdateBeamformer_of_ne q hi]
    exact continuous_const

/-- First-decoded user rate $\mathcal{R}_{1,n}^{\mathrm{U}}(\bm{\pi}, x, \mathbf{p}^\star)$
when coordinate `n` of `q` is set to `x`. -/
def elemUpdateFirstRate (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) : ℝ :=
  sicFirstRate c (elemUpdateBeamformer q n x) ord P₁ P₂

/-- Second-decoded user rate $\mathcal{R}_{2,n}^{\mathrm{U}}(\bm{\pi}, x, \mathbf{p}^\star)$
when coordinate `n` of `q` is set to `x`. -/
def elemUpdateSecondRate (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) : ℝ :=
  sicSecondRate c (elemUpdateBeamformer q n x) ord P₁ P₂

/-- Max-min objective $\min_{k \in \{1,2\}} \alpha_k^{-1} \mathcal{R}_{k,n}^{\mathrm{U}}
(\bm{\pi}, x, \mathbf{p}^\star)$ for the element-wise subproblem. -/
def elemUpdateMaxMinObj (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) : ℝ :=
  rateProfileMaxMinObj c ord α P₁ P₂ (elemUpdateBeamformer q n x)

/-- Definitional unfolding of `elemUpdateFirstRate`. -/
lemma elemUpdateFirstRate_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemUpdateFirstRate c ord P₁ P₂ q n x =
      sicFirstRate c (elemUpdateBeamformer q n x) ord P₁ P₂ := rfl

/-- Definitional unfolding of `elemUpdateSecondRate`. -/
lemma elemUpdateSecondRate_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemUpdateSecondRate c ord P₁ P₂ q n x =
      sicSecondRate c (elemUpdateBeamformer q n x) ord P₁ P₂ := rfl

/-- Definitional unfolding of `elemUpdateMaxMinObj`. -/
lemma elemUpdateMaxMinObj_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemUpdateMaxMinObj c ord α P₁ P₂ q n x =
      rateProfileMaxMinObj c ord α P₁ P₂ (elemUpdateBeamformer q n x) := rfl

/-- Coordinate feasibility predicate for the element-wise subproblem:
$x \in [q_0, q_{\max}]$ and $\lvert x - q_{n'} \rvert \ge \Delta$ for all $n' \ne n$. -/
def IsElemSubproblemCoordFeasible (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (n : Fin N) (x : ℝ) : Prop :=
  x ∈ Set.Icc c.q₀ c.qₘₐₓ ∧ ∀ n' : Fin N, n' ≠ n → c.Δ ≤ |x - q n'|

/-- Definitional unfolding of `IsElemSubproblemCoordFeasible`. -/
lemma isElemSubproblemCoordFeasible_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (n : Fin N) (x : ℝ) :
    IsElemSubproblemCoordFeasible c q n x ↔
      x ∈ Set.Icc c.q₀ c.qₘₐₓ ∧ ∀ n' : Fin N, n' ≠ n → c.Δ ≤ |x - q n'| := Iff.rfl

/-- Starting from a feasible beamformer `q`, `elemUpdateBeamformer q n x` is feasible if and
only if `IsElemSubproblemCoordFeasible c q n x` holds. -/
theorem isFeasibleBeamformer_elemUpdateBeamformer_iff (c : WaveguideConfig) {N : ℕ}
    {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) (n : Fin N) (x : ℝ) :
    IsFeasibleBeamformer c (elemUpdateBeamformer q n x) ↔
      IsElemSubproblemCoordFeasible c q n x := by
  constructor
  · intro hupd
    have hx := hupd.1 n
    rw [elemUpdateBeamformer_self] at hx
    refine ⟨hx, fun n' hn' ↦ ?_⟩
    simpa [elemUpdateBeamformer_def, hn'] using hupd.2 n n' hn'.symm
  · rintro ⟨hxIcc, hxsep⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i = n
      · subst hi
        simpa using hxIcc
      · simpa [hi] using hq.1 i
    · by_cases hi : i = n
      · subst hi
        simpa [hij.symm] using hxsep j hij.symm
      · by_cases hj : j = n
        · subst hj
          simpa [hi, abs_sub_comm] using hxsep i hi
        · simpa [hi, hj] using hq.2 i j hij

/-- Any feasible beamformer `q` is coordinate-feasible at its current entry `q n`. -/
lemma isElemSubproblemCoordFeasible_self (c : WaveguideConfig) {N : ℕ} {q : Fin N → ℝ}
    (hq : IsFeasibleBeamformer c q) (n : Fin N) :
    IsElemSubproblemCoordFeasible c q n (q n) :=
  (isFeasibleBeamformer_elemUpdateBeamformer_iff c hq n (q n)).mp (by simpa using hq)

/-- The coordinate-feasible set `{x | IsElemSubproblemCoordFeasible c q n x}` is compact. -/
lemma isCompact_isElemSubproblemCoordFeasible (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (n : Fin N) :
    IsCompact {x : ℝ | IsElemSubproblemCoordFeasible c q n x} := by
  have heq : {x : ℝ | IsElemSubproblemCoordFeasible c q n x} =
      Set.Icc c.q₀ c.qₘₐₓ ∩
        ⋂ (n' : Fin N) (_ : n' ≠ n), {x : ℝ | c.Δ ≤ |x - q n'|} := by
    ext x
    simp [IsElemSubproblemCoordFeasible]
  rw [heq]
  refine isCompact_Icc.inter_right (isClosed_iInter fun n' ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))

/-- Feasibility predicate for the element-wise rate-profile subproblem. -/
def IsElemSubproblemFeasible (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x R : ℝ) : Prop :=
  IsElemSubproblemCoordFeasible c q n x ∧ 0 ≤ R ∧
    α * R ≤ elemUpdateFirstRate c ord P₁ P₂ q n x ∧
    (1 - α) * R ≤ elemUpdateSecondRate c ord P₁ P₂ q n x

/-- Optimality predicate for the element-wise rate-profile subproblem. -/
def IsElemSubproblemOptimal (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (xOpt ROpt : ℝ) : Prop :=
  IsElemSubproblemFeasible c ord α P₁ P₂ q n xOpt ROpt ∧
    ∀ x R, IsElemSubproblemFeasible c ord α P₁ P₂ q n x R → R ≤ ROpt

/-- Definitional unfolding of `IsElemSubproblemFeasible`. -/
lemma isElemSubproblemFeasible_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x R : ℝ) :
    IsElemSubproblemFeasible c ord α P₁ P₂ q n x R ↔
      IsElemSubproblemCoordFeasible c q n x ∧ 0 ≤ R ∧
        α * R ≤ elemUpdateFirstRate c ord P₁ P₂ q n x ∧
        (1 - α) * R ≤ elemUpdateSecondRate c ord P₁ P₂ q n x := Iff.rfl

/-- Definitional unfolding of `IsElemSubproblemOptimal`. -/
lemma isElemSubproblemOptimal_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (xOpt ROpt : ℝ) :
    IsElemSubproblemOptimal c ord α P₁ P₂ q n xOpt ROpt ↔
      IsElemSubproblemFeasible c ord α P₁ P₂ q n xOpt ROpt ∧
        ∀ x R, IsElemSubproblemFeasible c ord α P₁ P₂ q n x R → R ≤ ROpt := Iff.rfl

/-- Equivalence between the element-wise rate-profile subproblem and maximizing
`elemUpdateMaxMinObj` for `α ∈ (0, 1)`. -/
theorem isElemSubproblemOptimal_iff_isMaxOn (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq)
    (q : Fin N → ℝ) (n : Fin N) (xOpt ROpt : ℝ) :
    IsElemSubproblemOptimal c ord α P₁ P₂ q n xOpt ROpt ↔
      IsElemSubproblemCoordFeasible c q n xOpt ∧
        ROpt = elemUpdateMaxMinObj c ord α P₁ P₂ q n xOpt ∧
        IsMaxOn (elemUpdateMaxMinObj c ord α P₁ P₂ q n)
          {x | IsElemSubproblemCoordFeasible c q n x} xOpt := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hfeas_iff : ∀ x R, IsElemSubproblemFeasible c ord α P₁ P₂ q n x R ↔
      IsElemSubproblemCoordFeasible c q n x ∧ 0 ≤ R ∧
        R ≤ elemUpdateMaxMinObj c ord α P₁ P₂ q n x := by
    intro x R
    rw [isElemSubproblemFeasible_def, elemUpdateMaxMinObj_def, elemUpdateFirstRate_def,
      elemUpdateSecondRate_def, rateProfileMaxMinObj_def, le_min_iff,
      ← le_inv_mul_iff₀ hα.1, ← le_inv_mul_iff₀ h1α]
  have hobj_nn : ∀ x, 0 ≤ elemUpdateMaxMinObj c ord α P₁ P₂ q n x := by
    intro x
    rw [elemUpdateMaxMinObj_def, rateProfileMaxMinObj_def, le_min_iff]
    exact ⟨mul_nonneg (inv_nonneg.mpr hα.1.le)
        (sicFirstRate_nonneg c _ ord hP₁ hP₂ hσ),
      mul_nonneg (inv_nonneg.mpr h1α.le) (sicSecondRate_nonneg c _ ord hP₁ hP₂ hσ)⟩
  constructor
  · rintro ⟨hfeas, hmax⟩
    rw [hfeas_iff] at hfeas
    rcases hfeas with ⟨hxOpt, _, hRle⟩
    have hle : ∀ x, IsElemSubproblemCoordFeasible c q n x →
        elemUpdateMaxMinObj c ord α P₁ P₂ q n x ≤ ROpt := by
      intro x hx
      exact hmax x _ ((hfeas_iff x _).mpr ⟨hx, hobj_nn x, le_rfl⟩)
    have hReq : ROpt = elemUpdateMaxMinObj c ord α P₁ P₂ q n xOpt :=
      le_antisymm hRle (hle xOpt hxOpt)
    refine ⟨hxOpt, hReq, fun x hx ↦ ?_⟩
    rw [← hReq]
    exact hle x hx
  · rintro ⟨hxOpt, hReq, hmax⟩
    refine ⟨(hfeas_iff xOpt ROpt).mpr ⟨hxOpt, hReq ▸ hobj_nn xOpt, hReq.le⟩, ?_⟩
    intro x R hfeas
    rw [hfeas_iff] at hfeas
    exact hfeas.2.2.trans (hReq ▸ hmax hfeas.1)

/-- Existence of an optimal solution `(xOpt, ROpt)` to the element-wise subproblem for every
feasible beamformer `q` and every `α ∈ [0, 1]`. -/
theorem exists_isElemSubproblemOptimal (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    (ord : DecodingOrder) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q)
    (n : Fin N) :
    ∃ xOpt ROpt : ℝ, IsElemSubproblemOptimal c ord α P₁ P₂ q n xOpt ROpt := by
  have hcomp := isCompact_isElemSubproblemCoordFeasible c q n
  have hne : {x : ℝ | IsElemSubproblemCoordFeasible c q n x}.Nonempty :=
    ⟨q n, isElemSubproblemCoordFeasible_self c hq n⟩
  have hcont_upd := continuous_elemUpdateBeamformer q n
  rcases hα.1.eq_or_lt with rfl | hα0
  · have hcont : Continuous (elemUpdateSecondRate c ord P₁ P₂ q n) :=
      (continuous_sicSecondRate c ord hc.d_pos hc.σSq_pos hP₁ hP₂).comp hcont_upd
    obtain ⟨xOpt, hxOpt, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    refine ⟨xOpt, elemUpdateSecondRate c ord P₁ P₂ q n xOpt, ?_⟩
    rw [isElemSubproblemOptimal_def, isElemSubproblemFeasible_def]
    refine ⟨⟨hxOpt, sicSecondRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos, ?_, by linarith⟩, ?_⟩
    · rw [elemUpdateFirstRate_def]
      simpa using sicFirstRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos
    · intro x R hfeas
      rw [isElemSubproblemFeasible_def] at hfeas
      have h1 : R ≤ elemUpdateSecondRate c ord P₁ P₂ q n x := by linarith [hfeas.2.2.2]
      exact h1.trans (hmax hfeas.1)
  · rcases hα.2.eq_or_lt with rfl | hα1
    · have hcont : Continuous (elemUpdateFirstRate c ord P₁ P₂ q n) :=
      (continuous_sicFirstRate c ord hc.d_pos hc.σSq_pos hP₁ hP₂).comp hcont_upd
      obtain ⟨xOpt, hxOpt, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
      refine ⟨xOpt, elemUpdateFirstRate c ord P₁ P₂ q n xOpt, ?_⟩
      rw [isElemSubproblemOptimal_def, isElemSubproblemFeasible_def]
      refine ⟨⟨hxOpt, sicFirstRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos, by linarith, ?_⟩, ?_⟩
      · rw [elemUpdateSecondRate_def]
        simpa using sicSecondRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos
      · intro x R hfeas
        rw [isElemSubproblemFeasible_def] at hfeas
        have h1 : R ≤ elemUpdateFirstRate c ord P₁ P₂ q n x := by linarith [hfeas.2.2.1]
        exact h1.trans (hmax hfeas.1)
    · have hαIoo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
      have hcont : Continuous (elemUpdateMaxMinObj c ord α P₁ P₂ q n) :=
        (continuous_rateProfileMaxMinObj c ord α hc.d_pos hc.σSq_pos hP₁ hP₂).comp hcont_upd
      obtain ⟨xOpt, hxOpt, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
      refine ⟨xOpt, elemUpdateMaxMinObj c ord α P₁ P₂ q n xOpt, ?_⟩
      exact (isElemSubproblemOptimal_iff_isMaxOn c ord hαIoo hP₁ hP₂ hc.σSq_pos q n _ _).mpr
        ⟨hxOpt, rfl, hmax⟩

/-- Optimal coordinate selector for the element-wise subproblem. -/
noncomputable def elemSubproblemOptPos (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) (ord : DecodingOrder) (n : Fin N) : ℝ :=
  (exists_isElemSubproblemOptimal c hc ord hα hP₁ hP₂ hq n).choose

/-- Definitional unfolding of `elemSubproblemOptPos`. -/
lemma elemSubproblemOptPos_def (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) (ord : DecodingOrder) (n : Fin N) :
    elemSubproblemOptPos c hc hα hP₁ hP₂ hq ord n =
      (exists_isElemSubproblemOptimal c hc ord hα hP₁ hP₂ hq n).choose := rfl

/-- `elemSubproblemOptPos` preserves beamformer feasibility. -/
theorem isFeasibleBeamformer_elemSubproblemOptPos (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q)
    (ord : DecodingOrder) (n : Fin N) :
    IsFeasibleBeamformer c
      (elemUpdateBeamformer q n (elemSubproblemOptPos c hc hα hP₁ hP₂ hq ord n)) := by
  rw [isFeasibleBeamformer_elemUpdateBeamformer_iff c hq]
  exact (exists_isElemSubproblemOptimal c hc ord hα hP₁ hP₂ hq n).choose_spec.choose_spec.1.1

/-- Single coordinate update via `elemSubproblemOptPos` never decreases `rateProfileMaxMinObj`
for `α ∈ (0, 1)`. -/
theorem rateProfileMaxMinObj_le_elemSubproblemOptPos (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q)
    (ord : DecodingOrder) (n : Fin N) :
    rateProfileMaxMinObj c ord α P₁ P₂ q ≤
      rateProfileMaxMinObj c ord α P₁ P₂
        (elemUpdateBeamformer q n
          (elemSubproblemOptPos c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ hq ord n)) := by
  have hopt := (exists_isElemSubproblemOptimal c hc ord ⟨hα.1.le, hα.2.le⟩
    hP₁ hP₂ hq n).choose_spec.choose_spec
  rw [isElemSubproblemOptimal_iff_isMaxOn c ord hα hP₁ hP₂ hc.σSq_pos] at hopt
  have hself := isElemSubproblemCoordFeasible_self c hq n
  have hle : elemUpdateMaxMinObj c ord α P₁ P₂ q n (q n) ≤
      elemUpdateMaxMinObj c ord α P₁ P₂ q n
        (elemSubproblemOptPos c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ hq ord n) := hopt.2.2 hself
  rw [elemUpdateMaxMinObj_def, elemUpdateMaxMinObj_def, elemUpdateBeamformer_eq_self] at hle
  exact hle

/-- $m$-th point $q_0 + \frac{m (q_{\max} - q_0)}{Q - 1}$ of the $Q$-point uniform grid
$\mathcal{Q}$ over $[q_0, q_{\max}]$. -/
def uniformGridPoint (c : WaveguideConfig) (Q : ℕ) (m : ℕ) : ℝ :=
  c.q₀ + ((m : ℝ) / ((Q - 1 : ℕ) : ℝ)) * (c.qₘₐₓ - c.q₀)

/-- Definitional unfolding of `uniformGridPoint`. -/
lemma uniformGridPoint_def (c : WaveguideConfig) (Q : ℕ) (m : ℕ) :
    uniformGridPoint c Q m = c.q₀ + ((m : ℝ) / ((Q - 1 : ℕ) : ℝ)) * (c.qₘₐₓ - c.q₀) := rfl

/-- Finite uniform grid $\mathcal{Q}$ of $Q$ points on $[q_0, q_{\max}]$. -/
def uniformGridFinset (c : WaveguideConfig) (Q : ℕ) : Finset ℝ :=
  (Finset.range Q).image (uniformGridPoint c Q)

/-- Definitional unfolding of `uniformGridFinset`. -/
lemma uniformGridFinset_def (c : WaveguideConfig) (Q : ℕ) :
    uniformGridFinset c Q = (Finset.range Q).image (uniformGridPoint c Q) := rfl

/-- Set view of the uniform grid $\mathcal{Q}$. -/
def uniformGridSet (c : WaveguideConfig) (Q : ℕ) : Set ℝ :=
  (uniformGridFinset c Q : Set ℝ)

/-- Definitional unfolding of `uniformGridSet`. -/
lemma uniformGridSet_def (c : WaveguideConfig) (Q : ℕ) :
    uniformGridSet c Q = (uniformGridFinset c Q : Set ℝ) := rfl

/-- Subset $\mathcal{Q}_n \subseteq \mathcal{Q}$ of grid points violating the minimum spacing
constraint $\lvert x - q_{n'} \rvert < \Delta$ for some $n' \ne n$. -/
def spacingViolationGrid (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (n : Fin N)
    (Q : ℕ) : Set ℝ :=
  {x ∈ uniformGridSet c Q | ∃ n' : Fin N, n' ≠ n ∧ |x - q n'| < c.Δ}

/-- Definitional unfolding of `spacingViolationGrid`. -/
lemma spacingViolationGrid_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (n : Fin N)
    (Q : ℕ) :
    spacingViolationGrid c q n Q =
      {x ∈ uniformGridSet c Q | ∃ n' : Fin N, n' ≠ n ∧ |x - q n'| < c.Δ} := rfl

/-- Finset of grid points in $\mathcal{Q} \setminus \mathcal{Q}_n$ satisfying the minimum
spacing constraint with respect to all other antennas $n' \ne n$. -/
def feasibleGridFinset (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (n : Fin N)
    (Q : ℕ) : Finset ℝ :=
  (uniformGridFinset c Q).filter (fun x ↦ ∀ n' : Fin N, n' ≠ n → c.Δ ≤ |x - q n'|)

/-- Definitional unfolding of `feasibleGridFinset`. -/
lemma feasibleGridFinset_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (n : Fin N)
    (Q : ℕ) :
    feasibleGridFinset c q n Q =
      (uniformGridFinset c Q).filter
        (fun x ↦ ∀ n' : Fin N, n' ≠ n → c.Δ ≤ |x - q n'|) := rfl

/-- First grid point equals $q_0$. -/
lemma uniformGridPoint_zero (c : WaveguideConfig) (Q : ℕ) :
    uniformGridPoint c Q 0 = c.q₀ := by
  simp [uniformGridPoint_def]

/-- Last grid point (index $Q - 1$) equals $q_{\max}$ whenever $2 \le Q$. -/
lemma uniformGridPoint_sub_one (c : WaveguideConfig) {Q : ℕ} (hQ : 2 ≤ Q) :
    uniformGridPoint c Q (Q - 1) = c.qₘₐₓ := by
  have hpos : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp [uniformGridPoint_def, div_self hpos.ne']

/-- Every grid point with $m < Q$ and $2 \le Q$ lies in $[q_0, q_{\max}]$ when
$q_0 \le q_{\max}$. -/
lemma uniformGridPoint_mem_Icc (c : WaveguideConfig) {Q m : ℕ} (hQ : 2 ≤ Q)
    (hq : c.q₀ ≤ c.qₘₐₓ) (hm : m < Q) :
    uniformGridPoint c Q m ∈ Set.Icc c.q₀ c.qₘₐₓ := by
  have hden : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : (m : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hfrac0 : 0 ≤ (m : ℝ) / ((Q - 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg m) hden.le
  have hfrac1 : (m : ℝ) / ((Q - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hm_le
  have hspan : 0 ≤ c.qₘₐₓ - c.q₀ := sub_nonneg.mpr hq
  rw [uniformGridPoint_def, Set.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Set-theoretic identity `(feasibleGridFinset c q n Q : Set ℝ) = uniformGridSet c Q \
spacingViolationGrid c q n Q`. -/
lemma coe_feasibleGridFinset_eq_diff (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (n : Fin N) (Q : ℕ) :
    (feasibleGridFinset c q n Q : Set ℝ) =
      uniformGridSet c Q \ spacingViolationGrid c q n Q := by
  ext x
  simp only [Finset.mem_coe, feasibleGridFinset_def, Finset.mem_filter, Set.mem_sdiff,
    uniformGridSet_def, spacingViolationGrid_def, Set.mem_ofPred_eq, not_and, not_exists, not_lt]
  tauto

/-- Every point in `feasibleGridFinset c q n Q` is coordinate-feasible for the element-wise
subproblem when $2 \le Q$ and $q_0 \le q_{\max}$. -/
lemma isElemSubproblemCoordFeasible_of_mem_feasibleGridFinset (c : WaveguideConfig) {N : ℕ}
    {q : Fin N → ℝ} {n : Fin N} {Q : ℕ} (hQ : 2 ≤ Q) (hq_box : c.q₀ ≤ c.qₘₐₓ) {x : ℝ}
    (hx : x ∈ feasibleGridFinset c q n Q) :
    IsElemSubproblemCoordFeasible c q n x := by
  simp only [feasibleGridFinset_def, Finset.mem_filter, uniformGridFinset_def, Finset.mem_image,
    Finset.mem_range] at hx
  rcases hx with ⟨⟨m, hm, rfl⟩, hsep⟩
  exact ⟨uniformGridPoint_mem_Icc c hQ hq_box hm, hsep⟩

/-- Predicate asserting that a beamformer `q` is feasible and lies entirely on the $Q$-point
uniform grid $\mathcal{Q}$. -/
def IsGridFeasibleBeamformer (c : WaveguideConfig) {N : ℕ} (Q : ℕ) (q : Fin N → ℝ) : Prop :=
  IsFeasibleBeamformer c q ∧ ∀ i : Fin N, q i ∈ uniformGridSet c Q

/-- Definitional unfolding of `IsGridFeasibleBeamformer`. -/
lemma isGridFeasibleBeamformer_def (c : WaveguideConfig) {N : ℕ} (Q : ℕ) (q : Fin N → ℝ) :
    IsGridFeasibleBeamformer c Q q ↔
      IsFeasibleBeamformer c q ∧ ∀ i : Fin N, q i ∈ uniformGridSet c Q := Iff.rfl

/-- Equivalence characterization of `IsGridFeasibleBeamformer`. -/
@[simp, grind =] theorem isGridFeasibleBeamformer_iff (c : WaveguideConfig) {N : ℕ} (Q : ℕ)
    (q : Fin N → ℝ) :
    IsGridFeasibleBeamformer c Q q ↔
      IsFeasibleBeamformer c q ∧ ∀ i : Fin N, q i ∈ uniformGridSet c Q := Iff.rfl

/-- For any grid-feasible beamformer `q`, its `n`-th coordinate belongs to
`feasibleGridFinset c q n Q`. -/
theorem mem_feasibleGridFinset_self (c : WaveguideConfig) {N : ℕ} {Q : ℕ} {q : Fin N → ℝ}
    (hq : IsGridFeasibleBeamformer c Q q) (n : Fin N) :
    q n ∈ feasibleGridFinset c q n Q := by
  rw [feasibleGridFinset_def, Finset.mem_filter]
  refine ⟨?_, fun n' hn' ↦ hq.1.2 n n' hn'.symm⟩
  have hmem := hq.2 n
  rwa [uniformGridSet_def, Finset.mem_coe] at hmem

/-- For any grid-feasible beamformer `q`, the feasible grid slice `feasibleGridFinset c q n Q`
is nonempty for every antenna index `n`. -/
theorem nonempty_feasibleGridFinset (c : WaveguideConfig) {N : ℕ} {Q : ℕ} {q : Fin N → ℝ}
    (hq : IsGridFeasibleBeamformer c Q q) (n : Fin N) :
    (feasibleGridFinset c q n Q).Nonempty :=
  ⟨q n, mem_feasibleGridFinset_self c hq n⟩

/-- The set of $Q$-grid-feasible beamformers is finite. -/
lemma finite_isGridFeasibleBeamformer (c : WaveguideConfig) (N Q : ℕ) :
    {q : Fin N → ℝ | IsGridFeasibleBeamformer c Q q}.Finite := by
  have hpi : (Set.univ.pi fun _ : Fin N ↦ uniformGridSet c Q).Finite :=
    Set.Finite.pi fun _ ↦ (uniformGridFinset c Q).finite_toSet
  exact hpi.subset fun q hq i _ ↦ hq.2 i

/-- Boundary-safe element-wise rate-profile objective on `[0, 1]`, selecting the second-decoded
user rate at `α ≤ 0`, the first-decoded user rate at `1 ≤ α`, and `elemUpdateMaxMinObj` on
`(0, 1)`. -/
def elemGridSearchObj (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) : ℝ :=
  if α ≤ 0 then elemUpdateSecondRate c ord P₁ P₂ q n x
  else if 1 ≤ α then elemUpdateFirstRate c ord P₁ P₂ q n x
  else elemUpdateMaxMinObj c ord α P₁ P₂ q n x

/-- Definitional unfolding of `elemGridSearchObj`. -/
lemma elemGridSearchObj_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemGridSearchObj c ord α P₁ P₂ q n x =
      if α ≤ 0 then elemUpdateSecondRate c ord P₁ P₂ q n x
      else if 1 ≤ α then elemUpdateFirstRate c ord P₁ P₂ q n x
      else elemUpdateMaxMinObj c ord α P₁ P₂ q n x := rfl

/-- On `(0, 1)`, `elemGridSearchObj` reduces to `elemUpdateMaxMinObj`. -/
@[simp] lemma elemGridSearchObj_of_mem_Ioo (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemGridSearchObj c ord α P₁ P₂ q n x = elemUpdateMaxMinObj c ord α P₁ P₂ q n x := by
  simp [elemGridSearchObj_def, not_le.mpr hα.1, not_le.mpr hα.2]

/-- At `α = 0`, `elemGridSearchObj` reduces to `elemUpdateSecondRate`. -/
@[simp] lemma elemGridSearchObj_zero (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemGridSearchObj c ord 0 P₁ P₂ q n x = elemUpdateSecondRate c ord P₁ P₂ q n x := by
  simp [elemGridSearchObj_def]

/-- At `α = 1`, `elemGridSearchObj` reduces to `elemUpdateFirstRate`. -/
@[simp] lemma elemGridSearchObj_one (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    elemGridSearchObj c ord 1 P₁ P₂ q n x = elemUpdateFirstRate c ord P₁ P₂ q n x := by
  simp [elemGridSearchObj_def]

/-- One-dimensional grid-search coordinate selector $\underline{q}_n^\star \in
\mathcal{Q} \setminus \mathcal{Q}_n$ maximizing the boundary-safe element-wise rate-profile
objective over `feasibleGridFinset c q n Q` (defaulting to `q n` if the grid slice is empty). -/
noncomputable def elemGridSearchPos (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (Q : ℕ) : ℝ :=
  if hne : (feasibleGridFinset c q n Q).Nonempty then
    (Finset.exists_max_image (feasibleGridFinset c q n Q)
      (elemGridSearchObj c ord α P₁ P₂ q n) hne).choose
  else
    q n

/-- Definitional unfolding of `elemGridSearchPos`. -/
lemma elemGridSearchPos_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (Q : ℕ) :
    elemGridSearchPos c ord α P₁ P₂ q n Q =
      if hne : (feasibleGridFinset c q n Q).Nonempty then
        (Finset.exists_max_image (feasibleGridFinset c q n Q)
          (elemGridSearchObj c ord α P₁ P₂ q n) hne).choose
      else
        q n := rfl

/-- When $\mathcal{Q} \setminus \mathcal{Q}_n$ is nonempty, `elemGridSearchPos` belongs to
$\mathcal{Q} \setminus \mathcal{Q}_n$ and maximizes `elemGridSearchObj` over it for any `α`. -/
theorem elemGridSearchPos_spec_Icc (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (Q : ℕ)
    (hne : (feasibleGridFinset c q n Q).Nonempty) :
    elemGridSearchPos c ord α P₁ P₂ q n Q ∈
        uniformGridSet c Q \ spacingViolationGrid c q n Q ∧
      ∀ x ∈ uniformGridSet c Q \ spacingViolationGrid c q n Q,
        elemGridSearchObj c ord α P₁ P₂ q n x ≤
          elemGridSearchObj c ord α P₁ P₂ q n (elemGridSearchPos c ord α P₁ P₂ q n Q) := by
  rw [elemGridSearchPos_def]
  split_ifs
  rw [← coe_feasibleGridFinset_eq_diff]
  have hspec := (Finset.exists_max_image (feasibleGridFinset c q n Q)
    (elemGridSearchObj c ord α P₁ P₂ q n) hne).choose_spec
  exact ⟨hspec.1, fun x hx ↦ hspec.2 x hx⟩

/-- When $\mathcal{Q} \setminus \mathcal{Q}_n$ is nonempty and `α ∈ (0, 1)`, `elemGridSearchPos`
belongs to $\mathcal{Q} \setminus \mathcal{Q}_n$ and maximizes `elemUpdateMaxMinObj` over it. -/
theorem elemGridSearchPos_spec (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (P₁ P₂ : ℝ) (q : Fin N → ℝ) (n : Fin N) (Q : ℕ)
    (hne : (feasibleGridFinset c q n Q).Nonempty) :
    elemGridSearchPos c ord α P₁ P₂ q n Q ∈
        uniformGridSet c Q \ spacingViolationGrid c q n Q ∧
      ∀ x ∈ uniformGridSet c Q \ spacingViolationGrid c q n Q,
        elemUpdateMaxMinObj c ord α P₁ P₂ q n x ≤
          elemUpdateMaxMinObj c ord α P₁ P₂ q n (elemGridSearchPos c ord α P₁ P₂ q n Q) := by
  have h := elemGridSearchPos_spec_Icc c ord α P₁ P₂ q n Q hne
  simpa only [elemGridSearchObj_of_mem_Ioo c ord hα P₁ P₂ q n] using h

/-- Updating coordinate `n` via `elemGridSearchPos` preserves `IsFeasibleBeamformer` when
$2 \le Q$. -/
theorem isFeasibleBeamformer_elemGridSearchUpdate (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q)
    (n : Fin N) {Q : ℕ} (hQ : 2 ≤ Q) :
    IsFeasibleBeamformer c
      (elemUpdateBeamformer q n (elemGridSearchPos c ord α P₁ P₂ q n Q)) := by
  rw [elemGridSearchPos_def]
  split_ifs with hne
  · rw [isFeasibleBeamformer_elemUpdateBeamformer_iff c hq]
    have hmem := (Finset.exists_max_image (feasibleGridFinset c q n Q)
      (elemGridSearchObj c ord α P₁ P₂ q n) hne).choose_spec.1
    exact isElemSubproblemCoordFeasible_of_mem_feasibleGridFinset c hQ
      ((hq.1 n).1.trans (hq.1 n).2) hmem
  · simpa using hq

/-- Updating coordinate `n` via `elemGridSearchPos` preserves `IsGridFeasibleBeamformer` when
$2 \le Q$. -/
theorem isGridFeasibleBeamformer_elemGridSearchUpdate (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q) {q : Fin N → ℝ}
    (hq : IsGridFeasibleBeamformer c Q q) (n : Fin N) :
    IsGridFeasibleBeamformer c Q
      (elemUpdateBeamformer q n (elemGridSearchPos c ord α P₁ P₂ q n Q)) := by
  refine ⟨isFeasibleBeamformer_elemGridSearchUpdate c ord α P₁ P₂ hq.1 n hQ, fun i ↦ ?_⟩
  by_cases hi : i = n
  · subst hi
    rw [elemUpdateBeamformer_self]
    exact (elemGridSearchPos_spec_Icc c ord α P₁ P₂ q i Q
      (nonempty_feasibleGridFinset c hq i)).1.1
  · rw [elemUpdateBeamformer_of_ne q hi]
    exact hq.2 i

/-! ### Exact and grid-search coordinate sweeps (Algorithm 1) -/

/-- Prefix sweep of element-wise coordinate updates for `0, 1, ..., k - 1` while preserving
`IsFeasibleBeamformer c`. -/
noncomputable def algo1SweepPrefix (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (ord : DecodingOrder) :
    (k : ℕ) → k ≤ N → {q : Fin N → ℝ // IsFeasibleBeamformer c q} →
      {q : Fin N → ℝ // IsFeasibleBeamformer c q}
  | 0, _, q => q
  | k + 1, hk, q =>
    let prev := algo1SweepPrefix c hc hα hP₁ hP₂ ord k (Nat.le_of_succ_le hk) q
    let n : Fin N := ⟨k, hk⟩
    ⟨elemUpdateBeamformer prev.1 n
      (elemSubproblemOptPos c hc hα hP₁ hP₂ prev.2 ord n),
      isFeasibleBeamformer_elemSubproblemOptPos c hc hα hP₁ hP₂ prev.2 ord n⟩

/-- Definitional unfolding of `algo1SweepPrefix`. -/
lemma algo1SweepPrefix_def (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (ord : DecodingOrder) (k : ℕ) (hk : k ≤ N)
    (q : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    algo1SweepPrefix c hc hα hP₁ hP₂ ord k hk q =
      match k, hk with
      | 0, _ => q
      | k + 1, hk =>
        let prev := algo1SweepPrefix c hc hα hP₁ hP₂ ord k (Nat.le_of_succ_le hk) q
        let n : Fin N := ⟨k, hk⟩
        ⟨elemUpdateBeamformer prev.1 n
          (elemSubproblemOptPos c hc hα hP₁ hP₂ prev.2 ord n),
          isFeasibleBeamformer_elemSubproblemOptPos c hc hα hP₁ hP₂ prev.2 ord n⟩ := by
  cases k <;> rfl

/-- Full element-wise alternating coordinate sweep over all `N` pinching antennas. -/
noncomputable def algo1Sweep (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (ord : DecodingOrder)
    (q : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    {q : Fin N → ℝ // IsFeasibleBeamformer c q} :=
  algo1SweepPrefix c hc hα hP₁ hP₂ ord N le_rfl q

/-- Definitional unfolding of `algo1Sweep`. -/
lemma algo1Sweep_def (c : WaveguideConfig) {N : ℕ} (hc : c.IsAdmissible)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (ord : DecodingOrder)
    (q : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    algo1Sweep c hc hα hP₁ hP₂ ord q =
      algo1SweepPrefix c hc hα hP₁ hP₂ ord N le_rfl q := rfl

/-- Each prefix coordinate sweep non-decreases `rateProfileMaxMinObj` for `α ∈ (0, 1)`. -/
lemma rateProfileMaxMinObj_le_algo1SweepPrefix (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder)
    (q : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    ∀ (k : ℕ) (hk : k ≤ N),
      rateProfileMaxMinObj c ord α P₁ P₂ q.1 ≤
        rateProfileMaxMinObj c ord α P₁ P₂
          (algo1SweepPrefix c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord k hk q).1
  | 0, _ => le_rfl
  | k + 1, hk =>
    (rateProfileMaxMinObj_le_algo1SweepPrefix c hc hα hP₁ hP₂ ord q k
      (Nat.le_of_succ_le hk)).trans
      (rateProfileMaxMinObj_le_elemSubproblemOptPos c hc hα hP₁ hP₂
        (algo1SweepPrefix c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord k
          (Nat.le_of_succ_le hk) q).2 ord ⟨k, hk⟩)

/-- A full `Fin N` coordinate sweep non-decreases `rateProfileMaxMinObj` for `α ∈ (0, 1)`. -/
theorem rateProfileMaxMinObj_le_algo1Sweep (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder)
    (q : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    rateProfileMaxMinObj c ord α P₁ P₂ q.1 ≤
      rateProfileMaxMinObj c ord α P₁ P₂
        (algo1Sweep c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord q).1 :=
  rateProfileMaxMinObj_le_algo1SweepPrefix c hc hα hP₁ hP₂ ord q N le_rfl

/-- Iterating `algo1Sweep` produces a monotone non-decreasing sequence of rate-profile
objectives. -/
theorem monotone_rateProfileMaxMinObj_algo1_iterate (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder)
    (q₀ : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    Monotone (fun t : ℕ ↦
      rateProfileMaxMinObj c ord α P₁ P₂
        (((algo1Sweep c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord)^[t]) q₀).1) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [Function.iterate_succ_apply']
  exact rateProfileMaxMinObj_le_algo1Sweep c hc hα hP₁ hP₂ ord _

/-- Convergence of the exact alternating-optimization objective along `algo1Sweep^[t]` as
$t \to \infty$ for every admissible configuration and $\alpha \in (0, 1)$. -/
theorem exists_tendsto_rateProfileMaxMinObj_algo1_iterate (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ord : DecodingOrder)
    (q₀ : {q : Fin N → ℝ // IsFeasibleBeamformer c q}) :
    ∃ L : ℝ, Tendsto (fun t : ℕ ↦
      rateProfileMaxMinObj c ord α P₁ P₂
        (((algo1Sweep c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord)^[t]) q₀).1)
      atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun t ↦
    rateProfileMaxMinObj c ord α P₁ P₂
      (((algo1Sweep c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord)^[t]) q₀).1
  have hmono : Monotone f :=
    monotone_rateProfileMaxMinObj_algo1_iterate c hc hα hP₁ hP₂ ord q₀
  have hbdd_img :
      BddAbove (rateProfileMaxMinObj c ord α P₁ P₂ ''
        {q : Fin N → ℝ | IsFeasibleBeamformer c q}) :=
    ((isCompact_isFeasibleBeamformer c).image_of_continuousOn
      (continuous_rateProfileMaxMinObj c ord α hc.d_pos hc.σSq_pos hP₁ hP₂).continuousOn).bddAbove
  have hbdd : BddAbove (Set.range f) := by
    refine hbdd_img.mono ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨_, (((algo1Sweep c hc ⟨hα.1.le, hα.2.le⟩ hP₁ hP₂ ord)^[t]) q₀).2, rfl⟩
  exact ⟨⨆ t, f t, tendsto_atTop_ciSup hmono hbdd⟩

/-- Prefix sweep of one-dimensional grid-search updates `elemGridSearchPos` over
`0, 1, ..., k - 1` on $Q$-grid-feasible beamformers. -/
noncomputable def algo1GridSweepPrefix (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q) :
    (k : ℕ) → k ≤ N → {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q} →
      {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}
  | 0, _, q => q
  | k + 1, hk, q =>
    let prev := algo1GridSweepPrefix c ord α P₁ P₂ hQ k (Nat.le_of_succ_le hk) q
    let n : Fin N := ⟨k, hk⟩
    ⟨elemUpdateBeamformer prev.1 n (elemGridSearchPos c ord α P₁ P₂ prev.1 n Q),
      isGridFeasibleBeamformer_elemGridSearchUpdate c ord α P₁ P₂ hQ prev.2 n⟩

/-- Definitional unfolding of `algo1GridSweepPrefix`. -/
lemma algo1GridSweepPrefix_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q) (k : ℕ) (hk : k ≤ N)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    algo1GridSweepPrefix c ord α P₁ P₂ hQ k hk q =
      match k, hk with
      | 0, _ => q
      | k + 1, hk =>
        let prev := algo1GridSweepPrefix c ord α P₁ P₂ hQ k (Nat.le_of_succ_le hk) q
        let n : Fin N := ⟨k, hk⟩
        ⟨elemUpdateBeamformer prev.1 n (elemGridSearchPos c ord α P₁ P₂ prev.1 n Q),
          isGridFeasibleBeamformer_elemGridSearchUpdate c ord α P₁ P₂ hQ prev.2 n⟩ := by
  cases k <;> rfl

/-- Full element-wise alternating one-dimensional grid-search sweep over all `N` pinching
antennas (Algorithm 1). -/
noncomputable def algo1GridSweep (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q} :=
  algo1GridSweepPrefix c ord α P₁ P₂ hQ N le_rfl q

/-- Definitional unfolding of `algo1GridSweep`. -/
lemma algo1GridSweep_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    algo1GridSweep c ord α P₁ P₂ hQ q =
      algo1GridSweepPrefix c ord α P₁ P₂ hQ N le_rfl q := rfl

/-- `algo1GridSweep` preserves `IsGridFeasibleBeamformer`. -/
theorem isGridFeasibleBeamformer_algo1GridSweep (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    IsGridFeasibleBeamformer c Q (algo1GridSweep c ord α P₁ P₂ hQ q).1 :=
  (algo1GridSweep c ord α P₁ P₂ hQ q).2

private lemma elemGridSearchObj_self_eq (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (m n : Fin N) :
    elemGridSearchObj c ord α P₁ P₂ q m (q m) =
      elemGridSearchObj c ord α P₁ P₂ q n (q n) := by
  simp only [elemGridSearchObj_def, elemUpdateSecondRate_def, elemUpdateFirstRate_def,
    elemUpdateMaxMinObj_def, elemUpdateBeamformer_eq_self]

private lemma elemGridSearchObj_le_elemGridSearchUpdate (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) {Q : ℕ} {q : Fin N → ℝ}
    (hq : IsGridFeasibleBeamformer c Q q) (m n : Fin N) :
    elemGridSearchObj c ord α P₁ P₂ q n (q n) ≤
      elemGridSearchObj c ord α P₁ P₂
        (elemUpdateBeamformer q m (elemGridSearchPos c ord α P₁ P₂ q m Q)) n
        ((elemUpdateBeamformer q m (elemGridSearchPos c ord α P₁ P₂ q m Q)) n) := by
  have hne := nonempty_feasibleGridFinset c hq m
  have hmem : q m ∈ uniformGridSet c Q \ spacingViolationGrid c q m Q := by
    rw [← coe_feasibleGridFinset_eq_diff]
    exact mem_feasibleGridFinset_self c hq m
  have hle := (elemGridSearchPos_spec_Icc c ord α P₁ P₂ q m Q hne).2 (q m) hmem
  rw [elemGridSearchObj_self_eq c ord α P₁ P₂ q n m]
  refine hle.trans_eq ?_
  simp only [elemGridSearchObj_def, elemUpdateSecondRate_def, elemUpdateFirstRate_def,
    elemUpdateMaxMinObj_def, elemUpdateBeamformer_eq_self]

private lemma elemGridSearchObj_le_algo1GridSweepPrefix (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) (n : Fin N) :
    ∀ (k : ℕ) (hk : k ≤ N),
      elemGridSearchObj c ord α P₁ P₂ q.1 n (q.1 n) ≤
        elemGridSearchObj c ord α P₁ P₂
          (algo1GridSweepPrefix c ord α P₁ P₂ hQ k hk q).1 n
          ((algo1GridSweepPrefix c ord α P₁ P₂ hQ k hk q).1 n)
  | 0, _ => le_rfl
  | k + 1, hk =>
    (elemGridSearchObj_le_algo1GridSweepPrefix c ord α P₁ P₂ hQ q n k
      (Nat.le_of_succ_le hk)).trans
      (elemGridSearchObj_le_elemGridSearchUpdate c ord α P₁ P₂
        (algo1GridSweepPrefix c ord α P₁ P₂ hQ k (Nat.le_of_succ_le hk) q).2 ⟨k, hk⟩ n)

/-- A full `Fin N` grid-search sweep never decreases the boundary-safe rate-profile objective
`elemGridSearchObj` for any $\alpha \in \mathbb{R}$. -/
theorem elemGridSearchObj_le_algo1GridSweep (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) {Q : ℕ} (hQ : 2 ≤ Q)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) (n : Fin N) :
    elemGridSearchObj c ord α P₁ P₂ q.1 n (q.1 n) ≤
      elemGridSearchObj c ord α P₁ P₂
        (algo1GridSweep c ord α P₁ P₂ hQ q).1 n
        ((algo1GridSweep c ord α P₁ P₂ hQ q).1 n) :=
  elemGridSearchObj_le_algo1GridSweepPrefix c ord α P₁ P₂ hQ q n N le_rfl

/-- A full `Fin N` grid-search sweep non-decreases `rateProfileMaxMinObj` for `α ∈ (0, 1)`. -/
theorem rateProfileMaxMinObj_le_algo1GridSweep (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (P₁ P₂ : ℝ)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    rateProfileMaxMinObj c ord α P₁ P₂ q.1 ≤
      rateProfileMaxMinObj c ord α P₁ P₂ (algo1GridSweep c ord α P₁ P₂ hQ q).1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rfl
  · have h := elemGridSearchObj_le_algo1GridSweep c ord α P₁ P₂ hQ q ⟨0, hN⟩
    simpa only [elemGridSearchObj_of_mem_Ioo c ord hα, elemUpdateMaxMinObj_def,
      elemUpdateBeamformer_eq_self] using h

/-- Iterating `algo1GridSweep` produces a monotone non-decreasing sequence of rate-profile
objectives. -/
theorem monotone_rateProfileMaxMinObj_algo1Grid_iterate (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (P₁ P₂ : ℝ)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q₀ : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    Monotone (fun t : ℕ ↦
      rateProfileMaxMinObj c ord α P₁ P₂
        (((algo1GridSweep c ord α P₁ P₂ hQ)^[t]) q₀).1) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [Function.iterate_succ_apply']
  exact rateProfileMaxMinObj_le_algo1GridSweep c ord hα P₁ P₂ hQ _

/-- Finite-step stabilization of the rate-profile objective along the discrete grid-search
Algorithm 1 iterates `algo1GridSweep^[t]`, since the $Q$-grid-feasible set is finite. -/
theorem exists_stabilize_algo1Grid_iterate (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (P₁ P₂ : ℝ)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q₀ : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      rateProfileMaxMinObj c ord α P₁ P₂
          (((algo1GridSweep c ord α P₁ P₂ hQ)^[t]) q₀).1 =
        rateProfileMaxMinObj c ord α P₁ P₂
          (((algo1GridSweep c ord α P₁ P₂ hQ)^[t₀]) q₀).1 := by
  let f : ℕ → ℝ := fun t ↦
    rateProfileMaxMinObj c ord α P₁ P₂
      (((algo1GridSweep c ord α P₁ P₂ hQ)^[t]) q₀).1
  have hmono : Monotone f :=
    monotone_rateProfileMaxMinObj_algo1Grid_iterate c ord hα P₁ P₂ hQ q₀
  have hfin_range : (Set.range f).Finite := by
    refine ((finite_isGridFeasibleBeamformer c N Q).image
      (rateProfileMaxMinObj c ord α P₁ P₂)).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨_, (((algo1GridSweep c ord α P₁ P₂ hQ)^[t]) q₀).2, rfl⟩
  have hne : hfin_range.toFinset.Nonempty := ⟨f 0, hfin_range.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := hfin_range.toFinset.exists_max_image id hne
  obtain ⟨t₀, ht₀⟩ := hfin_range.mem_toFinset.mp hM_mem
  refine ⟨t₀, fun t ht ↦ le_antisymm ?_ (hmono ht)⟩
  change f t ≤ f t₀
  rw [ht₀]
  exact hM_max (f t) (hfin_range.mem_toFinset.mpr ⟨t, rfl⟩)

/-- Convergence of the discrete grid-search Algorithm 1 objective along `algo1GridSweep^[t]` as
$t \to \infty$. -/
theorem exists_tendsto_rateProfileMaxMinObj_algo1Grid_iterate (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (P₁ P₂ : ℝ)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q₀ : {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q}) :
    ∃ L : ℝ, Tendsto (fun t : ℕ ↦
      rateProfileMaxMinObj c ord α P₁ P₂
        (((algo1GridSweep c ord α P₁ P₂ hQ)^[t]) q₀).1)
      atTop (𝓝 L) := by
  obtain ⟨t₀, ht₀⟩ := exists_stabilize_algo1Grid_iterate c ord hα P₁ P₂ hQ q₀
  exact ⟨_, tendsto_atTop_of_eventually_const (i₀ := t₀) ht₀⟩

/-! ### Capacity region inner bound and concrete benchmark witness -/

/-- Uplink capacity inner bound $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}}$ generated
by a family of pinching beamformers $\underline{\mathbf{q}}_{\bm{\pi}}^\alpha$ indexed by
decoding order $\bm{\pi}$ and rate-profile factor $\alpha \in [0, 1]$. -/
def uplinkInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (qIB : DecodingOrder → ℝ → (Fin N → ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (⋃ ord : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1, cornerBox c P₁ P₂ ord (qIB ord α))

/-- Definitional unfolding of `uplinkInnerBoundOfBeamformers`. -/
lemma uplinkInnerBoundOfBeamformers_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (qIB : DecodingOrder → ℝ → (Fin N → ℝ)) :
    uplinkInnerBoundOfBeamformers c P₁ P₂ qIB =
      convexHull ℝ
        (⋃ ord : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
          cornerBox c P₁ P₂ ord (qIB ord α)) := rfl

/-- Convexity of `uplinkInnerBoundOfBeamformers`. -/
theorem convex_uplinkInnerBoundOfBeamformers (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (qIB : DecodingOrder → ℝ → (Fin N → ℝ)) :
    Convex ℝ (uplinkInnerBoundOfBeamformers c P₁ P₂ qIB) :=
  convex_convexHull ℝ _

/-- Any feasible beamformer family `qIB` yields an inner bound
$\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}}
\subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}$. -/
theorem uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion (c : WaveguideConfig)
    {N : ℕ} {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq)
    (qIB : DecodingOrder → ℝ → (Fin N → ℝ))
    (hqIB : ∀ ord : DecodingOrder, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsFeasibleBeamformer c (qIB ord α)) :
    uplinkInnerBoundOfBeamformers c P₁ P₂ qIB ⊆ uplinkCapacityRegion c N P₁ P₂ := by
  rw [uplinkInnerBoundOfBeamformers_def, uplinkCapacityRegion_def]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
  rcases hr with ⟨ord, α, hα, hrbox⟩
  have hsub := cornerBox_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hσ ord (qIB ord α) hrbox
  exact subset_convexHull ℝ _ (Set.mem_biUnion (hqIB ord α hα) hsub)

/-- The rate-profile inner bound generated by exact alternating-optimization iterates
`algo1Sweep^[iters ord α]` is contained in `uplinkCapacityRegion`. -/
theorem algo1SweepInnerBound_subset_uplinkCapacityRegion (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (q₀ : DecodingOrder → ℝ → {q : Fin N → ℝ // IsFeasibleBeamformer c q})
    (iters : DecodingOrder → ℝ → ℕ) :
    uplinkInnerBoundOfBeamformers c P₁ P₂
        (fun ord α ↦
          if hα : α ∈ Set.Icc (0 : ℝ) 1 then
            (((algo1Sweep c hc hα hP₁ hP₂ ord)^[iters ord α]) (q₀ ord α)).1
          else
            (q₀ ord α).1) ⊆
      uplinkCapacityRegion c N P₁ P₂ := by
  refine uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion c hP₁ hP₂ hc.σSq_pos _ ?_
  intro ord α hα
  simp only [hα, ↓reduceDIte]
  exact (((algo1Sweep c hc hα hP₁ hP₂ ord)^[iters ord α]) (q₀ ord α)).2

/-- The rate-profile inner bound generated by discrete grid-search Algorithm 1 iterates
`algo1GridSweep^[iters ord α]` is contained in `uplinkCapacityRegion`. -/
theorem algo1GridInnerBound_subset_uplinkCapacityRegion (c : WaveguideConfig) {N : ℕ}
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q₀ : DecodingOrder → ℝ → {q : Fin N → ℝ // IsGridFeasibleBeamformer c Q q})
    (iters : DecodingOrder → ℝ → ℕ) :
    uplinkInnerBoundOfBeamformers c P₁ P₂
        (fun ord α ↦ (((algo1GridSweep c ord α P₁ P₂ hQ)^[iters ord α]) (q₀ ord α)).1) ⊆
      uplinkCapacityRegion c N P₁ P₂ := by
  refine uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion c hP₁ hP₂ hσ _ ?_
  intro ord α _
  exact ((((algo1GridSweep c ord α P₁ P₂ hQ)^[iters ord α]) (q₀ ord α)).2).1

/-- For $N = 1$, instantiating the rate-profile inner bound with the closed-form optimal
single-pinch positions `singlePinchOptPos` recovers the exact capacity region
$\mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$. -/
theorem uplinkInnerBound_single_eq_uplinkCapacityRegion (c : WaveguideConfig)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    uplinkInnerBoundOfBeamformers c P₁ P₂
        (fun ord α ↦ singlePinchBeamformer (singlePinchOptPos c hc hP₁ hP₂ ord α)) =
      uplinkCapacityRegion c 1 P₁ P₂ :=
  (uplinkCapacityRegion_single_eq_convexHull_closedForm c hc hP₁ hP₂).symm

/-- Concrete non-vacuity witness on the 28 GHz symmetric benchmark `benchConfig` for $N = 2$
and $Q = 10000$: the endpoint grid beamformer `[q₀, qₘₐₓ]` is grid-feasible and yields a
nonempty feasible grid slice for every antenna coordinate. -/
theorem benchConfig_gridFeasible_nonempty :
    ∃ q₀ : Fin 2 → ℝ,
      IsGridFeasibleBeamformer benchConfig 10000 q₀ ∧
        ∀ n : Fin 2, (feasibleGridFinset benchConfig q₀ n 10000).Nonempty := by
  let q₀ : Fin 2 → ℝ :=
    ![uniformGridPoint benchConfig 10000 0, uniformGridPoint benchConfig 10000 9999]
  have h0 : uniformGridPoint benchConfig 10000 0 = benchConfig.q₀ :=
    uniformGridPoint_zero benchConfig 10000
  have h1 : uniformGridPoint benchConfig 10000 9999 = benchConfig.qₘₐₓ :=
    uniformGridPoint_sub_one benchConfig (by norm_num)
  have hq₀ : benchConfig.q₀ = -11 := by rw [benchConfig_def]
  have hqₘ : benchConfig.qₘₐₓ = 11 := by rw [benchConfig_def]
  have hΔ : benchConfig.Δ = (3 / 280 : ℝ) / 2 := by rw [benchConfig_def]
  have hgrid : ∀ i : Fin 2, q₀ i ∈ uniformGridSet benchConfig 10000 := by
    intro i
    fin_cases i
    · rw [uniformGridSet_def, Finset.mem_coe, uniformGridFinset_def, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by norm_num), rfl⟩
    · rw [uniformGridSet_def, Finset.mem_coe, uniformGridFinset_def, Finset.mem_image]
      exact ⟨9999, Finset.mem_range.mpr (by norm_num), rfl⟩
  have hfeas : IsFeasibleBeamformer benchConfig q₀ := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · simp only [q₀, h0, Set.mem_Icc, hq₀, hqₘ]
        norm_num
      · simp only [q₀, h1, Set.mem_Icc, hq₀, hqₘ]
        norm_num
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp only [q₀, h0, h1, hq₀, hqₘ, hΔ]
        norm_num
      · simp only [q₀, h0, h1, hq₀, hqₘ, hΔ]
        norm_num
      · exact (hij rfl).elim
  have hgf : IsGridFeasibleBeamformer benchConfig 10000 q₀ := ⟨hfeas, hgrid⟩
  exact ⟨q₀, hgf, fun n ↦ nonempty_feasibleGridFinset benchConfig hgf n⟩

end Papers.arxiv_2506_14298

end

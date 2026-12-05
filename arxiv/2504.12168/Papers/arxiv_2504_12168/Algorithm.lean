module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Dempe, Joydeep Dutta, Tanushree
   Pandit, K. S. Mallikarjuna Rao, "A simple algorithm for the simple bilevel programming (SBP)
   problem", arXiv:2504.12168, https://arxiv.org/abs/2504.12168. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiFejer
public import PaperLib.Optimization.FirstOrder.ArmijoProjectedGradient
public import PaperLib.Optimization.Bilevel.SimpleBilevel
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sequences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Sublevel Scheme and Smooth Lower-Level Algorithm `(SBP-LFS)`

Lean 4 formalization under standard Lean axioms of the general sublevel approximation scheme and
the projected-gradient Armijo backtracking algorithm `(SBP-LFS)` for simple bilevel programming
(SBP) from Stephan Dempe, Joydeep Dutta, Tanushree Pandit, and K. S. Mallikarjuna Rao,
`arXiv:2504.12168` (`DempeJNSAO.tex`).

## Main declarations

- **General sublevel scheme**: `generalScheme_clusterPoint_mem_solSet_of_finiteDimensional`,
  `generalScheme_clusterPoint_mem_solSet`, `generalScheme_of_lowerLevel_seq`.
- **Algorithm `(SBP-LFS)`**: `sbpLfsNextAlpha`, `sbpLfsNextAlpha_def`,
  `sbpLfsNextAlpha_of_inner_eq_zero`, `sbpLfsNextAlpha_of_inner_lt_zero`, `sbpLfsNextAlpha_le`,
  `exists_mem_le_sbpLfsNextAlpha`, `IsSbpLfsTraj`, `isSbpLfsTraj_def`, `isSbpLfsTraj_iff`,
  `exists_isSbpLfsTraj_of_isCompact`, `IsSbpLfsTraj.mem_C`, `IsSbpLfsTraj.lowerLevel_le_alpha`,
  `IsSbpLfsTraj.alpha_le_g`, `IsSbpLfsTraj.alpha_succ_le`, `IsSbpLfsTraj.tendsto_alpha`.
- **Convergence and boundedness**: `IsSbpLfsTraj.clusterPoint_mem_simpleBilevelEpsSolSet`,
  `IsSbpLfsTraj.clusterPoint_mem_simpleBilevelSolSet`, `IsSbpLfsTraj.isBounded_range`,
  `IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelSol`,
  `IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelEpsSol`.
- **Erratum witness**: `exists_sbpLfsTraj_fixed_eps_not_exact_sol`.

## Source correspondence

Anchored to `DempeJNSAO.tex` (`arXiv:2504.12168`):
- Section 2 (`\label{gensch}`): Theorem 2.1 (`\label{gen}`) and Remark 2.1
  (`generalScheme_clusterPoint_mem_solSet_of_finiteDimensional`,
  `generalScheme_clusterPoint_mem_solSet`); Remark 2.2 (`generalScheme_of_lowerLevel_seq`).
- Section 4 (`\label{smoothalgo}`): Algorithm `(SBP-LFS)` (`sbpLfsNextAlpha`, `IsSbpLfsTraj`,
  `exists_isSbpLfsTraj_of_isCompact`); Theorem 4.1 (`\label{smcon}`,
  `IsSbpLfsTraj.clusterPoint_mem_simpleBilevelEpsSolSet`,
  `IsSbpLfsTraj.clusterPoint_mem_simpleBilevelSolSet`); Theorem 4.2
  (`IsSbpLfsTraj.isBounded_range`, `IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelSol`,
  `IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelEpsSol`).

-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2504_12168

/-! ### General sublevel approximation scheme -/

section GeneralScheme

/-- General sublevel scheme on a finite-dimensional real inner product space: if `xStar` is a
lower-level minimizer, `g xStar < α k`, `α k → g xStar`, and `x k` minimizes `f` over
`{y ∈ C | g y ≤ α k}`, then every cluster point of `x` lies in `simpleBilevelSolSet C f g`. -/
theorem generalScheme_clusterPoint_mem_solSet_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {C : Set H} {f g : H → ℝ} {xStar xBar : H} {α : ℕ → ℝ} {x : ℕ → H}
    (hC_closed : IsClosed C) (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hxStar : xStar ∈ Optimization.lowerLevelArgminSet C g)
    (hα_gt : ∀ k : ℕ, g xStar < α k) (hα_lim : Filter.Tendsto α Filter.atTop (nhds (g xStar)))
    (hx : ∀ k : ℕ, x k ∈ Optimization.sublevelMinSet C f g (α k))
    (hclust : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ Optimization.simpleBilevelSolSet C f g :=
  Optimization.clusterPoint_mem_simpleBilevelSolSet_of_sublevelMinSet hC_closed
    hf_conv.locallyLipschitz.continuous.continuousOn
    hg_conv.locallyLipschitz.continuous.continuousOn hxStar hα_gt hα_lim hx hclust

/-- General sublevel scheme specialized to `EuclideanSpace ℝ (Fin n)`. -/
theorem generalScheme_clusterPoint_mem_solSet {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar xBar : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hC_closed : IsClosed C) (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hxStar : xStar ∈ Optimization.lowerLevelArgminSet C g)
    (hα_gt : ∀ k : ℕ, g xStar < α k) (hα_lim : Filter.Tendsto α Filter.atTop (nhds (g xStar)))
    (hx : ∀ k : ℕ, x k ∈ Optimization.sublevelMinSet C f g (α k))
    (hclust : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ Optimization.simpleBilevelSolSet C f g :=
  generalScheme_clusterPoint_mem_solSet_of_finiteDimensional hC_closed hf_conv hg_conv hxStar
    hα_gt hα_lim hx hclust

/-- Sublevel threshold construction from a lower-level minimizing sequence `y k ∈ C` with
`g (y k) → g xStar` and positive perturbations `η k > 0` tending to `0`, setting
`α k = g (y k) + η k`. -/
theorem generalScheme_of_lowerLevel_seq {X : Type*} [MetricSpace X]
    {C : Set X} {f g : X → ℝ} {xStar xBar : X} {y : ℕ → X} {η : ℕ → ℝ} {x : ℕ → X}
    (hC_closed : IsClosed C) (hf_cont : ContinuousOn f C) (hg_cont : ContinuousOn g C)
    (hxStar : xStar ∈ Optimization.lowerLevelArgminSet C g) (hyC : ∀ k : ℕ, y k ∈ C)
    (hgy_lim : Filter.Tendsto (fun k ↦ g (y k)) Filter.atTop (nhds (g xStar)))
    (hη_pos : ∀ k : ℕ, 0 < η k) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    (hx : ∀ k : ℕ, x k ∈ Optimization.sublevelMinSet C f g (g (y k) + η k))
    (hclust : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ Optimization.simpleBilevelSolSet C f g := by
  have hxStar_min := (Optimization.mem_lowerLevelArgminSet_iff.mp hxStar).2
  exact Optimization.clusterPoint_mem_simpleBilevelSolSet_of_sublevelMinSet hC_closed hf_cont
    hg_cont hxStar (fun k ↦ lt_add_of_le_of_pos (hxStar_min (hyC k)) (hη_pos k))
    (by simpa using hgy_lim.add hη_lim) hx hclust

end GeneralScheme

/-! ### Algorithm `(SBP-LFS)` definition, existence, and descent properties -/

section SbpLfsAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Next lower-level sublevel threshold `α_k` computed in Step 2 of Algorithm `(SBP-LFS)` from
`z_k = Optimization.metricProj C (x_k - β_k • gradG x_k)` via dyadic Armijo backtracking when
`⟪gradG x_k, z_k - x_k⟫_ℝ < 0`, and `g x_k` otherwise. -/
@[expose] noncomputable def sbpLfsNextAlpha (C : Set H) (g : H → ℝ) (gradG : H → H)
    (σ β : ℝ) (x : H) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g (gradG x) x) : ℝ :=
  let z := Optimization.metricProj C (x - β • gradG x)
  if hneg : ⟪gradG x, z - x⟫_ℝ < 0 then
    let j := Optimization.armijoBacktrackExp g (gradG x) x (z - x) σ hσ hg hneg
    g (x + (2 : ℝ) ^ (-(j : ℤ)) • (z - x))
  else
    g x

/-- Definitional unfolding of `sbpLfsNextAlpha`. -/
theorem sbpLfsNextAlpha_def (C : Set H) (g : H → ℝ) (gradG : H → H) (σ β : ℝ) (x : H)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g (gradG x) x) :
    sbpLfsNextAlpha C g gradG σ β x hσ hg =
      let z := Optimization.metricProj C (x - β • gradG x)
      if hneg : ⟪gradG x, z - x⟫_ℝ < 0 then
        g (x + (2 : ℝ) ^ (-(Optimization.armijoBacktrackExp g (gradG x) x (z - x) σ hσ hg hneg
          : ℤ)) • (z - x))
      else g x := rfl

/-- When the projected gradient directional derivative vanishes, `sbpLfsNextAlpha` equals `g x`. -/
theorem sbpLfsNextAlpha_of_inner_eq_zero {C : Set H} {g : H → ℝ} {gradG : H → H} {σ β : ℝ} {x : H}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g (gradG x) x)
    (hzero : ⟪gradG x, Optimization.metricProj C (x - β • gradG x) - x⟫_ℝ = 0) :
    sbpLfsNextAlpha C g gradG σ β x hσ hg = g x := by
  rw [sbpLfsNextAlpha_def]; dsimp only; exact dite_eq_right fun hneg ↦ absurd hneg (by linarith)

/-- When `⟪gradG x, z - x⟫_ℝ < 0`, `sbpLfsNextAlpha` evaluates `g` at the Armijo backtracking
point `x + 2 ^ (-j) • (z - x)`. -/
theorem sbpLfsNextAlpha_of_inner_lt_zero {C : Set H} {g : H → ℝ} {gradG : H → H} {σ β : ℝ} {x : H}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g (gradG x) x)
    (hneg : ⟪gradG x, Optimization.metricProj C (x - β • gradG x) - x⟫_ℝ < 0) :
    sbpLfsNextAlpha C g gradG σ β x hσ hg =
      g (x + (2 : ℝ) ^ (-(Optimization.armijoBacktrackExp g (gradG x) x
        (Optimization.metricProj C (x - β • gradG x) - x) σ hσ hg hneg : ℤ)) •
        (Optimization.metricProj C (x - β • gradG x) - x)) := by
  rw [sbpLfsNextAlpha_def]; dsimp only; exact dite_eq_left hneg

/-- `sbpLfsNextAlpha` never exceeds `g x`. -/
theorem sbpLfsNextAlpha_le (C : Set H) (g : H → ℝ) (gradG : H → H) (σ β : ℝ) (x : H)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g (gradG x) x) :
    sbpLfsNextAlpha C g gradG σ β x hσ hg ≤ g x := by
  rw [sbpLfsNextAlpha_def]; dsimp only; split_ifs with hneg
  · exact (Optimization.armijoBacktrack_lt_of_neg hσ hg hneg).le
  · exact le_rfl

/-- Feasibility witness for `sbpLfsNextAlpha`: there exists `y ∈ C` achieving
`g y ≤ sbpLfsNextAlpha C g gradG σ β x hσ hg`. -/
theorem exists_mem_le_sbpLfsNextAlpha {C : Set H} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {g : H → ℝ} {gradG : H → H} {σ β : ℝ} {x : H} (hxC : x ∈ C)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : HasGradientAt g (gradG x) x) :
    ∃ y ∈ C, g y ≤ sbpLfsNextAlpha C g gradG σ β x hσ hg := by
  rw [sbpLfsNextAlpha_def]; dsimp only; split_ifs with hneg
  · set z := Optimization.metricProj C (x - β • gradG x)
    have hzC : z ∈ C := Optimization.metricProj_mem ⟨x, hxC⟩ hC_closed hC_conv _
    exact ⟨_, Optimization.armijoBacktrackStep_mem hC_conv hxC hzC
      (Optimization.armijoBacktrackExp g (gradG x) x (z - x) σ hσ hg hneg), le_rfl⟩
  · exact ⟨x, hxC, le_rfl⟩

/-- Trajectory predicate encoding Steps 1–3 of Algorithm `(SBP-LFS)`: initial feasibility
`x 0 ∈ C`, bounded positive step parameters `β k ∈ [βLo, βHi]`, positive summable relaxations
`η k`, nonnegative tolerances `ε k`, Armijo-backtracked thresholds `α k`, and `ε k`-approximate
sublevel minimization at each step. -/
@[expose] def IsSbpLfsTraj (C : Set H) (f g : H → ℝ) (gradG : H → H) (βLo βHi σ : ℝ)
    (β η ε : ℕ → ℝ) (x : ℕ → H) (α : ℕ → ℝ) : Prop :=
  0 < βLo ∧ βLo ≤ βHi ∧
  (∃ (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : ∀ k : ℕ, HasGradientAt g (gradG (x k)) (x k)),
    ∀ k : ℕ, α k = sbpLfsNextAlpha C g gradG σ (β k) (x k) hσ (hg k)) ∧
  (∀ k : ℕ, β k ∈ Set.Icc βLo βHi) ∧ (∀ k : ℕ, 0 < η k) ∧ Summable η ∧
  (∀ k : ℕ, 0 ≤ ε k) ∧ x 0 ∈ C ∧
  ∀ k : ℕ, Optimization.IsSublevelApproxMin C f g (α k + η k) (ε k) (x (k + 1))

/-- Definitional unfolding of `IsSbpLfsTraj`. -/
theorem isSbpLfsTraj_def (C : Set H) (f g : H → ℝ) (gradG : H → H) (βLo βHi σ : ℝ)
    (β η ε : ℕ → ℝ) (x : ℕ → H) (α : ℕ → ℝ) :
    IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α =
      (0 < βLo ∧ βLo ≤ βHi ∧
        (∃ (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : ∀ k : ℕ, HasGradientAt g (gradG (x k)) (x k)),
          ∀ k : ℕ, α k = sbpLfsNextAlpha C g gradG σ (β k) (x k) hσ (hg k)) ∧
        (∀ k : ℕ, β k ∈ Set.Icc βLo βHi) ∧ (∀ k : ℕ, 0 < η k) ∧ Summable η ∧
        (∀ k : ℕ, 0 ≤ ε k) ∧ x 0 ∈ C ∧
        ∀ k : ℕ, Optimization.IsSublevelApproxMin C f g (α k + η k) (ε k) (x (k + 1))) := rfl

/-- Logical equivalence unfolding `IsSbpLfsTraj`. -/
theorem isSbpLfsTraj_iff {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ}
    {β η ε : ℕ → ℝ} {x : ℕ → H} {α : ℕ → ℝ} :
    IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α ↔
      0 < βLo ∧ βLo ≤ βHi ∧
      (∃ (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hg : ∀ k : ℕ, HasGradientAt g (gradG (x k)) (x k)),
        ∀ k : ℕ, α k = sbpLfsNextAlpha C g gradG σ (β k) (x k) hσ (hg k)) ∧
      (∀ k : ℕ, β k ∈ Set.Icc βLo βHi) ∧ (∀ k : ℕ, 0 < η k) ∧ Summable η ∧
      (∀ k : ℕ, 0 ≤ ε k) ∧ x 0 ∈ C ∧
      ∀ k : ℕ, Optimization.IsSublevelApproxMin C f g (α k + η k) (ε k) (x (k + 1)) := Iff.rfl

namespace IsSbpLfsTraj

variable {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ}
  {β η ε : ℕ → ℝ} {x : ℕ → H} {α : ℕ → ℝ}

theorem βLo_pos (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) : 0 < βLo := h.1
theorem βLo_le_βHi (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) : βLo ≤ βHi := h.2.1
theorem σ_mem (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) : σ ∈ Set.Ioo (0 : ℝ) 1 :=
  h.2.2.1.choose
theorem hasGradientAt (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) :
    HasGradientAt g (gradG (x k)) (x k) := h.2.2.1.choose_spec.choose k
theorem alpha_eq (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) :
    α k = sbpLfsNextAlpha C g gradG σ (β k) (x k) h.σ_mem (h.hasGradientAt k) :=
  h.2.2.1.choose_spec.choose_spec k
theorem β_mem (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) :
    β k ∈ Set.Icc βLo βHi := h.2.2.2.1 k
theorem β_pos (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) : 0 < β k :=
  lt_of_lt_of_le h.βLo_pos (h.β_mem k).1
theorem η_pos (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) : 0 < η k := h.2.2.2.2.1 k
theorem η_nonneg (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) : 0 ≤ η k :=
  (h.η_pos k).le
theorem η_summable (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) : Summable η := h.2.2.2.2.2.1
theorem ε_nonneg (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) : 0 ≤ ε k :=
  h.2.2.2.2.2.2.1 k
theorem step_approx (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) :
    Optimization.IsSublevelApproxMin C f g (α k + η k) (ε k) (x (k + 1)) :=
  h.2.2.2.2.2.2.2.2 k

/-- Every iterate of an `(SBP-LFS)` trajectory belongs to the feasible set `C`. -/
theorem mem_C (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) : ∀ k : ℕ, x k ∈ C
  | 0 => h.2.2.2.2.2.2.2.1
  | k + 1 => (Optimization.isSublevelApproxMin_iff.mp (h.step_approx k)).1

/-- Sublevel feasibility at step `k + 1`: `g (x (k + 1)) ≤ α k + η k`. -/
theorem lowerLevel_le_alpha (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) :
    g (x (k + 1)) ≤ α k + η k := (Optimization.isSublevelApproxMin_iff.mp (h.step_approx k)).2.1

/-- The Armijo threshold `α k` never exceeds `g (x k)`. -/
theorem alpha_le_g (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) : α k ≤ g (x k) :=
  (h.alpha_eq k).le.trans (sbpLfsNextAlpha_le C g gradG σ (β k) (x k) h.σ_mem (h.hasGradientAt k))

/-- Quasi-Fejér monotonicity of the threshold sequence: `α (k + 1) ≤ α k + η k`. -/
theorem alpha_succ_le (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α) (k : ℕ) :
    α (k + 1) ≤ α k + η k := (h.alpha_le_g (k + 1)).trans (h.lowerLevel_le_alpha k)

/-- Every lower-level minimizer `xStar` satisfies `g xStar ≤ α k` for all `k`. -/
theorem le_alpha_of_mem_lowerLevelArgminSet (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {xStar : H} (hxStar : xStar ∈ Optimization.lowerLevelArgminSet C g) (k : ℕ) :
    g xStar ≤ α k := by
  obtain ⟨y, hyC, hyg⟩ := exists_mem_le_sbpLfsNextAlpha hC_closed hC_conv (h.mem_C k)
    h.σ_mem (h.hasGradientAt k)
  rw [h.alpha_eq k]; exact ((Optimization.mem_lowerLevelArgminSet_iff.mp hxStar).2 hyC).trans hyg

/-- Convergence of the threshold sequence `α` when the lower-level optimal set is nonempty. -/
theorem tendsto_alpha (h : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hlow_ne : (Optimization.lowerLevelArgminSet C g).Nonempty) :
    ∃ αBar : ℝ, Filter.Tendsto α Filter.atTop (nhds αBar) := by
  obtain ⟨xStar, hxStar⟩ := hlow_ne
  refine Optimization.tendsto_of_quasiFejer ⟨g xStar, ?_⟩ h.η_nonneg h.η_summable h.alpha_succ_le
  rintro _ ⟨k, rfl⟩; exact h.le_alpha_of_mem_lowerLevelArgminSet hC_closed hC_conv hxStar k

end IsSbpLfsTraj

/-- Constructive `Nat.rec` existence of an `(SBP-LFS)` trajectory starting at `x₀ ∈ C` whenever
`C` is compact and convex and `f, g` are globally convex with `g` differentiable along `C`. -/
theorem exists_isSbpLfsTraj_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {f g : E → ℝ} {gradG : E → E} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ} {x₀ : E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hx₀ : x₀ ∈ C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ y ∈ C, HasGradientAt g (gradG y) y)
    (hβLo : 0 < βLo) (hβ : βLo ≤ βHi) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hβ_mem : ∀ k : ℕ, β k ∈ Set.Icc βLo βHi)
    (hη_pos : ∀ k : ℕ, 0 < η k) (hη_sum : Summable η) (hε_nonneg : ∀ k : ℕ, 0 ≤ ε k) :
    ∃ x α, x 0 = x₀ ∧ IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α := by
  have hf_cont : ContinuousOn f C := hf_conv.locallyLipschitz.continuous.continuousOn
  have hg_cont : ContinuousOn g C := hg_conv.locallyLipschitz.continuous.continuousOn
  let stepAlpha : (y : E) → y ∈ C → ℕ → ℝ := fun y hy k ↦
    sbpLfsNextAlpha C g gradG σ (β k) y hσ (hg_grad y hy)
  have hfeas : ∀ (y : E) (hy : y ∈ C) (k : ℕ),
      (Optimization.sublevelMinSet C f g (stepAlpha y hy k + η k)).Nonempty := fun y hy k ↦ by
    obtain ⟨w, hwC, hwg⟩ :=
      exists_mem_le_sbpLfsNextAlpha hC_comp.isClosed hC_conv hy hσ (hg_grad y hy)
    exact Optimization.nonempty_sublevelMinSet_of_isCompact hC_comp hg_cont hf_cont
      ⟨w, hwC, le_add_of_le_of_nonneg hwg (hη_pos k).le⟩
  let state : ℕ → {y : E // y ∈ C} := Nat.rec ⟨x₀, hx₀⟩ fun k s ↦
    ⟨(hfeas s.1 s.2 k).choose,
      (Optimization.mem_sublevelMinSet_iff.mp (hfeas s.1 s.2 k).choose_spec).1⟩
  refine ⟨fun k ↦ (state k).1, fun k ↦ stepAlpha (state k).1 (state k).2 k, rfl, hβLo, hβ,
    ⟨hσ, fun k ↦ hg_grad (state k).1 (state k).2, fun _ ↦ rfl⟩,
    hβ_mem, hη_pos, hη_sum, hε_nonneg, hx₀, fun k ↦ ?_⟩
  have hmin := Optimization.mem_sublevelMinSet_iff.mp (hfeas (state k).1 (state k).2 k).choose_spec
  exact Optimization.isSublevelApproxMin_iff.mpr ⟨hmin.1, hmin.2.1, fun z hzC hzg ↦
    le_add_of_le_of_nonneg (hmin.2.2 z hzC hzg) (hε_nonneg k)⟩

end SbpLfsAlgorithm

/-! ### Convergence and boundedness theorems -/

section ConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma isSbpLfsTraj_clusterPoint_mem_lowerLevelArgminSet
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} {xBar : H}
    (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ y ∈ C, HasGradientAt g (gradG y) y) (hgrad_cont : ContinuousOn gradG C)
    (hclust : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ Optimization.lowerLevelArgminSet C g := by
  have hg_cont : Continuous g := hg_conv.locallyLipschitz.continuous
  obtain ⟨αBar, hα_lim⟩ := htraj.tendsto_alpha hC_closed hC_conv
    (hS_ne.mono (Optimization.simpleBilevelSolSet_subset_lowerLevelArgminSet C f g))
  obtain ⟨φ, hφ_mono, hxφ_lim⟩ := subseq_tendsto_of_neBot hclust
  have hxBarC : xBar ∈ C :=
    hC_closed.mem_of_tendsto hxφ_lim (Filter.Eventually.of_forall fun k ↦ htraj.mem_C (φ k))
  obtain ⟨βBar, hβBar_mem, ψ, hψ_mono, hβψ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ htraj.β_mem (φ k))
  let τ : ℕ → ℕ := φ ∘ ψ; have hτ_mono : StrictMono τ := hφ_mono.comp hψ_mono
  have hxτ_lim : Filter.Tendsto (fun k ↦ x (τ k)) Filter.atTop (nhds xBar) :=
    hxφ_lim.comp hψ_mono.tendsto_atTop
  have hβBar_pos : 0 < βBar := lt_of_lt_of_le htraj.βLo_pos hβBar_mem.1
  let z : ℕ → H := fun k ↦ Optimization.metricProj C (x k - β k • gradG (x k))
  let zBar : H := Optimization.metricProj C (xBar - βBar • gradG xBar)
  have hgrad_lim : Filter.Tendsto (fun k ↦ gradG (x (τ k))) Filter.atTop (nhds (gradG xBar)) :=
    (hgrad_cont xBar hxBarC).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxτ_lim
        (Filter.Eventually.of_forall fun k ↦ htraj.mem_C (τ k)))
  have hzτ_lim : Filter.Tendsto (fun k ↦ z (τ k)) Filter.atTop (nhds zBar) :=
    (Optimization.continuous_metricProj C).continuousAt.tendsto.comp
      (hxτ_lim.sub (hβψ_lim.smul hgrad_lim))
  have hinner_lim : Filter.Tendsto (fun k ↦ ⟪gradG (x (τ k)), z (τ k) - x (τ k)⟫_ℝ) Filter.atTop
      (nhds ⟪gradG xBar, zBar - xBar⟫_ℝ) := hgrad_lim.inner (hzτ_lim.sub hxτ_lim)
  have hinner_nonpos : ⟪gradG xBar, zBar - xBar⟫_ℝ ≤ 0 :=
    Optimization.inner_grad_metricProj_sub_nonpos hC_closed hC_conv hxBarC
      (hg_grad xBar hxBarC) hβBar_pos
  have hinner_zero : ⟪gradG xBar, zBar - xBar⟫_ℝ = 0 := by
    by_contra hne
    have hnegBar : ⟪gradG xBar, zBar - xBar⟫_ℝ < 0 := lt_of_le_of_ne hinner_nonpos hne
    let c : ℝ := -(1 / 2 : ℝ) * ⟪gradG xBar, zBar - xBar⟫_ℝ
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hlt_c : ⟪gradG xBar, zBar - xBar⟫_ℝ < -c := by dsimp [c]; linarith
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hinner_lim.eventually (Iio_mem_nhds hlt_c))
    have hneg_k : ∀ (k : ℕ), K₀ ≤ k → ⟪gradG (x (τ k)), z (τ k) - x (τ k)⟫_ℝ < 0 := fun k hk ↦
      lt_trans (hK₀ k hk) (by linarith)
    let j : ∀ (k : ℕ), K₀ ≤ k → ℕ := fun k hk ↦
      Optimization.armijoBacktrackExp g (gradG (x (τ k))) (x (τ k)) (z (τ k) - x (τ k))
        σ htraj.σ_mem (htraj.hasGradientAt (τ k)) (hneg_k k hk)
    have hstep_bound : ∀ (k : ℕ) (hk : K₀ + 1 ≤ k),
        σ * (2 : ℝ) ^ (-(j k (Nat.le_of_succ_le hk) : ℤ)) * c ≤
          α (τ k - 1) + η (τ k - 1) - α (τ k) := fun k hk ↦ by
      have hk0 : K₀ ≤ k := Nat.le_of_succ_le hk
      have hτ_pos : 1 ≤ τ k := le_trans (Nat.le_trans (Nat.le_add_left 1 K₀) hk) (hτ_mono.id_le k)
      have hg_le : g (x (τ k)) ≤ α (τ k - 1) + η (τ k - 1) := by
        simpa [Nat.sub_add_cancel hτ_pos] using htraj.lowerLevel_le_alpha (τ k - 1)
      have hα_eq := sbpLfsNextAlpha_of_inner_lt_zero htraj.σ_mem
        (htraj.hasGradientAt (τ k)) (hneg_k k hk0)
      rw [← htraj.alpha_eq (τ k)] at hα_eq
      have harm := Optimization.armijoBacktrackExp_spec g (gradG (x (τ k))) (x (τ k))
        (z (τ k) - x (τ k)) σ htraj.σ_mem (htraj.hasGradientAt (τ k)) (hneg_k k hk0)
      rw [← hα_eq] at harm
      have hmul : σ * (2 : ℝ) ^ (-(j k hk0 : ℤ)) * c ≤
          σ * (2 : ℝ) ^ (-(j k hk0 : ℤ)) * (-⟪gradG (x (τ k)), z (τ k) - x (τ k)⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [hK₀ k hk0])
          (mul_nonneg htraj.σ_mem.1.le (zpow_nonneg zero_le_two _))
      linarith
    have hτ_sub_tendsto : Filter.Tendsto (fun k ↦ τ k - 1) Filter.atTop Filter.atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦
        Nat.le_sub_of_add_le (le_trans hk (hτ_mono.id_le k))⟩
    have hrhs_lim :
        Filter.Tendsto (fun k ↦ α (τ k - 1) + η (τ k - 1) - α (τ k)) Filter.atTop (nhds 0) := by
      simpa using ((hα_lim.comp hτ_sub_tendsto).add
        (htraj.η_summable.tendsto_atTop_zero.comp hτ_sub_tendsto)).sub
        (hα_lim.comp hτ_mono.tendsto_atTop)
    let seq : ℕ → ℝ := fun k ↦
      if hk : K₀ + 1 ≤ k then σ * (2 : ℝ) ^ (-(j k (Nat.le_of_succ_le hk) : ℤ)) * c else 0
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
        (Filter.Eventually.of_forall fun k ↦ by
          dsimp [seq]; split_ifs with hk
          · exact mul_nonneg (mul_nonneg htraj.σ_mem.1.le (zpow_nonneg zero_le_two _)) hc_pos.le
          · exact le_rfl)
        (Filter.eventually_atTop.mpr ⟨K₀ + 1, fun k hk ↦ by
          dsimp [seq]; rw [dite_eq_left hk]; exact hstep_bound k hk⟩)
    have hpow_lim : Filter.Tendsto
        (fun k ↦ if hk : K₀ + 1 ≤ k then (2 : ℝ) ^ (-(j k (Nat.le_of_succ_le hk) : ℤ)) else 0)
        Filter.atTop (nhds 0) := by
      have hσ0 : σ ≠ 0 := htraj.σ_mem.1.ne'; have hc0 : c ≠ 0 := hc_pos.ne'
      have heq : (fun k ↦ σ⁻¹ * (seq k / c)) = fun k ↦
          if hk : K₀ + 1 ≤ k then (2 : ℝ) ^ (-(j k (Nat.le_of_succ_le hk) : ℤ)) else 0 := by
        ext k; dsimp [seq]; split_ifs with hk <;> [field_simp; simp]
      simpa [heq] using ((hseq_lim.div_const c).const_mul σ⁻¹)
    obtain ⟨γBar, hγBar, harmBar⟩ :=
      Optimization.exists_armijo_threshold htraj.σ_mem (hg_grad xBar hxBarC) hnegBar
    obtain ⟨M, hM⟩ := exists_nat_ge (γBar⁻¹)
    have hM_pos : (0 : ℝ) < (2 : ℝ) ^ (-(M : ℤ)) := zpow_pos zero_lt_two _
    have hM_le : (2 : ℝ) ^ (-(M : ℤ)) ≤ γBar := by
      have hM' : (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      rw [zpow_neg, zpow_natCast]; exact inv_le_of_inv_le₀ hγBar.1 (by simpa using hM.trans hM')
    have harmBar_M := harmBar ((2 : ℝ) ^ (-(M : ℤ))) ⟨hM_pos, hM_le⟩
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hpow_lim.eventually (Iio_mem_nhds hM_pos))
    have hM_viol : ∀ k ≥ max (K₀ + 1) K₁,
        g (x (τ k)) + σ * (2 : ℝ) ^ (-(M : ℤ)) * ⟪gradG (x (τ k)), z (τ k) - x (τ k)⟫_ℝ ≤
          g (x (τ k) + (2 : ℝ) ^ (-(M : ℤ)) • (z (τ k) - x (τ k))) := fun k hk ↦ by
      have hk1 : K₀ + 1 ≤ k := le_trans (le_max_left _ _) hk
      have hsmall := hK₁ k (le_trans (le_max_right _ _) hk); rw [dite_eq_left hk1] at hsmall
      have hM_lt_j : M < j k (Nat.le_of_succ_le hk1) := by
        by_contra hle
        linarith [zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two
          (Int.neg_le_neg (Int.ofNat_le.mpr (not_lt.mp hle)))]
      exact Optimization.armijoBacktrackExp_minimal g (gradG (x (τ k))) (x (τ k))
        (z (τ k) - x (τ k)) σ htraj.σ_mem (htraj.hasGradientAt (τ k))
        (hneg_k k (Nat.le_of_succ_le hk1)) hM_lt_j
    have hlim_lhs : Filter.Tendsto
        (fun k ↦ g (x (τ k)) + σ * (2 : ℝ) ^ (-(M : ℤ)) * ⟪gradG (x (τ k)), z (τ k) - x (τ k)⟫_ℝ)
        Filter.atTop (nhds (g xBar + σ * (2 : ℝ) ^ (-(M : ℤ)) * ⟪gradG xBar, zBar - xBar⟫_ℝ)) :=
      ((hg_cont.tendsto _).comp hxτ_lim).add (hinner_lim.const_mul _)
    have hlim_rhs : Filter.Tendsto
        (fun k ↦ g (x (τ k) + (2 : ℝ) ^ (-(M : ℤ)) • (z (τ k) - x (τ k))))
        Filter.atTop (nhds (g (xBar + (2 : ℝ) ^ (-(M : ℤ)) • (zBar - xBar)))) :=
      (hg_cont.tendsto _).comp (hxτ_lim.add ((hzτ_lim.sub hxτ_lim).const_smul _))
    have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_atTop.mpr ⟨max (K₀ + 1) K₁, hM_viol⟩)
    linarith
  exact Optimization.mem_lowerLevelArgminSet_iff.mpr ⟨hxBarC,
    (Optimization.inner_grad_metricProj_sub_eq_zero_iff hC_closed hC_conv hg_conv hxBarC
      (hg_grad xBar hxBarC) hβBar_pos).mp hinner_zero⟩

private lemma isSbpLfsTraj_upperLevel_clusterPoint_le
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} {xBar y : H} {L : ℝ}
    (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hf_conv : ConvexOn ℝ Set.univ f)
    (hy_low : y ∈ Optimization.lowerLevelArgminSet C g) (hclust : MapClusterPt xBar Filter.atTop x)
    (hε_lim : ∀ (φ : ℕ → ℕ), StrictMono φ →
      Filter.Tendsto (fun k ↦ f y + ε (φ k - 1)) Filter.atTop (nhds (f y + L))) :
    f xBar ≤ f y + L := by
  obtain ⟨φ, hφ_mono, hxφ_lim⟩ := subseq_tendsto_of_neBot hclust
  refine le_of_tendsto_of_tendsto
    ((hf_conv.locallyLipschitz.continuous.tendsto _).comp hxφ_lim) (hε_lim φ hφ_mono)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have happrox := (Optimization.isSublevelApproxMin_iff.mp (htraj.step_approx (φ k - 1))).2.2 y
    (Optimization.mem_lowerLevelArgminSet_iff.mp hy_low).1
    (le_add_of_le_of_nonneg (htraj.le_alpha_of_mem_lowerLevelArgminSet hC_closed hC_conv hy_low _)
      (htraj.η_nonneg _))
  rwa [Nat.sub_add_cancel (le_trans hk (hφ_mono.id_le k))] at happrox

/-- Fixed-tolerance convergence of Algorithm `(SBP-LFS)`: when `ε k = ε₀` (`0 ≤ ε₀`) for all `k`,
every cluster point of `x` is an `ε₀`-approximate simple bilevel solution. -/
theorem IsSbpLfsTraj.clusterPoint_mem_simpleBilevelEpsSolSet
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} {xBar : H} {ε₀ : ℝ}
    (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ y ∈ C, HasGradientAt g (gradG y) y) (hgrad_cont : ContinuousOn gradG C)
    (hε : ∀ k : ℕ, ε k = ε₀) (hclust : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ Optimization.simpleBilevelEpsSolSet C f g ε₀ :=
  Optimization.mem_simpleBilevelEpsSolSet_iff.mpr
    ⟨isSbpLfsTraj_clusterPoint_mem_lowerLevelArgminSet htraj hS_ne hC_closed hC_conv hg_conv
      hg_grad hgrad_cont hclust,
    fun y hy_low ↦ isSbpLfsTraj_upperLevel_clusterPoint_le htraj hC_closed hC_conv hf_conv
      hy_low hclust fun _ _ ↦ by simp [hε]⟩

/-- Vanishing-tolerance convergence of Algorithm `(SBP-LFS)`: when `ε k → 0`, every cluster point
of `x` is an exact simple bilevel optimal solution. -/
theorem IsSbpLfsTraj.clusterPoint_mem_simpleBilevelSolSet
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} {xBar : H} (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ y ∈ C, HasGradientAt g (gradG y) y) (hgrad_cont : ContinuousOn gradG C)
    (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0)) (hclust : MapClusterPt xBar Filter.atTop x) :
    xBar ∈ Optimization.simpleBilevelSolSet C f g := by
  refine Optimization.mem_simpleBilevelSolSet_iff.mpr
    ⟨isSbpLfsTraj_clusterPoint_mem_lowerLevelArgminSet htraj hS_ne hC_closed hC_conv hg_conv
      hg_grad hgrad_cont hclust, fun y hy_low ↦ ?_⟩
  simpa using isSbpLfsTraj_upperLevel_clusterPoint_le htraj hC_closed hC_conv hf_conv hy_low hclust
    (L := 0) fun φ hφ_mono ↦ by
      have hsub : Filter.Tendsto (fun k ↦ φ k - 1) Filter.atTop Filter.atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦
          Nat.le_sub_of_add_le (le_trans hk (hφ_mono.id_le k))⟩
      simpa using tendsto_const_nhds.add (hε_lim.comp hsub)

/-- Boundedness of `(SBP-LFS)` iterates when the simple bilevel solution set is nonempty and
bounded and the subproblem tolerances `ε` are bounded above. -/
theorem IsSbpLfsTraj.isBounded_range
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty)
    (hS_bdd : Bornology.IsBounded (Optimization.simpleBilevelSolSet C f g))
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hε_bdd : BddAbove (Set.range ε)) : Bornology.IsBounded (Set.range x) := by
  obtain ⟨xStar, hxStar⟩ := hS_ne
  have hxStar_low := (Optimization.mem_simpleBilevelSolSet_iff.mp hxStar).1
  obtain ⟨Mα, hMα⟩ :=
    Optimization.bddAbove_of_quasiFejer htraj.η_nonneg htraj.η_summable htraj.alpha_succ_le
  obtain ⟨Mε, hMε⟩ := hε_bdd
  let M₁ : ℝ := max (g (x 0)) (Mα + ∑' j, η j); let M₂ : ℝ := max (f (x 0)) (f xStar + Mε)
  have hsub : Set.range x ⊆ C ∩ {y : H | g y ≤ M₁} ∩ {y : H | f y ≤ M₂} := by
    rintro _ ⟨k, rfl⟩; refine ⟨⟨htraj.mem_C k, ?_⟩, ?_⟩
    · cases k with
      | zero => exact le_max_left (α := ℝ) _ _
      | succ m =>
        have h1 := htraj.lowerLevel_le_alpha m; have h2 : α m ≤ Mα := hMα ⟨m, rfl⟩
        have h3 := Summable.le_tsum htraj.η_summable m (fun j _ ↦ htraj.η_nonneg j)
        exact (by linarith : g (x (m + 1)) ≤ Mα + ∑' j, η j).trans (le_max_right (α := ℝ) _ _)
    · cases k with
      | zero => exact le_max_left (α := ℝ) _ _
      | succ m =>
        have happrox := (Optimization.isSublevelApproxMin_iff.mp (htraj.step_approx m)).2.2 xStar
          (Optimization.mem_lowerLevelArgminSet_iff.mp hxStar_low).1
          (le_add_of_le_of_nonneg
            (htraj.le_alpha_of_mem_lowerLevelArgminSet hC_closed hC_conv hxStar_low m)
            (htraj.η_nonneg m))
        exact (by linarith [hMε ⟨m, rfl⟩] : _ ≤ f xStar + Mε).trans (le_max_right (α := ℝ) _ _)
  exact (Optimization.isBounded_inter_sublevel_of_isBounded_simpleBilevelSolSet hf_conv hg_conv
    hC_closed hC_conv ⟨xStar, hxStar⟩ hS_bdd M₁ M₂).subset hsub

private lemma exists_subseq_mapClusterPt_of_isBounded {x : ℕ → H}
    (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ (φ : ℕ → ℕ) (xBar : H), StrictMono φ ∧ MapClusterPt xBar Filter.atTop x ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xBar) := by
  have hcomp := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  obtain ⟨xBar, _, φ, hφ_mono, hxφ_lim⟩ := hcomp.tendsto_subseq (fun k ↦ subset_closure ⟨k, rfl⟩)
  exact ⟨φ, xBar, hφ_mono, hxφ_lim.mapClusterPt.of_comp hφ_mono.tendsto_atTop, hxφ_lim⟩

/-- Subsequential convergence of Algorithm `(SBP-LFS)` with vanishing tolerances `ε k → 0` when
the simple bilevel solution set is nonempty and bounded. -/
theorem IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelSol
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty)
    (hS_bdd : Bornology.IsBounded (Optimization.simpleBilevelSolSet C f g))
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ y ∈ C, HasGradientAt g (gradG y) y) (hgrad_cont : ContinuousOn gradG C)
    (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (xBar : H), StrictMono φ ∧ xBar ∈ Optimization.simpleBilevelSolSet C f g ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xBar) := by
  obtain ⟨φ, xBar, hφ_mono, hclust, hxφ_lim⟩ := exists_subseq_mapClusterPt_of_isBounded
    (htraj.isBounded_range hS_ne hS_bdd hC_closed hC_conv hf_conv hg_conv hε_lim.bddAbove_range)
  exact ⟨φ, xBar, hφ_mono, htraj.clusterPoint_mem_simpleBilevelSolSet hS_ne hC_closed hC_conv
    hf_conv hg_conv hg_grad hgrad_cont hε_lim hclust, hxφ_lim⟩

/-- Subsequential convergence of Algorithm `(SBP-LFS)` with fixed tolerance `ε k = ε₀` when the
simple bilevel solution set is nonempty and bounded. -/
theorem IsSbpLfsTraj.exists_subseq_tendsto_simpleBilevelEpsSol
    {C : Set H} {f g : H → ℝ} {gradG : H → H} {βLo βHi σ : ℝ} {β η ε : ℕ → ℝ}
    {x : ℕ → H} {α : ℕ → ℝ} {ε₀ : ℝ} (htraj : IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α)
    (hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty)
    (hS_bdd : Bornology.IsBounded (Optimization.simpleBilevelSolSet C f g))
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_grad : ∀ y ∈ C, HasGradientAt g (gradG y) y) (hgrad_cont : ContinuousOn gradG C)
    (hε : ∀ k : ℕ, ε k = ε₀) :
    ∃ (φ : ℕ → ℕ) (xBar : H), StrictMono φ ∧ xBar ∈ Optimization.simpleBilevelEpsSolSet C f g ε₀ ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xBar) := by
  obtain ⟨φ, xBar, hφ_mono, hclust, hxφ_lim⟩ := exists_subseq_mapClusterPt_of_isBounded
    (htraj.isBounded_range hS_ne hS_bdd hC_closed hC_conv hf_conv hg_conv
      ⟨ε₀, by rintro _ ⟨k, rfl⟩; exact (hε k).le⟩)
  exact ⟨φ, xBar, hφ_mono, htraj.clusterPoint_mem_simpleBilevelEpsSolSet hS_ne hC_closed hC_conv
    hf_conv hg_conv hg_grad hgrad_cont hε hclust, hxφ_lim⟩

end ConvergenceTheorems

/-! ### Fixed-tolerance erratum counterexample -/

section FixedEpsCounterexample

/-- For every `ε₀ > 0`, there is a 1D convex SBP instance on `C = [0, 1]` with `g = 0` and
`f = id` where the constant sequence `x k = min ε₀ 1` is a valid `(SBP-LFS)` trajectory with fixed
tolerance `ε k = ε₀` and cluster point `min ε₀ 1`, yet `min ε₀ 1` is not an exact solution. -/
theorem exists_sbpLfsTraj_fixed_eps_not_exact_sol {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (C : Set ℝ) (f g gradG : ℝ → ℝ) (βLo βHi σ : ℝ) (β η ε : ℕ → ℝ)
      (x : ℕ → ℝ) (α : ℕ → ℝ) (xBar : ℝ),
      (Optimization.simpleBilevelSolSet C f g).Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
      (∀ y ∈ C, HasGradientAt g (gradG y) y) ∧ ContinuousOn gradG C ∧
      (∀ k : ℕ, ε k = ε₀) ∧ IsSbpLfsTraj C f g gradG βLo βHi σ β η ε x α ∧
      MapClusterPt xBar Filter.atTop x ∧ xBar ∉ Optimization.simpleBilevelSolSet C f g := by
  let C : Set ℝ := Set.Icc 0 1; let f : ℝ → ℝ := id
  let g : ℝ → ℝ := fun _ ↦ 0; let gradG : ℝ → ℝ := fun _ ↦ 0
  let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1); let xBar : ℝ := min ε₀ 1
  have hxBar_pos : 0 < xBar := lt_min hε₀ zero_lt_one
  have hxBarC : xBar ∈ C := ⟨hxBar_pos.le, min_le_right ε₀ 1⟩
  have hσ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg : ∀ y : ℝ, HasGradientAt g (gradG y) y := fun y ↦ hasGradientAt_const y 0
  have h0_low : (0 : ℝ) ∈ Optimization.lowerLevelArgminSet C g :=
    Optimization.mem_lowerLevelArgminSet_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ le_rfl⟩
  have hS_ne : (Optimization.simpleBilevelSolSet C f g).Nonempty :=
    ⟨0, Optimization.mem_simpleBilevelSolSet_iff.mpr ⟨h0_low, fun y hy ↦
      (Optimization.mem_lowerLevelArgminSet_iff.mp hy).1.1⟩⟩
  have hη_sum : Summable η := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨C, f, g, gradG, 1, 1, 1 / 2, fun _ ↦ 1, η, fun _ ↦ ε₀, fun _ ↦ xBar, fun _ ↦ 0, xBar,
    hS_ne, isClosed_Icc, convex_Icc 0 1, convexOn_id convex_univ, convexOn_const 0 convex_univ,
    fun y _ ↦ hg y, continuousOn_const, fun _ ↦ rfl, ?_, tendsto_const_nhds.mapClusterPt, ?_⟩
  · refine ⟨zero_lt_one, le_rfl, ⟨hσ, fun _ ↦ hg xBar, fun _ ↦ ?_⟩,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ by dsimp [η]; positivity, hη_sum,
      fun _ ↦ hε₀.le, hxBarC, fun k ↦ ?_⟩
    · symm; exact sbpLfsNextAlpha_of_inner_eq_zero hσ (hg xBar) (by simp [gradG])
    · refine Optimization.isSublevelApproxMin_iff.mpr
        ⟨hxBarC, by dsimp [g, η]; positivity, fun y hy _ ↦ ?_⟩
      have : 0 ≤ y := hy.1; have : xBar ≤ ε₀ := min_le_left ε₀ 1; change xBar ≤ y + ε₀; linarith
  · intro hmem
    have hle : xBar ≤ 0 := (Optimization.mem_simpleBilevelSolSet_iff.mp hmem).2 h0_low; linarith

end FixedEpsCounterexample

end Papers.arxiv_2504_12168

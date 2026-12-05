module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04123.FirstOrder
public import Papers.arxiv_2510_04123.HighOrderDomain

import Papers.arxiv_2510_04123.Feasibility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametrized Bound-Preserving Flux Limiter (Steps 1–2)

Formalizes the multi-cell global time-step remark (`paper.tex:785-791`) and Steps 1–2 of
Section 4.2 (`\label{sec:1594}`, `paper.tex:825-913`) of `arXiv:2510.04123`, constructing the
nested limiter parameter boxes `S₂ ⊆ S₁` guaranteeing `Ω₁ ∩ Ω₂` membership of the limited
high-order update.

## Main declarations

* `Papers.arxiv_2510_04123.global_firstOrder_cfl_omega1`,
  `Papers.arxiv_2510_04123.global_firstOrder_cfl_arzPos`,
  `Papers.arxiv_2510_04123.global_firstOrder_cfl_arzZero`,
  `Papers.arxiv_2510_04123.global_firstOrder_cfl_sedimentation`: multi-cell minimum CFL bounds.
* `Papers.arxiv_2510_04123.rectBox`: closed limiter parameter rectangle `[0, lM] × [0, lP]`.
* `Papers.arxiv_2510_04123.gammaStep1`, `Papers.arxiv_2510_04123.gDagStep1`,
  `Papers.arxiv_2510_04123.calTStep1`, `Papers.arxiv_2510_04123.lambdaStep1Comp`,
  `Papers.arxiv_2510_04123.lambdaStep1`, `Papers.arxiv_2510_04123.rectStep1`,
  `Papers.arxiv_2510_04123.limitedStep_mem_omega1_of_step1`,
  `Papers.arxiv_2510_04123.not_step1_case_d_non_strict`: Step 1 decoupled inequalities
  `\eqref{step1}`, membership in `Ω₁`, and Case `(d)` counterexample.
* `Papers.arxiv_2510_04123.step2Vertices`, `Papers.arxiv_2510_04123.step2Polygon`,
  `Papers.arxiv_2510_04123.step2Bounds`, `Papers.arxiv_2510_04123.rectStep2`,
  `Papers.arxiv_2510_04123.rectStep2_subset_polygon`,
  `Papers.arxiv_2510_04123.exists_step2_factor`,
  `Papers.arxiv_2510_04123.limitedStep_step2_mem_omega1_and_omega2`: Step 2 polygon `P` and
  rectangle `S₂` enforcing `v^{n+1} ≥ vMin`.

## Source correspondence

* `paper.tex:785-791` (Remark 4.2): `global_firstOrder_cfl_omega1`,
  `global_firstOrder_cfl_arzPos`, `global_firstOrder_cfl_arzZero`,
  `global_firstOrder_cfl_sedimentation`.
* `paper.tex:825-890` (`\eqref{C1}`, `\eqref{step1}`): `gammaStep1`, `gDagStep1`, `calTStep1`,
  `lambdaStep1Comp`, `lambdaStep1`, `rectStep1`, `calTStep1_nonneg_of_mem_rectStep1`,
  `limitedStep_mem_omega1_of_step1`, `not_step1_case_d_non_strict`.
* `paper.tex:892-913` (`P`, `S₂`, Figure `\ref{fig:sub1}`): `step2Vertices`, `step2Polygon`,
  `step2Bounds`, `rectStep2`, `rectStep2_subset_polygon`, `exists_step2_factor`,
  `limitedStep_step2_mem_omega1_and_omega2`.

## Formalization Notes

* `paper.tex:841`: `\Gamma_j^{[3]}` is misprinted as `\Gamma_j^{[4]}` (`gammaStep1 ... 2` defines
  `(Jφ)_j^n` consistently with `\mathcal{T}_j^{[3]}`).
* `paper.tex:881`: literal Step 1 Case `(d)` accepts `(1, 1)` whenever `0 ≤ \mathcal{T}_j^{[i]}`
  even for open bounds `i ∈ {0, 1, 2}`, which fails `Ω₁` at equality
  (`not_step1_case_d_non_strict`); `lambdaStep1` enforces strict `0 < \mathcal{T}_j^{[i]}(1, 1)`
  for `i ∈ {0, 1, 2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set

/-! ### 1. Multi-Cell Global First-Order Time-Step Remark and Parameter Boxes -/

/-- Multi-cell global first-order CFL bound for local `Ω₁` domains (Remark 4.2,
`paper.tex:785-791`): if `0 < dτ < inf_j Δτ_{n,j}^*`, every cell's first-order update stays in
its local `Ω₁` domain. -/
theorem global_firstOrder_cfl_omega1 {N : ℕ} {ε dξ dτ : ℝ}
    (kMin kMax : Fin N → ℝ) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ)
    (hU : ∀ j : Fin N, U j ∈ omega1 ε (kMin j) (kMax j))
    (hdτ_lt : (dτ : WithTop ℝ) <
      (Finset.univ : Finset (Fin N)).inf (fun j ↦ deltaTauStar dξ ε (U j) (vCurr j) (vNext j))) :
    ∀ j : Fin N,
      firstOrderStep dτ dξ (U j) (vCurr j) (vNext j) ∈ omega1 ε (kMin j) (kMax j) := by
  intro j
  exact firstOrderStep_mem_omega1 hε hdξ hdτ (hU j)
    (lt_of_lt_of_le hdτ_lt (Finset.inf_le (Finset.mem_univ j)))

/-- Multi-cell global first-order CFL bound for local `Ω` domains in the ARZ model (`γ > 0`,
Remark 4.2, `paper.tex:785-791`). -/
theorem global_firstOrder_cfl_arzPos {N : ℕ} {vRef γ ε dξ dτ : ℝ}
    (kMin kMax vMin vMax : Fin N → ℝ)
    (hvRef : 0 < vRef) (hγ : 0 < γ) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ)
    (hvCurr : ∀ j : Fin N, vCurr j = curvV (arzPosLaw vRef γ hvRef hγ) (U j))
    (hU : ∀ j : Fin N,
      U j ∈ omega (arzPosLaw vRef γ hvRef hγ) ε (kMin j) (kMax j) (vMin j) (vMax j))
    (hdτ_lt : (dτ : WithTop ℝ) < (Finset.univ : Finset (Fin N)).inf (fun j ↦
      min (deltaTauStar dξ ε (U j) (vCurr j) (vNext j))
        (deltaTauDoubleStarARZPos vRef γ dξ (U j) (vMax j) (vMin j) (vCurr j) (vNext j)))) :
    ∀ j : Fin N,
      firstOrderStep dτ dξ (U j) (vCurr j) (vNext j) ∈
        omega (arzPosLaw vRef γ hvRef hγ) ε (kMin j) (kMax j) (vMin j) (vMax j) := by
  intro j
  exact firstOrderStep_arzPos_mem_omega hvRef hγ hε hdξ hdτ (hU j) (hvCurr j)
    (lt_of_lt_of_le hdτ_lt (Finset.inf_le (Finset.mem_univ j)))

/-- Multi-cell global first-order CFL bound for local `Ω` domains in the ARZ model (`γ = 0`,
Remark 4.2, `paper.tex:785-791`). -/
theorem global_firstOrder_cfl_arzZero {N : ℕ} {vRef ε dξ dτ : ℝ}
    (kMin kMax vMin vMax : Fin N → ℝ)
    (hvRef : 0 < vRef) (hε : 0 ≤ ε) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ)
    (hvCurr : ∀ j : Fin N, vCurr j = curvV (arzZeroLaw vRef hvRef) (U j))
    (hU : ∀ j : Fin N,
      U j ∈ omega (arzZeroLaw vRef hvRef) ε (kMin j) (kMax j) (vMin j) (vMax j))
    (hdτ_lt : (dτ : WithTop ℝ) < (Finset.univ : Finset (Fin N)).inf (fun j ↦
      min (deltaTauStar dξ ε (U j) (vCurr j) (vNext j))
        (deltaTauDoubleStarARZZero vRef dξ (U j) (vMax j) (vMin j) (vCurr j) (vNext j)))) :
    ∀ j : Fin N,
      firstOrderStep dτ dξ (U j) (vCurr j) (vNext j) ∈
        omega (arzZeroLaw vRef hvRef) ε (kMin j) (kMax j) (vMin j) (vMax j) := by
  intro j
  exact firstOrderStep_arzZero_mem_omega hvRef hε hdξ hdτ (hU j) (hvCurr j)
    (lt_of_lt_of_le hdτ_lt (Finset.inf_le (Finset.mem_univ j)))

/-- Multi-cell global first-order CFL bound for local `Ω` domains in the sedimentation model
(Remark 4.2, `paper.tex:785-791`). -/
theorem global_firstOrder_cfl_sedimentation {N : ℕ} {ε dξ dτ : ℝ}
    (kMin kMax vMin vMax : Fin N → ℝ)
    (hε : 0 ≤ ε) (hvMin : ∀ j : Fin N, 0 ≤ vMin j) (hdξ : 0 < dξ) (hdτ : 0 < dτ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ)
    (hvCurr : ∀ j : Fin N, vCurr j = curvV sedimentationLaw (U j))
    (hU : ∀ j : Fin N,
      U j ∈ omega sedimentationLaw ε (kMin j) (kMax j) (vMin j) (vMax j))
    (hdτ_lt : (dτ : WithTop ℝ) < (Finset.univ : Finset (Fin N)).inf (fun j ↦
      min (deltaTauStar dξ ε (U j) (vCurr j) (vNext j))
        (deltaTauDoubleStarSed dξ (U j) (vMax j) (vMin j) (vCurr j) (vNext j)))) :
    ∀ j : Fin N,
      firstOrderStep dτ dξ (U j) (vCurr j) (vNext j) ∈
        omega sedimentationLaw ε (kMin j) (kMax j) (vMin j) (vMax j) := by
  intro j
  exact firstOrderStep_sedimentation_mem_omega hε (hvMin j) hdξ hdτ (hU j) (hvCurr j)
    (lt_of_lt_of_le hdτ_lt (Finset.inf_le (Finset.mem_univ j)))

/-- Closed parameter rectangle `[0, lM] × [0, lP]` in `(θ_{j-1/2}, θ_{j+1/2})`-space. -/
def rectBox (lM lP : ℝ) : Set (ℝ × ℝ) :=
  {θ | θ.1 ∈ Icc 0 lM ∧ θ.2 ∈ Icc 0 lP}

/-- Definitional expansion of `rectBox`. -/
theorem rectBox_def (lM lP : ℝ) :
    rectBox lM lP = {θ | θ.1 ∈ Icc 0 lM ∧ θ.2 ∈ Icc 0 lP} := by rfl

/-- Membership characterization for `rectBox`. -/
@[simp] lemma mem_rectBox_iff (lM lP : ℝ) (θ : ℝ × ℝ) :
    θ ∈ rectBox lM lP ↔ θ.1 ∈ Icc 0 lM ∧ θ.2 ∈ Icc 0 lP := by rfl

/-- Convexity of `rectBox lM lP`. -/
lemma convex_rectBox (lM lP : ℝ) : Convex ℝ (rectBox lM lP) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  rw [mem_rectBox_iff] at h₁ h₂ ⊢
  exact ⟨convex_Icc 0 lM h₁.1 h₂.1 ha hb hab, convex_Icc 0 lP h₁.2 h₂.2 ha hb hab⟩

/-- Containment of `rectBox lM lP` inside `rectBox lM' lP'` under componentwise bounds. -/
lemma rectBox_mono {lM lP lM' lP' : ℝ} (hM : lM ≤ lM') (hP : lP ≤ lP') :
    rectBox lM lP ⊆ rectBox lM' lP' := fun _ ⟨h1, h2⟩ ↦
  ⟨⟨h1.1, h1.2.trans hM⟩, ⟨h2.1, h2.2.trans hP⟩⟩

/-- `(0, 0)` belongs to `rectBox lM lP` whenever `0 ≤ lM` and `0 ≤ lP`. -/
lemma zero_mem_rectBox {lM lP : ℝ} (hM : 0 ≤ lM) (hP : 0 ≤ lP) :
    (0, 0) ∈ rectBox lM lP := by
  rw [mem_rectBox_iff]
  exact ⟨⟨le_refl 0, hM⟩, ⟨le_refl 0, hP⟩⟩

/-! ### 2. Step 1: Decoupled Linear Constraints and `S₁` -/

/-- First-order margin `Γ_j^{[i]}` (`i : Fin 5`) for the five linear constraints of `\eqref{C1}`
(`paper.tex:840-844`; index `2` fixes the `\Gamma_j^{[4]}` typo at `paper.tex:841`). -/
def gammaStep1 (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (i : Fin 5) : ℝ :=
  let lam := dτ / dξ
  match i with
  | 0 => U.2.2 + lam * (vNext - vCurr) - ε
  | 1 => U.2.2 + lam * (vNext - vCurr) - U.1
  | 2 => U.1
  | 3 => U.2.1 - kMin * U.1
  | 4 => kMax * U.1 - U.2.1

/-- Definitional expansion of `gammaStep1`. -/
theorem gammaStep1_def (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) :
    gammaStep1 dτ dξ ε kMin kMax U vCurr vNext = fun i ↦
      let lam := dτ / dξ
      match i with
      | 0 => U.2.2 + lam * (vNext - vCurr) - ε
      | 1 => U.2.2 + lam * (vNext - vCurr) - U.1
      | 2 => U.1
      | 3 => U.2.1 - kMin * U.1
      | 4 => kMax * U.1 - U.2.1 := by rfl

@[simp, grind =] lemma gammaStep1_zero (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) :
    gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 0 =
      U.2.2 + (dτ / dξ) * (vNext - vCurr) - ε := by rfl

@[simp, grind =] lemma gammaStep1_one (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) :
    gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 1 =
      U.2.2 + (dτ / dξ) * (vNext - vCurr) - U.1 := by rfl

@[simp, grind =] lemma gammaStep1_two (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) :
    gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 2 = U.1 := by rfl

@[simp, grind =] lemma gammaStep1_three (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) :
    gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 3 = U.2.1 - kMin * U.1 := by rfl

@[simp, grind =] lemma gammaStep1_four (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) :
    gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 4 = kMax * U.1 - U.2.1 := by rfl

/-- High-order interface difference coefficient `\widehat{\mathbf{G}}_{j \pm 1/2}^{\dag,[i]}`
(`paper.tex:864-869`). -/
def gDagStep1 (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) (i : Fin 5) : ℝ :=
  match i with
  | 0 => GhatEdge.2.2 + vEdge
  | 1 => GhatEdge.2.2 + vEdge - GhatEdge.1
  | 2 => GhatEdge.1
  | 3 => GhatEdge.2.1 - kMin * GhatEdge.1
  | 4 => kMax * GhatEdge.1 - GhatEdge.2.1

/-- Definitional expansion of `gDagStep1`. -/
theorem gDagStep1_def (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) :
    gDagStep1 kMin kMax vEdge GhatEdge = fun i ↦
      match i with
      | 0 => GhatEdge.2.2 + vEdge
      | 1 => GhatEdge.2.2 + vEdge - GhatEdge.1
      | 2 => GhatEdge.1
      | 3 => GhatEdge.2.1 - kMin * GhatEdge.1
      | 4 => kMax * GhatEdge.1 - GhatEdge.2.1 := by rfl

@[simp, grind =] lemma gDagStep1_zero (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) :
    gDagStep1 kMin kMax vEdge GhatEdge 0 = GhatEdge.2.2 + vEdge := by rfl

@[simp, grind =] lemma gDagStep1_one (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) :
    gDagStep1 kMin kMax vEdge GhatEdge 1 = GhatEdge.2.2 + vEdge - GhatEdge.1 := by rfl

@[simp, grind =] lemma gDagStep1_two (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) :
    gDagStep1 kMin kMax vEdge GhatEdge 2 = GhatEdge.1 := by rfl

@[simp, grind =] lemma gDagStep1_three (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) :
    gDagStep1 kMin kMax vEdge GhatEdge 3 = GhatEdge.2.1 - kMin * GhatEdge.1 := by rfl

@[simp, grind =] lemma gDagStep1_four (kMin kMax vEdge : ℝ) (GhatEdge : ℝ × ℝ × ℝ) :
    gDagStep1 kMin kMax vEdge GhatEdge 4 = kMax * GhatEdge.1 - GhatEdge.2.1 := by rfl

/-- Step 1 constraint functional `\mathcal{T}_j^{[i]}(\theta_{j-1/2}, \theta_{j+1/2})`
(`paper.tex:849`, `\eqref{step1}`). -/
def calTStep1 (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) (i : Fin 5) : ℝ :=
  gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i -
    (dτ / dξ) * (θP * gDagStep1 kMin kMax vNext GhatP i -
      θM * gDagStep1 kMin kMax vCurr GhatM i)

/-- Definitional expansion of `calTStep1`. -/
theorem calTStep1_def (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) (i : Fin 5) :
    calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θM θP i =
      gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i -
        (dτ / dξ) * (θP * gDagStep1 kMin kMax vNext GhatP i -
          θM * gDagStep1 kMin kMax vCurr GhatM i) := by rfl

/-- Exact algebraic equivalence between `calTStep1` and the five `\eqref{C1}` constraints on
`limitedStep` (`paper.tex:827-851`). -/
theorem calTStep1_eq_constraints (dτ dξ ε kMin kMax : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ) (θM θP : ℝ) :
    let U' := limitedStep dτ dξ U vCurr vNext GhatM GhatP θM θP
    calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θM θP 0 = curvJ U' - ε ∧
      calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θM θP 1 = curvJ U' - U'.1 ∧
      calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θM θP 2 = U'.1 ∧
      calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θM θP 3 = U'.2.1 - kMin * U'.1 ∧
      calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θM θP 4 =
        kMax * U'.1 - U'.2.1 := by
  intro U'
  have h124 := limitedStep_eq_124 dτ dξ U vCurr vNext GhatM GhatP θM θP
  dsimp only [U']
  rw [h124, curvJ_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [calTStep1_def, gammaStep1_zero, gammaStep1_one, gammaStep1_two, gammaStep1_three,
      gammaStep1_four, gDagStep1_zero, gDagStep1_one, gDagStep1_two, gDagStep1_three,
      gDagStep1_four] <;> ring

/-- Whenever `firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax` and `0 ≤ ε`,
`gammaStep1 ... 0, 1, 2` are strictly positive and `gammaStep1 ... 3, 4` are nonnegative
(`paper.tex:844`). -/
lemma gammaStep1_pos_of_firstOrder {dτ dξ ε kMin kMax : ℝ} (hε : 0 ≤ ε)
    {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ}
    (hFO : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax) :
    0 < gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 0 ∧
      0 < gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 1 ∧
      0 < gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 2 ∧
      0 ≤ gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 3 ∧
      0 ≤ gammaStep1 dτ dξ ε kMin kMax U vCurr vNext 4 := by
  have hU'1 : 0 < (firstOrderStep dτ dξ U vCurr vNext).1 := fst_pos_of_mem_omega1 hε hFO
  rw [mem_omega1_iff, curvJ_firstOrderStep, curvPhi_firstOrderStep, curvK_firstOrderStep,
    curvJ_def, curvK_def] at hFO
  have hJ' : 0 < U.2.2 + (dτ / dξ) * (vNext - vCurr) := hε.trans_lt hFO.1
  have hU1_pos : 0 < U.1 := by simpa [firstOrderStep_fst] using hU'1
  have hphi_lt : U.1 < U.2.2 + (dτ / dξ) * (vNext - vCurr) := (div_lt_one hJ').mp hFO.2.1.2
  have hk_lo : kMin * U.1 ≤ U.2.1 := (le_div_iff₀ hU1_pos).mp hFO.2.2.1
  have hk_hi : U.2.1 ≤ kMax * U.1 := (div_le_iff₀ hU1_pos).mp hFO.2.2.2
  refine ⟨by rw [gammaStep1_zero]; linarith [hFO.1],
    by rw [gammaStep1_one]; linarith,
    by rw [gammaStep1_two]; exact hU1_pos,
    by rw [gammaStep1_three]; linarith,
    by rw [gammaStep1_four]; linarith⟩

/-- Decoupled upper-bound pair `(\Lambda_{-1/2, I_j}^{[i]}, \Lambda_{+1/2, I_j}^{[i]})` for
cases (a)–(d) of Step 1 (`paper.tex:871-886`), parameterized by `strict : Bool`: `strict = true`
enforces `0 < \mathcal{T}_j^{[i]}(1, 1)` for open bounds `i ∈ {0, 1, 2}` (repairing
`paper.tex:881`), while `strict = false` uses literal `0 ≤ \mathcal{T}_j^{[i]}(1, 1)`
(`i ∈ {3, 4}`). -/
def lambdaStep1Comp (strict : Bool) (lam eps1 Γ gM gP : ℝ) : ℝ × ℝ :=
  if 0 ≤ gM then
    if gP ≤ 0 then (1, 1)
    else (1, min 1 (-Γ / (-lam * gP - eps1)))
  else
    if gP ≤ 0 then (min 1 (-Γ / (lam * gM - eps1)), 1)
    else if (if strict then 0 < Γ - lam * (gP - gM) else 0 ≤ Γ - lam * (gP - gM)) then (1, 1)
    else
      let q := -Γ / (lam * gM - lam * gP - eps1)
      (q, q)

/-- Definitional expansion of `lambdaStep1Comp`. -/
theorem lambdaStep1Comp_def (strict : Bool) (lam eps1 Γ gM gP : ℝ) :
    lambdaStep1Comp strict lam eps1 Γ gM gP =
      if 0 ≤ gM then
        if gP ≤ 0 then (1, 1)
        else (1, min 1 (-Γ / (-lam * gP - eps1)))
      else
        if gP ≤ 0 then (min 1 (-Γ / (lam * gM - eps1)), 1)
        else if (if strict then 0 < Γ - lam * (gP - gM) else 0 ≤ Γ - lam * (gP - gM)) then
          (1, 1)
        else
          let q := -Γ / (lam * gM - lam * gP - eps1)
          (q, q) := by rfl

/-- Step 1 upper bounds `(\Lambda_{-1/2, I_j}^1, \Lambda_{+1/2, I_j}^1)` taking the minimum over
all five constraints (`paper.tex:886`), with strict Case `(d)` checking for `i ∈ {0, 1, 2}`
(repairing `paper.tex:881`). -/
def lambdaStep1 (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let c (i : Fin 5) := lambdaStep1Comp (decide (i.1 < 3)) (dτ / dξ) eps1
    (gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i)
    (gDagStep1 kMin kMax vCurr GhatM i) (gDagStep1 kMin kMax vNext GhatP i)
  (min (c 0).1 (min (c 1).1 (min (c 2).1 (min (c 3).1 (c 4).1))),
   min (c 0).2 (min (c 1).2 (min (c 2).2 (min (c 3).2 (c 4).2))))

/-- Definitional expansion of `lambdaStep1`. -/
theorem lambdaStep1_def (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) :
    lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP =
      let c (i : Fin 5) := lambdaStep1Comp (decide (i.1 < 3)) (dτ / dξ) eps1
        (gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i)
        (gDagStep1 kMin kMax vCurr GhatM i) (gDagStep1 kMin kMax vNext GhatP i)
      (min (c 0).1 (min (c 1).1 (min (c 2).1 (min (c 3).1 (c 4).1))),
       min (c 0).2 (min (c 1).2 (min (c 2).2 (min (c 3).2 (c 4).2)))) := by rfl

/-- Step 1 parameter rectangle `S₁` (`paper.tex:888`). -/
def rectStep1 (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) : Set (ℝ × ℝ) :=
  let b := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
  rectBox b.1 b.2

/-- Definitional expansion of `rectStep1`. -/
theorem rectStep1_def (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) :
    rectStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP =
      let b := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
      rectBox b.1 b.2 := by rfl

private lemma lambdaStep1Comp_props {strict : Bool} {lam eps1 Γ gM gP : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps1) (hΓ : 0 ≤ Γ) :
    let b := lambdaStep1Comp strict lam eps1 Γ gM gP
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 ∧
      ∀ θM θP : ℝ, 0 ≤ θM → θM ≤ b.1 → 0 ≤ θP → θP ≤ b.2 →
        0 ≤ Γ - lam * (θP * gP - θM * gM) ∧
          (strict = true → 0 < Γ → 0 < Γ - lam * (θP * gP - θM * gM)) := by
  intro b
  dsimp only [b, lambdaStep1Comp]
  by_cases hgM : 0 ≤ gM
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgM h]
    by_cases hgP : gP ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgP h]
      refine ⟨zero_le_one, le_refl 1, zero_le_one, le_refl 1,
        fun θM θP hM0 _ hP0 _ ↦ ?_⟩
      have h1 : 0 ≤ θM * gM := mul_nonneg hM0 hgM
      have h2 : θP * gP ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0 hgP
      have h3 : 0 ≤ lam * (θM * gM - θP * gP) := mul_nonneg hlam.le (by linarith)
      exact ⟨by linarith, fun _ hΓpos ↦ by linarith⟩
    · have hgP_pos : 0 < gP := lt_of_not_ge hgP
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgP]
      have hden_pos : 0 < lam * gP + eps1 := by positivity
      have hquot : -Γ / (-lam * gP - eps1) = Γ / (lam * gP + eps1) := by
        rw [show -lam * gP - eps1 = -(lam * gP + eps1) by ring, neg_div_neg_eq]
      have hq_nonneg : 0 ≤ Γ / (lam * gP + eps1) := div_nonneg hΓ hden_pos.le
      refine ⟨zero_le_one, le_refl 1, le_min zero_le_one (hquot ▸ hq_nonneg), min_le_left _ _,
        fun θM θP hM0 _ hP0 hPb ↦ ?_⟩
      have hPb' : θP ≤ Γ / (lam * gP + eps1) := hPb.trans (hquot ▸ min_le_right _ _)
      have hmul : θP * (lam * gP + eps1) ≤ Γ := (le_div_iff₀ hden_pos).mp hPb'
      have heps_mul : 0 ≤ θP * eps1 := mul_nonneg hP0 heps.le
      have hθP_bound : lam * (θP * gP) ≤ Γ := by nlinarith
      have hM_nonneg : 0 ≤ lam * (θM * gM) := mul_nonneg hlam.le (mul_nonneg hM0 hgM)
      refine ⟨by linarith, fun _ hΓpos ↦ ?_⟩
      rcases eq_or_lt_of_le hP0 with rfl | hP_pos
      · linarith
      · have heps_pos : 0 < θP * eps1 := mul_pos hP_pos heps
        nlinarith
  · have hgM_neg : gM < 0 := lt_of_not_ge hgM
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgM]
    by_cases hgP : gP ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgP h]
      have hden_pos : 0 < -lam * gM + eps1 := by nlinarith
      have hquot : -Γ / (lam * gM - eps1) = Γ / (-lam * gM + eps1) := by
        rw [show lam * gM - eps1 = -(-lam * gM + eps1) by ring, neg_div_neg_eq]
      have hq_nonneg : 0 ≤ Γ / (-lam * gM + eps1) := div_nonneg hΓ hden_pos.le
      refine ⟨le_min zero_le_one (hquot ▸ hq_nonneg), min_le_left _ _, zero_le_one, le_refl 1,
        fun θM θP hM0 hMb hP0 _ ↦ ?_⟩
      have hMb' : θM ≤ Γ / (-lam * gM + eps1) := hMb.trans (hquot ▸ min_le_right _ _)
      have hmul : θM * (-lam * gM + eps1) ≤ Γ := (le_div_iff₀ hden_pos).mp hMb'
      have heps_mul : 0 ≤ θM * eps1 := mul_nonneg hM0 heps.le
      have hθM_bound : lam * (θM * (-gM)) ≤ Γ := by nlinarith
      have hP_nonneg : 0 ≤ lam * (θP * (-gP)) :=
        mul_nonneg hlam.le (mul_nonneg hP0 (neg_nonneg.mpr hgP))
      refine ⟨by linarith, fun _ hΓpos ↦ ?_⟩
      rcases eq_or_lt_of_le hM0 with rfl | hM_pos
      · linarith
      · have heps_pos : 0 < θM * eps1 := mul_pos hM_pos heps
        nlinarith
    · have hgP_pos : 0 < gP := lt_of_not_ge hgP
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgP]
      by_cases h11 : if strict then 0 < Γ - lam * (gP - gM) else 0 ≤ Γ - lam * (gP - gM)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h]
        refine ⟨zero_le_one, le_refl 1, zero_le_one, le_refl 1,
          fun θM θP hM0 hM1 hP0 hP1 ↦ ?_⟩
        have h1 : θP * gP ≤ gP := mul_le_of_le_one_left hgP_pos.le hP1
        have h2 : -(θM * gM) ≤ -gM := by nlinarith
        have h3 : lam * (θP * gP - θM * gM) ≤ lam * (gP - gM) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam.le
        have h11_le : 0 ≤ Γ - lam * (gP - gM) := by
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h11 <;> linarith
        refine ⟨by linarith, fun hstr _ ↦ ?_⟩
        simp only [hstr, ↓reduceIte] at h11
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h11]
        have hle11 : Γ ≤ lam * (gP - gM) := by
          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h11 <;> linarith
        have hden_pos : 0 < lam * (gP - gM) + eps1 := by nlinarith
        have hquot : -Γ / (lam * gM - lam * gP - eps1) = Γ / (lam * (gP - gM) + eps1) := by
          rw [show lam * gM - lam * gP - eps1 = -(lam * (gP - gM) + eps1) by ring, neg_div_neg_eq]
        have hq_nonneg : 0 ≤ Γ / (lam * (gP - gM) + eps1) := div_nonneg hΓ hden_pos.le
        have hq_le1 : Γ / (lam * (gP - gM) + eps1) ≤ 1 :=
          (div_le_one hden_pos).mpr (by linarith)
        refine ⟨hquot ▸ hq_nonneg, hquot ▸ hq_le1, hquot ▸ hq_nonneg, hquot ▸ hq_le1,
          fun θM θP hM0 hMb hP0 hPb ↦ ?_⟩
        have hMb' : θM ≤ Γ / (lam * (gP - gM) + eps1) := hquot ▸ hMb
        have hPb' : θP ≤ Γ / (lam * (gP - gM) + eps1) := hquot ▸ hPb
        have hdiff : θP * gP - θM * gM ≤ Γ / (lam * (gP - gM) + eps1) * (gP - gM) := by
          nlinarith [hgP_pos, hgM_neg]
        have hscaled : lam * (θP * gP - θM * gM) ≤
            (Γ / (lam * (gP - gM) + eps1)) * (lam * (gP - gM)) := by nlinarith
        have hprod : (Γ / (lam * (gP - gM) + eps1)) * (lam * (gP - gM) + eps1) = Γ :=
          div_mul_cancel₀ _ hden_pos.ne'
        have hmul_eps : 0 ≤ (Γ / (lam * (gP - gM) + eps1)) * eps1 :=
          mul_nonneg hq_nonneg heps.le
        refine ⟨by linarith, fun _ hΓpos ↦ ?_⟩
        have hq_pos : 0 < Γ / (lam * (gP - gM) + eps1) := div_pos hΓpos hden_pos
        have heps_pos : 0 < (Γ / (lam * (gP - gM) + eps1)) * eps1 := mul_pos hq_pos heps
        linarith

private lemma lambdaStep1_le_comp (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ)
    (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ) (i : Fin 5) :
    let b := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
    let ci := lambdaStep1Comp (decide (i.1 < 3)) (dτ / dξ) eps1
      (gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i)
      (gDagStep1 kMin kMax vCurr GhatM i) (gDagStep1 kMin kMax vNext GhatP i)
    b.1 ≤ ci.1 ∧ b.2 ≤ ci.2 := by
  fin_cases i <;> simp only [lambdaStep1_def]
  · exact ⟨min_le_left _ _, min_le_left _ _⟩
  · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  · exact ⟨(min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  · exact ⟨(min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- Bounds `0 ≤ Λ₁ ≤ 1` for `lambdaStep1` whenever `0 < dτ`, `0 < dξ`, `0 < eps1`, and the
first-order margins `gammaStep1` are nonnegative (`paper.tex:886`). -/
lemma lambdaStep1_bounds {dτ dξ ε kMin kMax eps1 : ℝ} (hdτ : 0 < dτ) (hdξ : 0 < dξ)
    (heps : 0 < eps1) (hε : 0 ≤ ε) {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ}
    (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax) :
    let b := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
    0 ≤ b.1 ∧ b.1 ≤ 1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1 := by
  have hlam : 0 < dτ / dξ := div_pos hdτ hdξ
  have hg := gammaStep1_pos_of_firstOrder hε hFO
  have hcomp : ∀ i : Fin 5, 0 ≤ gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i := fun i ↦ by
    fin_cases i <;> [exact hg.1.le; exact hg.2.1.le; exact hg.2.2.1.le;
      exact hg.2.2.2.1; exact hg.2.2.2.2]
  have hp : ∀ i : Fin 5,
      let ci := lambdaStep1Comp (decide (i.1 < 3)) (dτ / dξ) eps1
        (gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i)
        (gDagStep1 kMin kMax vCurr GhatM i) (gDagStep1 kMin kMax vNext GhatP i)
      0 ≤ ci.1 ∧ ci.1 ≤ 1 ∧ 0 ≤ ci.2 ∧ ci.2 ≤ 1 := fun i ↦ by
    have h := lambdaStep1Comp_props (strict := decide (i.1 < 3)) hlam heps (hcomp i)
      (gM := gDagStep1 kMin kMax vCurr GhatM i) (gP := gDagStep1 kMin kMax vNext GhatP i)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lambdaStep1_def]
    simp only [le_min_iff]
    exact ⟨(hp 0).1, (hp 1).1, (hp 2).1, (hp 3).1, (hp 4).1⟩
  · exact (lambdaStep1_le_comp dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP 0).1.trans
      (hp 0).2.1
  · rw [lambdaStep1_def]
    simp only [le_min_iff]
    exact ⟨(hp 0).2.2.1, (hp 1).2.2.1, (hp 2).2.2.1, (hp 3).2.2.1, (hp 4).2.2.1⟩
  · exact (lambdaStep1_le_comp dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP 0).2.trans
      (hp 0).2.2.2

/-- On `rectStep1` (`S₁`), all five Step 1 constraints `calTStep1` are nonnegative
(`paper.tex:849`, `\eqref{step1}`). -/
theorem calTStep1_nonneg_of_mem_rectStep1 {dτ dξ ε kMin kMax eps1 : ℝ}
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ} {GhatM GhatP : ℝ × ℝ × ℝ}
    (hFO : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax)
    {θ : ℝ × ℝ} (hθ : θ ∈ rectStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP)
    (i : Fin 5) :
    0 ≤ calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θ.1 θ.2 i := by
  have hlam : 0 < dτ / dξ := div_pos hdτ hdξ
  have hg := gammaStep1_pos_of_firstOrder hε hFO
  have hΓ : 0 ≤ gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i := by
    fin_cases i <;> [exact hg.1.le; exact hg.2.1.le; exact hg.2.2.1.le;
      exact hg.2.2.2.1; exact hg.2.2.2.2]
  rw [rectStep1_def, mem_rectBox_iff] at hθ
  have hle := lambdaStep1_le_comp dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP i
  have hprop := lambdaStep1Comp_props (strict := decide (i.1 < 3)) hlam heps hΓ
    (gM := gDagStep1 kMin kMax vCurr GhatM i) (gP := gDagStep1 kMin kMax vNext GhatP i)
  rw [calTStep1_def]
  exact (hprop.2.2.2.2 θ.1 θ.2 hθ.1.1 (hθ.1.2.trans hle.1) hθ.2.1 (hθ.2.2.trans hle.2)).1

/-- Membership in the open invariant domain `Ω₁` for every `θ ∈ S₁` under the strict Step 1
Case `(d)` repair for `i ∈ {0, 1, 2}` (`paper.tex:830-889`). -/
theorem limitedStep_mem_omega1_of_step1 {dτ dξ ε kMin kMax eps1 : ℝ}
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ} {GhatM GhatP : ℝ × ℝ × ℝ}
    (hFO : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax)
    {θ : ℝ × ℝ} (hθ : θ ∈ rectStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈ omega1 ε kMin kMax := by
  have hlam : 0 < dτ / dξ := div_pos hdτ hdξ
  have hg := gammaStep1_pos_of_firstOrder hε hFO
  have hθ' := hθ
  rw [rectStep1_def, mem_rectBox_iff] at hθ'
  have hStrict (i : Fin 3) :
      0 < calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θ.1 θ.2 ⟨i.1, by omega⟩ := by
    let idx : Fin 5 := ⟨i.1, by omega⟩
    have hΓpos : 0 < gammaStep1 dτ dξ ε kMin kMax U vCurr vNext idx := by
      fin_cases i <;> [exact hg.1; exact hg.2.1; exact hg.2.2.1]
    have hstr : decide (idx.1 < 3) = true := by
      simp only [idx, decide_eq_true_eq]
      omega
    have hle := lambdaStep1_le_comp dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP idx
    have hprop := lambdaStep1Comp_props (strict := decide (idx.1 < 3)) hlam heps hΓpos.le
      (gM := gDagStep1 kMin kMax vCurr GhatM idx)
      (gP := gDagStep1 kMin kMax vNext GhatP idx)
    rw [calTStep1_def]
    exact (hprop.2.2.2.2 θ.1 θ.2 hθ'.1.1 (hθ'.1.2.trans hle.1)
      hθ'.2.1 (hθ'.2.2.trans hle.2)).2 hstr hΓpos
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ :=
    calTStep1_eq_constraints dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θ.1 θ.2
  have hs0 : 0 < calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θ.1 θ.2 0 := hStrict 0
  have hs1 : 0 < calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θ.1 θ.2 1 := hStrict 1
  have hs2 : 0 < calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP θ.1 θ.2 2 := hStrict 2
  have hT3 := calTStep1_nonneg_of_mem_rectStep1 hdτ hdξ heps hε hFO hθ 3
  have hT4 := calTStep1_nonneg_of_mem_rectStep1 hdτ hdξ heps hε hFO hθ 4
  set U' := limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2
  have hJε : ε < curvJ U' := by linarith
  have hJpos : 0 < curvJ U' := hε.trans_lt hJε
  have hU1_pos : 0 < U'.1 := by linarith
  have hU1_lt_J : U'.1 < curvJ U' := by linarith
  rw [mem_omega1_iff]
  refine ⟨hJε, ?_, ?_⟩
  · rw [curvPhi_def, ← curvJ_def]
    exact ⟨div_pos hU1_pos hJpos, (div_lt_one hJpos).mpr hU1_lt_J⟩
  · rw [curvK_def]
    exact ⟨(le_div_iff₀ hU1_pos).mpr (by linarith), (div_le_iff₀ hU1_pos).mpr (by linarith)⟩

/-- Counterexample refuting the literal non-strict Step 1 Case `(d)` condition (`paper.tex:881`)
on open constraints `i ∈ {0, 1, 2}`: at `U = (1/2, 1/2, 1)`, `GhatM = (-1/4, -1/4, -1/2)`,
`GhatP = (1/4, 1/4, -1/2)`, `vCurr = vNext = 1/2`, `dτ = dξ = 1`, `ε = 1/100`, `kMin = 1/2`,
`kMax = 2`, the first-order update lies in `Ω₁` and literal `0 ≤ \mathcal{T}_j^{[i]}(1, 1)`
returns `(1, 1)` for every `i : Fin 5` (hitting Case `(d)` equality at `i = 2`), yet
`limitedStep ... 1 1 = (0, 0, 1) ∉ Ω₁`; the strict repair `lambdaStep1` preserves `Ω₁`. -/
theorem not_step1_case_d_non_strict :
    let U : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1)
    let GhatM : ℝ × ℝ × ℝ := (-1 / 4, -1 / 4, -1 / 2)
    let GhatP : ℝ × ℝ × ℝ := (1 / 4, 1 / 4, -1 / 2)
    let vCurr := (1 / 2 : ℝ)
    let vNext := (1 / 2 : ℝ)
    let dτ := (1 : ℝ)
    let dξ := (1 : ℝ)
    let ε := (1 / 100 : ℝ)
    let kMin := (1 / 2 : ℝ)
    let kMax := (2 : ℝ)
    let eps1 := (1e-13 : ℝ)
    firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax ∧
      (∀ i : Fin 5,
        lambdaStep1Comp false (dτ / dξ) eps1
          (gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i)
          (gDagStep1 kMin kMax vCurr GhatM i)
          (gDagStep1 kMin kMax vNext GhatP i) = (1, 1)) ∧
      gDagStep1 kMin kMax vCurr GhatM 2 < 0 ∧
      0 < gDagStep1 kMin kMax vNext GhatP 2 ∧
      calTStep1 dτ dξ ε kMin kMax U vCurr vNext GhatM GhatP 1 1 2 = 0 ∧
      limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1 = (0, 0, 1) ∧
      limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1 ∉ omega1 ε kMin kMax ∧
      ∀ θ ∈ rectStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP,
        limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈ omega1 ε kMin kMax := by
  intro U GhatM GhatP vCurr vNext dτ dξ ε kMin kMax eps1
  have hFO : firstOrderStep dτ dξ U vCurr vNext ∈ omega1 ε kMin kMax := by
    rw [mem_omega1_iff]
    simp only [firstOrderStep_apply, U, vCurr, vNext, dτ, dξ, curvJ_mk, curvPhi_mk, curvK_mk]
    norm_num [ε, kMin, kMax]
  have hlit : ∀ i : Fin 5,
      lambdaStep1Comp false (dτ / dξ) eps1
        (gammaStep1 dτ dξ ε kMin kMax U vCurr vNext i)
        (gDagStep1 kMin kMax vCurr GhatM i)
        (gDagStep1 kMin kMax vNext GhatP i) = (1, 1) := fun i ↦ by
    fin_cases i <;>
      simp only [lambdaStep1Comp_def, gammaStep1_def, gDagStep1_def, U, GhatM, GhatP, vCurr,
        vNext, dτ, dξ, ε, kMin, kMax, eps1, Bool.false_eq_true, ↓reduceIte] <;>
      norm_num
  have hstep11 : limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1 = (0, 0, 1) := by
    rw [limitedStep_eq_124]
    ext <;> simp [U, GhatM, GhatP, vCurr, vNext, dτ, dξ] <;> norm_num
  have hnot : limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1 ∉ omega1 ε kMin kMax := by
    rw [hstep11, mem_omega1_iff, curvPhi_mk]
    norm_num
  refine ⟨hFO, hlit, ?_, ?_, ?_, hstep11, hnot, fun θ hθ ↦
    limitedStep_mem_omega1_of_step1 (by norm_num [dτ]) (by norm_num [dξ]) (by norm_num [eps1])
      (by norm_num [ε]) hFO hθ⟩
  · simp [GhatM]; norm_num
  · simp [GhatP]
  · simp [calTStep1_def, U, GhatM, GhatP, vCurr, vNext, dτ, dξ]
    norm_num

/-! ### 3. Step 2: Polygon `P` and Lower Velocity Rectangle `S₂` -/

/-- Step 2 vertices `a₁ = (ΛM, 0)`, `a₂ = (ΛM, ΛP)`, `a₃ = (0, ΛP)` of `S₁` (`paper.tex:898`). -/
def step2Vertices (lM lP : ℝ) : Fin 3 → ℝ × ℝ
  | 0 => (lM, 0)
  | 1 => (lM, lP)
  | 2 => (0, lP)

/-- Definitional expansion of `step2Vertices`. -/
theorem step2Vertices_def (lM lP : ℝ) :
    step2Vertices lM lP = fun i ↦ match i with
      | 0 => (lM, 0)
      | 1 => (lM, lP)
      | 2 => (0, lP) := by rfl

@[simp, grind =] lemma step2Vertices_zero (lM lP : ℝ) : step2Vertices lM lP 0 = (lM, 0) := by rfl
@[simp, grind =] lemma step2Vertices_one (lM lP : ℝ) : step2Vertices lM lP 1 = (lM, lP) := by rfl
@[simp, grind =] lemma step2Vertices_two (lM lP : ℝ) : step2Vertices lM lP 2 = (0, lP) := by rfl

/-- Step 2 shrunk polygon `P = convHull {0, r₁ a₁, r₂ a₂, r₃ a₃}` (`paper.tex:901`). -/
def step2Polygon (lM lP : ℝ) (r : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {0, r 0 • step2Vertices lM lP 0, r 1 • step2Vertices lM lP 1,
    r 2 • step2Vertices lM lP 2}

/-- Definitional expansion of `step2Polygon`. -/
theorem step2Polygon_def (lM lP : ℝ) (r : Fin 3 → ℝ) :
    step2Polygon lM lP r =
      convexHull ℝ {0, r 0 • step2Vertices lM lP 0, r 1 • step2Vertices lM lP 1,
        r 2 • step2Vertices lM lP 2} := by rfl

/-- Step 2 upper bounds `(min r₁ r₂ * ΛM, min r₂ r₃ * ΛP)` (`paper.tex:908`). -/
def step2Bounds (lM lP : ℝ) (r : Fin 3 → ℝ) : ℝ × ℝ :=
  (min (r 0) (r 1) * lM, min (r 1) (r 2) * lP)

/-- Definitional expansion of `step2Bounds`. -/
theorem step2Bounds_def (lM lP : ℝ) (r : Fin 3 → ℝ) :
    step2Bounds lM lP r = (min (r 0) (r 1) * lM, min (r 1) (r 2) * lP) := by rfl

@[simp, grind =] lemma step2Bounds_apply (lM lP : ℝ) (r : Fin 3 → ℝ) :
    step2Bounds lM lP r = (min (r 0) (r 1) * lM, min (r 1) (r 2) * lP) := by rfl

/-- Step 2 parameter rectangle `S₂` (`paper.tex:904`). -/
def rectStep2 (lM lP : ℝ) (r : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  let b := step2Bounds lM lP r
  rectBox b.1 b.2

/-- Definitional expansion of `rectStep2`. -/
theorem rectStep2_def (lM lP : ℝ) (r : Fin 3 → ℝ) :
    rectStep2 lM lP r = let b := step2Bounds lM lP r; rectBox b.1 b.2 := by rfl

/-- `S₂ ⊆ S₁` whenever `0 ≤ lM`, `0 ≤ lP`, and `r i ∈ [0, 1]` (`paper.tex:901-910`). -/
lemma rectStep2_subset_rectStep1 {lM lP : ℝ} (hlM : 0 ≤ lM) (hlP : 0 ≤ lP)
    {r : Fin 3 → ℝ} (hr : ∀ i : Fin 3, r i ∈ Icc 0 1) :
    rectStep2 lM lP r ⊆ rectBox lM lP := by
  rw [rectStep2_def, step2Bounds_apply]
  refine rectBox_mono ?_ ?_
  · calc min (r 0) (r 1) * lM ≤ 1 * lM :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hr 0).2) hlM
      _ = lM := one_mul lM
  · calc min (r 1) (r 2) * lP ≤ 1 * lP :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hr 1).2) hlP
      _ = lP := one_mul lP

private lemma convex_combo3_mem_step2Polygon {lM lP : ℝ} {r : Fin 3 → ℝ}
    {w₀ w₁ w₂ w₃ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    w₀ • (0 : ℝ × ℝ) + w₁ • (r 0 • step2Vertices lM lP 0) +
        w₂ • (r 1 • step2Vertices lM lP 1) + w₃ • (r 2 • step2Vertices lM lP 2) ∈
      step2Polygon lM lP r := by
  rw [step2Polygon_def]
  set S : Set (ℝ × ℝ) := {0, r 0 • step2Vertices lM lP 0, r 1 • step2Vertices lM lP 1,
    r 2 • step2Vertices lM lP 2}
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hsub := subset_convexHull ℝ S
  have hm₀ : (0 : ℝ × ℝ) ∈ convexHull ℝ S := hsub (by simp [S])
  have hm₁ : r 0 • step2Vertices lM lP 0 ∈ convexHull ℝ S := hsub (by simp [S])
  have hm₂ : r 1 • step2Vertices lM lP 1 ∈ convexHull ℝ S := hsub (by simp [S])
  have hm₃ : r 2 • step2Vertices lM lP 2 ∈ convexHull ℝ S := hsub (by simp [S])
  let w : Fin 4 → ℝ := ![w₀, w₁, w₂, w₃]
  let z : Fin 4 → ℝ × ℝ := ![0, r 0 • step2Vertices lM lP 0,
    r 1 • step2Vertices lM lP 1, r 2 • step2Vertices lM lP 2]
  have hsum4 : ∑ i : Fin 4, w i = 1 := by simp [w, Fin.sum_univ_four]; linarith
  have hmem4 : ∑ i : Fin 4, w i • z i ∈ convexHull ℝ S := by
    refine hconv.sum_mem (fun i _ ↦ ?_) hsum4 (fun i _ ↦ ?_)
    · fin_cases i
      · exact hw₀
      · exact hw₁
      · exact hw₂
      · exact hw₃
    · fin_cases i
      · exact hm₀
      · exact hm₁
      · exact hm₂
      · exact hm₃
  have heq : ∑ i : Fin 4, w i • z i =
      w₀ • (0 : ℝ × ℝ) + w₁ • (r 0 • step2Vertices lM lP 0) +
        w₂ • (r 1 • step2Vertices lM lP 1) + w₃ • (r 2 • step2Vertices lM lP 2) := by
    simp only [Fin.sum_univ_four, w, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    rfl
  exact heq ▸ hmem4

/-- Every parameter pair `θ ∈ S₂` belongs to the convex polygon `P = convHull {0, b₁, b₂, b₃}`
(`paper.tex:901-910`, Figure `\ref{fig:sub1}`). -/
theorem rectStep2_subset_polygon {lM lP : ℝ} (hlM : 0 ≤ lM) (hlP : 0 ≤ lP)
    {r : Fin 3 → ℝ} (hr : ∀ i : Fin 3, r i ∈ Icc 0 1) :
    rectStep2 lM lP r ⊆ step2Polygon lM lP r := by
  intro ⟨x, y⟩ hθ
  rw [rectStep2_def, step2Bounds_apply, mem_rectBox_iff] at hθ
  rcases hθ with ⟨⟨hx0, hx⟩, ⟨hy0, hy⟩⟩
  let t₁ : ℝ := if lM = 0 then 0 else x / lM
  let t₂ : ℝ := if lP = 0 then 0 else y / lP
  have hx_eq : x = t₁ * lM := by
    by_cases h : lM = 0
    · have : x = 0 := le_antisymm (by simpa [h] using hx) hx0
      simp [t₁, h, this]
    · dsimp only [t₁]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, div_mul_cancel₀ _ h]
  have hy_eq : y = t₂ * lP := by
    by_cases h : lP = 0
    · have : y = 0 := le_antisymm (by simpa [h] using hy) hy0
      simp [t₂, h, this]
    · dsimp only [t₂]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, div_mul_cancel₀ _ h]
  have ht₁0 : 0 ≤ t₁ := by
    by_cases h : lM = 0
    · simp [t₁, h]
    · dsimp only [t₁]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact div_nonneg hx0 hlM
  have ht₁_le : t₁ ≤ min (r 0) (r 1) := by
    by_cases h : lM = 0
    · simp only [t₁, h, ↓reduceIte, le_min_iff]; exact ⟨(hr 0).1, (hr 1).1⟩
    · dsimp only [t₁]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact (div_le_iff₀ (lt_of_le_of_ne hlM (Ne.symm h))).mpr hx
  have ht₂0 : 0 ≤ t₂ := by
    by_cases h : lP = 0
    · simp [t₂, h]
    · dsimp only [t₂]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact div_nonneg hy0 hlP
  have ht₂_le : t₂ ≤ min (r 1) (r 2) := by
    by_cases h : lP = 0
    · simp only [t₂, h, ↓reduceIte, le_min_iff]; exact ⟨(hr 1).1, (hr 2).1⟩
    · dsimp only [t₂]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact (div_le_iff₀ (lt_of_le_of_ne hlP (Ne.symm h))).mpr hy
  by_cases h12 : t₁ ≤ t₂
  · rcases (hr 1).1.eq_or_lt with hr1_0 | hr1_pos
    · have ht₂0' : t₂ ≤ 0 := ht₂_le.trans (by rw [← hr1_0]; exact min_le_left _ _)
      have ht₁z : t₁ = 0 := le_antisymm (h12.trans ht₂0') ht₁0
      have ht₂z : t₂ = 0 := le_antisymm ht₂0' ht₂0
      have hxy : (x, y) = (1 : ℝ) • 0 + (0 : ℝ) • (r 0 • step2Vertices lM lP 0) +
          (0 : ℝ) • (r 1 • step2Vertices lM lP 1) + (0 : ℝ) • (r 2 • step2Vertices lM lP 2) := by
        ext <;> simp [hx_eq, hy_eq, ht₁z, ht₂z]
      rw [hxy]
      exact convex_combo3_mem_step2Polygon zero_le_one (le_refl 0) (le_refl 0) (le_refl 0) (by ring)
    · rcases (hr 2).1.eq_or_lt with hr2_0 | hr2_pos
      · have ht₂0' : t₂ ≤ 0 := ht₂_le.trans (by rw [← hr2_0]; exact min_le_right _ _)
        have ht₁z : t₁ = 0 := le_antisymm (h12.trans ht₂0') ht₁0
        have ht₂z : t₂ = 0 := le_antisymm ht₂0' ht₂0
        have hxy : (x, y) = (1 : ℝ) • 0 + (0 : ℝ) • (r 0 • step2Vertices lM lP 0) +
            (0 : ℝ) • (r 1 • step2Vertices lM lP 1) +
            (0 : ℝ) • (r 2 • step2Vertices lM lP 2) := by
          ext <;> simp [hx_eq, hy_eq, ht₁z, ht₂z]
        rw [hxy]
        exact convex_combo3_mem_step2Polygon zero_le_one (le_refl 0) (le_refl 0) (le_refl 0)
          (by ring)
      · let w₂ := t₁ / r 1
        let w₃ := (t₂ - t₁) / r 2
        let w₀ := 1 - w₂ - w₃
        have hw₂ : 0 ≤ w₂ := div_nonneg ht₁0 hr1_pos.le
        have hw₃ : 0 ≤ w₃ := div_nonneg (sub_nonneg.mpr h12) hr2_pos.le
        have ht₂_r1 : t₂ ≤ r 1 := ht₂_le.trans (min_le_left _ _)
        have ht₂_r2 : t₂ ≤ r 2 := ht₂_le.trans (min_le_right _ _)
        have hw_sum_le : w₂ + w₃ ≤ 1 := by
          rcases le_or_gt (r 1) (r 2) with hrr | hrr
          · have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr h12) hr1_pos hrr
            have hsum_eq : t₁ / r 1 + (t₂ - t₁) / r 1 = t₂ / r 1 := by
              rw [← add_div, add_sub_cancel]
            have hle1 : t₂ / r 1 ≤ 1 := (div_le_one hr1_pos).mpr ht₂_r1
            dsimp only [w₂, w₃]; linarith
          · have hd := div_le_div_of_nonneg_left ht₁0 hr2_pos hrr.le
            have hsum_eq : t₁ / r 2 + (t₂ - t₁) / r 2 = t₂ / r 2 := by
              rw [← add_div, add_sub_cancel]
            have hle1 : t₂ / r 2 ≤ 1 := (div_le_one hr2_pos).mpr ht₂_r2
            dsimp only [w₂, w₃]; linarith
        have hw₀ : 0 ≤ w₀ := by dsimp only [w₀]; linarith
        have hxy : (x, y) = w₀ • 0 + (0 : ℝ) • (r 0 • step2Vertices lM lP 0) +
            w₂ • (r 1 • step2Vertices lM lP 1) + w₃ • (r 2 • step2Vertices lM lP 2) := by
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_zero,
              zero_add, zero_mul, add_zero, step2Vertices_zero, step2Vertices_one,
              step2Vertices_two]
            dsimp only [w₂]; rw [hx_eq]; field_simp [hr1_pos.ne']
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero,
              zero_add, add_zero, step2Vertices_zero, step2Vertices_one, step2Vertices_two]
            dsimp only [w₂, w₃]; rw [hy_eq]; field_simp [hr1_pos.ne', hr2_pos.ne']; ring
        rw [hxy]
        exact convex_combo3_mem_step2Polygon hw₀ (le_refl 0) hw₂ hw₃ (by dsimp only [w₀]; ring)
  · have h21 : t₂ < t₁ := lt_of_not_ge h12
    have hr0_pos : 0 < r 0 := by
      rcases (hr 0).1.eq_or_lt with h0 | h0
      · have : t₁ ≤ 0 := ht₁_le.trans (by rw [← h0]; exact min_le_left _ _)
        linarith
      · exact h0
    have hr1_pos : 0 < r 1 := by
      rcases (hr 1).1.eq_or_lt with h1 | h1
      · have : t₁ ≤ 0 := ht₁_le.trans (by rw [← h1]; exact min_le_right _ _)
        linarith
      · exact h1
    let w₁ := (t₁ - t₂) / r 0
    let w₂ := t₂ / r 1
    let w₀ := 1 - w₁ - w₂
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr h21.le) hr0_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg ht₂0 hr1_pos.le
    have ht₁_r0 : t₁ ≤ r 0 := ht₁_le.trans (min_le_left _ _)
    have ht₁_r1 : t₁ ≤ r 1 := ht₁_le.trans (min_le_right _ _)
    have hw_sum_le : w₁ + w₂ ≤ 1 := by
      rcases le_or_gt (r 1) (r 0) with hrr | hrr
      · have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr h21.le) hr1_pos hrr
        have hsum_eq : (t₁ - t₂) / r 1 + t₂ / r 1 = t₁ / r 1 := by
          rw [← add_div, sub_add_cancel]
        have hle1 : t₁ / r 1 ≤ 1 := (div_le_one hr1_pos).mpr ht₁_r1
        dsimp only [w₁, w₂]; linarith
      · have hd := div_le_div_of_nonneg_left ht₂0 hr0_pos hrr.le
        have hsum_eq : (t₁ - t₂) / r 0 + t₂ / r 0 = t₁ / r 0 := by
          rw [← add_div, sub_add_cancel]
        have hle1 : t₁ / r 0 ≤ 1 := (div_le_one hr0_pos).mpr ht₁_r0
        dsimp only [w₁, w₂]; linarith
    have hw₀ : 0 ≤ w₀ := by dsimp only [w₀]; linarith
    have hxy : (x, y) = w₀ • 0 + w₁ • (r 0 • step2Vertices lM lP 0) +
        w₂ • (r 1 • step2Vertices lM lP 1) + (0 : ℝ) • (r 2 • step2Vertices lM lP 2) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_zero,
          zero_add, add_zero, step2Vertices_zero, step2Vertices_one, step2Vertices_two]
        dsimp only [w₁, w₂]; rw [hx_eq]; field_simp [hr0_pos.ne', hr1_pos.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero,
          zero_add, zero_mul, add_zero, step2Vertices_zero, step2Vertices_one,
          step2Vertices_two]
        dsimp only [w₂]; rw [hy_eq]; field_simp [hr1_pos.ne']
    rw [hxy]
    exact convex_combo3_mem_step2Polygon hw₀ hw₁ hw₂ (le_refl 0) (by dsimp only [w₀]; ring)

/-- Existence of a Step 2 radial scaling factor `r ∈ [0, 1]` along the ray `[0, a]` by the
Intermediate Value Theorem whenever `0 ≤ f 0` and `ContinuousOn f (Icc 0 1)` (`paper.tex:901`). -/
theorem exists_step2_factor {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : 0 ≤ f 0) :
    ∃ r ∈ Icc (0 : ℝ) 1, 0 ≤ f r ∧ (0 ≤ f 1 → r = 1) := by
  by_cases h1 : 0 ≤ f 1
  · exact ⟨1, ⟨zero_le_one, le_refl 1⟩, h1, fun _ ↦ rfl⟩
  · have hlt : f 1 < 0 := lt_of_not_ge h1
    have hmem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨hlt.le, h0⟩
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' zero_le_one hf hmem
    exact ⟨r, hr, hfr.ge, fun h ↦ absurd h h1⟩

/-- Every convex combination of points in `step2Polygon` preserves membership in a convex set `C`
containing the vertices `{0, b₁, b₂, b₃}` (`paper.tex:896-910`). -/
lemma step2Polygon_subset_of_convex {lM lP : ℝ} {r : Fin 3 → ℝ} {C : Set (ℝ × ℝ)}
    (hC : Convex ℝ C) (h0 : (0 : ℝ × ℝ) ∈ C)
    (hb0 : r 0 • step2Vertices lM lP 0 ∈ C)
    (hb1 : r 1 • step2Vertices lM lP 1 ∈ C)
    (hb2 : r 2 • step2Vertices lM lP 2 ∈ C) :
    step2Polygon lM lP r ⊆ C := by
  rw [step2Polygon_def]
  refine convexHull_min ?_ hC
  intro θ hθ
  rcases hθ with rfl | rfl | rfl | rfl <;> assumption

/-- Step 2 bound preservation (`paper.tex:910`): if `0, b₁, b₂, b₃` lie in `S₁` and map under
`limitedStep` into `Ω₁ ∩ Ω₂` (for `vMin ∈ M.vBoundDomain` and `0 ≤ ε`), then every `θ ∈ S₂`
maps into `Ω₁ ∩ Ω₂`. -/
theorem limitedStep_step2_mem_omega1_and_omega2 (M : TempleLaw)
    {dτ dξ ε kMin kMax vMin lM lP : ℝ}
    (hε : 0 ≤ ε) (hlM : 0 ≤ lM) (hlP : 0 ≤ lP)
    (hvMin : vMin ∈ M.vBoundDomain)
    (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    {r : Fin 3 → ℝ} (hr : ∀ i : Fin 3, r i ∈ Icc 0 1)
    (h0 : limitedStep dτ dξ U vCurr vNext GhatM GhatP 0 0 ∈ omega1 ε kMin kMax ∧
      limitedStep dτ dξ U vCurr vNext GhatM GhatP 0 0 ∈ omega2 M ε vMin)
    (hb : ∀ i : Fin 3,
      let bi := r i • step2Vertices lM lP i
      limitedStep dτ dξ U vCurr vNext GhatM GhatP bi.1 bi.2 ∈ omega1 ε kMin kMax ∧
        limitedStep dτ dξ U vCurr vNext GhatM GhatP bi.1 bi.2 ∈ omega2 M ε vMin)
    {θ : ℝ × ℝ} (hθ : θ ∈ rectStep2 lM lP r) :
    limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈ omega1 ε kMin kMax ∧
      limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈ omega2 M ε vMin := by
  let L := limitedStepAffineMap dτ dξ U vCurr vNext GhatM GhatP
  let C : Set (ℝ × ℝ) := L ⁻¹' (omega1 ε kMin kMax ∩ omega2 M ε vMin)
  have hC : Convex ℝ C :=
    ((convex_omega1 hε).inter (convex_omega2 M hε hvMin)).affine_preimage L
  have h0C : (0 : ℝ × ℝ) ∈ C := by
    simpa only [C, L, mem_preimage, limitedStepAffineMap_apply, Prod.fst_zero, Prod.snd_zero,
      mem_inter_iff] using h0
  have hbC : ∀ i : Fin 3, r i • step2Vertices lM lP i ∈ C := fun i ↦ by
    simpa only [C, L, mem_preimage, limitedStepAffineMap_apply, mem_inter_iff] using hb i
  have hmem : ∀ p ∈ step2Polygon lM lP r, p ∈ C :=
    step2Polygon_subset_of_convex hC h0C (hbC 0) (hbC 1) (hbC 2)
  simpa only [C, L, mem_preimage, limitedStepAffineMap_apply, mem_inter_iff] using
    hmem θ (rectStep2_subset_polygon hlM hlP hr hθ)

end Papers.arxiv_2510_04123



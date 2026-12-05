module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Carlo Fischione,
   "Decentralized Fairness Aware Multi Task Federated Learning for VR Network", arXiv:2512.02513
   (v1), https://arxiv.org/abs/2512.02513. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Decentralized Fairness-Aware Multi-Task Federated Learning: Core Definitions

Core mathematical definitions from Tharakan and Fischione, *Decentralized Fairness Aware Multi Task
Federated Learning for VR Network* (`arXiv:2512.02513v1`), Sections II–III and Appendix A:

1. **Simplex weights and mixing matrices**: standard probability simplex
   $\Delta_B \subseteq \mathbb{R}^B$ (bridged to `Convexity.StdSimplex ℝ (Fin B)`), $\ell_1$
   distance, open $\ell_1$ balls $B(c, \epsilon)$, finite $\epsilon$-covers, and minimum
   $\epsilon$-cover cardinality $|\Lambda_\epsilon|$.
2. **VR FOV caching loss and general bounded prediction loss**: per-tile mean squared error
   $e_{b,f} = (c_{b,f} - y_{b,f})^2$, base-10 logarithmic FOV loss
   $\sum_{f} \phi_{b,f} \log_{10}(e_{b,f})$, expected local loss $\mathcal{L}_b(\bm{\phi})$, and
   empirical local loss $\widehat{\mathcal{L}}(\bm{\phi}, S_i)$.
3. **Agnostic and neighbor-weighted multi-task objectives**: worst-case mixture loss
   $\theta_{\Phi, \mathbf{w}} = \sum_{b=1}^B w_b \mathcal{L}_b(\bm{\phi}_b)$, neighbor-weighted
   cross-BS loss
   $\theta_{\Phi, \mathbf{w}, \bm{\alpha}} =
     \sum_{b,i=1}^B w_b \alpha_{b,i} \mathcal{L}_i(\bm{\phi}_b)$,
   and empirical neighbor-weighted loss $\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S)$.
4. **Discrepancy, minimax weighted Rademacher complexity, and PAC penalty**: inter-BS
   distribution discrepancy
   $v_{i,j} = \sup_{\bm{\phi}} |\mathcal{L}_i(\bm{\phi}) - \mathcal{L}_j(\bm{\phi})|$, empirical
   discrepancy $\widehat{\Delta}_{b,i}(\bm{\phi}, S)$, weighted Rademacher complexity
   $\mathcal{R}_{\mathbf{w}}(\mathcal{H})$, minimax weighted Rademacher complexity
   $\mathcal{R}_\Lambda(\mathcal{H})$, and PAC bound penalty $\mathcal{P}(\mathbf{w}, \bm{\alpha})$.

## Main declarations

* `Papers.arxiv_2512_02513.simplexSet`, `Papers.arxiv_2512_02513.IsSimplexWeight`,
  `Papers.arxiv_2512_02513.IsMixingMatrix`, `Papers.arxiv_2512_02513.l1Dist`,
  `Papers.arxiv_2512_02513.l1Ball`, `Papers.arxiv_2512_02513.IsL1Cover`,
  `Papers.arxiv_2512_02513.minL1CoverCard`
* `Papers.arxiv_2512_02513.vrTileMse`, `Papers.arxiv_2512_02513.vrFovSampleLoss`,
  `Papers.arxiv_2512_02513.IsBoundedLoss`, `Papers.arxiv_2512_02513.expectedBsLoss`,
  `Papers.arxiv_2512_02513.empiricalBsLoss`
* `Papers.arxiv_2512_02513.agnosticLoss`, `Papers.arxiv_2512_02513.weightedCrossLoss`,
  `Papers.arxiv_2512_02513.empWeightedCrossLoss`,
  `Papers.arxiv_2512_02513.empLocalWeightedLoss`
* `Papers.arxiv_2512_02513.bsDiscrepancy`, `Papers.arxiv_2512_02513.empBsDiscrepancy`,
  `Papers.arxiv_2512_02513.weightedRademacherComplexity`,
  `Papers.arxiv_2512_02513.minimaxWeightedRademacherComplexity`,
  `Papers.arxiv_2512_02513.supAlphaWeightedRademacherComplexity`,
  `Papers.arxiv_2512_02513.pacPenalty`, `Papers.arxiv_2512_02513.pacPenaltyLiteral`

## Source correspondence

* `main.tex` (`arXiv:2512.02513v1`):
  - Section II (`\label{sec:sys_model}`, Eqs. (1)–(3)): `vrTileMse`, `vrFovSampleLoss`,
    `expectedBsLoss`, `empiricalBsLoss`, `agnosticLoss`, `weightedCrossLoss`,
    `empWeightedCrossLoss`, `empLocalWeightedLoss`.
  - Section III (`\label{sec:algo_guarant}`, Definitions 1–3): `weightedRademacherComplexity`,
    `minimaxWeightedRademacherComplexity`, `supAlphaWeightedRademacherComplexity`, `l1Dist`,
    `l1Ball`, `IsL1Cover`, `minL1CoverCard`, `bsDiscrepancy`.
  - Section III-A (Theorem 1, Eq. (4) & Eq. (6)): `pacPenalty`, `pacPenaltyLiteral`,
    `empBsDiscrepancy`.

## Formalization Notes

* In Definition 1 (`main.tex` lines 222–223) and Eq. (3) (`main.tex` line 191), sample indices are
  written as $m_b, (x_{b,j}, y_{b,j})$ and $\widehat{\mathcal{L}}_b(\bm{\phi}_i, \mathcal{D}_b)$,
  whereas Appendix A (`main.tex` lines 420–485) evaluates model $\bm{\phi}_b$ on BS $i$'s
  distribution $\mathcal{L}_i(\bm{\phi}_b)$ and sample $S_i$ of size $m_i$ so that
  $\mathcal{L}_b(\bm{\phi}_b) - \mathcal{L}_i(\bm{\phi}_b) \le v_{b,i}$. Both forms are defined
  here.
* In Theorem 1 (`main.tex` lines 264–268) and Appendix A (`main.tex` lines 455, 499), the
  McDiarmid variance factor is written as $\sum_{b,i} (w_b \alpha_{b,i} / m_b)^2$ and
  $\sum_i (\sum_b w_b \alpha_{b,i} / m_i)^2$, respectively, missing the factor $m_i$ from summing
  over all $m_i$ i.i.d. samples at BS $i$, yielding $\sum_i m_i^{-1} (\sum_b w_b \alpha_{b,i})^2$.
  Both `pacPenalty` (corrected) and `pacPenaltyLiteral` (Eq. (4)) are defined here.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_02513

/-! ### 1. Simplex Weights, Mixing Matrices, and $\ell_1$ Covering Numbers -/

section SimplexAndCover

variable {B : ℕ}

/-- The standard probability simplex
$\Delta_B = \{w \in \mathbb{R}^B : w_b \ge 0,\ \sum_b w_b = 1\}$. -/
def simplexSet (B : ℕ) : Set (Fin B → ℝ) :=
  {w | (∀ b, 0 ≤ w b) ∧ ∑ b, w b = 1}

/-- Bridge relating `simplexSet B` to Mathlib's `Convexity.StdSimplex ℝ (Fin B)`. -/
theorem simplexSet_eq_range_stdSimplex (B : ℕ) :
    simplexSet B = Set.range fun t : Convexity.StdSimplex ℝ (Fin B) ↦ ⇑t.weights := by
  ext w
  simp only [simplexSet, Set.mem_ofPred_eq, Convexity.StdSimplex.range_toFun_comp_weights,
    Set.mem_inter_iff, Set.mem_iInter]

/-- Membership of a weight vector `w : Fin B → ℝ` in the standard probability simplex $\Delta_B$. -/
def IsSimplexWeight (w : Fin B → ℝ) : Prop :=
  w ∈ simplexSet B

/-- Characterization of `IsSimplexWeight` via coordinate nonnegativity and unit sum. -/
@[simp, grind =]
theorem isSimplexWeight_iff {w : Fin B → ℝ} :
    IsSimplexWeight w ↔ (∀ b, 0 ≤ w b) ∧ ∑ b, w b = 1 := by
  rfl

/-- Every coordinate of a simplex weight vector lies in `[0, 1]`. -/
theorem IsSimplexWeight.mem_Icc {w : Fin B → ℝ} (hw : IsSimplexWeight w) (b : Fin B) :
    w b ∈ Icc (0 : ℝ) 1 := by
  refine ⟨hw.1 b, ?_⟩
  calc
    w b ≤ ∑ i, w i := Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ b)
    _ = 1 := hw.2

/-- A row-stochastic mixing matrix `α : Fin B → Fin B → ℝ` whose rows `α b` belong to $\Delta_B$. -/
def IsMixingMatrix (α : Fin B → Fin B → ℝ) : Prop :=
  ∀ b, IsSimplexWeight (α b)

/-- Characterization of `IsMixingMatrix`. -/
@[simp, grind =]
theorem isMixingMatrix_iff {α : Fin B → Fin B → ℝ} :
    IsMixingMatrix α ↔ ∀ b, (∀ i, 0 ≤ α b i) ∧ ∑ i, α b i = 1 := by
  simp [IsMixingMatrix]

/-- The $\ell_1$ distance $\|w - z\|_1 = \sum_{b=1}^B |w_b - z_b|$ on $\mathbb{R}^B$. -/
def l1Dist (w z : Fin B → ℝ) : ℝ :=
  ∑ b, |w b - z b|

/-- Definitional expansion of `l1Dist`. -/
theorem l1Dist_def (w z : Fin B → ℝ) :
    l1Dist w z = ∑ b, |w b - z b| := by
  rfl

/-- Nonnegativity of `l1Dist`. -/
theorem l1Dist_nonneg (w z : Fin B → ℝ) : 0 ≤ l1Dist w z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Self-distance under `l1Dist` is `0`. -/
@[simp, grind =]
theorem l1Dist_self (w : Fin B → ℝ) : l1Dist w w = 0 := by
  simp [l1Dist_def]

/-- Symmetry of `l1Dist`. -/
theorem l1Dist_comm (w z : Fin B → ℝ) : l1Dist w z = l1Dist z w := by
  simp only [l1Dist_def, abs_sub_comm]

/-- Triangle inequality for `l1Dist`. -/
theorem l1Dist_triangle (u v w : Fin B → ℝ) :
    l1Dist u w ≤ l1Dist u v + l1Dist v w := by
  simp only [l1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ ↦ abs_sub_le (u b) (v b) (w b)

/-- Open $\ell_1$ ball $B(c, \epsilon) = \{z \in \Lambda : \|z - c\|_1 < \epsilon\}$ inside
$\Lambda \subseteq \mathbb{R}^B$. -/
def l1Ball (Λ : Set (Fin B → ℝ)) (c : Fin B → ℝ) (ε : ℝ) : Set (Fin B → ℝ) :=
  {z ∈ Λ | l1Dist z c < ε}

/-- Membership characterization for `l1Ball`. -/
@[simp, grind =]
theorem mem_l1Ball_iff {Λ : Set (Fin B → ℝ)} {c z : Fin B → ℝ} {ε : ℝ} :
    z ∈ l1Ball Λ c ε ↔ z ∈ Λ ∧ l1Dist z c < ε := by
  rfl

/-- A finite subset `C : Finset (Fin B → ℝ)` is an $\epsilon$-cover of $\Lambda$ with respect to
the $\ell_1$ distance if every $z \in \Lambda$ lies within $\ell_1$ distance `< ε` of some $c \in C$
(with $C \subseteq \Lambda$). -/
def IsL1Cover (Λ : Set (Fin B → ℝ)) (C : Finset (Fin B → ℝ)) (ε : ℝ) : Prop :=
  (∀ c ∈ C, c ∈ Λ) ∧ ∀ z ∈ Λ, ∃ c ∈ C, l1Dist z c < ε

/-- Unfolding characterization of `IsL1Cover`. -/
@[simp, grind =]
theorem isL1Cover_iff {Λ : Set (Fin B → ℝ)} {C : Finset (Fin B → ℝ)} {ε : ℝ} :
    IsL1Cover Λ C ε ↔ (∀ c ∈ C, c ∈ Λ) ∧ ∀ z ∈ Λ, ∃ c ∈ C, l1Dist z c < ε := by
  rfl

/-- Every finite $\epsilon$-cover of a nonempty set $\Lambda$ is nonempty. -/
theorem IsL1Cover.nonempty {Λ : Set (Fin B → ℝ)} {C : Finset (Fin B → ℝ)} {ε : ℝ}
    (hC : IsL1Cover Λ C ε) (hΛ : Λ.Nonempty) : C.Nonempty := by
  obtain ⟨z, hz⟩ := hΛ
  obtain ⟨c, hc, _⟩ := hC.2 z hz
  exact ⟨c, hc⟩

/-- Minimum cardinality $|\Lambda_\epsilon|$ of a finite $\ell_1$ $\epsilon$-cover of $\Lambda$
(`0` if no finite $\epsilon$-cover exists). -/
def minL1CoverCard (Λ : Set (Fin B → ℝ)) (ε : ℝ) : ℕ :=
  @dite _ (∃ d : ℕ, ∃ C : Finset (Fin B → ℝ), IsL1Cover Λ C ε ∧ C.card = d)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- When a finite $\epsilon$-cover of $\Lambda$ exists, `minL1CoverCard Λ ε` is attained by an
actual finite $\epsilon$-cover. -/
theorem exists_isL1Cover_card_eq_minL1CoverCard {Λ : Set (Fin B → ℝ)} {ε : ℝ}
    (hex : ∃ C : Finset (Fin B → ℝ), IsL1Cover Λ C ε) :
    ∃ C : Finset (Fin B → ℝ), IsL1Cover Λ C ε ∧ C.card = minL1CoverCard Λ ε := by
  classical
  have h' : ∃ d : ℕ, ∃ C : Finset (Fin B → ℝ), IsL1Cover Λ C ε ∧ C.card = d := by
    obtain ⟨C, hC⟩ := hex
    exact ⟨C.card, C, hC, rfl⟩
  simp only [minL1CoverCard, h', ↓reduceDIte]
  exact Nat.find_spec h'

/-- Any finite $\epsilon$-cover of $\Lambda$ has cardinality at least `minL1CoverCard Λ ε`. -/
theorem minL1CoverCard_le_card {Λ : Set (Fin B → ℝ)} {C : Finset (Fin B → ℝ)} {ε : ℝ}
    (hC : IsL1Cover Λ C ε) :
    minL1CoverCard Λ ε ≤ C.card := by
  classical
  have h' : ∃ d : ℕ, ∃ C' : Finset (Fin B → ℝ), IsL1Cover Λ C' ε ∧ C'.card = d :=
    ⟨C.card, C, hC, rfl⟩
  simp only [minL1CoverCard, h', ↓reduceDIte]
  exact Nat.find_min' h' ⟨C, hC, rfl⟩

end SimplexAndCover

/-! ### 2. VR FOV Caching Loss, Expected Loss, and Empirical Loss -/

section Losses

variable {F : ℕ}

/-- Per-tile mean squared error $e_{b,f} = (c_{b,f} - y_{b,f})^2$ for cached indicator $c_{b,f}$
and demand target $y_{b,f}$ (Section II). -/
def vrTileMse (c y : Fin F → ℝ) (f : Fin F) : ℝ :=
  (c f - y f) ^ 2

/-- Definitional expansion of `vrTileMse`. -/
theorem vrTileMse_def (c y : Fin F → ℝ) (f : Fin F) :
    vrTileMse c y f = (c f - y f) ^ 2 := by
  rfl

/-- Nonnegativity of `vrTileMse`. -/
theorem vrTileMse_nonneg (c y : Fin F → ℝ) (f : Fin F) :
    0 ≤ vrTileMse c y f := by
  rw [vrTileMse_def]
  exact sq_nonneg _

/-- VR field-of-view sample loss $\sum_{f=1}^F \phi_{b,f} \log_{10}(e_{b,f})$ (Eq. (1)). -/
def vrFovSampleLoss (ϕ c y : Fin F → ℝ) : ℝ :=
  ∑ f, ϕ f * Real.logb 10 (vrTileMse c y f)

/-- Definitional expansion of `vrFovSampleLoss`. -/
theorem vrFovSampleLoss_def (ϕ c y : Fin F → ℝ) :
    vrFovSampleLoss ϕ c y = ∑ f, ϕ f * Real.logb 10 (vrTileMse c y f) := by
  rfl

/-- Boundedness of a loss function $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, H]$
(Definition 3 and Theorem 1). -/
def IsBoundedLoss {Y : Type*} (ℓ : Y → Y → ℝ) (H : ℝ) : Prop :=
  ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂ ∧ ℓ y₁ y₂ ≤ H

/-- Characterization of `IsBoundedLoss`. -/
@[simp, grind =]
theorem isBoundedLoss_iff {Y : Type*} {ℓ : Y → Y → ℝ} {H : ℝ} :
    IsBoundedLoss ℓ H ↔ ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂ ∧ ℓ y₁ y₂ ≤ H := by
  rfl

/-- Expected loss
$\mathcal{L}_b(\bm{\phi}) = \mathbb{E}_{(x,y) \sim D_b}[\ell(h_{\bm{\phi}}(x), y)]$ at base
station `b` for caching strategy `ϕ` (Eq. (1) and Appendix A). -/
def expectedBsLoss {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ) (ϕ : C) : ℝ :=
  ∫ z : X × Y, ℓ (h ϕ z.1) z.2 ∂μ

/-- Definitional expansion of `expectedBsLoss`. -/
theorem expectedBsLoss_def {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ) (ϕ : C) :
    expectedBsLoss μ h ℓ ϕ = ∫ z : X × Y, ℓ (h ϕ z.1) z.2 ∂μ := by
  rfl

/-- Boundedness of `expectedBsLoss` in `[0, H]` under a probability measure and `[0, H]`-bounded
integrable loss. -/
theorem expectedBsLoss_mem_Icc {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsProbabilityMeasure μ] {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ}
    (hℓ : IsBoundedLoss ℓ H) {ϕ : C}
    (hint : Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) μ) :
    expectedBsLoss μ h ℓ ϕ ∈ Icc (0 : ℝ) H := by
  refine ⟨integral_nonneg fun z ↦ (hℓ (h ϕ z.1) z.2).1, ?_⟩
  have hle : (∫ z : X × Y, ℓ (h ϕ z.1) z.2 ∂μ) ≤ ∫ _ : X × Y, H ∂μ :=
    integral_mono hint (integrable_const H) fun z ↦ (hℓ (h ϕ z.1) z.2).2
  simpa [expectedBsLoss_def] using hle

/-- Empirical loss
$\widehat{\mathcal{L}}(\bm{\phi}, S_i) =
  \frac{1}{m_i} \sum_{j=1}^{m_i} \ell(h_{\bm{\phi}}(x_{i,j}), y_{i,j})$
evaluated on a finite sample $S_i : \mathrm{Fin}\,m_i \to \mathcal{X} \times \mathcal{Y}$. -/
def empiricalBsLoss {X Y C : Type*} {m : ℕ} (S : Fin m → X × Y) (h : C → X → Y)
    (ℓ : Y → Y → ℝ) (ϕ : C) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2)

/-- Definitional expansion of `empiricalBsLoss`. -/
theorem empiricalBsLoss_def {X Y C : Type*} {m : ℕ} (S : Fin m → X × Y) (h : C → X → Y)
    (ℓ : Y → Y → ℝ) (ϕ : C) :
    empiricalBsLoss S h ℓ ϕ = ((m : ℝ)⁻¹) * ∑ j : Fin m, ℓ (h ϕ (S j).1) (S j).2 := by
  simp [empiricalBsLoss, ProbabilityTheory.empiricalExpectation_def]

/-- Boundedness of `empiricalBsLoss` in `[0, H]` for `0 < m` and `[0, H]`-bounded loss. -/
theorem empiricalBsLoss_mem_Icc {X Y C : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → X × Y)
    {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H) (ϕ : C) :
    empiricalBsLoss S h ℓ ϕ ∈ Icc (0 : ℝ) H := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine ⟨?_, ?_⟩
  · rw [empiricalBsLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ (hℓ (h ϕ (S j).1) (S j).2).1)
  · calc
      empiricalBsLoss S h ℓ ϕ
        ≤ ProbabilityTheory.empiricalExpectation S (fun _ : X × Y ↦ H) :=
          ProbabilityTheory.empiricalExpectation_mono fun j ↦ (hℓ (h ϕ (S j).1) (S j).2).2
      _ = H := ProbabilityTheory.empiricalExpectation_const S H

end Losses

/-! ### 3. Agnostic and Neighbor-Weighted Multi-Task Objectives -/

section Objectives

variable {B : ℕ}

/-- Agnostic multi-task true loss
$\theta_{\Phi, \mathbf{w}} = \sum_{b=1}^B w_b \mathcal{L}_b(\bm{\phi}_b)$ (Eq. (2)). -/
def agnosticLoss {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) : ℝ :=
  ∑ b, w b * expectedBsLoss (μ b) h ℓ (Φ b)

/-- Definitional expansion of `agnosticLoss`. -/
theorem agnosticLoss_def {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) :
    agnosticLoss μ h ℓ Φ w = ∑ b, w b * expectedBsLoss (μ b) h ℓ (Φ b) := by
  rfl

/-- Neighbor-weighted cross-BS true loss
$\theta_{\Phi, \mathbf{w}, \bm{\alpha}} =
  \sum_{b=1}^B \sum_{i=1}^B w_b \alpha_{b,i} \mathcal{L}_i(\bm{\phi}_b)$
(Appendix A, Eq. (424)). -/
def weightedCrossLoss {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) : ℝ :=
  ∑ b, ∑ i, w b * α b i * expectedBsLoss (μ i) h ℓ (Φ b)

/-- Definitional expansion of `weightedCrossLoss`. -/
theorem weightedCrossLoss_def {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    weightedCrossLoss μ h ℓ Φ w α =
      ∑ b, ∑ i, w b * α b i * expectedBsLoss (μ i) h ℓ (Φ b) := by
  rfl

/-- Empirical neighbor-weighted cross-BS loss
$\widehat{\theta}_{\Phi, \mathbf{w}, \bm{\alpha}}(S) =
  \sum_{b=1}^B \sum_{i=1}^B w_b \alpha_{b,i} \widehat{\mathcal{L}}(\bm{\phi}_b, S_i)$
matching `weightedCrossLoss` in Appendix A (`main.tex` lines 424–485). -/
def empWeightedCrossLoss {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) : ℝ :=
  ∑ b, ∑ i, w b * α b i * empiricalBsLoss (S i) h ℓ (Φ b)

/-- Definitional expansion of `empWeightedCrossLoss`. -/
theorem empWeightedCrossLoss_def {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    empWeightedCrossLoss S h ℓ Φ w α =
      ∑ b, ∑ i, w b * α b i * empiricalBsLoss (S i) h ℓ (Φ b) := by
  rfl

/-- Local-sample variant
$\sum_{b=1}^B w_b \sum_{i=1}^B \alpha_{b,i} \widehat{\mathcal{L}}(\bm{\phi}_i, S_b)$ written in
Eq. (3) (`main.tex` line 191). -/
def empLocalWeightedLoss {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ b : Fin B, Fin (m b) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) : ℝ :=
  ∑ b, w b * ∑ i, α b i * empiricalBsLoss (S b) h ℓ (Φ i)

/-- Definitional expansion of `empLocalWeightedLoss`. -/
theorem empLocalWeightedLoss_def {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ b : Fin B, Fin (m b) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (Φ : Fin B → C) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    empLocalWeightedLoss S h ℓ Φ w α =
      ∑ b, w b * ∑ i, α b i * empiricalBsLoss (S b) h ℓ (Φ i) := by
  rfl

end Objectives

/-! ### 4. Discrepancy, Minimax Weighted Rademacher Complexity, and PAC Penalty -/

section DiscrepancyAndRademacher

variable {B : ℕ}

/-- Inter-BS distribution discrepancy
$v_{i,j} = \sup_{\bm{\phi} \in \mathcal{C}} |\mathcal{L}_i(\bm{\phi}) - \mathcal{L}_j(\bm{\phi})|$
(Definition 3, `main.tex` line 241). -/
def bsDiscrepancy {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (𝒞 : Set C) (i j : Fin B) : ℝ :=
  sSup ((fun ϕ : C ↦ |expectedBsLoss (μ i) h ℓ ϕ - expectedBsLoss (μ j) h ℓ ϕ|) '' 𝒞)

/-- Definitional expansion of `bsDiscrepancy`. -/
theorem bsDiscrepancy_def {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (𝒞 : Set C) (i j : Fin B) :
    bsDiscrepancy μ h ℓ 𝒞 i j =
      sSup ((fun ϕ : C ↦ |expectedBsLoss (μ i) h ℓ ϕ - expectedBsLoss (μ j) h ℓ ϕ|) '' 𝒞) := by
  rfl

/-- Self-discrepancy vanishes: $v_{i,i} = 0$. -/
@[simp, grind =]
theorem bsDiscrepancy_self {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (𝒞 : Set C) (i : Fin B) :
    bsDiscrepancy μ h ℓ 𝒞 i i = 0 := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞 <;> simp [bsDiscrepancy_def, *]

/-- Symmetry of discrepancy: $v_{i,j} = v_{j,i}$. -/
theorem bsDiscrepancy_comm {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Fin B → Measure (X × Y)) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (𝒞 : Set C) (i j : Fin B) :
    bsDiscrepancy μ h ℓ 𝒞 i j = bsDiscrepancy μ h ℓ 𝒞 j i := by
  simp only [bsDiscrepancy_def, abs_sub_comm]

/-- Upper bound `bsDiscrepancy μ h ℓ 𝒞 i j ≤ H` for `[0, H]`-bounded integrable losses under
probability measures. -/
theorem bsDiscrepancy_le {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Fin B → Measure (X × Y)} [∀ b, IsProbabilityMeasure (μ b)]
    {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hH : 0 ≤ H) (hℓ : IsBoundedLoss ℓ H)
    {𝒞 : Set C} (hint : ∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) (μ b))
    (i j : Fin B) :
    bsDiscrepancy μ h ℓ 𝒞 i j ≤ H := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞
  · simp [bsDiscrepancy_def, hH]
  · refine csSup_le (h𝒞.image _) ?_
    rintro _ ⟨ϕ, hϕ, rfl⟩
    have hi := expectedBsLoss_mem_Icc hℓ (hint i ϕ hϕ)
    have hj := expectedBsLoss_mem_Icc hℓ (hint j ϕ hϕ)
    rw [abs_le]
    exact ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩

/-- Upper bound $|\mathcal{L}_i(\bm{\phi}) - \mathcal{L}_j(\bm{\phi})| \le v_{i,j}$ for any
$\bm{\phi} \in \mathcal{C}$ when losses are `[0, H]`-bounded and integrable. -/
theorem abs_expectedBsLoss_sub_le_bsDiscrepancy {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Fin B → Measure (X × Y)} [∀ b, IsProbabilityMeasure (μ b)]
    {h : C → X → Y} {ℓ : Y → Y → ℝ} {H : ℝ} (hℓ : IsBoundedLoss ℓ H)
    {𝒞 : Set C} (hint : ∀ b, ∀ ϕ ∈ 𝒞, Integrable (fun z : X × Y ↦ ℓ (h ϕ z.1) z.2) (μ b))
    {ϕ : C} (hϕ : ϕ ∈ 𝒞) (i j : Fin B) :
    |expectedBsLoss (μ i) h ℓ ϕ - expectedBsLoss (μ j) h ℓ ϕ| ≤ bsDiscrepancy μ h ℓ 𝒞 i j := by
  refine le_csSup ?_ ⟨ϕ, hϕ, rfl⟩
  refine ⟨H, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hi := expectedBsLoss_mem_Icc hℓ (hint i ψ hψ)
  have hj := expectedBsLoss_mem_Icc hℓ (hint j ψ hψ)
  rw [abs_le]
  exact ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩

/-- Empirical discrepancy
$\widehat{\Delta}_{b,i}(\bm{\phi}, S) =
  |\widehat{\mathcal{L}}(\bm{\phi}, S_b) - \widehat{\mathcal{L}}(\bm{\phi}, S_i)|$
between base stations `b` and `i` (Eq. (6)). -/
def empBsDiscrepancy {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (b i : Fin B) (ϕ : C) : ℝ :=
  |empiricalBsLoss (S b) h ℓ ϕ - empiricalBsLoss (S i) h ℓ ϕ|

/-- Definitional expansion of `empBsDiscrepancy`. -/
theorem empBsDiscrepancy_def {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (b i : Fin B) (ϕ : C) :
    empBsDiscrepancy S h ℓ b i ϕ =
      |empiricalBsLoss (S b) h ℓ ϕ - empiricalBsLoss (S i) h ℓ ϕ| := by
  rfl

/-- Sample-level weighted Rademacher correlation for sign vector
$\sigma \in \{\pm 1\}^{\sum_i m_i}$, weight $\mathbf{w}$, mixing matrix $\bm{\alpha}$, and policy
tuple $\Phi$. -/
def weightedRademacherSum {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) (Φ : Fin B → C)
    (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ) : ℝ :=
  ∑ b, ∑ i, (w b * α b i / (m i : ℝ)) *
    ∑ j : Fin (m i), ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S i j).1) (S i j).2

/-- Definitional expansion of `weightedRademacherSum`. -/
theorem weightedRademacherSum_def {X Y C : Type*} {m : Fin B → ℕ}
    (S : ∀ i : Fin B, Fin (m i) → X × Y) (h : C → X → Y) (ℓ : Y → Y → ℝ)
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) (Φ : Fin B → C)
    (σ : (Σ i : Fin B, Fin (m i)) → ℤˣ) :
    weightedRademacherSum S h ℓ w α Φ σ =
      ∑ b, ∑ i, (w b * α b i / (m i : ℝ)) *
        ∑ j : Fin (m i), ((σ ⟨i, j⟩ : ℤ) : ℝ) * ℓ (h (Φ b) (S i j).1) (S i j).2 := by
  rfl

/-- Weighted Rademacher complexity $\mathcal{R}_{\mathbf{w}}(\mathcal{H})$ for weight vector
$\mathbf{w}$ and mixing matrix $\bm{\alpha}$ (Definition 1). -/
def weightedRademacherComplexity {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) : ℝ :=
  ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
    (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
      sSup ((fun Φ : Fin B → C ↦
        weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ))
    ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)

/-- Definitional expansion of `weightedRademacherComplexity`. -/
theorem weightedRademacherComplexity_def {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    weightedRademacherComplexity μ m h ℓ ℋ w α =
      ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
        (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
          sSup ((fun Φ : Fin B → C ↦
            weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w α Φ σ) '' ℋ))
        ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1) := by
  rfl

/-- Minimax weighted Rademacher complexity
$\mathcal{R}_\Lambda(\mathcal{H}) =
  \sup_{\mathbf{w} \in \Lambda} \mathcal{R}_{\mathbf{w}}(\mathcal{H})$
(Definition 1). -/
def minimaxWeightedRademacherComplexity {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (Λ : Set (Fin B → ℝ)) (α : Fin B → Fin B → ℝ) : ℝ :=
  sSup ((fun w : Fin B → ℝ ↦ weightedRademacherComplexity μ m h ℓ ℋ w α) '' Λ)

/-- Definitional expansion of `minimaxWeightedRademacherComplexity`. -/
theorem minimaxWeightedRademacherComplexity_def {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (Λ : Set (Fin B → ℝ)) (α : Fin B → Fin B → ℝ) :
    minimaxWeightedRademacherComplexity μ m h ℓ ℋ Λ α =
      sSup ((fun w : Fin B → ℝ ↦ weightedRademacherComplexity μ m h ℓ ℋ w α) '' Λ) := by
  rfl

/-- Joint policy-and-mixing supremum Rademacher complexity from the displayed formula in
Definition 1 (`main.tex` line 219), taking the supremum over both $\Phi \in \mathcal{H}$ and
row-stochastic $\bm{\alpha}$. -/
def supAlphaWeightedRademacherComplexity {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (Λ : Set (Fin B → ℝ)) : ℝ :=
  sSup ((fun w : Fin B → ℝ ↦
    ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
      (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
        sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
          weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
          (ℋ ×ˢ {α | IsMixingMatrix α})))
      ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) '' Λ)

/-- Definitional expansion of `supAlphaWeightedRademacherComplexity`. -/
theorem supAlphaWeightedRademacherComplexity_def {X Y C : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Fin B → Measure (X × Y)) (m : Fin B → ℕ)
    (h : C → X → Y) (ℓ : Y → Y → ℝ) (ℋ : Set (Fin B → C))
    (Λ : Set (Fin B → ℝ)) :
    supAlphaWeightedRademacherComplexity μ m h ℓ ℋ Λ =
      sSup ((fun w : Fin B → ℝ ↦
        ∫ S : ∀ _ : Σ i : Fin B, Fin (m i), X × Y,
          (𝔼 σ : (Σ i : Fin B, Fin (m i)) → ℤˣ,
            sSup ((fun p : (Fin B → C) × (Fin B → Fin B → ℝ) ↦
              weightedRademacherSum (fun i j ↦ S ⟨i, j⟩) h ℓ w p.2 p.1 σ) ''
              (ℋ ×ˢ {α | IsMixingMatrix α})))
          ∂Measure.pi (fun p : Σ i : Fin B, Fin (m i) ↦ μ p.1)) '' Λ) := by
  rfl

/-- Corrected PAC complexity and discrepancy penalty
$\mathcal{P}(\mathbf{w}, \bm{\alpha}) =
  \sqrt{\frac{1}{2} \sum_{i=1}^B \frac{1}{m_i} (\sum_{b=1}^B w_b \alpha_{b,i})^2
    \log(|\Lambda_\epsilon| / \delta)} +
  \frac{1}{H} \sum_{b,i=1}^B w_b \alpha_{b,i} v_{b,i}$
(Theorem 1 / Appendix A). -/
def pacPenalty (m : Fin B → ℕ) (H ε δ : ℝ) (Λ : Set (Fin B → ℝ))
    (v : Fin B → Fin B → ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) *
      (∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2) *
      Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) +
    (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i

/-- Definitional expansion of `pacPenalty`. -/
theorem pacPenalty_def (m : Fin B → ℕ) (H ε δ : ℝ) (Λ : Set (Fin B → ℝ))
    (v : Fin B → Fin B → ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    pacPenalty m H ε δ Λ v w α =
      Real.sqrt ((1 / 2 : ℝ) *
          (∑ i : Fin B, ((m i : ℝ)⁻¹) * (∑ b : Fin B, w b * α b i) ^ 2) *
          Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) +
        (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i := by
  rfl

/-- Literal Eq. (4) penalty formula from `main.tex` lines 261–273 using
$\sum_{b=1}^B \sum_{i=1}^B (w_b \alpha_{b,i} / m_b)^2$. -/
def pacPenaltyLiteral (m : Fin B → ℕ) (H ε δ : ℝ) (Λ : Set (Fin B → ℝ))
    (v : Fin B → Fin B → ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) *
      (∑ b : Fin B, ∑ i : Fin B, (w b * α b i / (m b : ℝ)) ^ 2) *
      Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) +
    (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i

/-- Definitional expansion of `pacPenaltyLiteral`. -/
theorem pacPenaltyLiteral_def (m : Fin B → ℕ) (H ε δ : ℝ) (Λ : Set (Fin B → ℝ))
    (v : Fin B → Fin B → ℝ) (w : Fin B → ℝ) (α : Fin B → Fin B → ℝ) :
    pacPenaltyLiteral m H ε δ Λ v w α =
      Real.sqrt ((1 / 2 : ℝ) *
          (∑ b : Fin B, ∑ i : Fin B, (w b * α b i / (m b : ℝ)) ^ 2) *
          Real.log ((minL1CoverCard Λ ε : ℝ) / δ)) +
        (1 / H) * ∑ b : Fin B, ∑ i : Fin B, w b * α b i * v b i := by
  rfl

end DiscrepancyAndRademacher

end Papers.arxiv_2512_02513

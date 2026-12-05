module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Ngoc Kien, Nguyen Van Tuyen, Tran Van
   Nghi, "Directional Subdifferentials at Infinity and Its Applications", arXiv:2510.09179,
   https://arxiv.org/abs/2510.09179. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.DirectionalExtremumCalculus
public import PaperLib.Optimization.VariationalAnalysis.InfinityLipschitz
public import PaperLib.Optimization.VariationalAnalysis.InfinityConstraint

/-!
# Sections 3.2 & 3.3: Directional Subdifferentials and Directional Lipschitzness at Infinity

Formalization of Sections 3.2 and 3.3 (lines 456–814) of *Directional Subdifferentials at
Infinity and Its Applications* on `EuclideanSpace ℝ (Fin n)` over canonical `VariationalAnalysis`
carriers, verified under standard Lean axioms:

1. **Directional limiting and singular subdifferentials at infinity (Section 3.2)**:
   `innerDirInfLimitingSubdiff f u` (`mem_innerDirInfLimitingSubdiff_iff_eucl`) and
   `innerDirInfHorizonSubdiff f u` (`mem_innerDirInfHorizonSubdiff_iff_eucl`), epigraph
   limiting-normal characterizations (Proposition 3.5 `\label{pro-2}`), sequential Fréchet,
   limiting, and scaled limiting outer-limit characterizations (Proposition 3.6 `\label{pro-3}`),
   indicator function identities (Remark, lines 540–545), unit-sphere union decompositions for
   global subdifferentials at infinity (Proposition 3.7 `\label{Pro-n-2}`), and nonemptiness at
   infinity (Proposition 3.8 `\label{pro48}`).
2. **Directional subdifferential calculus at infinity (Section 3.2)**:
   directional sum rules (Proposition 3.9 `\label{pro49}`), directional maximum rules
   (Proposition 3.10 `\label{pro411}`), directional minimum rules (Proposition 3.11
   `\label{pro412}`), and partial directional subdifferential rules (Proposition 3.12
   `\label{pro413}`).
3. **Directional Lipschitzness at infinity, distance formulas, and constraint qualification
   (Section 3.3)**:
   `IsDirLipschitzAtInf f u` (`isDirLipschitzAtInf_eucl_iff`) and equivalence with
   `innerDirInfHorizonSubdiff f u = {0}` plus
   nonemptiness and compactness of `innerDirInfLimitingSubdiff f u` (Proposition 3.13
   `\label{Pro-n-1}`), exact directional limiting subdifferential formulas for Euclidean distance
   `Metric.infDist · Ω` in bounded and unbounded regimes (Proposition 3.14), and the directional
   normal cone multiplier rule at infinity for inequality-equality constraint systems under
   `LCQ_u^∞` (Proposition 3.15 `\label{DLCQ}`).
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2510_09179

/-! ### Directional Subdifferentials at Infinity (Section 3.2) -/

section DirectionalSubdifferentials

variable {n : ℕ}

/-- **Definition (Section 3.2, line 460)**: membership characterization of the directional
limiting subdifferential at infinity `innerDirInfLimitingSubdiff f u` (`∂f(∞; u)`) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_innerDirInfLimitingSubdiff_iff_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) (u ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ innerDirInfLimitingSubdiff f u ↔
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
        (v : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧
        dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1)) := Iff.rfl

/-- **Definition (Section 3.2, line 462)**: membership characterization of the directional
singular subdifferential at infinity `innerDirInfHorizonSubdiff f u` (`∂^∞ f(∞; u)`) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem mem_innerDirInfHorizonSubdiff_iff_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) (u ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ innerDirInfHorizonSubdiff f u ↔
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
        (v : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≤ (r k : EReal)) ∧
        dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, r k))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0) := Iff.rfl

/-- **Proposition 3.5 (`\label{pro-2}`, limiting part)**: epigraph limiting-normal
characterization of `innerDirInfLimitingSubdiff f u` (holds for any direction `u`, both sides
empty when `‖u‖ ≠ 1`). -/
theorem mem_innerDirInfLimitingSubdiff_iff_epigraph_limiting
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    {u ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ innerDirInfLimitingSubdiff f u ↔
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧
        dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 (-1)) :=
  mem_innerDirInfLimitingSubdiff_iff_exists_seq_limiting

/-- **Proposition 3.5 (`\label{pro-2}`, singular part)**: epigraph limiting-normal
characterization of `innerDirInfHorizonSubdiff f u` (holds for any direction `u`). -/
theorem mem_innerDirInfHorizonSubdiff_iff_epigraph_limiting
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    {u ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ innerDirInfHorizonSubdiff f u ↔
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin n)) (μ : ℕ → ℝ),
        (∀ k, f (x k) ≠ ⊥ ∧ f (x k) ≠ ⊤) ∧
        dirTendstoAtInf x u ∧
        (∀ k, WithLp.toLp 2 (v k, μ k) ∈ innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x k, (f (x k)).toReal))) ∧
        Tendsto v atTop (𝓝 ξ) ∧ Tendsto μ atTop (𝓝 0) :=
  mem_innerDirInfHorizonSubdiff_iff_exists_seq_limiting hbot

/-- **Proposition 3.6 (`\label{pro-3}`, eq. `\eqref{equ-n-3}`, limiting)**: sequential limiting
subdifferential outer-limit characterization of `innerDirInfLimitingSubdiff f u` (holds for any
`u`). -/
theorem innerDirInfLimitingSubdiff_eq_limsup_limiting_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfLimitingSubdiff f u =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ k, ξs k ∈ innerLimitingSubdiff f (x k)) ∧
          dirTendstoAtInf x u ∧ Tendsto ξs atTop (𝓝 ξ)} :=
  innerDirInfLimitingSubdiff_eq_limsup_limiting f u

/-- **Proposition 3.6 (`\label{pro-3}`, eq. `\eqref{equ-n-3}`, Fréchet)**: sequential Fréchet
subdifferential outer-limit characterization of `innerDirInfLimitingSubdiff f u` (holds for any
`u`). -/
theorem innerDirInfLimitingSubdiff_eq_limsup_frechet_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfLimitingSubdiff f u =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ k, ξs k ∈ innerFrechetSubdiff f (x k)) ∧
          dirTendstoAtInf x u ∧ Tendsto ξs atTop (𝓝 ξ)} :=
  innerDirInfLimitingSubdiff_eq_limsup_frechet f u

/-- **Proposition 3.6 (`\label{pro-3}`, eq. `\eqref{equ-n-4}`, equality)**: sequential scaled
limiting-subdifferential characterization of `innerDirInfHorizonSubdiff f u` for proper lower
semicontinuous functions (holds for any `u`). -/
theorem innerDirInfHorizonSubdiff_eq_limsup_smul_limiting_eucl
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfHorizonSubdiff f u =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ),
          (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
          (∀ k, ξs k ∈ innerLimitingSubdiff f (x k)) ∧
          dirTendstoAtInf x u ∧ Tendsto (fun k ↦ t k • ξs k) atTop (𝓝 ξ)} :=
  innerDirInfHorizonSubdiff_eq_limsup_smul_limiting hf hbot u

/-- **Proposition 3.6 (`\label{pro-3}`, eq. `\eqref{equ-n-4}`, inclusion)**: outer limits of
`innerHorizonSubdiff f (x k)` along `x k →_u ∞` lie inside `innerDirInfHorizonSubdiff f u`. -/
theorem limsup_horizon_subset_innerDirInfHorizonSubdiff_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) (u : EuclideanSpace ℝ (Fin n)) :
    {ξ : EuclideanSpace ℝ (Fin n) |
      ∃ (x ξs : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, ξs k ∈ innerHorizonSubdiff f (x k)) ∧
        dirTendstoAtInf x u ∧ Tendsto ξs atTop (𝓝 ξ)} ⊆
      innerDirInfHorizonSubdiff f u :=
  limsup_horizon_subset_innerDirInfHorizonSubdiff f u

/-- **Remark (lines 540–545, limiting)**: for any `Ω` and `u`,
`∂δ_Ω(∞; u) = N_Ω(∞; u)`. -/
theorem innerDirInfLimitingSubdiff_charIndicator_eq_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfLimitingSubdiff (charIndicator Ω) u = innerDirInfNormalCone Ω u :=
  innerDirInfLimitingSubdiff_charIndicator_eq Ω u

/-- **Remark (lines 540–545, singular)**: for any `Ω` and `u`,
`∂^∞ δ_Ω(∞; u) = N_Ω(∞; u)`. -/
theorem innerDirInfHorizonSubdiff_charIndicator_eq_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfHorizonSubdiff (charIndicator Ω) u = innerDirInfNormalCone Ω u :=
  innerDirInfHorizonSubdiff_charIndicator_eq Ω u

/-- **Proposition 3.7(i) (`\label{Pro-n-2}`)**: `∂f(∞) = ⋃_{u ∈ 𝕊} ∂f(∞; u)`. -/
theorem limitingSubdiffAtInfinity_eq_iUnion_sphere_eucl
    (f : EuclideanSpace ℝ (Fin n) → EReal) :
    limitingSubdiffAtInfinity f =
      ⋃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        innerDirInfLimitingSubdiff f u := by
  apply Subset.antisymm
  · rw [limitingSubdiffAtInfinity_eq_iUnion_innerDirInfLimitingSubdiff]
    exact iUnion₂_mono' fun u hu ↦ ⟨u, hu.2, Subset.rfl⟩
  · exact iUnion₂_subset fun u _ ↦
      innerDirInfLimitingSubdiff_subset_limitingSubdiffAtInfinity f u

/-- **Proposition 3.7(ii) (`\label{Pro-n-2}`)**: `∂^∞ f(∞) = ⋃_{u ∈ 𝕊} ∂^∞ f(∞; u)`. -/
theorem horizonSubdiffAtInfinity_eq_iUnion_sphere_eucl
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    horizonSubdiffAtInfinity f =
      ⋃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        innerDirInfHorizonSubdiff f u := by
  apply Subset.antisymm
  · rw [horizonSubdiffAtInfinity_eq_iUnion_innerDirInfHorizonSubdiff hbot]
    exact iUnion₂_mono' fun u hu ↦ ⟨u, hu.2, Subset.rfl⟩
  · exact iUnion₂_subset fun u _ ↦
      innerDirInfHorizonSubdiff_subset_horizonSubdiffAtInfinity f u

/-- **Proposition 3.8 (`\label{pro48}`)**: for a proper lower semicontinuous function `f` and
`u ∈ (dom f)^∞ ∩ 𝕊`, `∂f(∞; u) ∪ (∂^∞ f(∞; u) \ {0}) ≠ ∅`. -/
theorem nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff_eucl
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ asymptoticCone ℝ {x : EuclideanSpace ℝ (Fin n) | f x ≠ ⊤} ∩
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (innerDirInfLimitingSubdiff f u ∪ (innerDirInfHorizonSubdiff f u \ {0})).Nonempty :=
  nonempty_innerDirInfLimitingSubdiff_union_innerDirInfHorizonSubdiff hf hbot
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu.2) hu.1

/-! ### Directional Subdifferential Calculus Rules at Infinity -/

/-- **Proposition 3.9 (`\label{pro49}`, eq. `\eqref{5a}`, limiting sum rule)**: for lower
semicontinuous `f₁, f₂` and `u ∈ 𝕊`, if `∂^∞ f₁(∞; u) ∩ (-∂^∞ f₂(∞; u)) = {0}`, then
`∂(f₁ + f₂)(∞; u) ⊆ ∂f₁(∞; u) + ∂f₂(∞; u)`. -/
theorem innerDirInfLimitingSubdiff_add_subset_eucl
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) = {0}) :
    innerDirInfLimitingSubdiff (f₁ + f₂) u ⊆
      innerDirInfLimitingSubdiff f₁ u + innerDirInfLimitingSubdiff f₂ u :=
  innerDirInfLimitingSubdiff_add_subset hf₁ hf₂ hbot₁ hbot₂
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu) hqual.subset

/-- **Proposition 3.9 (`\label{pro49}`, eq. `\eqref{5b}`, singular sum rule)**: for lower
semicontinuous `f₁, f₂` and `u ∈ 𝕊`, if `∂^∞ f₁(∞; u) ∩ (-∂^∞ f₂(∞; u)) = {0}`, then
`∂^∞(f₁ + f₂)(∞; u) ⊆ ∂^∞ f₁(∞; u) + ∂^∞ f₂(∞; u)`. -/
theorem innerDirInfHorizonSubdiff_add_subset_eucl
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) = {0}) :
    innerDirInfHorizonSubdiff (f₁ + f₂) u ⊆
      innerDirInfHorizonSubdiff f₁ u + innerDirInfHorizonSubdiff f₂ u :=
  innerDirInfHorizonSubdiff_add_subset hf₁ hf₂ hbot₁ hbot₂
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu) hqual.subset

/-- **Proposition 3.10 (`\label{pro411}`, eq. `\eqref{6a}`, limiting maximum rule)**: for lower
semicontinuous `f₁, f₂` and `u` satisfying `∂^∞ f₁(∞; u) ∩ (-∂^∞ f₂(∞; u)) = {0}`,
`∂(max {f₁, f₂})(∞; u)` lies in the convex/recession combination of `∂f₁(∞; u)` and
`∂f₂(∞; u)`. -/
theorem innerDirInfLimitingSubdiff_max_subset_eucl
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    (u : EuclideanSpace ℝ (Fin n))
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) = {0}) :
    innerDirInfLimitingSubdiff (fun x ↦ max (f₁ x) (f₂ x)) u ⊆
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (lam₁ lam₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin n)),
          0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₁ + lam₂ = 1 ∧
          (if 0 < lam₁ then v₁ ∈ lam₁ • innerDirInfLimitingSubdiff f₁ u
           else v₁ ∈ innerDirInfHorizonSubdiff f₁ u) ∧
          (if 0 < lam₂ then v₂ ∈ lam₂ • innerDirInfLimitingSubdiff f₂ u
           else v₂ ∈ innerDirInfHorizonSubdiff f₂ u) ∧
          ξ = v₁ + v₂} :=
  innerDirInfLimitingSubdiff_max_subset hf₁ hf₂ hbot₁ hbot₂ u hqual.subset

/-- **Proposition 3.10 (`\label{pro411}`, eq. `\eqref{6b}`, singular maximum rule)**: for lower
semicontinuous `f₁, f₂` and `u` satisfying `∂^∞ f₁(∞; u) ∩ (-∂^∞ f₂(∞; u)) = {0}`,
`∂^∞(max {f₁, f₂})(∞; u) ⊆ ∂^∞ f₁(∞; u) + ∂^∞ f₂(∞; u)`. -/
theorem innerDirInfHorizonSubdiff_max_subset_eucl
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hf₂ : LowerSemicontinuous f₂)
    (hbot₁ : ∀ x, f₁ x ≠ ⊥) (hbot₂ : ∀ x, f₂ x ≠ ⊥)
    (u : EuclideanSpace ℝ (Fin n))
    (hqual : innerDirInfHorizonSubdiff f₁ u ∩ (-innerDirInfHorizonSubdiff f₂ u) = {0}) :
    innerDirInfHorizonSubdiff (fun x ↦ max (f₁ x) (f₂ x)) u ⊆
      innerDirInfHorizonSubdiff f₁ u + innerDirInfHorizonSubdiff f₂ u :=
  innerDirInfHorizonSubdiff_max_subset hf₁ hf₂ hbot₁ hbot₂ u hqual.subset

/-- **Proposition 3.11 (`\label{pro412}`, eq. `\eqref{8a}`, limiting minimum rule)**: for any
`f₁, f₂ : ℝⁿ → EReal` (including lower semicontinuous functions),
`∂(min {f₁, f₂})(∞; u) ⊆ ∂f₁(∞; u) ∪ ∂f₂(∞; u)`. -/
theorem innerDirInfLimitingSubdiff_min_subset_eucl
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal)
    (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfLimitingSubdiff (fun x ↦ min (f₁ x) (f₂ x)) u ⊆
      innerDirInfLimitingSubdiff f₁ u ∪ innerDirInfLimitingSubdiff f₂ u :=
  innerDirInfLimitingSubdiff_min_subset f₁ f₂ u

/-- **Proposition 3.11 (`\label{pro412}`, eq. `\eqref{8b}`, singular minimum rule)**: for any
`f₁, f₂ : ℝⁿ → EReal` (including lower semicontinuous functions),
`∂^∞(min {f₁, f₂})(∞; u) ⊆ ∂^∞ f₁(∞; u) ∪ ∂^∞ f₂(∞; u)`. -/
theorem innerDirInfHorizonSubdiff_min_subset_eucl
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → EReal)
    (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfHorizonSubdiff (fun x ↦ min (f₁ x) (f₂ x)) u ⊆
      innerDirInfHorizonSubdiff f₁ u ∪ innerDirInfHorizonSubdiff f₂ u :=
  innerDirInfHorizonSubdiff_min_subset f₁ f₂ u

/-- **Proposition 3.12 (`\label{pro413}`, eq. `\eqref{9b}`, partial limiting rule)**: for a
proper lower semicontinuous function `F` on `ℝⁿ × ℝᵐ`, fixed `yBar : ℝᵐ`, and `u`, if
`(0, η) ∈ ∂^∞ F(∞; (u, 0)) → η = 0`, then
`∂F_x(∞; yBar, u) ⊆ {ξ | ∃ η, (ξ, η) ∈ ∂F(∞; (u, 0))}`. -/
theorem innerDirInfLimitingSubdiff_partial_subset_eucl {m : ℕ}
    {F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    (hF : LowerSemicontinuous F) (hbot : ∀ p, F p ≠ ⊥)
    (yBar : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (hqual : ∀ η : EuclideanSpace ℝ (Fin m),
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), η) ∈
        innerDirInfHorizonSubdiff F
          (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin m)))) → η = 0) :
    innerDirInfLimitingSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) u ⊆
      {ξ : EuclideanSpace ℝ (Fin n) | ∃ η : EuclideanSpace ℝ (Fin m),
        WithLp.toLp 2 (ξ, η) ∈
          innerDirInfLimitingSubdiff F
            (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin m))))} :=
  innerDirInfLimitingSubdiff_partial_subset hF hbot yBar u hqual

/-- **Proposition 3.12 (`\label{pro413}`, eq. `\eqref{9c}`, partial singular rule)**: for a
proper lower semicontinuous function `F` on `ℝⁿ × ℝᵐ`, fixed `yBar : ℝᵐ`, and `u`, if
`(0, η) ∈ ∂^∞ F(∞; (u, 0)) → η = 0`, then
`∂^∞ F_x(∞; yBar, u) ⊆ {ξ | ∃ η, (ξ, η) ∈ ∂^∞ F(∞; (u, 0))}`. -/
theorem innerDirInfHorizonSubdiff_partial_subset_eucl {m : ℕ}
    {F : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    (hF : LowerSemicontinuous F) (hbot : ∀ p, F p ≠ ⊥)
    (yBar : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (hqual : ∀ η : EuclideanSpace ℝ (Fin m),
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), η) ∈
        innerDirInfHorizonSubdiff F
          (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin m)))) → η = 0) :
    innerDirInfHorizonSubdiff (fun x ↦ F (WithLp.toLp 2 (x, yBar))) u ⊆
      {ξ : EuclideanSpace ℝ (Fin n) | ∃ η : EuclideanSpace ℝ (Fin m),
        WithLp.toLp 2 (ξ, η) ∈
          innerDirInfHorizonSubdiff F
            (WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin m))))} :=
  innerDirInfHorizonSubdiff_partial_subset hF hbot yBar u hqual

end DirectionalSubdifferentials

/-! ### Directional Lipschitzness at Infinity (Section 3.3) -/

section DirectionalLipschitz

variable {n : ℕ}

/-- **Definition (Section 3.3, lines 698–702)**: characterization of directional Lipschitz
continuity at infinity `IsDirLipschitzAtInf f u` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isDirLipschitzAtInf_eucl_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    IsDirLipschitzAtInf f u ↔
      ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ dirInfNhds R δ u, ∀ y ∈ dirInfNhds R δ u, |f x - f y| ≤ L * ‖x - y‖ := Iff.rfl

/-- **Proposition 3.13 (`\label{Pro-n-1}`, equivalence)**: a lower semicontinuous function
`f : ℝⁿ → ℝ` is Lipschitz at infinity in direction `u ∈ 𝕊` if and only if
`∂^∞ f(∞; u) = {0}`. -/
theorem isDirLipschitzAtInf_iff_innerDirInfHorizonSubdiff_eq_singleton_zero_eucl
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsDirLipschitzAtInf f u ↔
      innerDirInfHorizonSubdiff (fun x ↦ (f x : EReal)) u = {0} :=
  isDirLipschitzAtInf_iff_innerDirInfHorizonSubdiff_eq_singleton_zero hf
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu)

/-- **Proposition 3.13 (`\label{Pro-n-1}`, nonemptiness)**: if `f : ℝⁿ → ℝ` is lower
semicontinuous and Lipschitz at infinity in direction `u ∈ 𝕊`, then `∂f(∞; u)` is nonempty. -/
theorem nonempty_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf_eucl
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LowerSemicontinuous (fun x ↦ (f x : EReal)))
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hlip : IsDirLipschitzAtInf f u) :
    (innerDirInfLimitingSubdiff (fun x ↦ (f x : EReal)) u).Nonempty :=
  nonempty_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf hf
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu) hlip

/-- **Proposition 3.13 (`\label{Pro-n-1}`, compactness)**: if `f : ℝⁿ → ℝ` is Lipschitz at
infinity in direction `u ∈ 𝕊`, then `∂f(∞; u)` is compact. -/
theorem isCompact_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf_eucl
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hlip : IsDirLipschitzAtInf f u) :
    IsCompact (innerDirInfLimitingSubdiff (fun x ↦ (f x : EReal)) u) :=
  isCompact_innerDirInfLimitingSubdiff_of_isDirLipschitzAtInf
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu) hlip

/-- **Proposition 3.14 (lines 741–752, general / unbounded-regime formula)**: for a nonempty
closed set `Ω ⊆ ℝⁿ` and direction `u`,
`∂d_Ω(∞; u) = (N_Ω(∞; u) ∩ 𝔹) ∪ Limsup_{x →_u ∞, x ∉ Ω} (x - Π_Ω(x)) / d_Ω(x)`. -/
theorem innerDirInfLimitingSubdiff_infDist_eq_union_eucl
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hΩ : IsClosed Ω)
    (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u =
      (innerDirInfNormalCone Ω u ∩ Metric.closedBall 0 1) ∪
        {ξ : EuclideanSpace ℝ (Fin n) |
          ∃ (x y : ℕ → EuclideanSpace ℝ (Fin n)),
            (∀ k, x k ∉ Ω ∧ y k ∈ nearestPts Ω (x k)) ∧
            dirTendstoAtInf x u ∧
            Tendsto (fun k ↦ (Metric.infDist (x k) Ω)⁻¹ • (x k - y k)) atTop (𝓝 ξ)} :=
  innerDirInfLimitingSubdiff_infDist_eq hne hΩ u

/-- **Proposition 3.14 (lines 741–752, bounded case)**: for a nonempty closed bounded set
`Ω ⊆ ℝⁿ` and `u ∈ 𝕊`, `∂d_Ω(∞; u) = {u}`. -/
theorem innerDirInfLimitingSubdiff_infDist_of_isBounded_eucl
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hΩ : IsClosed Ω)
    (hbdd : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    innerDirInfLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u = {u} :=
  innerDirInfLimitingSubdiff_infDist_of_isBounded hne hΩ hbdd
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu)

/-- **Proposition 3.14 (lines 741–752, piecewise formula)**: combined formula for `∂d_Ω(∞; u)`
for any nonempty closed set `Ω ⊆ ℝⁿ` and `u ∈ 𝕊`. -/
theorem innerDirInfLimitingSubdiff_infDist_eucl
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hΩ : IsClosed Ω)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    innerDirInfLimitingSubdiff (fun z ↦ (Metric.infDist z Ω : EReal)) u =
      {ξ : EuclideanSpace ℝ (Fin n) |
        (¬ Bornology.IsBounded Ω ∧
          ξ ∈ (innerDirInfNormalCone Ω u ∩ Metric.closedBall 0 1) ∪
            {η : EuclideanSpace ℝ (Fin n) |
              ∃ (x y : ℕ → EuclideanSpace ℝ (Fin n)),
                (∀ k, x k ∉ Ω ∧ y k ∈ nearestPts Ω (x k)) ∧
                dirTendstoAtInf x u ∧
                Tendsto (fun k ↦ (Metric.infDist (x k) Ω)⁻¹ • (x k - y k)) atTop (𝓝 η)}) ∨
        (Bornology.IsBounded Ω ∧ ξ = u)} := by
  by_cases hbdd : Bornology.IsBounded Ω
  · rw [innerDirInfLimitingSubdiff_infDist_of_isBounded_eucl hne hΩ hbdd hu]
    ext ξ
    simp [hbdd]
  · rw [innerDirInfLimitingSubdiff_infDist_eq_union_eucl hne hΩ u]
    ext ξ
    simp [hbdd]

/-- **Proposition 3.15 (`\label{DLCQ}`, lines 779–792)**: for a locally closed set `Ω ⊆ ℝⁿ`,
`u ∈ Ω^∞ ∩ 𝕊`, and inequality/equality constraint functions `g_1, ..., g_m` and `h_1, ..., h_p`
that are lower semicontinuous and directionally Lipschitz at infinity in direction `u`, under the
limiting constraint qualification at infinity `LCQ_u^∞`, every vector in
`N_S(∞; u)` for `S = {x ∈ Ω | g_i(x) ≤ 0, h_j(x) = 0}` belongs to
`pos {⋃_i ∂g_i(∞; u), ⋃_j [∂h_j(∞; u) ∪ ∂(-h_j)(∞; u)]} + N_Ω(∞; u)`. -/
theorem innerDirInfNormalCone_constraintSet_subset_eucl {m p : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsLocallyClosed Ω)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hg_lsc : ∀ i : Fin m, LowerSemicontinuous (fun x ↦ (g i x : EReal)))
    (hg_lip : ∀ i : Fin m, IsDirLipschitzAtInf (g i) u)
    (hh_lsc : ∀ j : Fin p, LowerSemicontinuous (fun x ↦ (h j x : EReal)))
    (hh_lip : ∀ j : Fin p, IsDirLipschitzAtInf (h j) u)
    (hh_neg_lsc : ∀ j : Fin p, LowerSemicontinuous (fun x ↦ (-h j x : EReal)))
    (hqual : ∀ (lam : Fin m → ℝ) (mu : Fin p → ℝ)
      (v : Fin m → EuclideanSpace ℝ (Fin n))
      (w : Fin p → EuclideanSpace ℝ (Fin n))
      (d : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin m, 0 ≤ lam i ∧
        v i ∈ innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u) →
      (∀ j : Fin p, 0 ≤ mu j ∧
        w j ∈ innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
          innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u) →
      d ∈ innerDirInfNormalCone Ω u →
      (∑ i : Fin m, lam i • v i) + (∑ j : Fin p, mu j • w j) + d = 0 →
      (∀ i : Fin m, lam i = 0) ∧ (∀ j : Fin p, mu j = 0)) :
    innerDirInfNormalCone
        {x ∈ Ω | (∀ i : Fin m, g i x ≤ 0) ∧ (∀ j : Fin p, h j x = 0)} u ⊆
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (lam : Fin m → ℝ) (mu : Fin p → ℝ)
          (v : Fin m → EuclideanSpace ℝ (Fin n))
          (w : Fin p → EuclideanSpace ℝ (Fin n))
          (d : EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin m, 0 ≤ lam i ∧
            v i ∈ innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u) ∧
          (∀ j : Fin p, 0 ≤ mu j ∧
            w j ∈ innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
              innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u) ∧
          d ∈ innerDirInfNormalCone Ω u ∧
          ξ = (∑ i : Fin m, lam i • v i) + (∑ j : Fin p, mu j • w j) + d} := by
  have hsub := innerDirInfNormalCone_constraintSet_subset
    hΩ (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin p))
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu.2)
    (fun i _ ↦ hg_lsc i) (fun i _ ↦ hg_lip i)
    (fun j _ ↦ hh_lsc j) (fun j _ ↦ hh_lip j)
    (fun j _ ↦ hh_neg_lsc j)
    (fun lam mu v w d hlam hmu hd hsum ↦ by
      simpa only [Finset.mem_univ, forall_true_left] using
        hqual lam mu v w d
          (fun i ↦ hlam i (Finset.mem_univ i))
          (fun j ↦ hmu j (Finset.mem_univ j)) hd hsum)
  simpa only [Finset.mem_univ, forall_true_left] using hsub

end DirectionalLipschitz

end Papers.arxiv_2510_09179

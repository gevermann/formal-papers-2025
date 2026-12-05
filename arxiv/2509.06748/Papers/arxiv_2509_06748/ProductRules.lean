module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Jonsson,
   "Differential Geometry on Pointwise Affine Spaces", arXiv:2509.06748,
   https://arxiv.org/abs/2509.06748. Original paper copyright (c) 2025 Dan Jonsson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2509_06748.Curvature
public import Papers.arxiv_2509_06748.FieldDerivatives
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Product Rules for Derivatives on Pointwise Affine Spaces

Formalization of Section 8 of Dan Jonsson, *Differential Geometry on Pointwise Affine Spaces*
(`arXiv:2509.06748`), covering limit-composition compatibility, pseudo-derivative product rules,
coherent uniform-field product rules (including scalar, bilinear, cross, projective-tensor,
exterior, and Clifford products), and mixed-derivative product rules for disparate fields.

## Main declarations (in `Papers.arxiv_2509_06748.Affine.Pointwise`)

* `tendsto_comp₂_of_continuousAt`: continuous two-variable limit composition (`\ref{eq:lim-lim}`).
* `PointwiseAffineSpace.HasPseudoDerivBilinAt`, `PointwiseAffineSpace.pseudoDerivBilin`,
  `PointwiseAffineSpace.HasPseudoDerivBilinAt.product_rule`,
  `PointwiseAffineSpace.pseudoDerivBilin_product_rule`: Section 8.1 pseudo-derivative product rules
  for continuous and finite-dimensional bilinear maps.
* `NormedPointwiseAffineSpace.eventually_norm_ctransition_step_le`,
  `NormedPointwiseAffineSpace.tendsto_transition_eval_of_tendsto`: sharp Banach–Steinhaus repair
  of Lemma `\label{lem:29}` requiring directional continuity of the vector field (plus Banach
  completeness or finite dimension).
* `HasReducedVecBilinDerivAt`, `reducedVecBilinDeriv`,
  `HasReducedVecBilinDerivAt.product_rule`, `reducedVecBilinDeriv_product_rule`: coherent reduced
  derivative product rule (Proposition `\label{prop:26a}`).
* `HasPlainDerivAt.bilin`, `plainDeriv_bilin`, `HasPlainDerivAt.mul_field`,
  `plainDeriv_mul_field`, `crossProductL`, `reducedVecDeriv_crossProduct`,
  `plainDeriv_projectiveTensor`, `exteriorWedgeL`, `plainDeriv_exteriorWedge`: Proposition
  `\label{prop:p30-1}` and its scalar, bilinear, cross, tensor, and exterior product applications.
* `HasMixedReducedPlainDerivAt`, `mixedReducedPlainDeriv`,
  `HasMixedReducedPlainDerivAt.product_rule`, `HasMixedReducedPlainOnVecDerivAt`,
  `mixedReducedPlainOnVecDeriv`, `HasMixedReducedPlainOnVecDerivAt.product_rule`,
  `HasReducedVecDerivAt.smul_field`, `HasReducedOnVecDerivAt.smul_field`: Section 8.3
  mixed-derivative product rules (Proposition `\label{prop:39}`, `\triangledown\partial`,
  Proposition `\label{prop:87}`, Corollary `\label{prop:33}`) and sharp covector-pairing
  evaluations.

## Source correspondence (`arXiv:2509.06748`)

* Section 8 (`\ref{eq:lim-lim}`, lines 1301–1315): `tendsto_comp₂_of_continuousAt`.
* Section 8.1 (lines 1317–1348): `PointwiseAffineSpace.HasPseudoDerivBilinAt`,
  `PointwiseAffineSpace.pseudoDerivBilin`,
  `PointwiseAffineSpace.HasPseudoDerivBilinAt.product_rule`,
  `PointwiseAffineSpace.pseudoDerivBilin_product_rule`,
  `PointwiseAffineSpace.pseudoDerivBilin_linear_product_rule`, and field-evaluated variants.
* Section 8.2 (`\label{lem:29}`, lines 1350–1461):
  `NormedPointwiseAffineSpace.tendsto_transition_eval_of_tendsto`,
  `PointwiseAffineSpace.tendsto_transition_eval_of_tendsto`, `HasReducedVecBilinDerivAt`,
  `reducedVecBilinDeriv`, `HasReducedVecBilinDerivAt.product_rule`, `HasPlainDerivAt.bilin`,
  `plainDeriv_bilin`, `plainDeriv_mul_field`, `reducedVecDeriv_crossProduct`,
  `plainDeriv_projectiveTensor`, `plainDeriv_exteriorWedge`.
* Section 8.3 (`\label{prop:39}`, `\triangledown\partial`, lines 1463–1563):
  `HasMixedReducedPlainDerivAt`,
  `mixedReducedPlainDeriv`, `HasMixedReducedPlainDerivAt.product_rule`,
  `mixedReducedPlainDeriv_eval`, `plainDeriv_eval_bilin`, `HasMixedReducedPlainOnVecDerivAt`,
  `mixedReducedPlainOnVecDeriv`, `HasMixedReducedPlainOnVecDerivAt.product_rule`,
  `mixedReducedPlainOnVecDeriv_eval`, `HasReducedVecDerivAt.smul_field`,
  `reducedVecDeriv_smul_field`, `HasReducedOnVecDerivAt.smul_field`,
  `reducedOnVecDeriv_smul_field`.

## Formalization Notes

* Lemma `\label{lem:29}` (lines 1358–1364) omits directional continuity of $\boldsymbol{v}$ along
  $p + \overline{\tau u}$ (and uniform boundedness / Banach completeness in infinite dimensions).
* Corollary `\label{cor:40}` (line 1507, `\ref{eq:c40}`) and Corollary `\label{cor:40-1}`
  (line 1538, `\ref{eq:c40-1}`) equate $\nabla\delta_u(\varphi(\boldsymbol{v}))$ with
  $\delta_u(\varphi(\boldsymbol{v}))$ (and $\triangledown\partial_u(\varphi(\boldsymbol{v}))$ with
  $\partial_u(\varphi(\boldsymbol{v}))$); the true identities hold either for the mixed
  derivatives $\nabla\delta_u(\varphi(\boldsymbol{v}))$ and
  $\triangledown\partial_u(\varphi(\boldsymbol{v}))$, or with $\delta_u \boldsymbol{v}$ /
  $\partial_u \boldsymbol{v}$ on the right-hand side.
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

open Filter
open scoped Topology RealInnerProductSpace

section LimitHelpers

/-- Continuous two-variable limit composition: if `f` is continuous at `(a, b)`, `X → a`, and
`Y → b` along a filter `l`, then `f (X τ) (Y τ) → f a b`. -/
theorem tendsto_comp₂_of_continuousAt {α X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {l : Filter α} {f : X → Y → Z} {g : α → X} {h : α → Y}
    {a : X} {b : Y} (hf : ContinuousAt (Function.uncurry f) (a, b))
    (hg : Tendsto g l (𝓝 a)) (hh : Tendsto h l (𝓝 b)) :
    Tendsto (fun τ ↦ f (g τ) (h τ)) l (𝓝 (f a b)) :=
  hf.tendsto.comp (hg.prodMk_nhds hh)

private lemma hasDerivAt_bilin_of_sub_const {K F G W : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G]
    [NormedAddCommGroup W] [NormedSpace K W] (B : F →L[K] G →L[K] W)
    {φ : K → F} {ψ : K → G} {a : F} {b : G} {dφ : F} {dψ : G}
    (hφ0 : φ 0 = a) (hψ0 : ψ 0 = b)
    (hφ : HasDerivAt (fun τ : K ↦ φ τ - a) dφ 0)
    (hψ : HasDerivAt (fun τ : K ↦ ψ τ - b) dψ 0) :
    HasDerivAt (fun τ : K ↦ B (φ τ) (ψ τ) - B a b) (B a dψ + B dφ b) 0 := by
  have hφ' : HasDerivAt φ dφ 0 := by
    simpa [sub_add_cancel] using hφ.add_const a
  have hψ' : HasDerivAt ψ dψ 0 := by
    simpa [sub_add_cancel] using hψ.add_const b
  have hprod : HasDerivAt (fun τ : K ↦ B (φ τ) (ψ τ)) (B a dψ + B dφ b) 0 := by
    have hcomp : HasDerivAt (fun τ : K ↦ B (φ τ)) (B dφ) 0 :=
      B.hasFDerivAt.comp_hasDerivAt 0 hφ'
    simpa only [hφ0, hψ0, add_comm] using hcomp.clm_apply hψ'
  exact hprod.sub_const (B a b)

private lemma tendsto_inv_smul_sub_iff_hasDerivAt {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] (f : K → V) (hf0 : f 0 = 0) (d : V) :
    Tendsto (fun τ : K ↦ τ⁻¹ • f τ) (𝓝[≠] 0) (𝓝 d) ↔ HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact tendsto_congr' (Eventually.of_forall fun τ ↦ by simp [hf0])

/-- Upgrade an algebraic bilinear map `E →ₗ[K] F →ₗ[K] G` between finite-dimensional normed
spaces over a complete nontrivially normed field `K` to a continuous bilinear map. -/
noncomputable def linearBilinToContinuous {K E F G : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F]
    [NormedAddCommGroup G] [NormedSpace K G] (B : E →ₗ[K] F →ₗ[K] G) :
    E →L[K] F →L[K] G :=
  let L : E →ₗ[K] F →L[K] G :=
    { toFun := fun x ↦ (B x).toContinuousLinearMap
      map_add' := fun x₁ x₂ ↦ by ext y; simp
      map_smul' := fun c x ↦ by ext y; simp }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

@[simp]
theorem linearBilinToContinuous_apply {K E F G : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F]
    [NormedAddCommGroup G] [NormedSpace K G] (B : E →ₗ[K] F →ₗ[K] G) (x : E) (y : F) :
    linearBilinToContinuous B x y = B x y := rfl

end LimitHelpers

/-! ### Section 8.1: Pseudo-derivative product rules -/

section PseudoDerivProductRule

namespace PointwiseAffineSpace

variable {K V VecV A W : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V] [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]
  [NormedAddCommGroup W] [NormedSpace K W]

/-- Predicate asserting that `B (S.deviation (τ • u) v p) (S.deviation (τ • u) w p)` has
pseudo-derivative `d` at `p` along `u` for a continuous bilinear map `B : V →L[K] V →L[K] W`. -/
def HasPseudoDerivBilinAt (S : PointwiseAffineSpace K V VecV A) (B : V →L[K] V →L[K] W)
    (u v w : V) (p : A) (d : W) : Prop :=
  Tendsto (fun τ : K ↦ τ⁻¹ • (B (S.deviation (τ • u) v p) (S.deviation (τ • u) w p) - B v w))
    (𝓝[≠] 0) (𝓝 d)

/-- The pseudo-derivative $\Delta_u \langle\!\langle v, w \rangle\!\rangle(p)$ of a continuous
bilinear map `B : V →L[K] V →L[K] W` (totalized to `0` when non-differentiable). -/
noncomputable def pseudoDerivBilin (S : PointwiseAffineSpace K V VecV A)
    (B : V →L[K] V →L[K] W) (u v w : V) (p : A) : W :=
  deriv (fun τ : K ↦ B (S.deviation (τ • u) v p) (S.deviation (τ • u) w p)) 0

theorem hasPseudoDerivBilinAt_def (S : PointwiseAffineSpace K V VecV A) (B : V →L[K] V →L[K] W)
    (u v w : V) (p : A) (d : W) :
    S.HasPseudoDerivBilinAt B u v w p d ↔
      Tendsto (fun τ : K ↦ τ⁻¹ • (B (S.deviation (τ • u) v p) (S.deviation (τ • u) w p) - B v w))
        (𝓝[≠] 0) (𝓝 d) := Iff.rfl

theorem pseudoDerivBilin_def (S : PointwiseAffineSpace K V VecV A) (B : V →L[K] V →L[K] W)
    (u v w : V) (p : A) :
    S.pseudoDerivBilin B u v w p =
      deriv (fun τ : K ↦ B (S.deviation (τ • u) v p) (S.deviation (τ • u) w p)) 0 := rfl

theorem hasPseudoDerivBilinAt_iff_hasDerivAt (S : PointwiseAffineSpace K V VecV A)
    (B : V →L[K] V →L[K] W) (u v w : V) (p : A) (d : W) :
    S.HasPseudoDerivBilinAt B u v w p d ↔
      HasDerivAt (fun τ : K ↦ B (S.deviation (τ • u) v p) (S.deviation (τ • u) w p)) d 0 := by
  rw [hasPseudoDerivBilinAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) d, hasDerivAt_sub_const_iff (B v w)]

theorem HasPseudoDerivBilinAt.pseudoDerivBilin_eq {S : PointwiseAffineSpace K V VecV A}
    {B : V →L[K] V →L[K] W} {u v w : V} {p : A} {d : W}
    (h : S.HasPseudoDerivBilinAt B u v w p d) : S.pseudoDerivBilin B u v w p = d :=
  ((hasPseudoDerivBilinAt_iff_hasDerivAt S B u v w p d).mp h).deriv

theorem HasPseudoDerivBilinAt.unique {S : PointwiseAffineSpace K V VecV A}
    {B : V →L[K] V →L[K] W} {u v w : V} {p : A} {d₁ d₂ : W}
    (h₁ : S.HasPseudoDerivBilinAt B u v w p d₁)
    (h₂ : S.HasPseudoDerivBilinAt B u v w p d₂) : d₁ = d₂ :=
  h₁.pseudoDerivBilin_eq.symm.trans h₂.pseudoDerivBilin_eq

/-- Product rule for bilinear pseudo-derivatives: if `S.HasPseudoDerivAt u v p dv` and
`S.HasPseudoDerivAt u w p dw`, then `S.HasPseudoDerivBilinAt B u v w p (B v dw + B dv w)`. -/
theorem HasPseudoDerivBilinAt.product_rule {S : PointwiseAffineSpace K V VecV A}
    (B : V →L[K] V →L[K] W) {u v w : V} {p : A} {dv dw : V}
    (hv : S.HasPseudoDerivAt u v p dv) (hw : S.HasPseudoDerivAt u w p dw) :
    S.HasPseudoDerivBilinAt B u v w p (B v dw + B dv w) := by
  rw [hasPseudoDerivBilinAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) (B v dw + B dv w)]
  rw [hasPseudoDerivAt_iff_hasDerivAt] at hv hw
  exact hasDerivAt_bilin_of_sub_const B (by simp) (by simp) hv hw

/-- Value form of the bilinear pseudo-derivative product rule:
$\Delta_u \langle\!\langle v, w \rangle\!\rangle(p) =
\langle\!\langle v, \Delta_u w(p) \rangle\!\rangle +
\langle\!\langle \Delta_u v(p), w \rangle\!\rangle$. -/
theorem pseudoDerivBilin_product_rule {S : PointwiseAffineSpace K V VecV A}
    (B : V →L[K] V →L[K] W) {u v w : V} {p : A}
    (hv : ∃ dv : V, S.HasPseudoDerivAt u v p dv)
    (hw : ∃ dw : V, S.HasPseudoDerivAt u w p dw) :
    S.pseudoDerivBilin B u v w p =
      B v (S.pseudoDeriv u w p) + B (S.pseudoDeriv u v p) w := by
  obtain ⟨dv, hdv⟩ := hv
  obtain ⟨dw, hdw⟩ := hw
  rw [hdv.pseudoDeriv_eq, hdw.pseudoDeriv_eq,
    (HasPseudoDerivBilinAt.product_rule B hdv hdw).pseudoDerivBilin_eq]

/-- Differentiable-space specialization of `pseudoDerivBilin_product_rule` on vector fields. -/
theorem pseudoDerivBilin_field_product_rule {S : PointwiseAffineSpace K V VecV A}
    (hS : S.IsDifferentiable) (B : V →L[K] V →L[K] W) (uField vField wField : A → V) (p : A) :
    S.pseudoDerivBilin B (uField p) (vField p) (wField p) p =
      B (vField p) (S.pseudoDerivField uField wField p) +
        B (S.pseudoDerivField uField vField p) (wField p) :=
  pseudoDerivBilin_product_rule B (hS.1 p (uField p) (vField p)) (hS.1 p (uField p) (wField p))

/-- Finite-dimensional pseudo-derivative product rule for an arbitrary algebraic bilinear map
`B : V →ₗ[K] V →ₗ[K] W`. -/
theorem pseudoDerivBilin_linear_product_rule [CompleteSpace K] [FiniteDimensional K V]
    {S : PointwiseAffineSpace K V VecV A} (B : V →ₗ[K] V →ₗ[K] W) {u v w : V} {p : A}
    (hv : ∃ dv : V, S.HasPseudoDerivAt u v p dv)
    (hw : ∃ dw : V, S.HasPseudoDerivAt u w p dw) :
    S.pseudoDerivBilin (linearBilinToContinuous B) u v w p =
      B v (S.pseudoDeriv u w p) + B (S.pseudoDeriv u v p) w := by
  simpa only [linearBilinToContinuous_apply] using
    pseudoDerivBilin_product_rule (linearBilinToContinuous B) hv hw

end PointwiseAffineSpace

end PseudoDerivProductRule

/-! ### Section 8.2: Continuity under parallel transport (repaired Lemma 8.2) and coherent
product rules -/

section ParallelTransportContinuity

namespace NormedPointwiseAffineSpace

variable {K U VecU A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
  [NormedAddCommGroup VecU] [NormedSpace K VecU] [AddTorsor VecU A]

/-- Uniform boundedness along a line
`τ ↦ SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u))`
near `τ = 0` on a Banach space `U`, via the Banach–Steinhaus theorem (`_root_.banach_steinhaus`).
Needs only pointwise convergence `SA.toPointwiseAffineSpace.dissociation (τ • u) w p → 0`
for every `w : U`. -/
theorem eventually_norm_ctransition_step_le (SA : NormedPointwiseAffineSpace K U VecU A)
    {u : U} {p : A}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w p)
      (𝓝[≠] 0) (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ τ : K in 𝓝[≠] 0,
      ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)‖ ≤ C := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ τ : K, τ ≠ 0 ∧ ‖τ‖ < (1 : ℝ) / (n + 1) ∧
      (n : ℝ) <
        ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)‖ := by
    intro n
    have hn := hnot (n : ℝ)
    have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1) := div_pos zero_lt_one (Nat.cast_add_one_pos n)
    have hmem : {τ : K | ‖τ‖ < (1 : ℝ) / (n + 1)} ∈ 𝓝[≠] (0 : K) := by
      simpa only [Metric.ball, dist_zero_right] using
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : K) hpos)
    have hmem2 : {τ : K | ‖τ‖ < (1 : ℝ) / (n + 1)} ∩ {0}ᶜ ∈ 𝓝[≠] (0 : K) :=
      Filter.inter_mem hmem self_mem_nhdsWithin
    obtain ⟨τ, hgt, hball, hne⟩ := (hn.and_eventually hmem2).exists
    exact ⟨τ, hne, hball, hgt⟩
  choose τ hτ_ne hτ_lt hτ_big using hseq
  have hτ_tend : Tendsto τ atTop (𝓝[≠] (0 : K)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hτ_ne⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    calc
      dist (τ n) 0 = ‖τ n‖ := dist_zero_right _
      _ < (1 : ℝ) / (n + 1) := hτ_lt n
      _ ≤ (1 : ℝ) / (N + 1) := by gcongr
      _ < ε := hN
  have hpt_bdd : ∀ w : U, ∃ C : ℝ, ∀ n : ℕ,
      ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ n • u)) : U →L[K] U) w‖ ≤ C := by
    intro w
    have hlim : Tendsto
        (fun n : ℕ ↦
          (SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ n • u)) : U →L[K] U) w)
        atTop (𝓝 w) := by
      have hsub : Tendsto
          (fun t : K ↦ SA.toPointwiseAffineSpace.transition p
            (SA.toPointwiseAffineSpace.step p (t • u)) w) (𝓝[≠] 0) (𝓝 w) := by
        have := (hpt w).add_const w
        simpa [PointwiseAffineSpace.dissociation_eq_transition_sub] using this
      exact hsub.comp hτ_tend
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    let f : ℕ → ℝ := fun n ↦
      ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ n • u)) : U →L[K] U) w‖
    let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f
    refine ⟨max B (‖w‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
        (le_max_left _ _)
    · have hle : N ≤ n := Nat.le_of_not_ge hn
      have hdist : dist
          ((SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ n • u)) : U →L[K] U) w)
          w < 1 := hN n hle
      have hnorm : f n ≤ ‖w‖ + 1 := by
        calc
          f n = ‖((SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ n • u)) :
                U →L[K] U) w - w) + w‖ := by simp [f]
          _ ≤ ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ n • u)) :
                U →L[K] U) w - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 + ‖w‖ := by rw [← dist_eq_norm]; linarith
          _ = ‖w‖ + 1 := add_comm _ _
      exact le_trans hnorm (le_max_right _ _)
  obtain ⟨C, hC⟩ := _root_.banach_steinhaus hpt_bdd
  obtain ⟨N, hN⟩ := exists_nat_gt C
  exact absurd (lt_of_lt_of_le hN (hτ_big N).le) (not_lt.mpr (hC N))

/-- Parallel-transport continuity on a normed pointwise affine space with `U` Banach: if
`SA.toPointwiseAffineSpace.dissociation (τ • u) w p → 0` for all `w : U` and
`vField (p + \overline{τu}) → vField p` along `𝓝[≠] 0`, then
`p⁻¹ ∘ (p + \overline{τu}) (vField (p + \overline{τu})) → vField p` along `𝓝[≠] 0`. -/
theorem tendsto_transition_eval_of_tendsto (SA : NormedPointwiseAffineSpace K U VecU A)
    {u : U} {vField : A → U} {p : A}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.toPointwiseAffineSpace.dissociation (τ • u) w p)
      (𝓝[≠] 0) (𝓝 0))
    (hv : Tendsto (fun τ : K ↦ vField (SA.toPointwiseAffineSpace.step p (τ • u)))
      (𝓝[≠] 0) (𝓝 (vField p))) :
    Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition p
        (SA.toPointwiseAffineSpace.step p (τ • u))
        (vField (SA.toPointwiseAffineSpace.step p (τ • u))))
      (𝓝[≠] 0) (𝓝 (vField p)) := by
  obtain ⟨C, hC⟩ := SA.eventually_norm_ctransition_step_le hpt
  have h1 : Tendsto
      (fun τ : K ↦ (SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)
        (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv0 : Tendsto (fun τ : K ↦ vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_self] using hv.sub_const (vField p)
    have hC_pos : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hv_small : ∀ᶠ τ : K in 𝓝[≠] 0,
        ‖vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p‖ < ε / max C 1 := by
      simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hv0) (ε / max C 1) (div_pos hε hC_pos)
    filter_upwards [hC, hv_small] with τ hτC hτv
    rw [dist_zero_right]
    calc
      ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)
          (vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p)‖
          ≤ ‖(SA.ctransition p (SA.toPointwiseAffineSpace.step p (τ • u)) : U →L[K] U)‖ *
              ‖vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max C 1) * ‖vField (SA.toPointwiseAffineSpace.step p (τ • u)) - vField p‖ :=
            mul_le_mul_of_nonneg_right (hτC.trans (le_max_left C 1)) (norm_nonneg _)
      _ < (max C 1) * (ε / max C 1) := by gcongr
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hC_pos)
  have h2 : Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition p
        (SA.toPointwiseAffineSpace.step p (τ • u)) (vField p))
      (𝓝[≠] 0) (𝓝 (vField p)) := by
    simpa [PointwiseAffineSpace.dissociation_eq_transition_sub] using
      (hpt (vField p)).add_const (vField p)
  have hsum := h1.add h2
  simp only [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun τ ↦ ?_)
  simp [NormedPointwiseAffineSpace.ctransition_apply, map_sub]

/-- Differentiable-space specialization of
`NormedPointwiseAffineSpace.tendsto_transition_eval_of_tendsto` on a Banach space `U`. -/
theorem IsDifferentiable.tendsto_transition_eval_of_tendsto
    {SA : NormedPointwiseAffineSpace K U VecU A}
    (hSA : SA.toPointwiseAffineSpace.IsDifferentiable) {u : U} {vField : A → U} {p : A}
    (hv : Tendsto (fun τ : K ↦ vField (SA.toPointwiseAffineSpace.step p (τ • u)))
      (𝓝[≠] 0) (𝓝 (vField p))) :
    Tendsto
      (fun τ : K ↦ SA.toPointwiseAffineSpace.transition p
        (SA.toPointwiseAffineSpace.step p (τ • u))
        (vField (SA.toPointwiseAffineSpace.step p (τ • u))))
      (𝓝[≠] 0) (𝓝 (vField p)) :=
  SA.tendsto_transition_eval_of_tendsto
    (fun w ↦ (hSA.hasPseudoDerivAt u w p).tendsto_dissociation_zero_within) hv

end NormedPointwiseAffineSpace

namespace PointwiseAffineSpace

variable {K U VecU A : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup U] [NormedSpace K U] [FiniteDimensional K U]
  [NormedAddCommGroup VecU] [NormedSpace K VecU] [FiniteDimensional K VecU] [AddTorsor VecU A]

/-- Finite-dimensional parallel-transport continuity via `SA.toNormed`, requiring pointwise
convergence of `SA.dissociation` and directional continuity of `vField`. -/
theorem tendsto_transition_eval_of_tendsto (SA : PointwiseAffineSpace K U VecU A)
    {u : U} {vField : A → U} {p : A}
    (hpt : ∀ w : U, Tendsto (fun τ : K ↦ SA.dissociation (τ • u) w p) (𝓝[≠] 0) (𝓝 0))
    (hv : Tendsto (fun τ : K ↦ vField (SA.step p (τ • u))) (𝓝[≠] 0) (𝓝 (vField p))) :
    Tendsto (fun τ : K ↦ SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
      (𝓝[≠] 0) (𝓝 (vField p)) := by
  have : CompleteSpace U := FiniteDimensional.completeSpace K U
  exact SA.toNormed.tendsto_transition_eval_of_tendsto hpt hv

end PointwiseAffineSpace

end ParallelTransportContinuity

section CoherentReducedProductRule

variable {K U VecU A W : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [NormedAddCommGroup W] [NormedSpace K W]

/-- Predicate asserting that the coherent bilinear pairing
`B (P_τ (vField (p + \overline{τu}))) (P_τ (wField (p + \overline{τu})))` has reduced
derivative `d` along `u` at `p`. -/
def HasReducedVecBilinDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (B : U →L[K] U →L[K] W) (u : U) (vField wField : A → U) (p : A) (d : W) : Prop :=
  Tendsto
    (fun τ : K ↦ τ⁻¹ •
      (B (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
         (SA.transition p (SA.step p (τ • u)) (wField (SA.step p (τ • u)))) -
       B (vField p) (wField p)))
    (𝓝[≠] 0) (𝓝 d)

/-- The coherent reduced derivative $\nabla_u \langle\!\langle \boldsymbol{v}, \boldsymbol{w}
\rangle\!\rangle(p)$ of a continuous bilinear pairing `B : U →L[K] U →L[K] W` (totalized to `0`
when non-differentiable). -/
noncomputable def reducedVecBilinDeriv (SA : PointwiseAffineSpace K U VecU A)
    (B : U →L[K] U →L[K] W) (u : U) (vField wField : A → U) (p : A) : W :=
  deriv
    (fun τ : K ↦
      B (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
        (SA.transition p (SA.step p (τ • u)) (wField (SA.step p (τ • u)))))
    0

theorem hasReducedVecBilinDerivAt_def (SA : PointwiseAffineSpace K U VecU A)
    (B : U →L[K] U →L[K] W) (u : U) (vField wField : A → U) (p : A) (d : W) :
    HasReducedVecBilinDerivAt SA B u vField wField p d ↔
      Tendsto
        (fun τ : K ↦ τ⁻¹ •
          (B (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
             (SA.transition p (SA.step p (τ • u)) (wField (SA.step p (τ • u)))) -
           B (vField p) (wField p)))
        (𝓝[≠] 0) (𝓝 d) := Iff.rfl

theorem reducedVecBilinDeriv_def (SA : PointwiseAffineSpace K U VecU A)
    (B : U →L[K] U →L[K] W) (u : U) (vField wField : A → U) (p : A) :
    reducedVecBilinDeriv SA B u vField wField p =
      deriv
        (fun τ : K ↦
          B (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
            (SA.transition p (SA.step p (τ • u)) (wField (SA.step p (τ • u)))))
        0 := rfl

theorem hasReducedVecBilinDerivAt_iff_hasDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (B : U →L[K] U →L[K] W) (u : U) (vField wField : A → U) (p : A) (d : W) :
    HasReducedVecBilinDerivAt SA B u vField wField p d ↔
      HasDerivAt
        (fun τ : K ↦
          B (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u))))
            (SA.transition p (SA.step p (τ • u)) (wField (SA.step p (τ • u)))))
        d 0 := by
  rw [hasReducedVecBilinDerivAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) d,
    hasDerivAt_sub_const_iff (B (vField p) (wField p))]

theorem HasReducedVecBilinDerivAt.reducedVecBilinDeriv_eq
    {SA : PointwiseAffineSpace K U VecU A} {B : U →L[K] U →L[K] W}
    {u : U} {vField wField : A → U} {p : A} {d : W}
    (h : HasReducedVecBilinDerivAt SA B u vField wField p d) :
    reducedVecBilinDeriv SA B u vField wField p = d :=
  ((hasReducedVecBilinDerivAt_iff_hasDerivAt SA B u vField wField p d).mp h).deriv

/-- Coherent reduced product rule (`HasReducedVecBilinDerivAt`): if `vField` and `wField` have
reduced derivatives `dv` and `dw` at `p` along `u`, then
`HasReducedVecBilinDerivAt SA B u vField wField p (B (vField p) dw + B dv (wField p))`. -/
theorem HasReducedVecBilinDerivAt.product_rule {SA : PointwiseAffineSpace K U VecU A}
    (B : U →L[K] U →L[K] W) {u : U} {vField wField : A → U} {p : A} {dv dw : U}
    (hv : HasReducedVecDerivAt SA u vField p dv)
    (hw : HasReducedVecDerivAt SA u wField p dw) :
    HasReducedVecBilinDerivAt SA B u vField wField p (B (vField p) dw + B dv (wField p)) := by
  rw [hasReducedVecBilinDerivAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) (B (vField p) dw + B dv (wField p))]
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at hv hw
  exact hasDerivAt_bilin_of_sub_const B (by simp) (by simp) hv hw

/-- Value form of the coherent reduced product rule for a continuous bilinear pairing `B`:
$\nabla_u \langle\!\langle \boldsymbol{v}, \boldsymbol{w} \rangle\!\rangle(p) =
\langle\!\langle \boldsymbol{v}(p), \nabla_u \boldsymbol{w}(p) \rangle\!\rangle +
\langle\!\langle \nabla_u \boldsymbol{v}(p), \boldsymbol{w}(p) \rangle\!\rangle$. -/
theorem reducedVecBilinDeriv_product_rule {SA : PointwiseAffineSpace K U VecU A}
    (B : U →L[K] U →L[K] W) {u : U} {vField wField : A → U} {p : A}
    (hv : ∃ dv : U, HasReducedVecDerivAt SA u vField p dv)
    (hw : ∃ dw : U, HasReducedVecDerivAt SA u wField p dw) :
    reducedVecBilinDeriv SA B u vField wField p =
      B (vField p) (reducedVecDeriv SA u wField p) +
        B (reducedVecDeriv SA u vField p) (wField p) := by
  obtain ⟨dv, hdv⟩ := hv
  obtain ⟨dw, hdw⟩ := hw
  rw [hdv.reducedVecDeriv_eq, hdw.reducedVecDeriv_eq,
    (HasReducedVecBilinDerivAt.product_rule B hdv hdw).reducedVecBilinDeriv_eq]

end CoherentReducedProductRule

section PlainProductRules

variable {K U VecU A W : Type*} [NontriviallyNormedField K]
  [AddCommGroup U] [Module K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [NormedAddCommGroup W] [NormedSpace K W]

/-- Product rule (`HasPlainDerivAt`) for the plain derivative of a continuous bilinear pairing
`B : V₁ →L[K] V₂ →L[K] W`. -/
theorem HasPlainDerivAt.bilin {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace K V₁]
    [NormedAddCommGroup V₂] [NormedSpace K V₂] {SA : PointwiseAffineSpace K U VecU A}
    (B : V₁ →L[K] V₂ →L[K] W) {u : U} {v₁ : A → V₁} {v₂ : A → V₂} {p : A} {d₁ : V₁} {d₂ : V₂}
    (h₁ : HasPlainDerivAt SA u v₁ p d₁) (h₂ : HasPlainDerivAt SA u v₂ p d₂) :
    HasPlainDerivAt SA u (fun q ↦ B (v₁ q) (v₂ q)) p (B (v₁ p) d₂ + B d₁ (v₂ p)) := by
  rw [hasPlainDerivAt_iff_hasDerivAt] at h₁ h₂ ⊢
  have hcomp : HasDerivAt (fun τ : K ↦ B (v₁ (SA.step p (τ • u)))) (B d₁) 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 h₁
  simpa only [zero_smul, PointwiseAffineSpace.step_zero, add_comm] using hcomp.clm_apply h₂

/-- Value form of the plain derivative product rule for a continuous bilinear pairing `B`:
$\delta_u \langle\!\langle \boldsymbol{v}, \boldsymbol{w} \rangle\!\rangle(p) =
\langle\!\langle \boldsymbol{v}(p), \delta_u \boldsymbol{w}(p) \rangle\!\rangle +
\langle\!\langle \delta_u \boldsymbol{v}(p), \boldsymbol{w}(p) \rangle\!\rangle$. -/
theorem plainDeriv_bilin {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace K V₁]
    [NormedAddCommGroup V₂] [NormedSpace K V₂] (SA : PointwiseAffineSpace K U VecU A)
    (B : V₁ →L[K] V₂ →L[K] W) {u : U} {v₁ : A → V₁} {v₂ : A → V₂} {p : A}
    (h₁ : ∃ d₁ : V₁, HasPlainDerivAt SA u v₁ p d₁)
    (h₂ : ∃ d₂ : V₂, HasPlainDerivAt SA u v₂ p d₂) :
    plainDeriv SA u (fun q ↦ B (v₁ q) (v₂ q)) p =
      B (v₁ p) (plainDeriv SA u v₂ p) + B (plainDeriv SA u v₁ p) (v₂ p) := by
  obtain ⟨d₁, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂⟩ := h₂
  rw [hd₁.plainDeriv_eq, hd₂.plainDeriv_eq, (hd₁.bilin B hd₂).plainDeriv_eq]

/-- Product rule for the plain derivative of scalar fields `f * g : A → K`. -/
theorem HasPlainDerivAt.mul_field {SA : PointwiseAffineSpace K U VecU A} {u : U}
    {f g : FieldOn A K} {p : A} {df dg : K}
    (hf : HasPlainDerivAt SA u f p df) (hg : HasPlainDerivAt SA u g p dg) :
    HasPlainDerivAt SA u (fun q ↦ f q * g q) p (f p * dg + df * g p) := by
  simpa using hf.bilin (ContinuousLinearMap.mul K K) hg

/-- Value form of the plain derivative product rule for scalar fields `f, g : A → K`. -/
theorem plainDeriv_mul_field (SA : PointwiseAffineSpace K U VecU A) {u : U}
    {f g : FieldOn A K} {p : A}
    (hf : ∃ df : K, HasPlainDerivAt SA u f p df)
    (hg : ∃ dg : K, HasPlainDerivAt SA u g p dg) :
    plainDeriv SA u (fun q ↦ f q * g q) p =
      f p * plainDeriv SA u g p + plainDeriv SA u f p * g p :=
  plainDeriv_bilin SA (ContinuousLinearMap.mul K K) hf hg

/-- Product rule for the plain derivative of a scalar-valued continuous bilinear form
`B : V →L[K] V →L[K] K`. -/
theorem plainDeriv_bilinForm {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
    (SA : PointwiseAffineSpace K U VecU A) (B : V →L[K] V →L[K] K)
    {u : U} {v₁ v₂ : A → V} {p : A}
    (h₁ : ∃ d₁ : V, HasPlainDerivAt SA u v₁ p d₁)
    (h₂ : ∃ d₂ : V, HasPlainDerivAt SA u v₂ p d₂) :
    plainDeriv SA u (fun q ↦ B (v₁ q) (v₂ q)) p =
      B (v₁ p) (plainDeriv SA u v₂ p) + B (plainDeriv SA u v₁ p) (v₂ p) :=
  plainDeriv_bilin SA B h₁ h₂

end PlainProductRules

section AlgebraApplications

open Matrix

/-- The 3D cross product `crossProduct` on `Fin 3 → ℝ`, bundled as a continuous bilinear map. -/
noncomputable def crossProductL : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  linearBilinToContinuous (crossProduct (R := ℝ))

@[simp]
theorem crossProductL_apply (a b : Fin 3 → ℝ) : crossProductL a b = crossProduct a b := rfl

/-- Coherent reduced product rule for the 3D cross product on `Fin 3 → ℝ`. -/
theorem reducedVecDeriv_crossProduct {VecU A : Type*} [AddCommGroup VecU] [Module ℝ VecU]
    [AddTorsor VecU A] (SA : PointwiseAffineSpace ℝ (Fin 3 → ℝ) VecU A)
    {u : Fin 3 → ℝ} {vField wField : A → (Fin 3 → ℝ)} {p : A}
    (hv : ∃ dv : Fin 3 → ℝ, HasReducedVecDerivAt SA u vField p dv)
    (hw : ∃ dw : Fin 3 → ℝ, HasReducedVecDerivAt SA u wField p dw) :
    reducedVecBilinDeriv SA crossProductL u vField wField p =
      crossProduct (vField p) (reducedVecDeriv SA u wField p) +
        crossProduct (reducedVecDeriv SA u vField p) (wField p) := by
  simpa only [crossProductL_apply] using reducedVecBilinDeriv_product_rule crossProductL hv hw

/-- Plain derivative product rule for the projective tensor product
`TauCeti.ProjectiveTensor ℝ V V`. -/
theorem plainDeriv_projectiveTensor {U VecU A V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup VecU] [Module ℝ VecU] [AddTorsor VecU A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (SA : PointwiseAffineSpace ℝ U VecU A)
    {u : U} {vField wField : A → V} {p : A}
    (hv : ∃ dv : V, HasPlainDerivAt SA u vField p dv)
    (hw : ∃ dw : V, HasPlainDerivAt SA u wField p dw) :
    plainDeriv SA u (fun q ↦ TauCeti.ProjectiveTensor.tmulL ℝ V V (vField q) (wField q)) p =
      TauCeti.ProjectiveTensor.tmulL ℝ V V (vField p) (plainDeriv SA u wField p) +
        TauCeti.ProjectiveTensor.tmulL ℝ V V (plainDeriv SA u vField p) (wField p) :=
  plainDeriv_bilin SA (TauCeti.ProjectiveTensor.tmulL ℝ V V) hv hw

/-- The exterior wedge product `(v, w) ↦ ιMulti ℝ 2 ![v, w]` into `⋀[ℝ]^2 V` as a continuous
bilinear map on a finite-dimensional real inner product space `V`. -/
noncomputable def exteriorWedgeL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : V →L[ℝ] V →L[ℝ] ⋀[ℝ]^2 V :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b : V ↦ exteriorPower.ιMulti ℝ 2 ![a, b])
      (fun a₁ a₂ b ↦ by
        have h : (![a₁ + a₂, b] : Fin 2 → V) = Function.update ![a₁, b] 0 (a₁ + a₂) := by
          ext i; fin_cases i <;> rfl
        have h1 : (![a₁, b] : Fin 2 → V) = Function.update ![a₁, b] 0 a₁ := by
          ext i; fin_cases i <;> rfl
        have h2 : (![a₂, b] : Fin 2 → V) = Function.update ![a₁, b] 0 a₂ := by
          ext i; fin_cases i <;> rfl
        rw [h, h1, h2]
        exact (exteriorPower.ιMulti ℝ 2).map_update_add ![a₁, b] 0 a₁ a₂)
      (fun c a b ↦ by
        have h : (![c • a, b] : Fin 2 → V) = Function.update ![a, b] 0 (c • a) := by
          ext i; fin_cases i <;> rfl
        have h1 : (![a, b] : Fin 2 → V) = Function.update ![a, b] 0 a := by
          ext i; fin_cases i <;> rfl
        rw [h, h1]
        exact (exteriorPower.ιMulti ℝ 2).map_update_smul ![a, b] 0 c a)
      (fun a b₁ b₂ ↦ by
        have h : (![a, b₁ + b₂] : Fin 2 → V) = Function.update ![a, b₁] 1 (b₁ + b₂) := by
          ext i; fin_cases i <;> rfl
        have h1 : (![a, b₁] : Fin 2 → V) = Function.update ![a, b₁] 1 b₁ := by
          ext i; fin_cases i <;> rfl
        have h2 : (![a, b₂] : Fin 2 → V) = Function.update ![a, b₁] 1 b₂ := by
          ext i; fin_cases i <;> rfl
        rw [h, h1, h2]
        exact (exteriorPower.ιMulti ℝ 2).map_update_add ![a, b₁] 1 b₁ b₂)
      (fun c a b ↦ by
        have h : (![a, c • b] : Fin 2 → V) = Function.update ![a, b] 1 (c • b) := by
          ext i; fin_cases i <;> rfl
        have h1 : (![a, b] : Fin 2 → V) = Function.update ![a, b] 1 b := by
          ext i; fin_cases i <;> rfl
        rw [h, h1]
        exact (exteriorPower.ιMulti ℝ 2).map_update_smul ![a, b] 1 c b))
    1 fun a b ↦ by
      change ‖exteriorPower.ιMulti ℝ 2 ![a, b]‖ ≤ 1 * ‖a‖ * ‖b‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        ← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self]
      simp only [Matrix.gram, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, real_inner_self_eq_norm_sq]
      rw [real_inner_comm b a]
      nlinarith [sq_nonneg ⟪a, b⟫]

@[simp]
theorem exteriorWedgeL_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (a b : V) :
    exteriorWedgeL V a b = exteriorPower.ιMulti ℝ 2 ![a, b] := rfl

/-- Plain derivative product rule for the exterior wedge product `v ∧ w` into `⋀[ℝ]^2 V`. -/
theorem plainDeriv_exteriorWedge {U VecU A V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup VecU] [Module ℝ VecU] [AddTorsor VecU A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (SA : PointwiseAffineSpace ℝ U VecU A) {u : U} {vField wField : A → V} {p : A}
    (hv : ∃ dv : V, HasPlainDerivAt SA u vField p dv)
    (hw : ∃ dw : V, HasPlainDerivAt SA u wField p dw) :
    plainDeriv SA u (fun q ↦ exteriorPower.ιMulti ℝ 2 ![vField q, wField q]) p =
      exteriorPower.ιMulti ℝ 2 ![vField p, plainDeriv SA u wField p] +
        exteriorPower.ιMulti ℝ 2 ![plainDeriv SA u vField p, wField p] := by
  simpa only [exteriorWedgeL_apply] using plainDeriv_bilin SA (exteriorWedgeL V) hv hw

end AlgebraApplications

/-! ### Section 8.3: Mixed derivatives of disparate vector fields -/

section MixedPointDerivatives

variable {K U VecU A F W : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU A]
  [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup W] [NormedSpace K W]

/-- Predicate asserting that the mixed pairing
`B (φ (p + \overline{τu})) (P_τ (vField (p + \overline{τu})))` has mixed derivative `d`
along `u` at `p`. -/
def HasMixedReducedPlainDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (B : F →L[K] U →L[K] W) (u : U) (φ : A → F) (vField : A → U) (p : A) (d : W) : Prop :=
  Tendsto
    (fun τ : K ↦ τ⁻¹ •
      (B (φ (SA.step p (τ • u)))
         (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u)))) -
       B (φ p) (vField p)))
    (𝓝[≠] 0) (𝓝 d)

/-- The mixed derivative
$\nabla\delta_u \langle\!\langle \varphi, \boldsymbol{v} \rangle\!\rangle(p)$
of a continuous bilinear pairing `B : F →L[K] U →L[K] W` (totalized to `0` when
non-differentiable). -/
noncomputable def mixedReducedPlainDeriv (SA : PointwiseAffineSpace K U VecU A)
    (B : F →L[K] U →L[K] W) (u : U) (φ : A → F) (vField : A → U) (p : A) : W :=
  deriv
    (fun τ : K ↦
      B (φ (SA.step p (τ • u)))
        (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u)))))
    0

theorem hasMixedReducedPlainDerivAt_def (SA : PointwiseAffineSpace K U VecU A)
    (B : F →L[K] U →L[K] W) (u : U) (φ : A → F) (vField : A → U) (p : A) (d : W) :
    HasMixedReducedPlainDerivAt SA B u φ vField p d ↔
      Tendsto
        (fun τ : K ↦ τ⁻¹ •
          (B (φ (SA.step p (τ • u)))
             (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u)))) -
           B (φ p) (vField p)))
        (𝓝[≠] 0) (𝓝 d) := Iff.rfl

theorem mixedReducedPlainDeriv_def (SA : PointwiseAffineSpace K U VecU A)
    (B : F →L[K] U →L[K] W) (u : U) (φ : A → F) (vField : A → U) (p : A) :
    mixedReducedPlainDeriv SA B u φ vField p =
      deriv
        (fun τ : K ↦
          B (φ (SA.step p (τ • u)))
            (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u)))))
        0 := rfl

theorem hasMixedReducedPlainDerivAt_iff_hasDerivAt (SA : PointwiseAffineSpace K U VecU A)
    (B : F →L[K] U →L[K] W) (u : U) (φ : A → F) (vField : A → U) (p : A) (d : W) :
    HasMixedReducedPlainDerivAt SA B u φ vField p d ↔
      HasDerivAt
        (fun τ : K ↦
          B (φ (SA.step p (τ • u)))
            (SA.transition p (SA.step p (τ • u)) (vField (SA.step p (τ • u)))))
        d 0 := by
  rw [hasMixedReducedPlainDerivAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) d,
    hasDerivAt_sub_const_iff (B (φ p) (vField p))]

theorem HasMixedReducedPlainDerivAt.mixedReducedPlainDeriv_eq
    {SA : PointwiseAffineSpace K U VecU A} {B : F →L[K] U →L[K] W}
    {u : U} {φ : A → F} {vField : A → U} {p : A} {d : W}
    (h : HasMixedReducedPlainDerivAt SA B u φ vField p d) :
    mixedReducedPlainDeriv SA B u φ vField p = d :=
  ((hasMixedReducedPlainDerivAt_iff_hasDerivAt SA B u φ vField p d).mp h).deriv

/-- Mixed-derivative product rule (`HasMixedReducedPlainDerivAt`): if `φ` has plain derivative
`dφ` and `vField` has reduced derivative `dv`, then `HasMixedReducedPlainDerivAt SA B u φ vField p
(B (φ p) dv + B dφ (vField p))`. -/
theorem HasMixedReducedPlainDerivAt.product_rule {SA : PointwiseAffineSpace K U VecU A}
    (B : F →L[K] U →L[K] W) {u : U} {φ : A → F} {vField : A → U} {p : A} {dφ : F} {dv : U}
    (hφ : HasPlainDerivAt SA u φ p dφ) (hv : HasReducedVecDerivAt SA u vField p dv) :
    HasMixedReducedPlainDerivAt SA B u φ vField p (B (φ p) dv + B dφ (vField p)) := by
  rw [hasMixedReducedPlainDerivAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) (B (φ p) dv + B dφ (vField p))]
  rw [hasPlainDerivAt_iff_hasDerivAt] at hφ
  rw [hasReducedVecDerivAt_iff_hasDerivAt] at hv
  exact hasDerivAt_bilin_of_sub_const B (by simp) (by simp) (hφ.sub_const (φ p)) hv

/-- Value form of the mixed-derivative product rule for a continuous bilinear pairing `B`:
$\nabla\delta_u \langle\!\langle \varphi, \boldsymbol{v} \rangle\!\rangle(p) =
\langle\!\langle \varphi(p), \nabla_u \boldsymbol{v}(p) \rangle\!\rangle +
\langle\!\langle \delta_u \varphi(p), \boldsymbol{v}(p) \rangle\!\rangle$. -/
theorem mixedReducedPlainDeriv_product_rule {SA : PointwiseAffineSpace K U VecU A}
    (B : F →L[K] U →L[K] W) {u : U} {φ : A → F} {vField : A → U} {p : A}
    (hφ : ∃ dφ : F, HasPlainDerivAt SA u φ p dφ)
    (hv : ∃ dv : U, HasReducedVecDerivAt SA u vField p dv) :
    mixedReducedPlainDeriv SA B u φ vField p =
      B (φ p) (reducedVecDeriv SA u vField p) + B (plainDeriv SA u φ p) (vField p) := by
  obtain ⟨dφ, hdφ⟩ := hφ
  obtain ⟨dv, hdv⟩ := hv
  rw [hdφ.plainDeriv_eq, hdv.reducedVecDeriv_eq,
    (HasMixedReducedPlainDerivAt.product_rule B hdφ hdv).mixedReducedPlainDeriv_eq]

/-- Mixed-derivative covector-pairing rule: for a continuous covector field
`φ : A → StrongDual K U` and vector field `vField : A → U`, the mixed derivative satisfies
$\nabla\delta_u(\varphi(\boldsymbol{v}))(p) =
\varphi(p)(\nabla_u\boldsymbol{v}(p)) + (\delta_u\varphi(p))(\boldsymbol{v}(p))$. -/
theorem mixedReducedPlainDeriv_eval (SA : PointwiseAffineSpace K U VecU A)
    {u : U} {φ : A → StrongDual K U} {vField : A → U} {p : A}
    (hφ : ∃ dφ : StrongDual K U, HasPlainDerivAt SA u φ p dφ)
    (hv : ∃ dv : U, HasReducedVecDerivAt SA u vField p dv) :
    mixedReducedPlainDeriv SA (ContinuousLinearMap.apply K (E' := U) K).flip u φ vField p =
      (φ p) (reducedVecDeriv SA u vField p) + (plainDeriv SA u φ p) (vField p) :=
  mixedReducedPlainDeriv_product_rule (ContinuousLinearMap.apply K (E' := U) K).flip hφ hv

/-- Plain derivative of a covector-vector pairing `p ↦ φ p (vField p)`:
$\delta_u(\varphi(\boldsymbol{v}))(p) =
\varphi(p)(\delta_u\boldsymbol{v}(p)) + (\delta_u\varphi(p))(\boldsymbol{v}(p))$. -/
theorem plainDeriv_eval_bilin (SA : PointwiseAffineSpace K U VecU A)
    {u : U} {φ : A → StrongDual K U} {vField : A → U} {p : A}
    (hφ : ∃ dφ : StrongDual K U, HasPlainDerivAt SA u φ p dφ)
    (hv : ∃ dv : U, HasPlainDerivAt SA u vField p dv) :
    plainDeriv SA u (fun q ↦ φ q (vField q)) p =
      (φ p) (plainDeriv SA u vField p) + (plainDeriv SA u φ p) (vField p) :=
  plainDeriv_bilin SA (ContinuousLinearMap.apply K (E' := U) K).flip hφ hv

/-- Mixed-derivative scalar-field product rule: for `ϕ : A → K` and `vField : A → U`,
`HasMixedReducedPlainDerivAt SA (ContinuousLinearMap.lsmul K K) u ϕ vField p
(ϕ p • dv + dϕ • vField p)`. -/
theorem HasMixedReducedPlainDerivAt.smul_field {SA : PointwiseAffineSpace K U VecU A}
    {u : U} {ϕ : FieldOn A K} {vField : A → U} {p : A} {dϕ : K} {dv : U}
    (hϕ : HasPlainDerivAt SA u ϕ p dϕ) (hv : HasReducedVecDerivAt SA u vField p dv) :
    HasMixedReducedPlainDerivAt SA (ContinuousLinearMap.lsmul K K) u ϕ vField p
      (ϕ p • dv + dϕ • vField p) :=
  HasMixedReducedPlainDerivAt.product_rule (ContinuousLinearMap.lsmul K K) hϕ hv

/-- Reduced Leibniz rule for a scalar multiple of a vector field: because transition maps are
`K`-linear, `SA.transition p (SA.step p (τ • u)) (ϕ (SA.step p (τ • u)) • vField ...)` equals
`ϕ (...) • SA.transition ... (vField ...)`, yielding
$\nabla_u(\phi \boldsymbol{v})(p) = \phi(p) \nabla_u\boldsymbol{v}(p) +
(\delta_u\phi(p))\boldsymbol{v}(p)$. -/
theorem HasReducedVecDerivAt.smul_field {SA : PointwiseAffineSpace K U VecU A}
    {u : U} {ϕ : FieldOn A K} {vField : A → U} {p : A} {dϕ : K} {dv : U}
    (hϕ : HasPlainDerivAt SA u ϕ p dϕ) (hv : HasReducedVecDerivAt SA u vField p dv) :
    HasReducedVecDerivAt SA u (ϕ • vField) p (ϕ p • dv + dϕ • vField p) := by
  have hmix := HasMixedReducedPlainDerivAt.smul_field hϕ hv
  refine hmix.congr' (Eventually.of_forall fun τ ↦ ?_)
  have hsmul : (ϕ • vField) (SA.step p (τ • u)) =
      ϕ (SA.step p (τ • u)) • vField (SA.step p (τ • u)) := rfl
  have hsmul0 : (ϕ • vField) p = ϕ p • vField p := rfl
  simp only [reducedVecDiff_def, hsmul, hsmul0, map_smul, ContinuousLinearMap.lsmul_apply]

/-- Value form of the reduced Leibniz rule showing both equalities
$\nabla\delta_u(\phi\boldsymbol{v})(p) = \nabla_u(\phi\boldsymbol{v})(p) =
\phi(p)\nabla_u\boldsymbol{v}(p) + (\delta_u\phi(p))\boldsymbol{v}(p)$. -/
theorem reducedVecDeriv_smul_field {SA : PointwiseAffineSpace K U VecU A}
    {u : U} {ϕ : FieldOn A K} {vField : A → U} {p : A}
    (hϕ : ∃ dϕ : K, HasPlainDerivAt SA u ϕ p dϕ)
    (hv : ∃ dv : U, HasReducedVecDerivAt SA u vField p dv) :
    mixedReducedPlainDeriv SA (ContinuousLinearMap.lsmul K K) u ϕ vField p =
      reducedVecDeriv SA u (ϕ • vField) p ∧
    reducedVecDeriv SA u (ϕ • vField) p =
      ϕ p • reducedVecDeriv SA u vField p + plainDeriv SA u ϕ p • vField p := by
  obtain ⟨dϕ, hdϕ⟩ := hϕ
  obtain ⟨dv, hdv⟩ := hv
  have hm := (HasMixedReducedPlainDerivAt.smul_field hdϕ hdv).mixedReducedPlainDeriv_eq
  have hr := (hdv.smul_field hdϕ).reducedVecDeriv_eq
  rw [hdϕ.plainDeriv_eq, hdv.reducedVecDeriv_eq]
  exact ⟨hm.trans hr.symm, hr⟩

end MixedPointDerivatives

section MixedOnVecDerivatives

variable {K U VecU F W : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup U] [NormedSpace K U] [AddCommGroup VecU] [Module K VecU] [AddTorsor VecU U]
  [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup W] [NormedSpace K W]

/-- Predicate asserting that the mixed on-vector pairing
`B (φ (x + τu)) (x⁻¹ ∘ (x + \overline{τu}) (vField (x + τu)))` has mixed derivative `d`
along `u` at `x`. -/
def HasMixedReducedPlainOnVecDerivAt (SA : PointwiseAffineSpace K U VecU U)
    (B : F →L[K] U →L[K] W) (u : U) (φ : U → F) (vField : U → U) (x : U) (d : W) : Prop :=
  Tendsto
    (fun τ : K ↦ τ⁻¹ •
      (B (φ (x + τ • u)) (SA.transition x (SA.step x (τ • u)) (vField (x + τ • u))) -
       B (φ x) (vField x)))
    (𝓝[≠] 0) (𝓝 d)

/-- The mixed on-vector derivative $\triangledown\partial_u \langle\!\langle \varphi, \boldsymbol{v}
\rangle\!\rangle(x)$ (totalized to `0` when non-differentiable). -/
noncomputable def mixedReducedPlainOnVecDeriv (SA : PointwiseAffineSpace K U VecU U)
    (B : F →L[K] U →L[K] W) (u : U) (φ : U → F) (vField : U → U) (x : U) : W :=
  deriv
    (fun τ : K ↦
      B (φ (x + τ • u)) (SA.transition x (SA.step x (τ • u)) (vField (x + τ • u))))
    0

theorem hasMixedReducedPlainOnVecDerivAt_def (SA : PointwiseAffineSpace K U VecU U)
    (B : F →L[K] U →L[K] W) (u : U) (φ : U → F) (vField : U → U) (x : U) (d : W) :
    HasMixedReducedPlainOnVecDerivAt SA B u φ vField x d ↔
      Tendsto
        (fun τ : K ↦ τ⁻¹ •
          (B (φ (x + τ • u)) (SA.transition x (SA.step x (τ • u)) (vField (x + τ • u))) -
           B (φ x) (vField x)))
        (𝓝[≠] 0) (𝓝 d) := Iff.rfl

theorem mixedReducedPlainOnVecDeriv_def (SA : PointwiseAffineSpace K U VecU U)
    (B : F →L[K] U →L[K] W) (u : U) (φ : U → F) (vField : U → U) (x : U) :
    mixedReducedPlainOnVecDeriv SA B u φ vField x =
      deriv
        (fun τ : K ↦
          B (φ (x + τ • u)) (SA.transition x (SA.step x (τ • u)) (vField (x + τ • u))))
        0 := rfl

theorem hasMixedReducedPlainOnVecDerivAt_iff_hasDerivAt (SA : PointwiseAffineSpace K U VecU U)
    (B : F →L[K] U →L[K] W) (u : U) (φ : U → F) (vField : U → U) (x : U) (d : W) :
    HasMixedReducedPlainOnVecDerivAt SA B u φ vField x d ↔
      HasDerivAt
        (fun τ : K ↦
          B (φ (x + τ • u)) (SA.transition x (SA.step x (τ • u)) (vField (x + τ • u))))
        d 0 := by
  rw [hasMixedReducedPlainOnVecDerivAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) d,
    hasDerivAt_sub_const_iff (B (φ x) (vField x))]

theorem HasMixedReducedPlainOnVecDerivAt.mixedReducedPlainOnVecDeriv_eq
    {SA : PointwiseAffineSpace K U VecU U} {B : F →L[K] U →L[K] W}
    {u : U} {φ : U → F} {vField : U → U} {x : U} {d : W}
    (h : HasMixedReducedPlainOnVecDerivAt SA B u φ vField x d) :
    mixedReducedPlainOnVecDeriv SA B u φ vField x = d :=
  ((hasMixedReducedPlainOnVecDerivAt_iff_hasDerivAt SA B u φ vField x d).mp h).deriv

/-- Mixed on-vector product rule (`HasMixedReducedPlainOnVecDerivAt`): if `φ` has plain derivative
`dφ` on `U` and `vField` has reduced on-vector derivative `dv`, then
`HasMixedReducedPlainOnVecDerivAt SA B u φ vField x (B (φ x) dv + B dφ (vField x))`. -/
theorem HasMixedReducedPlainOnVecDerivAt.product_rule {SA : PointwiseAffineSpace K U VecU U}
    (B : F →L[K] U →L[K] W) {u : U} {φ : U → F} {vField : U → U} {x : U} {dφ : F} {dv : U}
    (hφ : HasPlainOnVecDerivAt K u φ x dφ) (hv : HasReducedOnVecDerivAt SA u vField x dv) :
    HasMixedReducedPlainOnVecDerivAt SA B u φ vField x (B (φ x) dv + B dφ (vField x)) := by
  rw [hasMixedReducedPlainOnVecDerivAt_def,
    tendsto_inv_smul_sub_iff_hasDerivAt _ (by simp) (B (φ x) dv + B dφ (vField x))]
  rw [hasPlainOnVecDerivAt_iff_hasDerivAt] at hφ
  rw [hasReducedOnVecDerivAt_iff_hasDerivAt] at hv
  exact hasDerivAt_bilin_of_sub_const B (by simp) (by simp) (hφ.sub_const (φ x)) hv

/-- Value form of the mixed on-vector product rule `\triangledown\partial_u`. -/
theorem mixedReducedPlainOnVecDeriv_product_rule {SA : PointwiseAffineSpace K U VecU U}
    (B : F →L[K] U →L[K] W) {u : U} {φ : U → F} {vField : U → U} {x : U}
    (hφ : ∃ dφ : F, HasPlainOnVecDerivAt K u φ x dφ)
    (hv : ∃ dv : U, HasReducedOnVecDerivAt SA u vField x dv) :
    mixedReducedPlainOnVecDeriv SA B u φ vField x =
      B (φ x) (reducedOnVecDeriv SA u vField x) + B (plainOnVecDeriv K u φ x) (vField x) := by
  obtain ⟨dφ, hdφ⟩ := hφ
  obtain ⟨dv, hdv⟩ := hv
  rw [hdφ.plainOnVecDeriv_eq, hdv.reducedOnVecDeriv_eq,
    (HasMixedReducedPlainOnVecDerivAt.product_rule B hdφ hdv).mixedReducedPlainOnVecDeriv_eq]

/-- Mixed on-vector covector-pairing rule:
$\triangledown\partial_u(\varphi(\boldsymbol{v}))(x) =
\varphi(x)(\triangledown_u\boldsymbol{v}(x)) + (\partial_u\varphi(x))(\boldsymbol{v}(x))$. -/
theorem mixedReducedPlainOnVecDeriv_eval (SA : PointwiseAffineSpace K U VecU U)
    {u : U} {φ : U → StrongDual K U} {vField : U → U} {x : U}
    (hφ : ∃ dφ : StrongDual K U, HasPlainOnVecDerivAt K u φ x dφ)
    (hv : ∃ dv : U, HasReducedOnVecDerivAt SA u vField x dv) :
    mixedReducedPlainOnVecDeriv SA (ContinuousLinearMap.apply K (E' := U) K).flip u φ vField x =
      (φ x) (reducedOnVecDeriv SA u vField x) + (plainOnVecDeriv K u φ x) (vField x) :=
  mixedReducedPlainOnVecDeriv_product_rule (ContinuousLinearMap.apply K (E' := U) K).flip hφ hv

/-- On-vector plain derivative of a covector-vector pairing `x ↦ φ x (vField x)`:
$\partial_u(\varphi(\boldsymbol{v}))(x) =
\varphi(x)(\partial_u\boldsymbol{v}(x)) + (\partial_u\varphi(x))(\boldsymbol{v}(x))$. -/
theorem plainOnVecDeriv_eval_bilin {u : U} {φ : U → StrongDual K U} {vField : U → U} {x : U}
    (hφ : ∃ dφ : StrongDual K U, HasPlainOnVecDerivAt K u φ x dφ)
    (hv : ∃ dv : U, HasPlainOnVecDerivAt K u vField x dv) :
    plainOnVecDeriv K u (fun y ↦ φ y (vField y)) x =
      (φ x) (plainOnVecDeriv K u vField x) + (plainOnVecDeriv K u φ x) (vField x) := by
  have h := plainDeriv_bilin (PointwiseAffineSpace.canonical K U)
    (ContinuousLinearMap.apply K (E' := U) K).flip
    (by simpa [hasPlainDerivAt_canonical_iff] using hφ)
    (by simpa [hasPlainDerivAt_canonical_iff] using hv)
  simpa only [plainDeriv_canonical_eq, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply] using h

/-- Reduced on-vector Leibniz rule for a scalar multiple of a vector field:
$\triangledown_u(\phi\boldsymbol{v})(x) = \phi(x)\triangledown_u\boldsymbol{v}(x) +
(\partial_u\phi(x))\boldsymbol{v}(x)$. -/
theorem HasReducedOnVecDerivAt.smul_field {SA : PointwiseAffineSpace K U VecU U}
    {u : U} {ϕ : FieldOn U K} {vField : U → U} {x : U} {dϕ : K} {dv : U}
    (hϕ : HasPlainOnVecDerivAt K u ϕ x dϕ) (hv : HasReducedOnVecDerivAt SA u vField x dv) :
    HasReducedOnVecDerivAt SA u (ϕ • vField) x (ϕ x • dv + dϕ • vField x) := by
  have hmix := HasMixedReducedPlainOnVecDerivAt.product_rule
    (ContinuousLinearMap.lsmul K K) hϕ hv
  refine hmix.congr' (Eventually.of_forall fun τ ↦ ?_)
  have hsmul : (ϕ • vField) (x + τ • u) = ϕ (x + τ • u) • vField (x + τ • u) := rfl
  have hsmul0 : (ϕ • vField) x = ϕ x • vField x := rfl
  simp only [onVecReducedDiff_def, hsmul, hsmul0, map_smul, ContinuousLinearMap.lsmul_apply]

/-- Value form of the reduced on-vector Leibniz rule showing both equalities
$\triangledown\partial_u(\phi\boldsymbol{v})(x) = \triangledown_u(\phi\boldsymbol{v})(x) =
\phi(x)\triangledown_u\boldsymbol{v}(x) + (\partial_u\phi(x))\boldsymbol{v}(x)$. -/
theorem reducedOnVecDeriv_smul_field {SA : PointwiseAffineSpace K U VecU U}
    {u : U} {ϕ : FieldOn U K} {vField : U → U} {x : U}
    (hϕ : ∃ dϕ : K, HasPlainOnVecDerivAt K u ϕ x dϕ)
    (hv : ∃ dv : U, HasReducedOnVecDerivAt SA u vField x dv) :
    mixedReducedPlainOnVecDeriv SA (ContinuousLinearMap.lsmul K K) u ϕ vField x =
      reducedOnVecDeriv SA u (ϕ • vField) x ∧
    reducedOnVecDeriv SA u (ϕ • vField) x =
      ϕ x • reducedOnVecDeriv SA u vField x + plainOnVecDeriv K u ϕ x • vField x := by
  obtain ⟨dϕ, hdϕ⟩ := hϕ
  obtain ⟨dv, hdv⟩ := hv
  have hm := (HasMixedReducedPlainOnVecDerivAt.product_rule
    (ContinuousLinearMap.lsmul K K) hdϕ hdv).mixedReducedPlainOnVecDeriv_eq
  have hr := (hdv.smul_field hdϕ).reducedOnVecDeriv_eq
  rw [hdϕ.plainOnVecDeriv_eq, hdv.reducedOnVecDeriv_eq]
  exact ⟨hm.trans hr.symm, hr⟩

end MixedOnVecDerivatives

end Papers.arxiv_2509_06748.Affine.Pointwise

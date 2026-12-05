module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, Ilya I. Zavolokin,
   "On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle",
   arXiv:2512.24283, https://arxiv.org/abs/2512.24283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Papers.arxiv_2512_24283.RealPicardBase

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Base Holomorphic Curve Space and Integral Operator for Complex Time

Formalization of Section 4.1 of A. I. Bufetov and I. I. Zavolokin,
*On the Picard-Lindelöf Argument and the Banach-Caccioppoli Contraction Mapping Principle*
(`arXiv:2512.24283`, `Picard-301225.tex`, lines 346–378), over a
general complex Banach space `E`:

1. **Complex space-time parallelepiped and holomorphic vector field hypotheses**:
   `complexSpaceTimeBox` and `ComplexPicardHyp`.
2. **Base holomorphic curve space `H_0`**: `ComplexPicardBase` of continuous functions
   `z : Metric.closedBall t₀ α → E` holomorphic on `Metric.ball t₀ α` with `z t₀ = z₀` and
   `‖z t - z₀‖ ≤ b`, equipped with its uniform `MetricSpace` and `CompleteSpace` instances (via
   Weierstrass's locally uniform limit theorem `TendstoLocallyUniformlyOn.differentiableOn`) and
   interior strict-ball confinement `ComplexPicardBase.mem_ball_of_mem_ball`.
3. **Complex Picard integral operator `P : H_0 → H_0`**: `complexPicardOp` defined along
   straight-line segments `u ↦ t₀ + u • (t - t₀)`, complex differentiability and Cauchy ODE
   derivative identity `hasDerivAt_complexPicardOp`, ball confinement
   `norm_complexPicardOp_sub_z₀_le`, and uniform Lipschitz bound `dist_complexPicardOp_le`.

## Main declarations

- `Papers.«arxiv-2512.24283».complexSpaceTimeBox`
- `Papers.«arxiv-2512.24283».ComplexPicardHyp`
- `Papers.«arxiv-2512.24283».ComplexPicardHyp.of_nhd`
- `Papers.«arxiv-2512.24283».ComplexPicardBase`
- `Papers.«arxiv-2512.24283».ComplexPicardBase.mem_ball_of_mem_ball`
- `Papers.«arxiv-2512.24283».norm_sub_t₀_le_radius`
- `Papers.«arxiv-2512.24283».complexBallProj`
- `Papers.«arxiv-2512.24283».complexPicardOp`
- `Papers.«arxiv-2512.24283».complexPicardOp_apply`
- `Papers.«arxiv-2512.24283».norm_complexPicardOp_sub_z₀_le`
- `Papers.«arxiv-2512.24283».hasDerivAt_complexPicardOp`
- `Papers.«arxiv-2512.24283».dist_complexPicardOp_le`

## Source correspondence

- `Picard-301225.tex`, Section 4.1 (`\label{PL_complex}` setup,
  lines 346–378): `complexSpaceTimeBox`, `ComplexPicardHyp`, `ComplexPicardBase`,
  `complexPicardOp`, `complexPicardOp_apply`, `norm_complexPicardOp_sub_z₀_le`,
  `hasDerivAt_complexPicardOp`, `dist_complexPicardOp_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24283

open Filter Topology

section ComplexBoxAndHyp

/-- The closed complex space-time parallelepiped
`Metric.closedBall t₀ a ×ˢ Metric.closedBall z₀ b`. -/
noncomputable def complexSpaceTimeBox {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℂ) (z₀ : E) (a b : ℝ) : Set (ℂ × E) :=
  Metric.closedBall t₀ a ×ˢ Metric.closedBall z₀ b

@[simp]
theorem complexSpaceTimeBox_def {E : Type*} [NormedAddCommGroup E]
    (t₀ : ℂ) (z₀ : E) (a b : ℝ) :
    complexSpaceTimeBox t₀ z₀ a b = Metric.closedBall t₀ a ×ˢ Metric.closedBall z₀ b :=
  rfl

/-- Hypotheses for the complex Banach-space Picard-Lindelöf setup on
`complexSpaceTimeBox t₀ z₀ a b`: positivity of `a, b, M`, nonnegativity of `L`, joint continuity
of `F` on the closed parallelepiped, complex differentiability on
`Metric.ball t₀ a ×ˢ Metric.ball z₀ b`, spatial `L`-Lipschitz continuity in `z`, and uniform norm
bound `‖F t z‖ ≤ M`. -/
structure ComplexPicardHyp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E → E) (t₀ : ℂ) (z₀ : E) (a b L M : ℝ) : Prop where
  /-- Positive time disc radius `a`. -/
  a_pos : 0 < a
  /-- Positive spatial ball radius `b`. -/
  b_pos : 0 < b
  /-- Nonnegative spatial Lipschitz constant `L`. -/
  L_nonneg : 0 ≤ L
  /-- Positive uniform norm bound `M`. -/
  M_pos : 0 < M
  /-- Joint continuity of `(t, z) ↦ F t z` on `complexSpaceTimeBox t₀ z₀ a b`. -/
  continuousOn : ContinuousOn (Function.uncurry F) (complexSpaceTimeBox t₀ z₀ a b)
  /-- Holomorphicity of `(t, z) ↦ F t z` on `Metric.ball t₀ a ×ˢ Metric.ball z₀ b`. -/
  differentiableOn :
    DifferentiableOn ℂ (Function.uncurry F) (Metric.ball t₀ a ×ˢ Metric.ball z₀ b)
  /-- Spatial `L`-Lipschitz continuity in the second argument on `complexSpaceTimeBox t₀ z₀ a b`. -/
  lipschitzOn :
    ∀ t ∈ Metric.closedBall t₀ a,
      ∀ z₁ ∈ Metric.closedBall z₀ b, ∀ z₂ ∈ Metric.closedBall z₀ b,
        ‖F t z₁ - F t z₂‖ ≤ L * ‖z₁ - z₂‖
  /-- Uniform norm bound `‖F t z‖ ≤ M` on `complexSpaceTimeBox t₀ z₀ a b`. -/
  norm_le :
    ∀ t ∈ Metric.closedBall t₀ a, ∀ z ∈ Metric.closedBall z₀ b, ‖F t z‖ ≤ M

/-- Convenience constructor for `ComplexPicardHyp` from holomorphicity on `Metric.ball t₀ a ×ˢ W`
for an open neighborhood `W` of `Metric.closedBall z₀ b`. -/
theorem ComplexPicardHyp.of_nhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (a_pos : 0 < a) (b_pos : 0 < b) (L_nonneg : 0 ≤ L) (M_pos : 0 < M)
    (continuousOn : ContinuousOn (Function.uncurry F) (complexSpaceTimeBox t₀ z₀ a b))
    (differentiableOn : ∃ W : Set E, IsOpen W ∧ Metric.closedBall z₀ b ⊆ W ∧
      DifferentiableOn ℂ (Function.uncurry F) (Metric.ball t₀ a ×ˢ W))
    (lipschitzOn : ∀ t ∈ Metric.closedBall t₀ a,
      ∀ z₁ ∈ Metric.closedBall z₀ b, ∀ z₂ ∈ Metric.closedBall z₀ b,
        ‖F t z₁ - F t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (norm_le : ∀ t ∈ Metric.closedBall t₀ a, ∀ z ∈ Metric.closedBall z₀ b, ‖F t z‖ ≤ M) :
    ComplexPicardHyp F t₀ z₀ a b L M :=
  let ⟨_, _, hW, hdiff⟩ := differentiableOn
  ⟨a_pos, b_pos, L_nonneg, M_pos, continuousOn,
    hdiff.mono (Set.prod_mono_right (Metric.ball_subset_closedBall.trans hW)), lipschitzOn, norm_le⟩

/-- Positivity of `picardRadius a b M` under `ComplexPicardHyp`. -/
theorem ComplexPicardHyp.picardRadius_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) : 0 < picardRadius a b M :=
  Papers.arxiv_2512_24283.picardRadius_pos hF.a_pos hF.b_pos hF.M_pos

end ComplexBoxAndHyp

section ComplexBaseSpace

/-- Ambient extension of a map `g : Metric.closedBall t₀ α → E` to `ℂ → E` by `0` outside the
closed disc. -/
noncomputable def extendClosedBall {E : Type*} [Zero E] {t₀ : ℂ} {α : ℝ}
    (g : Metric.closedBall t₀ α → E) : ℂ → E :=
  Function.extend Subtype.val g 0

/-- On `Metric.closedBall t₀ α`, `extendClosedBall g t.1 = g t`. -/
@[simp]
theorem extendClosedBall_coe {E : Type*} [Zero E] {t₀ : ℂ} {α : ℝ}
    (g : Metric.closedBall t₀ α → E) (t : Metric.closedBall t₀ α) :
    extendClosedBall g t.1 = g t :=
  Subtype.val_injective.extend_apply g 0 t

/-- The base holomorphic curve space `H_0` of continuous maps
`z : Metric.closedBall t₀ α → E` (`α = picardRadius a b M`) that are holomorphic on
`Metric.ball t₀ α`, satisfy `z t₀ = z₀`, and map into `Metric.closedBall z₀ b`. -/
@[ext]
structure ComplexPicardBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) where
  /-- Underlying continuous curve on `Metric.closedBall t₀ (picardRadius a b M)`. -/
  toFun : C(Metric.closedBall t₀ (picardRadius a b M), E)
  /-- Initial condition `z t = z₀` whenever `t.1 = t₀`. -/
  at_t₀ : ∀ t : Metric.closedBall t₀ (picardRadius a b M), t.1 = t₀ → toFun t = z₀
  /-- Confinement `‖z t - z₀‖ ≤ b` across the closed disc. -/
  mem_closedBall : ∀ t : Metric.closedBall t₀ (picardRadius a b M), ‖toFun t - z₀‖ ≤ b
  /-- Holomorphicity on the open disc `Metric.ball t₀ (picardRadius a b M)`. -/
  differentiableOn :
    DifferentiableOn ℂ (extendClosedBall toFun) (Metric.ball t₀ (picardRadius a b M))

/-- Coercion of `ComplexPicardBase t₀ z₀ a b M` to an underlying function on
`Metric.closedBall t₀ (picardRadius a b M)`. -/
instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) :
    CoeFun (ComplexPicardBase t₀ z₀ a b M)
      (fun _ ↦ Metric.closedBall t₀ (picardRadius a b M) → E) where
  coe z := z.toFun

/-- Pointwise extensionality for `ComplexPicardBase`. -/
@[ext]
theorem ComplexPicardBase.ext_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} {z w : ComplexPicardBase t₀ z₀ a b M}
    (h : ∀ t, z t = w t) : z = w :=
  ComplexPicardBase.ext (DFunLike.ext z.toFun w.toFun h)

/-- Constant curve `t ↦ z₀` in `ComplexPicardBase t₀ z₀ a b M` when `0 ≤ b`. -/
noncomputable def ComplexPicardBase.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} (hb : 0 ≤ b) : ComplexPicardBase t₀ z₀ a b M where
  toFun := ContinuousMap.const _ z₀
  at_t₀ _ _ := rfl
  mem_closedBall _ := by
    rw [ContinuousMap.const_apply, sub_self, norm_zero]
    exact hb
  differentiableOn := by
    refine (differentiableOn_const z₀).congr fun t ht ↦ ?_
    have ht_cl : t ∈ Metric.closedBall t₀ (picardRadius a b M) := Metric.ball_subset_closedBall ht
    exact extendClosedBall_coe (ContinuousMap.const _ z₀) ⟨t, ht_cl⟩

@[simp]
theorem ComplexPicardBase.const_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} (hb : 0 ≤ b)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ComplexPicardBase.const (t₀ := t₀) (z₀ := z₀) (a := a) (b := b) (M := M) hb t = z₀ :=
  rfl

/-- Injectivity of the forgetful map `ComplexPicardBase.toFun`. -/
theorem ComplexPicardBase.toFun_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) :
    Function.Injective (@ComplexPicardBase.toFun E _ _ t₀ z₀ a b M) :=
  fun _ _ h ↦ ComplexPicardBase.ext h

/-- Uniform `MetricSpace` structure on `ComplexPicardBase t₀ z₀ a b M` induced from
`C(Metric.closedBall t₀ (picardRadius a b M), E)`. -/
noncomputable instance instMetricSpaceComplexPicardBase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) :
    MetricSpace (ComplexPicardBase t₀ z₀ a b M) :=
  MetricSpace.induced ComplexPicardBase.toFun
    (ComplexPicardBase.toFun_injective t₀ z₀ a b M) inferInstance

private lemma dist_complexPicardBase_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} (z w : ComplexPicardBase t₀ z₀ a b M) :
    dist z w = dist z.toFun w.toFun := rfl

private lemma isClosed_range_complexPicardBase_toFun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) :
    IsClosed (Set.range (@ComplexPicardBase.toFun E _ _ t₀ z₀ a b M)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  choose z hz using hu
  have hlim_z : Filter.Tendsto (fun n ↦ (z n).toFun) Filter.atTop (nhds g) := by
    simpa [hz] using hlim
  have hpt : ∀ t : Metric.closedBall t₀ (picardRadius a b M),
      Filter.Tendsto (fun n ↦ (z n).toFun t) Filter.atTop (nhds (g t)) := fun t ↦
    ((continuous_eval_const t).tendsto g).comp hlim_z
  have hat : ∀ t : Metric.closedBall t₀ (picardRadius a b M), t.1 = t₀ → g t = z₀ := by
    intro t ht
    have hconst : (fun n ↦ (z n).toFun t) = fun _ ↦ z₀ := funext fun n ↦ (z n).at_t₀ t ht
    have hpt_t := hpt t
    rw [hconst] at hpt_t
    exact tendsto_nhds_unique hpt_t tendsto_const_nhds
  have hball : ∀ t : Metric.closedBall t₀ (picardRadius a b M), ‖g t - z₀‖ ≤ b := by
    intro t
    exact le_of_tendsto_of_tendsto'
      ((continuous_norm.comp (continuous_sub_right z₀)).continuousAt.tendsto.comp (hpt t))
      tendsto_const_nhds fun n ↦ (z n).mem_closedBall t
  have hunif : TendstoUniformlyOn (fun n ↦ extendClosedBall (z n).toFun)
      (extendClosedBall g) Filter.atTop (Metric.ball t₀ (picardRadius a b M)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_z ε hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    have ht_cl : t ∈ Metric.closedBall t₀ (picardRadius a b M) := Metric.ball_subset_closedBall ht
    rw [extendClosedBall_coe g ⟨t, ht_cl⟩, extendClosedBall_coe (z n).toFun ⟨t, ht_cl⟩]
    exact (ContinuousMap.dist_apply_le_dist (f := g) (g := (z n).toFun) ⟨t, ht_cl⟩).trans_lt
      (by rw [dist_comm]; exact hN n hn)
  have hdiff : DifferentiableOn ℂ (extendClosedBall g) (Metric.ball t₀ (picardRadius a b M)) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun n ↦ (z n).differentiableOn) Metric.isOpen_ball
  exact ⟨⟨g, hat, hball, hdiff⟩, rfl⟩

/-- Completeness of `ComplexPicardBase t₀ z₀ a b M` as a closed subspace of
`C(Metric.closedBall t₀ (picardRadius a b M), E)` via Weierstrass's locally uniform limit
theorem (Section 4.2, line 377). -/
instance instCompleteSpaceComplexPicardBase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (t₀ : ℂ) (z₀ : E) (a b M : ℝ) :
    CompleteSpace (ComplexPicardBase t₀ z₀ a b M) := by
  have : CompleteSpace (Set.range (@ComplexPicardBase.toFun E _ _ t₀ z₀ a b M)) :=
    (isClosed_range_complexPicardBase_toFun t₀ z₀ a b M).completeSpace_coe
  let e : ComplexPicardBase t₀ z₀ a b M ≃ᵢ
      Set.range (@ComplexPicardBase.toFun E _ _ t₀ z₀ a b M) :=
    { toEquiv := Equiv.ofInjective ComplexPicardBase.toFun
        (ComplexPicardBase.toFun_injective t₀ z₀ a b M)
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact e.completeSpace_iff.mpr inferInstance

/-- Pointwise norm difference is bounded by the uniform distance on `ComplexPicardBase`. -/
theorem ComplexPicardBase.norm_sub_le_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} (z w : ComplexPicardBase t₀ z₀ a b M)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖z t - w t‖ ≤ dist z w := by
  rw [dist_complexPicardBase_eq, ← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (f := z.toFun) (g := w.toFun) t

/-- Uniform distance bound on `ComplexPicardBase` from a pointwise bound `c ≥ 0`. -/
theorem ComplexPicardBase.dist_le_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t₀ : ℂ} {z₀ : E} {a b M : ℝ} {z w : ComplexPicardBase t₀ z₀ a b M} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, ‖z t - w t‖ ≤ c) : dist z w ≤ c := by
  rw [dist_complexPicardBase_eq]
  exact (ContinuousMap.dist_le (f := z.toFun) (g := w.toFun) hc).mpr fun t ↦
    (dist_eq_norm _ _).trans_le (h t)

/-- By Hahn–Banach and the scalar Maximum Modulus Principle on `Metric.ball t₀ α`, every
`z : ComplexPicardBase t₀ z₀ a b M` with `0 < α` and `0 < b` maps the open disc
`Metric.ball t₀ α` strictly inside the open ball `Metric.ball z₀ b`. -/
theorem ComplexPicardBase.mem_ball_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {t₀ : ℂ} {z₀ : E} {a b M : ℝ}
    (hα : 0 < picardRadius a b M) (hb : 0 < b)
    (z : ComplexPicardBase t₀ z₀ a b M) {t : ℂ}
    (ht : t ∈ Metric.ball t₀ (picardRadius a b M)) :
    z ⟨t, Metric.ball_subset_closedBall ht⟩ ∈ Metric.ball z₀ b := by
  let t_cl : Metric.closedBall t₀ (picardRadius a b M) := ⟨t, Metric.ball_subset_closedBall ht⟩
  by_contra hlt
  have hnorm_eq : ‖z t_cl - z₀‖ = b :=
    le_antisymm (z.mem_closedBall t_cl) (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℂ (z t_cl - z₀) (hnorm_eq.symm ▸ hb.ne')
  let φ : ℂ → ℂ := fun w ↦ g (extendClosedBall z.toFun w - z₀)
  have hφ_t : φ t = (b : ℂ) := by
    change g (extendClosedBall z.toFun t - z₀) = (b : ℂ)
    rw [extendClosedBall_coe z.toFun t_cl, hg_val, hnorm_eq]
    rfl
  have hφ_max : IsMaxOn (norm ∘ φ) (Metric.ball t₀ (picardRadius a b M)) t := by
    intro w hw
    let w_cl : Metric.closedBall t₀ (picardRadius a b M) := ⟨w, Metric.ball_subset_closedBall hw⟩
    change ‖g (extendClosedBall z.toFun w - z₀)‖ ≤ ‖φ t‖
    rw [hφ_t, Complex.norm_real, Real.norm_of_nonneg hb.le, extendClosedBall_coe z.toFun w_cl]
    exact (g.le_opNorm _).trans (by rw [hg_norm, one_mul]; exact z.mem_closedBall w_cl)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball t₀ (picardRadius a b M)).isPreconnected Metric.isOpen_ball
    (g.differentiable.comp_differentiableOn (z.differentiableOn.sub_const z₀)) ht hφ_max
  have ht₀ : t₀ ∈ Metric.ball t₀ (picardRadius a b M) := Metric.mem_ball_self hα
  have hφ_t₀ : φ t₀ = 0 := by
    change g (extendClosedBall z.toFun t₀ - z₀) = 0
    rw [extendClosedBall_coe z.toFun ⟨t₀, Metric.ball_subset_closedBall ht₀⟩,
      z.at_t₀ ⟨t₀, Metric.ball_subset_closedBall ht₀⟩ rfl, sub_self, map_zero]
  exact hb.ne' (Complex.ofReal_eq_zero.mp (hφ_t.symm.trans ((heq ht₀).symm.trans hφ_t₀)))

end ComplexBaseSpace

section ComplexProjectionAndOperator

/-- Continuous radial retraction `ℂ → Metric.closedBall t₀ α` for `0 < α`. -/
noncomputable def complexBallProj (t₀ : ℂ) (α : ℝ) (hα : 0 < α) (s : ℂ) :
    Metric.closedBall t₀ α :=
  if h : ‖s - t₀‖ ≤ α then
    ⟨s, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using h)⟩
  else
    ⟨t₀ + ((α / ‖s - t₀‖ : ℝ) : ℂ) • (s - t₀), by
      have hr : 0 < ‖s - t₀‖ := hα.trans (not_le.mp h)
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hα hr),
        div_mul_cancel₀ α hr.ne']⟩

/-- Continuity of the radial disc retraction `complexBallProj t₀ α hα`. -/
theorem continuous_complexBallProj (t₀ : ℂ) (α : ℝ) (hα : 0 < α) :
    Continuous (complexBallProj t₀ α hα) := by
  have hval : (fun s : ℂ ↦ (complexBallProj t₀ α hα s).1) =
      fun s : ℂ ↦ if ‖s - t₀‖ ≤ α then s else t₀ + ((α / ‖s - t₀‖ : ℝ) : ℂ) • (s - t₀) := by
    ext s
    dsimp [complexBallProj]
    split_ifs <;> rfl
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun s : ℂ ↦ (complexBallProj t₀ α hα s).1)
  rw [hval]
  have hnorm_cont : Continuous (fun s : ℂ ↦ ‖s - t₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  refine continuousOn_univ.mp (ContinuousOn.if (fun s hs ↦ ?_) continuous_id.continuousOn ?_)
  · have hs_eq : ‖s - t₀‖ = α := frontier_le_subset_eq hnorm_cont continuous_const hs.2
    have hr : α ≠ 0 := hα.ne'
    rw [hs_eq, div_self hr, Complex.ofReal_one, one_smul, add_sub_cancel]
  · have hsub_cl : closure {s : ℂ | ¬ ‖s - t₀‖ ≤ α} ⊆ {s : ℂ | α ≤ ‖s - t₀‖} := by
      refine closure_minimal (fun s hs ↦ le_of_lt (not_le.mp hs)) ?_
      exact isClosed_Ici.preimage hnorm_cont
    refine ContinuousOn.add continuousOn_const
      (ContinuousOn.smul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.div hnorm_cont.continuousOn fun s hs ↦ ?_))
        (continuous_id.sub continuous_const).continuousOn)
    have hge : α ≤ ‖s - t₀‖ := hsub_cl hs.2
    linarith

/-- `complexBallProj t₀ α hα` fixes every `s ∈ Metric.closedBall t₀ α`. -/
theorem complexBallProj_coe_of_mem_closedBall {t₀ : ℂ} {α : ℝ} (hα : 0 < α)
    {s : ℂ} (hs : s ∈ Metric.closedBall t₀ α) :
    (complexBallProj t₀ α hα s).1 = s := by
  have hle : ‖s - t₀‖ ≤ α := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hs
  dsimp [complexBallProj]
  split_ifs
  rfl

/-- Every point `t₀ + (u : ℂ) • (t.1 - t₀)` (`u ∈ [0, 1]`) along the straight segment from `t₀` to
`t ∈ Metric.closedBall t₀ α` belongs to `Metric.closedBall t₀ α`. -/
theorem complexSegment_mem_closedBall {t₀ : ℂ} {α : ℝ}
    (t : Metric.closedBall t₀ α) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    t₀ + (u : ℂ) • (t.1 - t₀) ∈ Metric.closedBall t₀ α := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
  have ht : ‖t.1 - t₀‖ ≤ α := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp t.2
  calc
    u * ‖t.1 - t₀‖ ≤ 1 * ‖t.1 - t₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
    _ = ‖t.1 - t₀‖ := one_mul _
    _ ≤ α := ht

/-- Every `t ∈ Metric.closedBall t₀ α` satisfies `‖t.1 - t₀‖ ≤ α`. -/
theorem norm_sub_t₀_le_radius {t₀ : ℂ} {α : ℝ} (t : Metric.closedBall t₀ α) :
    ‖t.1 - t₀‖ ≤ α := by
  simpa [dist_eq_norm] using Metric.mem_closedBall.mp t.2

/-- Membership of the radially projected pair in the complex parallelepiped. -/
theorem complexProj_mem_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M) (s : ℂ) :
    ((complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s).1,
      z (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s)) ∈
      complexSpaceTimeBox t₀ z₀ a b := by
  have hp := (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s).2
  have hle := picardRadius_le_left a b M
  refine ⟨Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hp).trans hle), ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact z.mem_closedBall _

/-- Continuity of the composed Picard integrand after radial projection. -/
theorem continuous_complexPicardComposed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M) :
    Continuous (fun s : ℂ ↦
      F (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s).1
        (z (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s))) := by
  have hproj := continuous_complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos
  have hpair :=
    Continuous.prodMk (continuous_subtype_val.comp hproj) (z.toFun.continuous.comp hproj)
  exact hF.continuousOn.comp_continuous hpair (complexProj_mem_box hF z)

/-- Holomorphicity of the composed Picard integrand on `Metric.ball t₀ α`. -/
theorem differentiableOn_complexPicardComposed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      F (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s).1
        (z (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s)))
      (Metric.ball t₀ (picardRadius a b M)) := by
  let g : ℂ → E := fun s ↦ F s (extendClosedBall z.toFun s)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball t₀ (picardRadius a b M)) := by
    intro s hs
    have hs_a : s ∈ Metric.ball t₀ a :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (picardRadius_le_left a b M))
    have hs_cl : s ∈ Metric.closedBall t₀ (picardRadius a b M) := Metric.ball_subset_closedBall hs
    have hz_b : extendClosedBall z.toFun s ∈ Metric.ball z₀ b := by
      rw [extendClosedBall_coe z.toFun ⟨s, hs_cl⟩]
      exact ComplexPicardBase.mem_ball_of_mem_ball hF.picardRadius_pos hF.b_pos z hs
    have hF_at : DifferentiableAt ℂ (Function.uncurry F) (s, extendClosedBall z.toFun s) :=
      hF.differentiableOn.differentiableAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hs_a, hz_b⟩)
    have hz_at : DifferentiableAt ℂ (extendClosedBall z.toFun) s :=
      z.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hs)
    exact (hF_at.comp s (differentiableAt_id.prodMk hz_at)).differentiableWithinAt
  refine hg_diff.congr fun s hs ↦ ?_
  have hs_cl : s ∈ Metric.closedBall t₀ (picardRadius a b M) := Metric.ball_subset_closedBall hs
  have hproj : complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s = ⟨s, hs_cl⟩ :=
    Subtype.ext (complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos hs_cl)
  have hval := congrArg (fun p : Metric.closedBall t₀ (picardRadius a b M) ↦ F p.1 (z p)) hproj
  exact hval.trans (congrArg (F s) (extendClosedBall_coe z.toFun ⟨s, hs_cl⟩).symm)

/-- Complex differentiability of the straight-line radial primitive
`w ↦ (w - t₀) • ∫_0^1 g(t₀ + u(w - t₀)) du`. -/
theorem hasDerivAt_segmentIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {t₀ : ℂ} {α : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball t₀ α)) {t : ℂ} (ht : t ∈ Metric.ball t₀ α) :
    HasDerivAt (fun w : ℂ ↦ (w - t₀) • ∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (w - t₀)))
      (g t) t := by
  set r : ℝ := (‖t - t₀‖ + α) / 2
  have ht_norm : ‖t - t₀‖ < α := by simpa [dist_eq_norm] using Metric.mem_ball.mp ht
  have ht_lt_r : ‖t - t₀‖ < r := by dsimp [r]; linarith
  have hr_lt_α : r < α := by dsimp [r]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg (t - t₀)]
  set δ : ℝ := r - ‖t - t₀‖
  have hδ : 0 < δ := sub_pos.mpr ht_lt_r
  have hball_sub : Metric.closedBall t₀ r ⊆ Metric.ball t₀ α := fun w hw ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt hr_lt_α)
  have hderiv_cont : ContinuousOn (deriv g) (Metric.closedBall t₀ r) :=
    ((hg.deriv Metric.isOpen_ball).continuousOn).mono hball_sub
  obtain ⟨K, hK⟩ := (isCompact_closedBall t₀ r).exists_bound_of_continuousOn hderiv_cont
  set K₀ : ℝ := max K 0
  have hK₀_nonneg : 0 ≤ K₀ := le_max_right K 0
  have hseg_mem : ∀ w ∈ Metric.ball t δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      t₀ + (u : ℂ) • (w - t₀) ∈ Metric.closedBall t₀ r := by
    intro w hw u hu
    have hw_t : ‖w - t‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hw_t₀ : ‖w - t₀‖ ≤ r := by
      calc
        ‖w - t₀‖ = ‖(w - t) + (t - t₀)‖ := by ring_nf
        _ ≤ ‖w - t‖ + ‖t - t₀‖ := norm_add_le _ _
        _ ≤ δ + ‖t - t₀‖ := add_le_add_left hw_t.le _
        _ = r := sub_add_cancel r _
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
    calc
      u * ‖w - t₀‖ ≤ 1 * r := mul_le_mul hu.2 hw_t₀ (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hdiff_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1, ∀ w ∈ Metric.ball t δ,
      HasDerivAt (fun z : ℂ ↦ g (t₀ + (u : ℂ) • (z - t₀)))
        ((u : ℂ) • deriv g (t₀ + (u : ℂ) • (w - t₀))) w := by
    intro u hu w hw
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hmem : t₀ + (u : ℂ) • (w - t₀) ∈ Metric.ball t₀ α :=
      hball_sub (hseg_mem w hw u hu)
    have hg_at : HasDerivAt g (deriv g (t₀ + (u : ℂ) • (w - t₀))) (t₀ + (u : ℂ) • (w - t₀)) :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ ↦ t₀ + (u : ℂ) • (z - t₀)) (u : ℂ) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z - t₀) 1 w := (hasDerivAt_id w).sub_const t₀
      simpa using ((h1.const_smul (u : ℂ)).const_add t₀)
    have hcomp := hg_at.scomp w hlin
    exact hcomp.congr_deriv (by simp [smul_eq_mul])
  have hbnd_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1, ∀ w ∈ Metric.ball t δ,
      ‖(u : ℂ) • deriv g (t₀ + (u : ℂ) • (w - t₀))‖ ≤ K₀ := by
    intro u hu w hw
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
    calc
      u * ‖deriv g (t₀ + (u : ℂ) • (w - t₀))‖ ≤ 1 * K₀ :=
        mul_le_mul hu.2 ((hK _ (hseg_mem w hw u hu)).trans (le_max_left K 0))
          (norm_nonneg _) zero_le_one
      _ = K₀ := one_mul K₀
  have hcont_seg : ∀ w ∈ Metric.ball t δ,
      ContinuousOn (fun u : ℝ ↦ g (t₀ + (u : ℂ) • (w - t₀))) (Set.uIcc 0 1) := by
    intro w hw
    rw [Set.uIcc_of_le zero_le_one]
    refine hg.continuousOn.comp ?_ fun u hu ↦ hball_sub (hseg_mem w hw u hu)
    exact (continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)).continuousOn
  have hF_meas : ∀ᶠ w in 𝓝 t,
      MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ g (t₀ + (u : ℂ) • (w - t₀)))
        (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with w hw
    exact ((hcont_seg w hw).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun u : ℝ ↦ g (t₀ + (u : ℂ) • (t - t₀)))
      MeasureTheory.volume 0 1 :=
    (hcont_seg t (Metric.mem_ball_self hδ)).intervalIntegrable
  have hF'_cont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) • deriv g (t₀ + (u : ℂ) • (t - t₀)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (Complex.continuous_ofReal.continuousOn).smul (hderiv_cont.comp ?_ fun u hu ↦
      hseg_mem t (Metric.mem_ball_self hδ) u hu)
    exact (continuous_const.add
      ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)).continuousOn
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ ↦ (u : ℂ) • deriv g (t₀ + (u : ℂ) • (t - t₀)))
      (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    (hF'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hδ) hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun u hu w hw ↦ hbnd_u u (Set.Ioc_subset_Icc_self hu) w hw)
    (intervalIntegrable_const (c := K₀))
    (Filter.Eventually.of_forall fun u hu w hw ↦ hdiff_u u (Set.Ioc_subset_Icc_self hu) w hw)
  have hprod0 := ((hasDerivAt_id t).sub_const t₀).smul hdom.2
  have hprod : HasDerivAt
      (fun w : ℂ ↦ (w - t₀) • ∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (w - t₀)))
      ((1 : ℂ) • (∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t - t₀))) +
        (t - t₀) • (∫ u in (0 : ℝ)..1, (u : ℂ) • deriv g (t₀ + (u : ℂ) • (t - t₀)))) t :=
    hprod0.congr_deriv (by simp [add_comm])
  have hsum_int :
      (1 : ℂ) • (∫ u in (0 : ℝ)..1, g (t₀ + (u : ℂ) • (t - t₀))) +
        (t - t₀) • (∫ u in (0 : ℝ)..1, (u : ℂ) • deriv g (t₀ + (u : ℂ) • (t - t₀))) =
      ∫ u in (0 : ℝ)..1,
        (g (t₀ + (u : ℂ) • (t - t₀)) +
          (u : ℂ) • ((t - t₀) • deriv g (t₀ + (u : ℂ) • (t - t₀)))) := by
    have h2_int : IntervalIntegrable
        (fun u : ℝ ↦ (t - t₀) • ((u : ℂ) • deriv g (t₀ + (u : ℂ) • (t - t₀))))
        MeasureTheory.volume 0 1 :=
      hdom.1.smul (t - t₀)
    rw [one_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add hF_int h2_int]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact congrArg (g (t₀ + (u : ℂ) • (t - t₀)) + ·)
      (smul_comm (t - t₀) (u : ℂ) (deriv g (t₀ + (u : ℂ) • (t - t₀))))
  have hftc_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) • g (t₀ + (s : ℂ) • (t - t₀)))
        (g (t₀ + (u : ℂ) • (t - t₀)) +
          (u : ℂ) • ((t - t₀) • deriv g (t₀ + (u : ℂ) • (t - t₀)))) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hmem : t₀ + (u : ℂ) • (t - t₀) ∈ Metric.ball t₀ α :=
      hball_sub (hseg_mem t (Metric.mem_ball_self hδ) u hu)
    have hg_at : HasDerivAt g (deriv g (t₀ + (u : ℂ) • (t - t₀))) (t₀ + (u : ℂ) • (t - t₀)) :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hseg_u : HasDerivAt (fun s : ℝ ↦ t₀ + (s : ℂ) • (t - t₀)) (t - t₀) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
      have h2 := ((h1.smul_const (t - t₀)).const_add t₀)
      simpa using h2
    have hg_comp : HasDerivAt (fun s : ℝ ↦ g (t₀ + (s : ℂ) • (t - t₀)))
        ((t - t₀) • deriv g (t₀ + (u : ℂ) • (t - t₀))) u :=
      hg_at.scomp_of_eq u hseg_u rfl
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) u := Complex.ofRealCLM.hasDerivAt
    exact (h1.smul hg_comp).congr_deriv (by simp [one_smul, add_comm])
  have hint_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_u
    (hF_int.add ((hF'_cont.intervalIntegrable.smul (t - t₀)).congr fun u _ ↦ smul_comm _ _ _))
  rw [hsum_int, hint_eval] at hprod
  exact hprod.congr_deriv (by simp)

/-- Radial projection of `s` paired with `z` composed into `F`. -/
noncomputable def complexPicardIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M) (s : ℂ) : E :=
  F (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s).1
    (z (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos s))

/-- Radial norm bound for the complex Picard integral expression. -/
theorem norm_complex_picard_integral_sub_z₀_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖(z₀ + (t.1 - t₀) • ∫ u in (0 : ℝ)..1,
      complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀))) - z₀‖ ≤
      M * ‖t.1 - t₀‖ := by
  rw [add_sub_cancel_left, norm_smul]
  have hint : ‖∫ u in (0 : ℝ)..1,
      complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀))‖ ≤ M := by
    have h1 : ‖∫ u in (0 : ℝ)..1,
        complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀))‖ ≤ M * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := (0 : ℝ)) (b := 1)
        fun u _ ↦ by
          have hbox := complexProj_mem_box hF z (t₀ + (u : ℂ) • (t.1 - t₀))
          exact hF.norm_le _ hbox.1 _ hbox.2
    simpa only [sub_zero, abs_one, mul_one] using h1
  calc
    ‖t.1 - t₀‖ * ‖∫ u in (0 : ℝ)..1, _‖ ≤ ‖t.1 - t₀‖ * M :=
      mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = M * ‖t.1 - t₀‖ := mul_comm _ _

/-- The complex Picard integral operator `P : H_0 → H_0` sending `z` to
`t ↦ z₀ + ∫_{t₀}^t F(s, z(s)) ds` along the straight-line segment joining `t₀` to `t`
(Section 4.1, line 360). -/
noncomputable def complexPicardOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M) :
    ComplexPicardBase t₀ z₀ a b M where
  toFun :=
    { toFun := fun t ↦ z₀ + (t.1 - t₀) • ∫ u in (0 : ℝ)..1,
        complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀))
      continuous_toFun := by
        have hg_cont : Continuous (complexPicardIntegrand hF z) :=
          continuous_complexPicardComposed hF z
        have hcomp_cont : Continuous (fun p : Metric.closedBall t₀ (picardRadius a b M) × ℝ ↦
            complexPicardIntegrand hF z (t₀ + (p.2 : ℂ) • (p.1.1 - t₀))) :=
          hg_cont.comp (continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_snd).smul
              ((continuous_subtype_val.comp continuous_fst).sub continuous_const)))
        have hint_cont : Continuous (fun t : Metric.closedBall t₀ (picardRadius a b M) ↦
            ∫ u in (0 : ℝ)..1, complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀))) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp_cont 0 1
        exact continuous_const.add
          ((continuous_subtype_val.sub continuous_const).smul hint_cont) }
  at_t₀ t ht := by
    change z₀ + (t.1 - t₀) • ∫ u in (0 : ℝ)..1, _ = z₀
    simp [ht]
  mem_closedBall t :=
    (norm_complex_picard_integral_sub_z₀_le hF z t).trans
      ((mul_le_mul_of_nonneg_left (norm_sub_t₀_le_radius t) hF.M_pos.le).trans
        ((mul_comm M _).trans_le (picardRadius_mul_le hF.M_pos)))
  differentiableOn := by
    have hg_diff : DifferentiableOn ℂ (complexPicardIntegrand hF z)
        (Metric.ball t₀ (picardRadius a b M)) :=
      differentiableOn_complexPicardComposed hF z
    intro t ht
    have hd := (hasDerivAt_segmentIntegral hg_diff ht).const_add z₀
    refine hd.differentiableAt.differentiableWithinAt.congr (fun w hw ↦ ?_) ?_
    · exact extendClosedBall_coe _ ⟨w, Metric.ball_subset_closedBall hw⟩
    · exact extendClosedBall_coe _ ⟨t, Metric.ball_subset_closedBall ht⟩

/-- Projection-based evaluation formula for `complexPicardOp`. -/
theorem complexPicardOp_apply_proj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    (complexPicardOp hF z) t = z₀ + (t.1 - t₀) • ∫ u in (0 : ℝ)..1,
      complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) :=
  rfl

/-- Evaluation formula for `complexPicardOp` along the straight-line segment
`u ↦ t₀ + u • (t - t₀)` (`u ∈ [0, 1]`). -/
theorem complexPicardOp_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    (complexPicardOp hF z) t = z₀ + (t.1 - t₀) • ∫ u in (0 : ℝ)..1,
      F (t₀ + (u : ℂ) • (t.1 - t₀))
        (z (complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos
          (t₀ + (u : ℂ) • (t.1 - t₀)))) := by
  rw [complexPicardOp_apply_proj]
  congr 2
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hproj := complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos
    (complexSegment_mem_closedBall t hu)
  dsimp [complexPicardIntegrand]
  exact congrArg (fun s : ℂ ↦ F s (z (complexBallProj t₀ (picardRadius a b M)
    hF.picardRadius_pos (t₀ + (u : ℂ) • (t.1 - t₀))))) hproj

/-- Pointwise radial bound `‖(complexPicardOp hF z) t - z₀‖ ≤ M * ‖t.1 - t₀‖`. -/
theorem norm_complexPicardOp_sub_z₀_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M)
    (t : Metric.closedBall t₀ (picardRadius a b M)) :
    ‖(complexPicardOp hF z) t - z₀‖ ≤ M * ‖t.1 - t₀‖ :=
  norm_complex_picard_integral_sub_z₀_le hF z t

/-- Complex derivative of `complexPicardOp hF z` on the open disc `Metric.ball t₀ α`: for every
`t ∈ Metric.ball t₀ (picardRadius a b M)`,
`HasDerivAt (extendClosedBall (complexPicardOp hF z).toFun) (F t (z ⟨t, ...⟩)) t`. -/
theorem hasDerivAt_complexPicardOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z : ComplexPicardBase t₀ z₀ a b M)
    {t : ℂ} (ht : t ∈ Metric.ball t₀ (picardRadius a b M)) :
    HasDerivAt (extendClosedBall (complexPicardOp hF z).toFun)
      (F t (z ⟨t, Metric.ball_subset_closedBall ht⟩)) t := by
  have hg_diff : DifferentiableOn ℂ (complexPicardIntegrand hF z)
      (Metric.ball t₀ (picardRadius a b M)) :=
    differentiableOn_complexPicardComposed hF z
  have hd := (hasDerivAt_segmentIntegral hg_diff ht).const_add z₀
  have hgt : complexPicardIntegrand hF z t = F t (z ⟨t, Metric.ball_subset_closedBall ht⟩) := by
    have hproj : complexBallProj t₀ (picardRadius a b M) hF.picardRadius_pos t =
        ⟨t, Metric.ball_subset_closedBall ht⟩ :=
      Subtype.ext (complexBallProj_coe_of_mem_closedBall hF.picardRadius_pos
        (Metric.ball_subset_closedBall ht))
    exact congrArg (fun p : Metric.closedBall t₀ (picardRadius a b M) ↦ F p.1 (z p)) hproj
  rw [← hgt]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw
  exact extendClosedBall_coe _ ⟨w, Metric.ball_subset_closedBall hw⟩

/-- Uniform Lipschitz bound `dist (complexPicardOp hF z) (complexPicardOp hF w) ≤ α * L * dist z w`
on the complex base space `H_0`. -/
theorem dist_complexPicardOp_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → E} {t₀ : ℂ} {z₀ : E} {a b L M : ℝ}
    (hF : ComplexPicardHyp F t₀ z₀ a b L M) (z w : ComplexPicardBase t₀ z₀ a b M) :
    dist (complexPicardOp hF z) (complexPicardOp hF w) ≤
      picardRadius a b M * L * dist z w := by
  have hnonneg : 0 ≤ picardRadius a b M * L * dist z w :=
    mul_nonneg (mul_nonneg hF.picardRadius_pos.le hF.L_nonneg) dist_nonneg
  refine ComplexPicardBase.dist_le_of_forall hnonneg fun t ↦ ?_
  have hseg_cont : Continuous (fun u : ℝ ↦ t₀ + (u : ℂ) • (t.1 - t₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
  have hz_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF z).comp hseg_cont).intervalIntegrable 0 1
  have hw_int : IntervalIntegrable
      (fun u : ℝ ↦ complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))
      MeasureTheory.volume 0 1 :=
    ((continuous_complexPicardComposed hF w).comp hseg_cont).intervalIntegrable 0 1
  rw [complexPicardOp_apply_proj, complexPicardOp_apply_proj, add_sub_add_left_eq_sub, ← smul_sub,
    ← intervalIntegral.integral_sub hz_int hw_int, norm_smul]
  have hconst : ‖∫ u in (0 : ℝ)..1,
      (complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
       complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))‖ ≤
      L * dist z w := by
    have h1 : ‖∫ u in (0 : ℝ)..1,
        (complexPicardIntegrand hF z (t₀ + (u : ℂ) • (t.1 - t₀)) -
         complexPicardIntegrand hF w (t₀ + (u : ℂ) • (t.1 - t₀)))‖ ≤
        L * dist z w * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (C := L * dist z w)
        (a := (0 : ℝ)) (b := 1) fun u _ ↦ by
          have hbz := complexProj_mem_box hF z (t₀ + (u : ℂ) • (t.1 - t₀))
          have hbw := complexProj_mem_box hF w (t₀ + (u : ℂ) • (t.1 - t₀))
          exact (hF.lipschitzOn _ hbz.1 _ hbz.2 _ hbw.2).trans
            (mul_le_mul_of_nonneg_left (z.norm_sub_le_dist w _) hF.L_nonneg)
    simpa only [sub_zero, abs_one, mul_one] using h1
  calc
    ‖t.1 - t₀‖ * ‖∫ u in (0 : ℝ)..1, _‖ ≤ picardRadius a b M * (L * dist z w) :=
      mul_le_mul (norm_sub_t₀_le_radius t) hconst (norm_nonneg _) hF.picardRadius_pos.le
    _ = picardRadius a b M * L * dist z w := by ring

end ComplexProjectionAndOperator

end Papers.arxiv_2512_24283

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2511_11122.ViscositySubdiff

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Clarke Generalized Gradients and Squared-Distance Subdifferentials

Formalization of Appendix A (`\label{app: nonsmooth}`, §§4--6, lines 2102--2226) of Yuyang Huang,
Dante Kalise, and Hicham Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization
Problem: Convergence Rates* (`arXiv:2511.11122`), built over `ViscositySubdiff`, `Mathlib`,
`TauCeti`, and `PaperLib.Optimization.VariationalAnalysis.HilbertClarke`:

1. **Clarke generalized gradient bridges**: inclusions of viscosity sub- and super-differentials
   into `VariationalAnalysis.clarkeGradSubdiff`, directional comparisons, finite-dim
   compactness, attained support, upper semicontinuity, and closed-graph properties.
2. **Subdifferential of squared distance**: local Lipschitzness of
   `VariationalAnalysis.halfInfDistSq`, projection-set upper bound for Clarke directional
   derivatives, subgradient norm bound by `Metric.infDist`, and a.e. chain rule along absolutely
   continuous curves.
3. **Concrete `EuclideanSpace ℝ (Fin 1)` witness**: exact evaluation for `{-e₀, e₀}` at `0`.

## Source correspondence
- Clarke generalized directional derivative & gradient (`\label{def: general direc deriv}`,
  `main.tex:2102-2127`)
- Subdifferential of squared distance (`\label{lem:geom}`, `main.tex:2131-2226`)

## Formalization notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2511_11122

/-! ### Helper Lemmas -/

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  cases b with
  | bot => simpa using h 1 zero_lt_one
  | top => exact le_top
  | coe rb =>
    cases a with
    | bot => exact bot_le
    | top =>
      have htop := h 1 zero_lt_one
      rw [← EReal.coe_add] at htop
      exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 htop))
    | coe ra =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ by
        simpa [← EReal.coe_add, EReal.coe_le_coe_iff] using h ε hε

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_neg_le_neg_iff {a b : EReal} : -a ≤ -b ↔ b ≤ a := by
  cases a <;> cases b <;> simp [EReal.coe_le_coe_iff]

private lemma ereal_neg_le_iff {a b : EReal} : -a ≤ b ↔ -b ≤ a := by
  have h := ereal_neg_le_neg_iff (a := a) (b := -b)
  simpa only [neg_neg] using h

private lemma tendsto_add_comp_strictMono (N : ℕ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Tendsto (fun k ↦ N + σ k) atTop atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hσ.tendsto_atTop b)
  exact eventually_atTop.2 ⟨K₀, fun k hk ↦ (hK₀ k hk).trans (Nat.le_add_left _ _)⟩

/-! ### 4. Bridges to Clarke Generalized Gradients -/

section ClarkeBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any neighborhood `Ω ∈ 𝓝 x`, every viscosity subgradient belongs to the Hilbert-space
Clarke generalized gradient `VariationalAnalysis.clarkeGradSubdiff u x`. -/
theorem subDiffOn_subset_clarkeGradSubdiff {Ω : Set E} {u : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) :
    subDiffOn Ω u x ⊆ VariationalAnalysis.clarkeGradSubdiff u x := by
  intro p hp
  have hnhds : 𝓝[Ω] x = 𝓝 x := nhdsWithin_eq_nhds.2 hΩ
  have hfrechet : innerSL ℝ p ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (u z : EReal)) x := by
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    intro ε hε
    rw [mem_subDiffOn_iff] at hp
    have hp_nhds := hp.2 ε hε
    rw [hnhds] at hp_nhds
    refine hp_nhds.mono fun y hy ↦ ?_
    rw [innerSL_apply_apply]
    linarith
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  exact VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff u x hfrechet

/-- On any neighborhood `Ω ∈ 𝓝 x`, every viscosity supergradient belongs to the Hilbert-space
Clarke generalized gradient `VariationalAnalysis.clarkeGradSubdiff u x`. -/
theorem superDiffOn_subset_clarkeGradSubdiff {Ω : Set E} {u : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) :
    superDiffOn Ω u x ⊆ VariationalAnalysis.clarkeGradSubdiff u x := by
  intro p hp
  have hnp : -p ∈ subDiffOn Ω (-u) x := mem_superDiffOn_neg_iff.1 (by simpa using hp)
  have hcl := subDiffOn_subset_clarkeGradSubdiff hΩ hnp
  rwa [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg] at hcl

/-- For a function locally Lipschitz at `x`, `contingentUpperDeriv u x q` is bounded above by the
Clarke generalized directional derivative `VariationalAnalysis.clarkeDirDeriv u x q`. -/
theorem contingentUpperDeriv_le_clarkeDirDeriv_of_isLocallyLipschitzAt {u : E → ℝ} {x : E}
    (hu : VariationalAnalysis.IsLocallyLipschitzAt u x) (q : E) :
    contingentUpperDeriv u x q ≤ VariationalAnalysis.clarkeDirDeriv u x q := by
  rw [contingentUpperDeriv_eq_limsup_radial_of_isLocallyLipschitzAt hu q,
    VariationalAnalysis.clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((u (p.1 + p.2 • q) - u p.1) / p.2 : ℝ) : EReal))

/-- For a function locally Lipschitz at `x`, `-VariationalAnalysis.clarkeDirDeriv u x (-q)` is
bounded above by `contingentLowerDeriv u x q`. -/
theorem neg_clarkeDirDeriv_neg_le_contingentLowerDeriv_of_isLocallyLipschitzAt {u : E → ℝ}
    {x : E} (hu : VariationalAnalysis.IsLocallyLipschitzAt u x) (q : E) :
    -VariationalAnalysis.clarkeDirDeriv u x (-q) ≤ contingentLowerDeriv u x q := by
  have h := contingentUpperDeriv_le_clarkeDirDeriv_of_isLocallyLipschitzAt hu.neg q
  rw [contingentUpperDeriv_neg_fun, VariationalAnalysis.clarkeDirDeriv_neg_left] at h
  exact ereal_neg_le_iff.1 h

/-- In finite dimension, for locally Lipschitz `φ` at `x`, `VariationalAnalysis.clarkeGradSubdiff
φ x` is nonempty, convex, and compact. -/
theorem clarkeGradSubdiff_nonempty_convex_isCompact [FiniteDimensional ℝ E] {φ : E → ℝ} {x : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x) :
    (VariationalAnalysis.clarkeGradSubdiff φ x).Nonempty ∧
      Convex ℝ (VariationalAnalysis.clarkeGradSubdiff φ x) ∧
      IsCompact (VariationalAnalysis.clarkeGradSubdiff φ x) := by
  obtain ⟨K, hK⟩ := hφ
  exact ⟨hK.nonempty_clarkeGradSubdiff, VariationalAnalysis.convex_clarkeGradSubdiff φ x,
    hK.isCompact_clarkeGradSubdiff⟩

/-- Attained maximum support formula for locally Lipschitz `φ` at `x` in a Hilbert space:
`(VariationalAnalysis.clarkeDirDeriv φ x v).toReal` is the maximum of `⟪ζ, v⟫_ℝ` over
`ζ ∈ VariationalAnalysis.clarkeGradSubdiff φ x`. -/
theorem isGreatest_inner_clarkeGradSubdiff [CompleteSpace E] {φ : E → ℝ} {x : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x) (v : E) :
    IsGreatest ((fun ζ : E ↦ ⟪ζ, v⟫_ℝ) '' VariationalAnalysis.clarkeGradSubdiff φ x)
      (VariationalAnalysis.clarkeDirDeriv φ x v).toReal := by
  obtain ⟨K, hK⟩ := hφ
  obtain ⟨g₀, hg₀, heq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq v
  refine ⟨⟨g₀, hg₀, by rw [← heq, EReal.toReal_coe]⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact EReal.coe_le_coe_iff.1 ((hg v).trans_eq (hK.coe_toReal_clarkeDirDeriv v).symm)

/-- Support-supremum formula for `VariationalAnalysis.clarkeDirDeriv` under
`VariationalAnalysis.IsLocallyLipschitzAt φ x`. -/
theorem clarkeDirDeriv_eq_sSup_inner_of_isLocallyLipschitzAt [CompleteSpace E] {φ : E → ℝ} {x : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x) (v : E) :
    (VariationalAnalysis.clarkeDirDeriv φ x v).toReal =
      sSup ((fun ζ : E ↦ ⟪ζ, v⟫_ℝ) '' VariationalAnalysis.clarkeGradSubdiff φ x) :=
  (isGreatest_inner_clarkeGradSubdiff hφ v).csSup_eq.symm

/-- Real-valued support characterization of `VariationalAnalysis.clarkeGradSubdiff` under
`VariationalAnalysis.IsLocallyLipschitzAt φ x`. -/
theorem mem_clarkeGradSubdiff_iff_forall_inner_le_toReal {φ : E → ℝ} {x : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x) {ζ : E} :
    ζ ∈ VariationalAnalysis.clarkeGradSubdiff φ x ↔
      ∀ v : E, ⟪ζ, v⟫_ℝ ≤ (VariationalAnalysis.clarkeDirDeriv φ x v).toReal := by
  obtain ⟨K, hK⟩ := hφ
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
  refine forall_congr' fun v ↦ ?_
  conv_lhs => rw [← hK.coe_toReal_clarkeDirDeriv v]
  exact EReal.coe_le_coe_iff

/-- Upper semicontinuity of `VariationalAnalysis.clarkeGradSubdiff φ` at `x` in finite
dimension: every open neighborhood of `clarkeGradSubdiff φ x` contains `clarkeGradSubdiff φ y`
for all `y` sufficiently close to `x`. -/
theorem eventually_clarkeGradSubdiff_subset_of_isOpen [FiniteDimensional ℝ E] {φ : E → ℝ} {x : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x) {V : Set E} (hV : IsOpen V)
    (hsub : VariationalAnalysis.clarkeGradSubdiff φ x ⊆ V) :
    ∀ᶠ y in 𝓝 x, VariationalAnalysis.clarkeGradSubdiff φ y ⊆ V := by
  by_contra hnot
  have hseq_ex : ∀ n : ℕ, ∃ y ∈ Metric.ball x ((1 : ℝ) / (n + 1)),
      ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff φ y, g ∉ V := fun n ↦ by
    by_contra hnone
    push Not at hnone
    apply hnot
    filter_upwards [Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / (n + 1))] with y hy g hg
    exact hnone y hy g hg
  choose y hy_ball g hg_mem hg_notMem using hseq_ex
  have hy_lim : Tendsto y atTop (𝓝 x) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (Metric.mem_ball.1 (hy_ball n)).trans_le (le_trans ?_ hN.le)⟩
    gcongr
  obtain ⟨K, hK0, U, hU, hlip⟩ := hφ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_lim (r / 2) (half_pos hr)
  have hg_bd : ∀ k : ℕ, g (N + k) ∈ Metric.closedBall (0 : E) K := fun k ↦ by
    have hball_sub : Metric.ball (y (N + k)) (r / 2) ⊆ U := fun z hz ↦
      hball <| (dist_triangle z (y (N + k)) x).trans_lt
        ((add_lt_add hz (hN (N + k) (Nat.le_add_right N k))).trans_eq (add_halves r))
    have hK_yk : VariationalAnalysis.IsLocallyLipschitzWithAt K φ (y (N + k)) :=
      ⟨hK0, Metric.ball (y (N + k)) (r / 2), Metric.ball_mem_nhds _ (half_pos hr),
        fun z₁ hz₁ z₂ hz₂ ↦ hlip z₁ (hball_sub hz₁) z₂ (hball_sub hz₂)⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hK_yk.norm_le_of_mem_clarkeGradSubdiff (hg_mem (N + k))
  obtain ⟨g₀, _, σ, hσ_mono, hσ⟩ := (isCompact_closedBall (0 : E) K).tendsto_subseq hg_bd
  have hy_sub : Tendsto (fun k ↦ y (N + σ k)) atTop (𝓝 x) :=
    hy_lim.comp (tendsto_add_comp_strictMono N hσ_mono)
  have hg₀_mem : g₀ ∈ VariationalAnalysis.clarkeGradSubdiff φ x :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto ⟨K, hK0, U, hU, hlip⟩ hy_sub hσ
      (Eventually.of_forall fun k ↦ hg_mem (N + σ k))
  obtain ⟨k, hk⟩ := (hσ.eventually (hV.mem_nhds (hsub hg₀_mem))).exists
  exact hg_notMem (N + σ k) hk

/-- Metric `ε`-thickening form of upper semicontinuity of `VariationalAnalysis.clarkeGradSubdiff`
in finite dimension. -/
theorem eventually_clarkeGradSubdiff_subset_thickening [FiniteDimensional ℝ E] {φ : E → ℝ} {x : E}
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x,
      VariationalAnalysis.clarkeGradSubdiff φ y ⊆
        Metric.thickening ε (VariationalAnalysis.clarkeGradSubdiff φ x) :=
  eventually_clarkeGradSubdiff_subset_of_isOpen hφ Metric.isOpen_thickening
    (Metric.self_subset_thickening hε _)

/-- Closed-graph property of `x ↦ VariationalAnalysis.clarkeGradSubdiff φ x` for locally Lipschitz
functions `φ : E → ℝ`. -/
theorem isClosed_graph_clarkeGradSubdiff {φ : E → ℝ}
    (hφ : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt φ x) :
    IsClosed {p : E × E | p.2 ∈ VariationalAnalysis.clarkeGradSubdiff φ p.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq hlim
  exact VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto (hφ p.1)
    (continuous_fst.tendsto p |>.comp hlim) (continuous_snd.tendsto p |>.comp hlim)
    (Eventually.of_forall hseq)

end ClarkeBridges

/-! ### 5. Subdifferential of Squared Distance (`lem:geom`) -/

section DistProjSet

variable {E : Type*} [PseudoMetricSpace E]

/-- The nearest-point projection set `P_O(y) = {z ∈ O | dist y z = Metric.infDist y O}`. -/
def distProjSet (O : Set E) (y : E) : Set E :=
  {z ∈ O | dist y z = Metric.infDist y O}

/-- Definitional unfolding of `Papers.arxiv_2511_11122.distProjSet`. -/
theorem distProjSet_def (O : Set E) (y : E) :
    distProjSet O y = {z ∈ O | dist y z = Metric.infDist y O} := by rfl

/-- Membership characterization for `Papers.arxiv_2511_11122.distProjSet`. -/
@[simp, grind =]
theorem mem_distProjSet_iff {O : Set E} {y z : E} :
    z ∈ distProjSet O y ↔ z ∈ O ∧ dist y z = Metric.infDist y O := by exact Iff.rfl

/-- For nonempty compact `O : Set E`, `distProjSet O y` is nonempty for every `y : E`. -/
theorem nonempty_distProjSet {O : Set E} (hO_ne : O.Nonempty) (hO_comp : IsCompact O) (y : E) :
    (distProjSet O y).Nonempty := by
  obtain ⟨z, hzO, hz_dist⟩ := hO_comp.exists_infDist_eq_dist hO_ne y
  exact ⟨z, hzO, hz_dist.symm⟩

/-- For compact `O : Set E`, `distProjSet O y` is compact for every `y : E`. -/
theorem isCompact_distProjSet {O : Set E} (hO_comp : IsCompact O) (y : E) :
    IsCompact (distProjSet O y) :=
  hO_comp.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)

end DistProjSet

section SquaredDistanceNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise local `(Metric.infDist x O + r)`-Lipschitz witness for
`VariationalAnalysis.halfInfDistSq O` on `Metric.ball x r`. -/
theorem isLocallyLipschitzWithAt_halfInfDistSq (O : Set E) (x : E) {r : ℝ} (hr : 0 < r) :
    VariationalAnalysis.IsLocallyLipschitzWithAt (Metric.infDist x O + r)
      (VariationalAnalysis.halfInfDistSq O) x := by
  refine ⟨add_nonneg Metric.infDist_nonneg hr.le, Metric.ball x r, Metric.ball_mem_nhds x hr,
    fun y hy z hz ↦ ?_⟩
  rw [VariationalAnalysis.halfInfDistSq_def, VariationalAnalysis.halfInfDistSq_def]
  have hy_bd : Metric.infDist y O ≤ Metric.infDist x O + r := by
    have hle := (Metric.mem_ball.1 hy).le
    linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := O)]
  have hz_bd : Metric.infDist z O ≤ Metric.infDist x O + r := by
    have hle := (Metric.mem_ball.1 hz).le
    linarith [Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := O)]
  have hdiff : |Metric.infDist y O - Metric.infDist z O| ≤ ‖y - z‖ := by
    simpa [Real.dist_eq, dist_eq_norm, one_mul] using
      (Metric.lipschitz_infDist_pt O).dist_le_mul y z
  have hsum_nonneg : 0 ≤ (1 / 2 : ℝ) * (Metric.infDist y O + Metric.infDist z O) :=
    mul_nonneg (by norm_num) (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
  have hfac : (1 / 2 : ℝ) * Metric.infDist y O ^ 2 - (1 / 2 : ℝ) * Metric.infDist z O ^ 2 =
      ((1 / 2 : ℝ) * (Metric.infDist y O + Metric.infDist z O)) *
        (Metric.infDist y O - Metric.infDist z O) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
  exact mul_le_mul (by linarith) hdiff (abs_nonneg _) (add_nonneg Metric.infDist_nonneg hr.le)

/-- On any bounded set `s : Set E`, `VariationalAnalysis.halfInfDistSq O` is Lipschitz. -/
theorem lipschitzOnWith_halfInfDistSq_of_isBounded (O : Set E) {s : Set E}
    (hs : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (VariationalAnalysis.halfInfDistSq O) s := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  by_cases hs_ne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs_ne
    let M : ℝ≥0 := ⟨Metric.infDist x₀ O + 2 * max C 0,
      add_nonneg Metric.infDist_nonneg (mul_nonneg (by norm_num) (le_max_right C 0))⟩
    have hM_eq : (M : ℝ) = Metric.infDist x₀ O + 2 * max C 0 := by rfl
    refine ⟨M, fun y hy z hz ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, VariationalAnalysis.halfInfDistSq_def, VariationalAnalysis.halfInfDistSq_def]
    have hy_bd : Metric.infDist y O ≤ (M : ℝ) := by
      have htri : dist y x₀ ≤ 2 * max C 0 := by
        rw [dist_eq_norm]
        exact (norm_sub_le y x₀).trans (by linarith [hC y hy, hC x₀ hx₀, le_max_left C 0])
      linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x₀) (s := O)]
    have hz_bd : Metric.infDist z O ≤ (M : ℝ) := by
      have htri : dist z x₀ ≤ 2 * max C 0 := by
        rw [dist_eq_norm]
        exact (norm_sub_le z x₀).trans (by linarith [hC z hz, hC x₀ hx₀, le_max_left C 0])
      linarith [Metric.infDist_le_infDist_add_dist (x := z) (y := x₀) (s := O)]
    have hdiff : |Metric.infDist y O - Metric.infDist z O| ≤ dist y z := by
      simpa [Real.dist_eq, one_mul] using (Metric.lipschitz_infDist_pt O).dist_le_mul y z
    have hsum_nonneg : 0 ≤ (1 / 2 : ℝ) * (Metric.infDist y O + Metric.infDist z O) :=
      mul_nonneg (by norm_num) (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
    have hfac : (1 / 2 : ℝ) * Metric.infDist y O ^ 2 - (1 / 2 : ℝ) * Metric.infDist z O ^ 2 =
        ((1 / 2 : ℝ) * (Metric.infDist y O + Metric.infDist z O)) *
          (Metric.infDist y O - Metric.infDist z O) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
    exact mul_le_mul (by linarith) hdiff (abs_nonneg _) M.coe_nonneg
  · rw [Set.not_nonempty_iff_eq_empty] at hs_ne; subst hs_ne; exact ⟨0, fun _ h ↦ False.elim h⟩

/-- **Lemma `lem:geom` (i)**: `VariationalAnalysis.halfInfDistSq O` is locally Lipschitz on `E`. -/
theorem locallyLipschitz_halfInfDistSq (O : Set E) :
    LocallyLipschitz (VariationalAnalysis.halfInfDistSq O) := by
  rw [VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt]
  exact fun x ↦ ⟨Metric.infDist x O + 1, isLocallyLipschitzWithAt_halfInfDistSq O x zero_lt_one⟩

/-- **Lemma `lem:geom` (iii), AC preservation**: if `y : ℝ → E` is `AbsolutelyContinuousOnInterval`
on `[0, T]`, then `t ↦ VariationalAnalysis.halfInfDistSq O (y t)` is also
`AbsolutelyContinuousOnInterval` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_halfInfDistSq_comp (O : Set E) {T : ℝ} {y : ℝ → E}
    (hy : AbsolutelyContinuousOnInterval y 0 T) :
    AbsolutelyContinuousOnInterval (fun t ↦ VariationalAnalysis.halfInfDistSq O (y t)) 0 T := by
  have hcomp : IsCompact (y '' Set.uIcc 0 T) :=
    isCompact_uIcc.image_of_continuousOn hy.continuousOn
  obtain ⟨K, hK⟩ := lipschitzOnWith_halfInfDistSq_of_isBounded O hcomp.isBounded
  exact hK.comp_absolutelyContinuousOnInterval (Set.mapsTo_image y (Set.uIcc 0 T)) hy

end SquaredDistanceNormed

section SquaredDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection-set upper bound for the Clarke directional derivative of
`VariationalAnalysis.halfInfDistSq O` when `O` is nonempty and compact. -/
theorem clarkeDirDeriv_halfInfDistSq_le_sSup_proj {O : Set E} (hO_ne : O.Nonempty)
    (hO_comp : IsCompact O) (x h : E) :
    VariationalAnalysis.clarkeDirDeriv (VariationalAnalysis.halfInfDistSq O) x h ≤
      ((sSup ((fun z : E ↦ ⟪x - z, h⟫_ℝ) '' distProjSet O x) : ℝ) : EReal) := by
  let S : ℝ := sSup ((fun z : E ↦ ⟪x - z, h⟫_ℝ) '' distProjSet O x)
  have hS_bdd : BddAbove ((fun z : E ↦ ⟪x - z, h⟫_ℝ) '' distProjSet O x) := by
    refine ⟨Metric.infDist x O * ‖h‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hcs := real_inner_le_norm (x - z) h
    rw [← dist_eq_norm, hz.2] at hcs
    exact hcs
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← EReal.coe_add, VariationalAnalysis.clarkeDirDeriv_def]
  have hproj_ev : ∀ᶠ y : E in 𝓝 x, ∀ z ∈ distProjSet O y, ⟪y - z, h⟫_ℝ ≤ S + ε / 2 := by
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ y ∈ Metric.ball x ((1 : ℝ) / (n + 1)),
        ∃ z ∈ distProjSet O y, S + ε / 2 < ⟪y - z, h⟫_ℝ := fun n ↦ by
      by_contra hnone
      push Not at hnone
      apply hnot
      filter_upwards [Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / (n + 1))] with y hy z hz
      exact hnone y hy z hz
    choose y hy_ball z hz_proj hz_gt using hex
    have hy_lim : Tendsto y atTop (𝓝 x) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ (Metric.mem_ball.1 (hy_ball n)).trans_le (le_trans ?_ hN.le)⟩
      gcongr
    obtain ⟨z₀, hz₀_O, σ, hσ_mono, hσ⟩ := hO_comp.tendsto_subseq fun n ↦ (hz_proj n).1
    have hy_sub : Tendsto (fun k ↦ y (σ k)) atTop (𝓝 x) := hy_lim.comp hσ_mono.tendsto_atTop
    have hdist_lim : Tendsto (fun k ↦ dist (y (σ k)) (z (σ k))) atTop (𝓝 (dist x z₀)) :=
      hy_sub.dist hσ
    have hinf_lim : Tendsto (fun k ↦ Metric.infDist (y (σ k)) O) atTop (𝓝 (Metric.infDist x O)) :=
      (Metric.continuous_infDist_pt O).tendsto x |>.comp hy_sub
    have hdist_eq : dist x z₀ = Metric.infDist x O :=
      tendsto_nhds_unique hdist_lim (hinf_lim.congr fun k ↦ (hz_proj (σ k)).2.symm)
    have hz₀_proj : z₀ ∈ distProjSet O x := ⟨hz₀_O, hdist_eq⟩
    have hinner_lim : Tendsto (fun k ↦ ⟪y (σ k) - z (σ k), h⟫_ℝ) atTop (𝓝 ⟪x - z₀, h⟫_ℝ) :=
      (hy_sub.sub hσ).inner tendsto_const_nhds
    have hle_lim : S + ε / 2 ≤ ⟪x - z₀, h⟫_ℝ :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hinner_lim fun k ↦ (hz_gt (σ k)).le
    have hle_sup : ⟪x - z₀, h⟫_ℝ ≤ S := le_csSup hS_bdd ⟨z₀, hz₀_proj, rfl⟩
    linarith
  have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t / 2) * ‖h‖ ^ 2 ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε (by positivity : 0 < ‖h‖ ^ 2 + 1))]
      with t ⟨ht0, ht1⟩
    calc (t / 2) * ‖h‖ ^ 2 ≤ (t / 2) * (‖h‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((ε / (‖h‖ ^ 2 + 1)) / 2) * (‖h‖ ^ 2 + 1) := by gcongr
      _ = ε / 2 := by field_simp
  refine ereal_limsup_le_of_eventually_le ?_
  have ht_pos : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), 0 < p.2 :=
    Filter.Eventually.mono (prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
      fun _ hp ↦ hp.2
  filter_upwards [Filter.Eventually.mono (prod_mem_prod hproj_ev ht_ev) fun p hp ↦ hp, ht_pos]
    with p ⟨hp_proj, hp_t⟩ ht0
  obtain ⟨z_y, hz_y⟩ := nonempty_distProjSet hO_ne hO_comp p.1
  have hle_dist :
      VariationalAnalysis.halfInfDistSq O (p.1 + p.2 • h) ≤
        (1 / 2 : ℝ) * dist (p.1 + p.2 • h) z_y ^ 2 := by
    rw [VariationalAnalysis.halfInfDistSq_def]
    have hnn : 0 ≤ Metric.infDist (p.1 + p.2 • h) O := Metric.infDist_nonneg
    have hle := Metric.infDist_le_dist_of_mem hz_y.1 (x := p.1 + p.2 • h)
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [dist_nonneg (x := p.1 + p.2 • h) (y := z_y)]) hle)
      (by positivity)
  have heq_y : VariationalAnalysis.halfInfDistSq O p.1 = (1 / 2 : ℝ) * ‖p.1 - z_y‖ ^ 2 := by
    rw [VariationalAnalysis.halfInfDistSq_def, ← hz_y.2, dist_eq_norm]
  have hsq : dist (p.1 + p.2 • h) z_y ^ 2 =
      ‖p.1 - z_y‖ ^ 2 + 2 * p.2 * ⟪p.1 - z_y, h⟫_ℝ + p.2 ^ 2 * ‖h‖ ^ 2 := by
    rw [dist_eq_norm, show p.1 + p.2 • h - z_y = (p.1 - z_y) + p.2 • h by abel,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
    ring
  rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
  have hproj_z := hp_proj z_y hz_y
  nlinarith

/-- **Lemma `lem:geom` (ii)**: for every `x : E` and `q ∈ clarkeGradSubdiff (halfInfDistSq O) x`,
`‖q‖ ≤ Metric.infDist x O`. -/
theorem norm_le_infDist_of_mem_clarkeGradSubdiff_halfInfDistSq {O : Set E} {x q : E}
    (hq : q ∈ VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq O) x) :
    ‖q‖ ≤ Metric.infDist x O := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact (isLocallyLipschitzWithAt_halfInfDistSq O x hε).norm_le_of_mem_clarkeGradSubdiff hq

private lemma exists_mem_clarkeGradSubdiff_hasDerivAt_halfInfDistSq_at [FiniteDimensional ℝ E]
    (O : Set E) {y : ℝ → E} {t : ℝ} (hy_diff : DifferentiableAt ℝ y t)
    (hψ_diff : DifferentiableAt ℝ (fun s ↦ VariationalAnalysis.halfInfDistSq O (y s)) t) :
    ∃ q ∈ VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq O) (y t),
      HasDerivAt (fun s ↦ VariationalAnalysis.halfInfDistSq O (y s)) ⟪q, deriv y t⟫_ℝ t := by
  let φ : E → ℝ := VariationalAnalysis.halfInfDistSq O
  let ψ : ℝ → ℝ := fun s ↦ φ (y s)
  have hφ_lip : ∀ z : E, VariationalAnalysis.IsLocallyLipschitzAt φ z :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_halfInfDistSq O)
  let h : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hh_lim : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ show (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) by positivity⟩
  have hseg : ∀ n : ℕ, ∃ z ∈ segment ℝ (y t) (y (t + h n)),
      ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff φ z,
        ψ (t + h n) - ψ t = ⟪ζ, y (t + h n) - y t⟫_ℝ := fun n ↦ by
    by_cases heq : y (t + h n) = y t
    · obtain ⟨ζ₀, hζ₀⟩ := (hφ_lip (y t)).nonempty_clarkeGradSubdiff
      exact ⟨y t, left_mem_segment ℝ _ _, ζ₀, hζ₀, by simp [ψ, heq]⟩
    · obtain ⟨z, hz, ζ, hζ, hval⟩ :=
        VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq (Ne.symm heq)
          fun w _ ↦ hφ_lip w
      exact ⟨z, openSegment_subset_segment ℝ _ _ hz, ζ, hζ, hval⟩
  choose z hz_seg ζ hζ_mem hζ_eq using hseg
  have hy_cont_seq : Tendsto (fun n ↦ y (t + h n)) atTop (𝓝 (y t)) := by
    have ht_lim : Tendsto (fun n ↦ t + h n) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (hh_lim.mono_right nhdsWithin_le_nhds)
    exact hy_diff.continuousAt.tendsto.comp ht_lim
  have hz_lim : Tendsto z atTop (𝓝 (y t)) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_cont_seq ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hseg_n := hz_seg n; rw [segment_eq_image'] at hseg_n
    obtain ⟨s, hs, hseq⟩ := hseg_n
    rw [← hseq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖y (t + h n) - y t‖ ≤ 1 * ‖y (t + h n) - y t‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = dist (y (t + h n)) (y t) := by rw [one_mul, dist_eq_norm]
      _ < ε := hN n hn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_cont_seq 1 zero_lt_one
  let R : ℝ := Metric.infDist (y t) O + 1
  have hR_bd : ∀ k : ℕ, ζ (N + k) ∈ Metric.closedBall (0 : E) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm := norm_le_infDist_of_mem_clarkeGradSubdiff_halfInfDistSq (hζ_mem (N + k))
    have hdist_z : Metric.infDist (z (N + k)) O ≤
        Metric.infDist (y t) O + dist (z (N + k)) (y t) := Metric.infDist_le_infDist_add_dist
    have hseg_k := hz_seg (N + k); rw [segment_eq_image'] at hseg_k
    obtain ⟨s, hs, hseq⟩ := hseg_k
    have hzy : dist (z (N + k)) (y t) ≤ dist (y (t + h (N + k))) (y t) := by
      rw [← hseq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1,
        dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hlt1 := hN (N + k) (Nat.le_add_right N k)
    linarith
  obtain ⟨q, _, σ, hσ_mono, hσ_lim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hR_bd
  have hsub_atTop : Tendsto (fun k ↦ N + σ k) atTop atTop :=
    tendsto_add_comp_strictMono N hσ_mono
  have hz_sub : Tendsto (fun k ↦ z (N + σ k)) atTop (𝓝 (y t)) := hz_lim.comp hsub_atTop
  have hq_mem : q ∈ VariationalAnalysis.clarkeGradSubdiff φ (y t) :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto (hφ_lip (y t)) hz_sub hσ_lim
      (Eventually.of_forall fun k ↦ hζ_mem (N + σ k))
  have hh_sub : Tendsto (fun k ↦ h (N + σ k)) atTop (𝓝[>] (0 : ℝ)) := hh_lim.comp hsub_atTop
  have hψ_lim :
      Tendsto (fun k ↦ (h (N + σ k))⁻¹ • (ψ (t + h (N + σ k)) - ψ t)) atTop
        (𝓝 (deriv ψ t)) :=
    hψ_diff.hasDerivAt.tendsto_slope_zero_right.comp hh_sub
  have hy_slope :
      Tendsto (fun k ↦ (h (N + σ k))⁻¹ • (y (t + h (N + σ k)) - y t)) atTop
        (𝓝 (deriv y t)) :=
    hy_diff.hasDerivAt.tendsto_slope_zero_right.comp hh_sub
  have hinner_lim :
      Tendsto (fun k ↦ ⟪ζ (N + σ k), (h (N + σ k))⁻¹ • (y (t + h (N + σ k)) - y t)⟫_ℝ) atTop
        (𝓝 ⟪q, deriv y t⟫_ℝ) :=
    hσ_lim.inner hy_slope
  have hmatch : ∀ k : ℕ,
      (h (N + σ k))⁻¹ • (ψ (t + h (N + σ k)) - ψ t) =
        ⟪ζ (N + σ k), (h (N + σ k))⁻¹ • (y (t + h (N + σ k)) - y t)⟫_ℝ := fun k ↦ by
    rw [smul_eq_mul, inv_mul_eq_div, hζ_eq (N + σ k), inner_smul_right, inv_mul_eq_div]
  have hderiv_eq : deriv ψ t = ⟪q, deriv y t⟫_ℝ :=
    tendsto_nhds_unique hψ_lim (hinner_lim.congr fun k ↦ (hmatch k).symm)
  exact ⟨q, hq_mem, hderiv_eq ▸ hψ_diff.hasDerivAt⟩

/-- **Lemma `lem:geom` (iii), a.e. chain rule**: if `y : ℝ → E` is `AbsolutelyContinuousOnInterval`
on `[0, T]` in a finite-dimensional real inner product space, then there exists `q : ℝ → E` with
`q t ∈ VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq O) (y t)` for all
`t ∈ Set.Icc 0 T` and `HasDerivAt (fun s ↦ VariationalAnalysis.halfInfDistSq O (y s))
⟪q t, deriv y t⟫_ℝ t` for almost every `t ∈ Set.Ioc 0 T`. -/
theorem exists_mem_clarkeGradSubdiff_ae_hasDerivAt_halfInfDistSq_comp [FiniteDimensional ℝ E]
    (O : Set E) {T : ℝ} {y : ℝ → E} (hy : AbsolutelyContinuousOnInterval y 0 T) :
    ∃ q : ℝ → E,
      (∀ t ∈ Set.Icc 0 T,
        q t ∈ VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq O) (y t)) ∧
      (∀ᵐ t, t ∈ Set.Ioc 0 T →
        HasDerivAt (fun s ↦ VariationalAnalysis.halfInfDistSq O (y s)) ⟪q t, deriv y t⟫_ℝ t) := by
  let φ : E → ℝ := VariationalAnalysis.halfInfDistSq O
  let ψ : ℝ → ℝ := fun s ↦ φ (y s)
  have hφ_lip : ∀ z : E, VariationalAnalysis.IsLocallyLipschitzAt φ z :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_halfInfDistSq O)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 T :=
    absolutelyContinuousOnInterval_halfInfDistSq_comp O hy
  have hy_ae := hy.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hψ_ae := hψ_ac.ae_differentiableAt
  have hpt : ∀ t : ℝ, ∃ q : E,
      q ∈ VariationalAnalysis.clarkeGradSubdiff φ (y t) ∧
        (DifferentiableAt ℝ y t → DifferentiableAt ℝ ψ t →
          HasDerivAt ψ ⟪q, deriv y t⟫_ℝ t) := fun t ↦ by
    by_cases hdiff : DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ ψ t
    · obtain ⟨q, hq_mem, hq_der⟩ :=
        exists_mem_clarkeGradSubdiff_hasDerivAt_halfInfDistSq_at O hdiff.1 hdiff.2
      exact ⟨q, hq_mem, fun _ _ ↦ hq_der⟩
    · obtain ⟨q, hq_mem⟩ := (hφ_lip (y t)).nonempty_clarkeGradSubdiff
      exact ⟨q, hq_mem, fun hy_d hψ_d ↦ False.elim (hdiff ⟨hy_d, hψ_d⟩)⟩
  choose q hq_mem hq_der using hpt
  refine ⟨q, fun t _ ↦ hq_mem t, ?_⟩
  filter_upwards [hy_ae, hψ_ae] with t hyt hψt ht_Ioc
  have ht_uIcc : t ∈ Set.uIcc 0 T := Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self ht_Ioc)
  exact hq_der t (hyt ht_uIcc) (hψt ht_uIcc)

/-- Fundamental theorem of calculus corollary of `lem:geom` (iii) via `TauCeti`: along an
absolutely continuous curve `y` on `[0, T]` (`0 ≤ T`), there exists a selector
`q t ∈ clarkeGradSubdiff (halfInfDistSq O) (y t)` such that `t ↦ ⟪q t, deriv y t⟫_ℝ` is interval
integrable with
`∫ t in 0..T, ⟪q t, deriv y t⟫_ℝ = halfInfDistSq O (y T) - halfInfDistSq O (y 0)`. -/
theorem exists_mem_clarkeGradSubdiff_intervalIntegral_eq_sub [FiniteDimensional ℝ E] (O : Set E)
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ → E} (hy : AbsolutelyContinuousOnInterval y 0 T) :
    ∃ q : ℝ → E,
      (∀ t ∈ Set.Icc 0 T,
        q t ∈ VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq O) (y t)) ∧
      IntervalIntegrable (fun t ↦ ⟪q t, deriv y t⟫_ℝ) volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ⟪q t, deriv y t⟫_ℝ =
        VariationalAnalysis.halfInfDistSq O (y T) - VariationalAnalysis.halfInfDistSq O (y 0) := by
  obtain ⟨q, hq_mem, hq_der⟩ := exists_mem_clarkeGradSubdiff_ae_hasDerivAt_halfInfDistSq_comp O hy
  have hψ_ac := absolutelyContinuousOnInterval_halfInfDistSq_comp O hy
  have hV : ∀ᵐ t, t ∈ Set.uIoc 0 T →
      HasDerivAt (fun s ↦ VariationalAnalysis.halfInfDistSq O (y s)) ⟪q t, deriv y t⟫_ℝ t := by
    rwa [Set.uIoc_of_le hT]
  exact ⟨q, hq_mem, hψ_ac.intervalIntegrable_of_ae_hasDerivAt hV,
    hψ_ac.integral_eq_sub_of_ae_hasDerivAt hV⟩

end SquaredDistance

/-! ### 6. Concrete Sanity Witness on `EuclideanSpace ℝ (Fin 1)` -/

section Witness

private lemma infDist_unitPair_eq_one_sub_norm (y : EuclideanSpace ℝ (Fin 1)) (hy : ‖y‖ ≤ 1) :
    Metric.infDist y ({-EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin 1))) = 1 - ‖y‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let O₁ : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
  have hnorm_y : ‖y‖ = |y 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs]
  have hy_bd : |y 0| ≤ 1 := hnorm_y ▸ hy
  have hy_lo : -1 ≤ y 0 := (abs_le.1 hy_bd).1
  have hy_hi : y 0 ≤ 1 := (abs_le.1 hy_bd).2
  have hd_pos : dist y e₀ = 1 - y 0 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [e₀, Finset.univ_unique, Fin.default_eq_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos
      (sub_nonpos.2 hy_hi)]
  have hd_neg : dist y (-e₀) = 1 + y 0 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [e₀, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, sub_neg_eq_add,
      PiLp.add_apply, PiLp.single_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    rw [abs_of_nonneg (by linarith : 0 ≤ y 0 + 1), add_comm]
  have hle : Metric.infDist y O₁ ≤ 1 - ‖y‖ := by
    rw [hnorm_y]
    rcases le_or_gt 0 (y 0) with h0 | h0
    · rw [abs_of_nonneg h0, ← hd_pos]; exact Metric.infDist_le_dist_of_mem (by simp [O₁])
    · rw [abs_of_neg h0, sub_neg_eq_add, ← hd_neg]
      exact Metric.infDist_le_dist_of_mem (by simp [O₁])
  have hge : 1 - ‖y‖ ≤ Metric.infDist y O₁ := by
    rw [Metric.le_infDist ⟨e₀, by simp [O₁]⟩]
    intro z hz; rcases hz with rfl | rfl
    · rw [hd_neg, hnorm_y]; linarith [neg_le_abs (y 0), le_abs_self (y 0)]
    · rw [hd_pos, hnorm_y]; linarith [le_abs_self (y 0)]
  exact le_antisymm hle hge

private lemma halfInfDistSq_unitPair_eq_near_zero {y : EuclideanSpace ℝ (Fin 1)} (hy : ‖y‖ ≤ 1) :
    VariationalAnalysis.halfInfDistSq
      ({-EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 1))) y = (1 / 2 : ℝ) - ‖y‖ + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [VariationalAnalysis.halfInfDistSq_def, infDist_unitPair_eq_one_sub_norm y hy]; ring

/-- Concrete witness: for `O = {-e₀, e₀}` in `EuclideanSpace ℝ (Fin 1)`,
the Clarke generalized gradient of `halfInfDistSq O` at `0` is the full closed unit ball
`Metric.closedBall 0 1`. -/
theorem clarkeGradSubdiff_halfInfDistSq_unitPair_zero :
    VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq
      ({-EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 1)))) 0 = Metric.closedBall 0 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let O₁ : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := VariationalAnalysis.halfInfDistSq O₁
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y ↦ ((1 / 2 : ℝ) - ‖y‖) + (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hdir_eq : ∀ v : EuclideanSpace ℝ (Fin 1),
      VariationalAnalysis.clarkeDirDeriv φ 0 v = VariationalAnalysis.clarkeDirDeriv ψ 0 v := by
    intro v
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_congr ?_
    have hball_y : ∀ᶠ p : EuclideanSpace ℝ (Fin 1) × ℝ in 𝓝 0 ×ˢ 𝓝[>] (0 : ℝ), ‖p.1‖ < 1 / 2 :=
      Filter.Eventually.mono (prod_mem_prod (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
        (by norm_num : (0 : ℝ) < 1 / 2)) (univ_mem : Set.univ ∈ 𝓝[>] (0 : ℝ)))
        fun p hp ↦ by simpa [Metric.mem_ball, dist_zero_right] using hp.1
    have hball_yt : ∀ᶠ p : EuclideanSpace ℝ (Fin 1) × ℝ in 𝓝 0 ×ˢ 𝓝[>] (0 : ℝ),
        ‖p.1 + p.2 • v‖ < 1 := by
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 + p.2 • v) :=
        continuous_fst.add (continuous_snd.smul continuous_const)
      have h0 : Tendsto (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 + p.2 • v)
          (𝓝 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ))) (𝓝 0) := by
        simpa using hcont.tendsto ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ))
      have hball1 : ∀ᶠ y : EuclideanSpace ℝ (Fin 1) in 𝓝 0, ‖y‖ < 1 :=
        Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one)
          fun y hy ↦ by simpa [Metric.mem_ball, dist_zero_right] using hy
      exact (h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
        ).eventually hball1
    filter_upwards [hball_y, hball_yt] with p _ hp₂
    have h1 := halfInfDistSq_unitPair_eq_near_zero (y := p.1) (by linarith)
    have h2 := halfInfDistSq_unitPair_eq_near_zero (y := p.1 + p.2 • v) hp₂.le
    dsimp only [φ, O₁, e₀, ψ]; rw [h1, h2]
  have hclarke_eq : VariationalAnalysis.clarkeGradSubdiff φ 0 =
      VariationalAnalysis.clarkeGradSubdiff ψ 0 := by
    ext q; simp only [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, hdir_eq]
  rw [hclarke_eq]
  have hsmooth : HasStrictFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
    convert ((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 1))).const_mul
      (1 / 2 : ℝ)).const_add (1 / 2 : ℝ) using 1
    ext v; simp
  have hψ_eq : ψ = -(fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖) +
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    ext y; change (1 / 2 - ‖y‖) + 1 / 2 * ‖y‖ ^ 2 = -‖y‖ + (1 / 2 + 1 / 2 * ‖y‖ ^ 2); ring
  rw [hψ_eq, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hsmooth]
  ext q
  simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, add_zero,
    VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg,
    VariationalAnalysis.mem_clarkeGradSubdiff_iff, VariationalAnalysis.clarkeSubdiff_norm_zero,
    Set.mem_ofPred_eq, innerSL_apply_norm, norm_neg, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨_, h, rfl⟩ ↦ h, fun h ↦ ⟨q, h, rfl⟩⟩

/-- Sharpness witness for Squared-distance subdifferential sharpness: `e₀` lies in
`clarkeGradSubdiff (halfInfDistSq {-e₀, e₀}) 0` and attains `‖e₀‖ = Metric.infDist 0 {-e₀, e₀}`. -/
theorem mem_clarkeGradSubdiff_halfInfDistSq_unitPair_zero :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    e₀ ∈ VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq {-e₀, e₀}) 0 ∧
      ‖e₀‖ = Metric.infDist 0 ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨?_, ?_⟩
  · rw [clarkeGradSubdiff_halfInfDistSq_unitPair_zero, Metric.mem_closedBall, dist_zero_right, he₀]
  · rw [infDist_unitPair_eq_one_sub_norm 0 (by simp), norm_zero, sub_zero, he₀]

/-- Negative sharpness witness: `2 • e₀` fails membership in
`clarkeGradSubdiff (halfInfDistSq {-e₀, e₀}) 0`. -/
theorem notMem_clarkeGradSubdiff_halfInfDistSq_unitPair_zero :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    (2 : ℝ) • e₀ ∉
      VariationalAnalysis.clarkeGradSubdiff (VariationalAnalysis.halfInfDistSq {-e₀, e₀}) 0 := by
  dsimp only; let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ); intro hmem
  have hle := norm_le_infDist_of_mem_clarkeGradSubdiff_halfInfDistSq hmem
  rw [infDist_unitPair_eq_one_sub_norm 0 (by simp), norm_zero, sub_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num), show ‖e₀‖ = 1 by simp [e₀]] at hle
  norm_num at hle

/-- Super-differential witness: `e₀ ∈ superDiffOn Set.univ (halfInfDistSq {-e₀, e₀}) 0`. -/
theorem mem_superDiffOn_halfInfDistSq_unitPair_zero :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    e₀ ∈ superDiffOn Set.univ (VariationalAnalysis.halfInfDistSq {-e₀, e₀}) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [mem_superDiffOn_iff]
  refine ⟨trivial, fun ε hε ↦ ?_⟩
  rw [nhdsWithin_univ]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
    (lt_min zero_lt_one (by positivity : 0 < 2 * ε))] with y hy
  have hy_norm : ‖y‖ < min 1 (2 * ε) := by simpa [Metric.mem_ball, dist_zero_right] using hy
  rw [halfInfDistSq_unitPair_eq_near_zero (hy_norm.le.trans (min_le_left _ _)),
    halfInfDistSq_unitPair_eq_near_zero (by simp), norm_zero, sub_zero, zero_pow two_ne_zero,
    mul_zero, add_zero, sub_zero]
  have hcs : -‖y‖ - ⟪e₀, y⟫_ℝ ≤ 0 := by
    have h1 := neg_le_abs ⟪e₀, y⟫_ℝ
    have h2 := (abs_real_inner_le_norm e₀ y).trans (by rw [he₀, one_mul])
    linarith
  have hsq : (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ ε * ‖y‖ := by
    have hle : ‖y‖ ≤ 2 * ε := hy_norm.le.trans (min_le_right _ _)
    nlinarith [norm_nonneg y]
  linarith

/-- Empty sub-differential witness: `subDiffOn Set.univ (halfInfDistSq {-e₀, e₀}) 0 = ∅`. -/
theorem subDiffOn_halfInfDistSq_unitPair_zero_eq_empty :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    subDiffOn Set.univ (VariationalAnalysis.halfInfDistSq {-e₀, e₀}) 0 = ∅ := by
  dsimp only; let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  rw [mem_subDiffOn_iff, nhdsWithin_univ] at hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hp.2 (1 / 2) (by norm_num))
  let t : ℝ := min (1 / 2 : ℝ) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt_r : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hnorm_pos : ‖t • e₀‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
  have hnorm_neg : ‖(-t) • e₀‖ = t := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
  have hpos := hball (by rw [Metric.mem_ball, dist_zero_right, hnorm_pos]; exact ht_lt_r)
  have hneg := hball (by rw [Metric.mem_ball, dist_zero_right, hnorm_neg]; exact ht_lt_r)
  have hpos_eq := halfInfDistSq_unitPair_eq_near_zero (y := t • e₀) (hnorm_pos.symm ▸ ht_le1)
  have hneg_eq := halfInfDistSq_unitPair_eq_near_zero (y := (-t) • e₀) (hnorm_neg.symm ▸ ht_le1)
  have h0_eq : VariationalAnalysis.halfInfDistSq {-e₀, e₀} 0 = 1 / 2 := by
    have h0 := halfInfDistSq_unitPair_eq_near_zero (y := 0) (by simp)
    simpa using h0
  change -(1 / 2 : ℝ) * ‖t • e₀ - 0‖ ≤ _ at hpos
  change -(1 / 2 : ℝ) * ‖(-t) • e₀ - 0‖ ≤ _ at hneg
  rw [sub_zero, hpos_eq, h0_eq, hnorm_pos, inner_smul_right] at hpos
  rw [sub_zero, hneg_eq, h0_eq, hnorm_neg, inner_smul_right] at hneg
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  nlinarith [ht_pos, ht_half]

end Witness


end Papers.arxiv_2511_11122

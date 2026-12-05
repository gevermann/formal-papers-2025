module

/-
Source paper attribution (adapted work):
Adapted from Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang,
"Self-improving properties of weighted norm inequalities on metric measure spaces",
arXiv:2501.17651 (v1), https://arxiv.org/abs/2501.17651 (Copyright © 2025 the authors),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties
per Section 5). Lean 4 formalization adapted by AI; no endorsement by the authors is implied.
See Papers/arxiv_2501_17651/README.md.
-/

public import Papers.arxiv_2501_17651.Preliminaries

import TauCeti.MeasureTheory.Integral.Average

/-!
# Whitney Covering and Calderón–Zygmund Truncation

This module formalizes the first half of Section 5 (`\label{s.si_wne}`) of Kinnunen, Lehrbäck,
Vähäkangas, and Yang (`arXiv:2501.17651v1`), constructing bounded-overlap Whitney ball coverings of
nonempty proper open sets on open-ball doubling Borel-regular metric measure spaces, defining the
maximal superlevel set $E_t$ and the Whitney Calderón–Zygmund truncation $f_t$, and proving both
the almost-everywhere upper bound $f_t \le c_\mu^4 t$ and the complementary maximal domination
$\mathcal{M}f(x) \le c_\mu^5 \mathcal{M}f_t(x)$ for $x \in X \setminus E_t$.

## Main declarations

- `Papers.arxiv_2501_17651.whitneyRadius`, `Papers.arxiv_2501_17651.whitneyRadius_def`,
  `Papers.arxiv_2501_17651.whitneyRadius_nonneg`,
  `Papers.arxiv_2501_17651.whitneyRadius_pos_of_mem`,
  `Papers.arxiv_2501_17651.ball_eight_mul_whitneyRadius_subset`,
  `Papers.arxiv_2501_17651.ball_whitneyRadius_subset`,
  `Papers.arxiv_2501_17651.eight_mul_whitneyRadius_le_add_dist`: Whitney radius
  $r(x) = \frac{1}{8}\mathrm{dist}(x, X \setminus \Omega)$, strict positivity on proper open sets,
  safety inclusion $B(x, 8 r(x)) \subseteq \Omega$, and $1$-Lipschitz regularity of $8 r$.
- `Papers.arxiv_2501_17651.WhitneyBallCover`,
  `Papers.arxiv_2501_17651.WhitneyBallCover.infinite_centers`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.exists_whitneyBallCover`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.whitneyBallCover`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.exists_nat_whitneyBallCover_of_connectedSpace`,
  `Papers.arxiv_2501_17651.not_exists_nat_whitneyBallCover_int_singleton_zero`,
  `Papers.arxiv_2501_17651.nonempty_whitneyBallCover_int_singleton_zero`,
  `Papers.arxiv_2501_17651.exists_nat_whitneyBallCover_real_Ioo`: countable Whitney ball coverings
  with overlap multiplicity at most $c_\mu^4$, automatic infinitude of centers and
  $\mathbb{N}$-indexed coverings on connected spaces, and concrete benchmarks on
  $(\mathbb{Z}, |\cdot|, \mathrm{count})$ with $\Omega = \{0\}$ and $(\mathbb{R}, \mathrm{volume})$
  with $\Omega = (a, b)$.
- `Papers.arxiv_2501_17651.maxSuperlevelSet`, `Papers.arxiv_2501_17651.maxSuperlevelSet_def`,
  `Papers.arxiv_2501_17651.mem_maxSuperlevelSet_iff`,
  `Papers.arxiv_2501_17651.isOpen_maxSuperlevelSet`,
  `Papers.arxiv_2501_17651.measurableSet_maxSuperlevelSet`,
  `Papers.arxiv_2501_17651.uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet`,
  `Papers.arxiv_2501_17651.toReal_uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet`: open
  superlevel set $E_t = \{x \in X : \mathcal{M}f(x) > t\}$ of the uncentered maximal function.
- `Papers.arxiv_2501_17651.whitneyTruncation`,
  `Papers.arxiv_2501_17651.whitneyTruncation_of_notMem`,
  `Papers.arxiv_2501_17651.whitneyTruncation_of_mem`,
  `Papers.arxiv_2501_17651.whitneyTruncation_of_maxSuperlevelSet_eq_empty`,
  `Papers.arxiv_2501_17651.whitneyTruncation_of_maxSuperlevelSet_eq_univ`,
  `Papers.arxiv_2501_17651.setAverage_le_whitneyTruncation_of_mem_ball`,
  `Papers.arxiv_2501_17651.whitneyTruncation_nonneg`,
  `Papers.arxiv_2501_17651.measurable_whitneyTruncation`,
  `Papers.arxiv_2501_17651.aestronglyMeasurable_whitneyTruncation`: Whitney Calderón–Zygmund
  truncation $f_t$ at level $t$, evaluation identities, nonnegativity, and measurability.
- `Papers.arxiv_2501_17651.whitneyTruncation_le_on_maxSuperlevelSet`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_whitneyTruncation_le`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.uncenteredMaximalFunction_le_mul_whitneyTruncation`:
  pointwise bound $f_t \le c_\mu^4 t$ on $E_t$, almost-everywhere bound $f_t \le c_\mu^4 t$ on $X$,
  and domination $\mathcal{M}f(x) \le c_\mu^5 \mathcal{M}f_t(x)$ outside $E_t$.

## Source correspondence

- `arXiv:2501.17651v1`, Section 5 (`\label{s.si_wne}`):
  - `\label{l.whitney_dec}` with `\eqref{e.dist_est}` and `\eqref{e.cover_bound}` (lines 737–752):
    `Papers.arxiv_2501_17651.whitneyRadius`, `Papers.arxiv_2501_17651.WhitneyBallCover`,
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.exists_whitneyBallCover`,
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.whitneyBallCover`,
    `Papers.arxiv_2501_17651.IsOpenBallDoubling.exists_nat_whitneyBallCover_of_connectedSpace`,
    `Papers.arxiv_2501_17651.not_exists_nat_whitneyBallCover_int_singleton_zero`,
    `Papers.arxiv_2501_17651.nonempty_whitneyBallCover_int_singleton_zero`,
    `Papers.arxiv_2501_17651.exists_nat_whitneyBallCover_real_Ioo`.
  - Superlevel set $E_t$ and Whitney truncation `\eqref{d.ul}` (lines 779–802):
    `Papers.arxiv_2501_17651.maxSuperlevelSet`,
    `Papers.arxiv_2501_17651.isOpen_maxSuperlevelSet`, `Papers.arxiv_2501_17651.whitneyTruncation`,
    `Papers.arxiv_2501_17651.whitneyTruncation_of_notMem`,
    `Papers.arxiv_2501_17651.whitneyTruncation_of_maxSuperlevelSet_eq_empty`,
    `Papers.arxiv_2501_17651.whitneyTruncation_nonneg`,
    `Papers.arxiv_2501_17651.aestronglyMeasurable_whitneyTruncation`.
  - `\label{l.curious_dom}` (lines 806–872):
    - Part `\label{it.lambda_ineq}` (lines 811–812, 821–835):
      `Papers.arxiv_2501_17651.whitneyTruncation_le_on_maxSuperlevelSet`,
      `Papers.arxiv_2501_17651.IsOpenBallDoubling.ae_whitneyTruncation_le`.
    - Part `\label{it.star2}` (lines 814–816, 837–871):
      `IsOpenBallDoubling.uncenteredMaximalFunction_le_mul_whitneyTruncation`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17651

/-! ### 1. Whitney Covering of Proper Open Subsets -/

section WhitneyCovering

section WhitneyRadius

variable {X : Type*} [PseudoMetricSpace X]

/-- The Whitney radius `Metric.infDist x Ωᶜ / 8` associated with a subset `Ω` of a pseudometric
space `X` at `x : X`. -/
noncomputable def whitneyRadius (Ω : Set X) (x : X) : ℝ :=
  Metric.infDist x Ωᶜ / 8

/-- Definitional unfolding of `MeasureTheory.whitneyRadius`. -/
theorem whitneyRadius_def (Ω : Set X) (x : X) :
    whitneyRadius Ω x = Metric.infDist x Ωᶜ / 8 :=
  rfl

/-- The Whitney radius is everywhere nonnegative. -/
theorem whitneyRadius_nonneg (Ω : Set X) (x : X) :
    0 ≤ whitneyRadius Ω x :=
  div_nonneg Metric.infDist_nonneg (by norm_num)

/-- At every point `x` of an open set `Ω` with nonempty complement `Ωᶜ`, the Whitney radius
`whitneyRadius Ω x` is strictly positive. -/
theorem whitneyRadius_pos_of_mem {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩc_ne : Ωᶜ.Nonempty)
    {x : X} (hx : x ∈ Ω) :
    0 < whitneyRadius Ω x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  have hle : ε ≤ Metric.infDist x Ωᶜ :=
    (Metric.le_infDist hΩc_ne).mpr fun z hz ↦ by
      by_contra hlt
      exact hz (hball (by rw [Metric.mem_ball, dist_comm]; exact not_le.mp hlt))
  rw [whitneyRadius_def]
  linarith

/-- The `8`-dilated Whitney ball `Metric.ball x (8 * whitneyRadius Ω x)` is contained in `Ω`. -/
theorem ball_eight_mul_whitneyRadius_subset (Ω : Set X) (x : X) :
    Metric.ball x (8 * whitneyRadius Ω x) ⊆ Ω := by
  intro y hy
  by_contra hyc
  have hinf : Metric.infDist x Ωᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyc
  have hlt : dist x y < 8 * whitneyRadius Ω x := by rw [dist_comm]; exact Metric.mem_ball.mp hy
  rw [whitneyRadius_def] at hlt
  linarith

/-- The Whitney ball `Metric.ball x (whitneyRadius Ω x)` is contained in `Ω`. -/
theorem ball_whitneyRadius_subset (Ω : Set X) (x : X) :
    Metric.ball x (whitneyRadius Ω x) ⊆ Ω :=
  (Metric.ball_subset_ball (by linarith [whitneyRadius_nonneg Ω x])).trans
    (ball_eight_mul_whitneyRadius_subset Ω x)

/-- `1`-Lipschitz regularity of `8 * whitneyRadius Ω`:
`8 * whitneyRadius Ω x ≤ 8 * whitneyRadius Ω y + dist x y` for all `x, y : X`. -/
theorem eight_mul_whitneyRadius_le_add_dist (Ω : Set X) (x y : X) :
    8 * whitneyRadius Ω x ≤ 8 * whitneyRadius Ω y + dist x y := by
  rw [whitneyRadius_def, whitneyRadius_def]
  linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)]

end WhitneyRadius

/-- A countable Whitney ball covering of a subset `Ω` of a pseudometric space `X` by open balls of
radius `whitneyRadius Ω x` with pointwise overlap bounded by `cμ ^ 4`. -/
@[ext]
structure WhitneyBallCover {X : Type*} [PseudoMetricSpace X] (cμ : ℝ) (Ω : Set X) where
  /-- Countable set of Whitney ball centers inside `Ω`. -/
  centers : Set X
  /-- Countability of `centers`. -/
  countable : centers.Countable
  /-- Every center lies in `Ω`. -/
  centers_subset : centers ⊆ Ω
  /-- Every center has strictly positive Whitney radius. -/
  radius_pos : ∀ x ∈ centers, 0 < whitneyRadius Ω x
  /-- Every Whitney ball is contained in `Ω`. -/
  ball_subset : ∀ x ∈ centers, Metric.ball x (whitneyRadius Ω x) ⊆ Ω
  /-- The Whitney balls cover `Ω` with equality. -/
  iUnion_ball : (⋃ x ∈ centers, Metric.ball x (whitneyRadius Ω x)) = Ω
  /-- Every point of `Ω` belongs to only finitely many Whitney balls. -/
  finite_overlap : ∀ y ∈ Ω, {x ∈ centers | y ∈ Metric.ball x (whitneyRadius Ω x)}.Finite
  /-- Sum of indicator functions of the Whitney balls on `Ω` is bounded by `cμ ^ 4`. -/
  tsum_indicator_le : ∀ y ∈ Ω,
    (∑' x : centers,
      (Metric.ball x.1 (whitneyRadius Ω x.1)).indicator (1 : X → ℝ≥0∞) y) ≤
      ENNReal.ofReal (cμ ^ 4)

/-- On a connected pseudometric space `X`, the center set of any `WhitneyBallCover` of a nonempty
proper open subset `Ω` is infinite. -/
theorem WhitneyBallCover.infinite_centers {X : Type*} [PseudoMetricSpace X] [ConnectedSpace X]
    {cμ : ℝ} {Ω : Set X} (W : WhitneyBallCover cμ Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩc_ne : Ωᶜ.Nonempty) :
    W.centers.Infinite := by
  intro hfin
  let F : Finset X := hfin.toFinset
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  have hy₀_mem : y₀ ∈ ⋃ c ∈ W.centers, Metric.ball c (whitneyRadius Ω c) := by
    rwa [W.iUnion_ball]
  obtain ⟨c₀, hc₀, -⟩ := Set.mem_iUnion₂.mp hy₀_mem
  have hF_ne : F.Nonempty := ⟨c₀, hfin.mem_toFinset.mpr hc₀⟩
  let δ : ℝ := F.inf' hF_ne fun c ↦ 7 * whitneyRadius Ω c
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff hF_ne).mpr fun c hc ↦
      mul_pos (by norm_num) (W.radius_pos c (hfin.mem_toFinset.mp hc))
  have hΩ_eq : Ω = {y : X | δ ≤ Metric.infDist y Ωᶜ} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hy
      have hy_u : y ∈ ⋃ c ∈ W.centers, Metric.ball c (whitneyRadius Ω c) := by
        rwa [W.iUnion_ball]
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy_u
      have hδ_le : δ ≤ 7 * whitneyRadius Ω c := Finset.inf'_le _ (hfin.mem_toFinset.mpr hc)
      have hdyc : dist c y < whitneyRadius Ω c := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hyc
      have hlip := eight_mul_whitneyRadius_le_add_dist Ω c y
      rw [whitneyRadius_def Ω y] at hlip
      linarith
    · intro hle
      by_contra hyc
      have hinf0 : Metric.infDist y Ωᶜ ≤ dist y y :=
        Metric.infDist_le_dist_of_mem (show y ∈ Ωᶜ from hyc)
      rw [dist_self] at hinf0
      linarith
  have hΩ_closed : IsClosed Ω := by
    rw [hΩ_eq]
    exact isClosed_Ici.preimage (Metric.continuous_infDist_pt Ωᶜ)
  rcases isClopen_iff.mp ⟨hΩ_closed, hΩ_open⟩ with rfl | h_univ
  · exact Set.notMem_empty y₀ hy₀
  · exact Set.Nonempty.ne_empty hΩc_ne (compl_empty_iff.mpr h_univ)

namespace IsOpenBallDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {cμ : ℝ} {μ : Measure X}

private lemma card_le_of_subset_whitneyNet [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (hdoub : IsOpenBallDoubling cμ μ) {Ω S : Set X} (hS_sub : S ⊆ Ω)
    (hr_pos : ∀ x ∈ Ω, 0 < whitneyRadius Ω x)
    (hS_disj : S.Pairwise fun x y ↦
      Disjoint (ball x (whitneyRadius Ω x / 3)) (ball y (whitneyRadius Ω y / 3)))
    {y : X} (hy : y ∈ Ω) (F : Finset X)
    (hF : (F : Set X) ⊆ {x ∈ S | y ∈ ball x (whitneyRadius Ω x)}) :
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (cμ ^ 4) := by
  let r := whitneyRadius Ω
  have hry : 0 < r y := hr_pos y hy
  have h2ry : 0 < 2 * r y := by positivity
  have hsub1 : ∀ x ∈ F, ball x (r x / 3) ⊆ ball y (2 * r y) := by
    intro x hx z hz
    obtain ⟨hxS, hyx⟩ := hF hx
    have hdyx : dist y x < r x := mem_ball.mp hyx
    have hlip := eight_mul_whitneyRadius_le_add_dist Ω x y
    rw [dist_comm] at hlip
    have htri := dist_triangle z x y
    rw [dist_comm x y] at htri
    rw [mem_ball]
    linarith [mem_ball.mp hz, hr_pos x (hS_sub hxS)]
  have hsub2 : ∀ x ∈ F, ball y (2 * r y) ⊆ ball x ((2 : ℝ) ^ 4 * (r x / 3)) := by
    intro x hx z hz
    obtain ⟨hxS, hyx⟩ := hF hx
    rw [mem_ball]
    linarith [mem_ball.mp hyx, eight_mul_whitneyRadius_le_add_dist Ω y x, mem_ball.mp hz,
      dist_triangle z y x, hr_pos x (hS_sub hxS)]
  have hF_disj : (F : Set X).PairwiseDisjoint fun x ↦ ball x (r x / 3) :=
    fun u hu v hv huv ↦ hS_disj (hF hu).1 (hF hv).1 huv
  have hmul : (F.card : ℝ≥0∞) * μ (ball y (2 * r y)) ≤
      ENNReal.ofReal (cμ ^ 4) * μ (ball y (2 * r y)) := by
    calc (F.card : ℝ≥0∞) * μ (ball y (2 * r y))
      _ = ∑ _x ∈ F, μ (ball y (2 * r y)) := by simp
      _ ≤ ∑ x ∈ F, ENNReal.ofReal (cμ ^ 4) * μ (ball x (r x / 3)) :=
          Finset.sum_le_sum fun x hx ↦ (measure_mono (hsub2 x hx)).trans
            (hdoub.measure_ball_two_pow_mul_le 4 x
              (div_pos (hr_pos x (hS_sub (hF hx).1)) (by norm_num)))
      _ = ENNReal.ofReal (cμ ^ 4) * ∑ x ∈ F, μ (ball x (r x / 3)) := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (cμ ^ 4) * μ (⋃ x ∈ F, ball x (r x / 3)) := by
          rw [measure_biUnion_finset hF_disj fun _ _ ↦ isOpen_ball.measurableSet]
      _ ≤ ENNReal.ofReal (cμ ^ 4) * μ (ball y (2 * r y)) :=
          mul_le_mul_right (measure_mono (iUnion₂_subset hsub1)) _
  have hpos : μ (ball y (2 * r y)) ≠ 0 := IsBorelRegularMetricMeasure.measure_ball_ne_zero μ y h2ry
  have htop : μ (ball y (2 * r y)) ≠ ∞ := IsBorelRegularMetricMeasure.measure_ball_ne_top μ y h2ry
  calc (F.card : ℝ≥0∞)
    _ = (F.card : ℝ≥0∞) * μ (ball y (2 * r y)) * (μ (ball y (2 * r y)))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hpos htop, mul_one]
    _ ≤ ENNReal.ofReal (cμ ^ 4) * μ (ball y (2 * r y)) * (μ (ball y (2 * r y)))⁻¹ :=
        mul_le_mul_left hmul _
    _ = ENNReal.ofReal (cμ ^ 4) := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hpos htop, mul_one]

/-- **Countable Whitney ball covering theorem**: on an open-ball doubling, Borel-regular metric
measure space (with open sets measurable), every nonempty proper open set `Ω` admits a countable
Whitney ball covering `WhitneyBallCover cμ Ω` with overlap bounded by `cμ ^ 4`. -/
theorem exists_whitneyBallCover [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (hdoub : IsOpenBallDoubling cμ μ) {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩc_ne : Ωᶜ.Nonempty) :
    Nonempty (WhitneyBallCover cμ Ω) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hSep : SeparableSpace X := hdoub.separableSpace
  let r : X → ℝ := whitneyRadius Ω
  have hr_pos : ∀ x ∈ Ω, 0 < r x := fun x hx ↦ whitneyRadius_pos_of_mem hΩ_open hΩc_ne hx
  let P : Set (Set X) :=
    {T : Set X | T ⊆ Ω ∧ T.Pairwise fun x y ↦ Disjoint (ball x (r x / 3)) (ball y (r y / 3))}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hc _
    refine ⟨⋃₀ c, ⟨sUnion_subset fun T hT ↦ (hcP hT).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    intro x hx y hy hne
    obtain ⟨Tx, hTx, hxTx⟩ := mem_sUnion.mp hx
    obtain ⟨Ty, hTy, hyTy⟩ := mem_sUnion.mp hy
    rcases hc.total hTx hTy with hsub | hsub
    · exact (hcP hTy).2 (hsub hxTx) hyTy hne
    · exact (hcP hTx).2 hxTx (hsub hyTy) hne
  obtain ⟨S, _, hSP, hSmax⟩ := zorn_subset_nonempty P hchain {x₀}
    ⟨singleton_subset_iff.mpr hx₀, pairwise_singleton _ _⟩
  have hS_sub : S ⊆ Ω := hSP.1
  have hS_disj : S.Pairwise fun x y ↦ Disjoint (ball x (r x / 3)) (ball y (r y / 3)) := hSP.2
  have hS_count : S.Countable := by
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
    have hpick : ∀ x : S, ∃ d ∈ D, d ∈ ball x.1 (r x.1 / 3) := fun x ↦ by
      have hrx3 : 0 < r x.1 / 3 := div_pos (hr_pos x.1 (hS_sub x.2)) (by norm_num)
      obtain ⟨d, hdb, hdD⟩ := hDd.inter_open_nonempty _ isOpen_ball ⟨x.1, mem_ball_self hrx3⟩
      exact ⟨d, hdD, hdb⟩
    choose f hfD hfb using hpick
    let f' : S → D := fun x ↦ ⟨f x, hfD x⟩
    have hinj : Function.Injective f' := fun x y hxy ↦ by
      by_contra hne
      have hd := hS_disj x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
      have h1 := hfb x
      rw [show f x = f y from congrArg Subtype.val hxy] at h1
      exact Set.disjoint_left.mp hd h1 (hfb y)
    have : Countable D := hDc.to_subtype
    exact countable_coe_iff.mp (Function.Injective.countable hinj)
  have hcover : (⋃ x ∈ S, ball x (r x)) = Ω := by
    refine Subset.antisymm (iUnion₂_subset fun x _ ↦ ball_whitneyRadius_subset Ω x) fun y hy ↦ ?_
    by_contra hnot
    simp only [mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have hdisj_y : ∀ x ∈ S, Disjoint (ball y (r y / 3)) (ball x (r x / 3)) := fun x hx ↦ by
      rw [Set.disjoint_left]
      intro z hzy hzx
      have h1 : dist y z < r y / 3 := by rw [dist_comm]; exact mem_ball.mp hzy
      have hge : r x ≤ dist y x := not_lt.mp (by simpa only [mem_ball] using hnot x hx)
      linarith [dist_triangle y z x, mem_ball.mp hzx, eight_mul_whitneyRadius_le_add_dist Ω y x,
        hr_pos x (hS_sub hx)]
    have hmemP : S ∪ {y} ∈ P := by
      refine ⟨union_subset hS_sub (singleton_subset_iff.mpr hy), fun u hu v hv huv ↦ ?_⟩
      rcases hu with hu | rfl <;> rcases hv with hv | rfl
      · exact hS_disj hu hv huv
      · exact (hdisj_y u hu).symm
      · exact hdisj_y v hv
      · exact absurd rfl huv
    have hyS : y ∈ S := (hSmax hmemP subset_union_left) (mem_union_right S (mem_singleton y))
    exact hnot y hyS (mem_ball_self (hr_pos y hy))
  refine ⟨{
    centers := S
    countable := hS_count
    centers_subset := hS_sub
    radius_pos := fun x hx ↦ hr_pos x (hS_sub hx)
    ball_subset := fun x _ ↦ ball_whitneyRadius_subset Ω x
    iUnion_ball := hcover
    finite_overlap := fun y hy ↦ by
      by_contra hinf
      obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊cμ ^ 4⌋₊ + 1)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (card_le_of_subset_whitneyNet hdoub hS_sub hr_pos hS_disj hy F hF_sub)
      rw [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hdoub.pos.le 4)] at htr
      have := Nat.le_floor htr
      omega
    tsum_indicator_le := fun y hy ↦ by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun G ↦ ?_
      let G' : Finset S := G.filter fun x ↦ y ∈ ball x.1 (r x.1)
      let F : Finset X := G'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hF_sub : (F : Set X) ⊆ {x ∈ S | y ∈ ball x (r x)} := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
        exact ⟨u.2, (Finset.mem_filter.mp hu).2⟩
      have hsum_eq :
          (∑ x ∈ G, (ball x.1 (r x.1)).indicator (1 : X → ℝ≥0∞) y) = (F.card : ℝ≥0∞) := by
        rw [show (∑ x ∈ G, (ball x.1 (r x.1)).indicator (1 : X → ℝ≥0∞) y) =
            ∑ _x ∈ G', (1 : ℝ≥0∞) by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hxy : y ∈ ball x.1 (r x.1) <;> simp [hxy]]
        simp [F]
      rw [hsum_eq]
      exact card_le_of_subset_whitneyNet hdoub hS_sub hr_pos hS_disj hy F hF_sub
  }⟩

/-- Chosen `WhitneyBallCover cμ Ω` of a nonempty proper open set `Ω` on an open-ball doubling,
Borel-regular metric measure space. -/
noncomputable def whitneyBallCover [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (hdoub : IsOpenBallDoubling cμ μ) {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩc_ne : Ωᶜ.Nonempty) :
    WhitneyBallCover cμ Ω :=
  (hdoub.exists_whitneyBallCover hΩ_open hΩ_ne hΩc_ne).some

/-- **$\mathbb{N}$-indexed Whitney ball covering on connected spaces**: when `X` is connected,
every nonempty proper open set `Ω` admits an `ℕ`-indexed sequence of Whitney balls covering `Ω`
with overlap sum bounded by `cμ ^ 4`. -/
theorem exists_nat_whitneyBallCover_of_connectedSpace [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] [ConnectedSpace X] (hdoub : IsOpenBallDoubling cμ μ)
    {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩc_ne : Ωᶜ.Nonempty) :
    ∃ x : ℕ → X,
      (∀ i, x i ∈ Ω) ∧
      (∀ i, Metric.ball (x i) (whitneyRadius Ω (x i)) ⊆ Ω) ∧
      Ω = (⋃ i : ℕ, Metric.ball (x i) (whitneyRadius Ω (x i))) ∧
      ∀ y ∈ Ω,
        (∑' i : ℕ, (Metric.ball (x i) (whitneyRadius Ω (x i))).indicator (1 : X → ℝ≥0∞) y) ≤
          ENNReal.ofReal (cμ ^ 4) := by
  let W := hdoub.whitneyBallCover hΩ_open hΩ_ne hΩc_ne
  have hinf : Infinite W.centers :=
    W.centers.infinite_coe_iff.mpr (W.infinite_centers hΩ_open hΩ_ne hΩc_ne)
  have hcnt : Countable W.centers := W.countable.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := W.centers)
  refine ⟨fun i ↦ (e i).1, fun i ↦ W.centers_subset (e i).2,
    fun i ↦ W.ball_subset (e i).1 (e i).2, ?_, ?_⟩
  · calc Ω
      _ = ⋃ c ∈ W.centers, Metric.ball c (whitneyRadius Ω c) := W.iUnion_ball.symm
      _ = ⋃ c : W.centers, Metric.ball c.1 (whitneyRadius Ω c.1) := Set.biUnion_eq_iUnion _ _
      _ = ⋃ i : ℕ, Metric.ball (e i).1 (whitneyRadius Ω (e i).1) := e.iSup_comp.symm
  · intro y hy
    rw [e.tsum_eq fun c : W.centers ↦
      (Metric.ball c.1 (whitneyRadius Ω c.1)).indicator (1 : X → ℝ≥0∞) y]
    exact W.tsum_indicator_le y hy

end IsOpenBallDoubling

/-- On `(ℤ, |·|, Measure.count)`, the singleton `{0}` is a nonempty proper open set, yet no
`ℕ`-indexed family of positive-radius open balls contained in `{0}` can have finite overlap at `0`.
-/
theorem not_exists_nat_whitneyBallCover_int_singleton_zero :
    (IsOpen ({0} : Set ℤ) ∧ ({0} : Set ℤ).Nonempty ∧ (({0} : Set ℤ)ᶜ).Nonempty) ∧
    ¬ ∃ (x : ℕ → ℤ) (r : ℕ → ℝ) (C : ℝ),
      (∀ i, 0 < r i) ∧
      (∀ i, Metric.ball (x i) (r i) ⊆ ({0} : Set ℤ)) ∧
      (∀ i, r i = Metric.infDist (x i) ({0} : Set ℤ)ᶜ / 8) ∧
      ({0} : Set ℤ) = (⋃ i : ℕ, Metric.ball (x i) (r i)) ∧
      ∀ y ∈ ({0} : Set ℤ),
        (∑' i : ℕ, (Metric.ball (x i) (r i)).indicator (1 : ℤ → ℝ≥0∞) y) ≤ ENNReal.ofReal C := by
  refine ⟨⟨isOpen_discrete ({0} : Set ℤ), Set.singleton_nonempty 0, ⟨1, by simp⟩⟩, ?_⟩
  rintro ⟨x, r, C, hr_pos, hball_sub, -, -, htsum⟩
  have hx0 : ∀ i : ℕ, (0 : ℤ) ∈ Metric.ball (x i) (r i) := fun i ↦ by
    have hmem : x i ∈ Metric.ball (x i) (r i) := Metric.mem_ball_self (hr_pos i)
    have hxi : x i = 0 := Set.mem_singleton_iff.mp (hball_sub i hmem)
    rwa [← hxi]
  let N : ℕ := ⌊max C 0⌋₊ + 1
  have hN_le : (N : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    calc (N : ℝ≥0∞)
      _ = ∑ i ∈ Finset.range N,
            (Metric.ball (x i) (r i)).indicator (1 : ℤ → ℝ≥0∞) 0 := by
          have h1 : ∀ i ∈ Finset.range N,
              (Metric.ball (x i) (r i)).indicator (1 : ℤ → ℝ≥0∞) 0 = 1 :=
            fun i _ ↦ Set.indicator_of_mem (hx0 i) _
          rw [Finset.sum_congr rfl h1]
          simp
      _ ≤ ∑' i : ℕ, (Metric.ball (x i) (r i)).indicator (1 : ℤ → ℝ≥0∞) 0 :=
          sum_le_tsum (Finset.range N)
      _ ≤ ENNReal.ofReal C := htsum 0 (Set.mem_singleton 0)
  have hC_lt : ENNReal.ofReal C < (N : ℝ≥0∞) := by
    have hlt_real : max C 0 < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (max C 0)
    calc ENNReal.ofReal C
      _ ≤ ENNReal.ofReal (max C 0) := ENNReal.ofReal_le_ofReal (le_max_left C 0)
      _ < ENNReal.ofReal (N : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (N : ℝ))).mpr hlt_real
      _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  exact not_lt_of_ge hN_le hC_lt

/-- On `(ℤ, |·|, Measure.count)`, the singleton `{0}` admits a countable `WhitneyBallCover` with
doubling constant `4`. -/
theorem nonempty_whitneyBallCover_int_singleton_zero :
    Nonempty (WhitneyBallCover 4 ({0} : Set ℤ)) := by
  have := isBorelRegularMetricMeasure_int_count
  exact isOpenBallDoubling_four_int_count.exists_whitneyBallCover
    (isOpen_discrete ({0} : Set ℤ)) (Set.singleton_nonempty 0) ⟨1, by simp⟩

/-- On `(ℝ, volume)`, every nonempty open interval `Set.Ioo a b` (`a < b`) admits an `ℕ`-indexed
Whitney ball covering with overlap sum at most `16`. -/
theorem exists_nat_whitneyBallCover_real_Ioo {a b : ℝ} (hab : a < b) :
    ∃ x : ℕ → ℝ,
      (∀ i, x i ∈ Set.Ioo a b) ∧
      (∀ i, Metric.ball (x i) (whitneyRadius (Set.Ioo a b) (x i)) ⊆ Set.Ioo a b) ∧
      Set.Ioo a b = (⋃ i : ℕ, Metric.ball (x i) (whitneyRadius (Set.Ioo a b) (x i))) ∧
      ∀ y ∈ Set.Ioo a b,
        (∑' i : ℕ,
          (Metric.ball (x i) (whitneyRadius (Set.Ioo a b) (x i))).indicator
            (1 : ℝ → ℝ≥0∞) y) ≤ 16 := by
  have := isBorelRegularMetricMeasure_real_volume
  simpa only [show ENNReal.ofReal ((2 : ℝ) ^ 4) = 16 by norm_num] using
    isOpenBallDoubling_two_real_volume.exists_nat_whitneyBallCover_of_connectedSpace
      isOpen_Ioo (Set.nonempty_Ioo.mpr hab) ⟨a, by simp⟩

end WhitneyCovering

/-! ### 2. Maximal Superlevel Sets and Calderón–Zygmund Truncation -/

section Truncation

section SuperlevelSet

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The `t`-superlevel set `{x : X | ENNReal.ofReal t < TauCeti.uncenteredMaximalFunction μ f x}`
of the uncentered Hardy–Littlewood maximal function. -/
def maxSuperlevelSet (μ : Measure X) (f : X → F) (t : ℝ) : Set X :=
  {x : X | ENNReal.ofReal t < TauCeti.uncenteredMaximalFunction μ f x}

/-- Definitional unfolding of `MeasureTheory.maxSuperlevelSet`. -/
theorem maxSuperlevelSet_def (μ : Measure X) (f : X → F) (t : ℝ) :
    maxSuperlevelSet μ f t =
      {x : X | ENNReal.ofReal t < TauCeti.uncenteredMaximalFunction μ f x} :=
  rfl

@[simp, grind =]
theorem mem_maxSuperlevelSet_iff {μ : Measure X} {f : X → F} {t : ℝ} {x : X} :
    x ∈ maxSuperlevelSet μ f t ↔
      ENNReal.ofReal t < TauCeti.uncenteredMaximalFunction μ f x :=
  Iff.rfl

/-- Every superlevel set `maxSuperlevelSet μ f t` of the uncentered maximal function is open. -/
theorem isOpen_maxSuperlevelSet (μ : Measure X) (f : X → F) (t : ℝ) :
    IsOpen (maxSuperlevelSet μ f t) :=
  (TauCeti.lowerSemicontinuous_uncenteredMaximalFunction μ f).isOpen_preimage (ENNReal.ofReal t)

/-- On any pseudometric space with measurable open sets, `maxSuperlevelSet μ f t` is measurable. -/
theorem measurableSet_maxSuperlevelSet [OpensMeasurableSpace X] (μ : Measure X) (f : X → F)
    (t : ℝ) :
    MeasurableSet (maxSuperlevelSet μ f t) :=
  (isOpen_maxSuperlevelSet μ f t).measurableSet

/-- Outside `maxSuperlevelSet μ f t`, the uncentered maximal function is bounded by
`ENNReal.ofReal t`. -/
theorem uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet {μ : Measure X} {f : X → F}
    {t : ℝ} {x : X} (hx : x ∉ maxSuperlevelSet μ f t) :
    TauCeti.uncenteredMaximalFunction μ f x ≤ ENNReal.ofReal t :=
  not_lt.mp (by simpa only [mem_maxSuperlevelSet_iff] using hx)

/-- Outside `maxSuperlevelSet μ f t`, for `0 ≤ t`, the real value
`(TauCeti.uncenteredMaximalFunction μ f x).toReal` is bounded by `t`. -/
theorem toReal_uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet {μ : Measure X} {f : X → F}
    {t : ℝ} {x : X} (hx : x ∉ maxSuperlevelSet μ f t) (ht : 0 ≤ t) :
    (TauCeti.uncenteredMaximalFunction μ f x).toReal ≤ t :=
  ENNReal.toReal_le_of_le_ofReal ht (uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet hx)

end SuperlevelSet

private lemma bddAbove_range_whitneyIndicator {X : Type*} [PseudoMetricSpace X] {cμ : ℝ}
    {Ω : Set X} (W : WhitneyBallCover cμ Ω) (g : W.centers → ℝ) (x : X) :
    BddAbove (Set.range fun c : W.centers ↦
      (Metric.ball c.1 (whitneyRadius Ω c.1)).indicator (fun _ ↦ g c) x) := by
  by_cases hx : x ∈ Ω
  · let Sx : Set W.centers := {c : W.centers | x ∈ Metric.ball c.1 (whitneyRadius Ω c.1)}
    have himg : Subtype.val '' Sx = {z ∈ W.centers | x ∈ Metric.ball z (whitneyRadius Ω z)} := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, hzx, rfl⟩; exact ⟨hz, hzx⟩
      · rintro ⟨hz, hzx⟩; exact ⟨⟨z, hz⟩, hzx, rfl⟩
    have hSx_fin : Sx.Finite :=
      Set.Finite.of_finite_image (by rw [himg]; exact W.finite_overlap x hx)
        Subtype.val_injective.injOn
    have hfin : (insert (0 : ℝ) (g '' Sx)).Finite := (hSx_fin.image g).insert 0
    refine hfin.subset ?_ |>.bddAbove
    rintro _ ⟨c, rfl⟩
    dsimp only
    by_cases hxc : x ∈ Metric.ball c.1 (whitneyRadius Ω c.1)
    · rw [Set.indicator_of_mem hxc]
      exact Set.mem_insert_of_mem _ ⟨c, hxc, rfl⟩
    · rw [Set.indicator_of_notMem hxc]
      exact Set.mem_insert 0 _
  · refine (Set.finite_singleton (0 : ℝ)).subset ?_ |>.bddAbove
    rintro _ ⟨c, rfl⟩
    have hxc : x ∉ Metric.ball c.1 (whitneyRadius Ω c.1) :=
      fun hmem ↦ hx (W.ball_subset c.1 c.2 hmem)
    simp [hxc]

section WhitneyTruncationAPI

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {cμ : ℝ} {μ : Measure X} [IsBorelRegularMetricMeasure μ]

/-- The Whitney Calderón–Zygmund truncation `f_t` of `f : X → ℝ` at level `t : ℝ`. When
`E := maxSuperlevelSet μ f t` is nonempty with nonempty complement, `whitneyTruncation hdoub f t x`
equals the supremum of integral averages `⨍_{B_c} f dμ` over all Whitney balls `B_c` of
`hdoub.whitneyBallCover` containing `x` for `x ∈ E`, and equals `f x` outside `E`; otherwise (in
particular when `E = ∅`) it equals `f x` everywhere. -/
noncomputable def whitneyTruncation (hdoub : IsOpenBallDoubling cμ μ) (f : X → ℝ) (t : ℝ)
    (x : X) : ℝ := by
  classical
  exact if h : (maxSuperlevelSet μ f t).Nonempty ∧ (maxSuperlevelSet μ f t)ᶜ.Nonempty then
    if x ∈ maxSuperlevelSet μ f t then
      let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) h.1 h.2
      ⨆ c : W.centers,
        (Metric.ball c.1 (whitneyRadius (maxSuperlevelSet μ f t) c.1)).indicator
          (fun _ ↦ ⨍ y in Metric.ball c.1 (whitneyRadius (maxSuperlevelSet μ f t) c.1), f y ∂μ) x
    else f x
  else f x

@[simp, grind =]
theorem whitneyTruncation_of_notMem (hdoub : IsOpenBallDoubling cμ μ) (f : X → ℝ) (t : ℝ) {x : X}
    (hx : x ∉ maxSuperlevelSet μ f t) :
    whitneyTruncation hdoub f t x = f x := by
  classical
  simp [whitneyTruncation, hx]

/-- Inside `E := maxSuperlevelSet μ f t` (when `E` and `Eᶜ` are nonempty), `whitneyTruncation`
evaluates to the supremum of Whitney-ball integral averages over `hdoub.whitneyBallCover`. -/
theorem whitneyTruncation_of_mem (hdoub : IsOpenBallDoubling cμ μ) (f : X → ℝ) (t : ℝ)
    (hne : (maxSuperlevelSet μ f t).Nonempty) (hc : (maxSuperlevelSet μ f t)ᶜ.Nonempty) {x : X}
    (hx : x ∈ maxSuperlevelSet μ f t) :
    whitneyTruncation hdoub f t x =
      let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne hc
      ⨆ c : W.centers,
        (Metric.ball c.1 (whitneyRadius (maxSuperlevelSet μ f t) c.1)).indicator
          (fun _ ↦ ⨍ y in Metric.ball c.1 (whitneyRadius (maxSuperlevelSet μ f t) c.1), f y ∂μ)
          x := by
  classical
  have h : (maxSuperlevelSet μ f t).Nonempty ∧ (maxSuperlevelSet μ f t)ᶜ.Nonempty := ⟨hne, hc⟩
  simp [whitneyTruncation, h, hx]

/-- When `maxSuperlevelSet μ f t = ∅`, the Whitney truncation `whitneyTruncation hdoub f t` equals
`f` everywhere. -/
theorem whitneyTruncation_of_maxSuperlevelSet_eq_empty (hdoub : IsOpenBallDoubling cμ μ)
    (f : X → ℝ) {t : ℝ} (hempty : maxSuperlevelSet μ f t = ∅) :
    whitneyTruncation hdoub f t = f := by
  ext x
  exact whitneyTruncation_of_notMem hdoub f t (by simp [hempty])

/-- When `maxSuperlevelSet μ f t = Set.univ`, the Whitney truncation `whitneyTruncation hdoub f t`
equals `f` everywhere. -/
theorem whitneyTruncation_of_maxSuperlevelSet_eq_univ (hdoub : IsOpenBallDoubling cμ μ) (f : X → ℝ)
    {t : ℝ} (huniv : maxSuperlevelSet μ f t = Set.univ) :
    whitneyTruncation hdoub f t = f := by
  classical
  ext x
  have hnot : ¬ ((maxSuperlevelSet μ f t).Nonempty ∧ (maxSuperlevelSet μ f t)ᶜ.Nonempty) := by
    simp [huniv]
  simp [whitneyTruncation, hnot]

/-- At any point `x` belonging to a Whitney ball `B_c` of `hdoub.whitneyBallCover`, the integral
average `⨍_{B_c} f dμ` is bounded above by `whitneyTruncation hdoub f t x`. -/
theorem setAverage_le_whitneyTruncation_of_mem_ball (hdoub : IsOpenBallDoubling cμ μ) (f : X → ℝ)
    (t : ℝ) (hne : (maxSuperlevelSet μ f t).Nonempty) (hc : (maxSuperlevelSet μ f t)ᶜ.Nonempty)
    {c x : X}
    (hcW : c ∈ (hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne hc).centers)
    (hx : x ∈ Metric.ball c (whitneyRadius (maxSuperlevelSet μ f t) c)) :
    ⨍ y in Metric.ball c (whitneyRadius (maxSuperlevelSet μ f t) c), f y ∂μ ≤
      whitneyTruncation hdoub f t x := by
  let E := maxSuperlevelSet μ f t
  let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne hc
  rw [whitneyTruncation_of_mem hdoub f t hne hc (W.ball_subset c hcW hx)]
  have hbdd := bddAbove_range_whitneyIndicator W
    (fun z : W.centers ↦ ⨍ y in Metric.ball z.1 (whitneyRadius E z.1), f y ∂μ) x
  simpa only [Set.indicator_of_mem hx] using le_ciSup hbdd (⟨c, hcW⟩ : W.centers)

/-- Pointwise nonnegativity of `f` is preserved by `whitneyTruncation hdoub f t`. -/
theorem whitneyTruncation_nonneg (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (t : ℝ) (x : X) :
    0 ≤ whitneyTruncation hdoub f t x := by
  by_cases hx : x ∈ maxSuperlevelSet μ f t
  · by_cases hc : (maxSuperlevelSet μ f t)ᶜ.Nonempty
    · have hne : (maxSuperlevelSet μ f t).Nonempty := ⟨x, hx⟩
      let E := maxSuperlevelSet μ f t
      let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne hc
      have hx_u : x ∈ ⋃ z ∈ W.centers, Metric.ball z (whitneyRadius E z) := by
        rwa [W.iUnion_ball]
      obtain ⟨c, hcW, hxc⟩ := Set.mem_iUnion₂.mp hx_u
      have havg_nn : 0 ≤ ⨍ y in Metric.ball c (whitneyRadius E c), f y ∂μ := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
          (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ hf y)
      exact havg_nn.trans (setAverage_le_whitneyTruncation_of_mem_ball hdoub f t hne hc hcW hxc)
    · rw [whitneyTruncation_of_maxSuperlevelSet_eq_univ hdoub f
        (Set.not_nonempty_iff_eq_empty.mp hc |> compl_empty_iff.mp)]
      exact hf x
  · rw [whitneyTruncation_of_notMem hdoub f t hx]
    exact hf x

private lemma exists_measurable_piecewise_whitneyTruncation (hdoub : IsOpenBallDoubling cμ μ)
    (f : X → ℝ) (t : ℝ) :
    ∃ (s : Set X) (u : X → ℝ) (_ : DecidablePred (· ∈ s)),
      MeasurableSet s ∧ Measurable u ∧ whitneyTruncation hdoub f t = s.piecewise u f := by
  classical
  by_cases h : (maxSuperlevelSet μ f t).Nonempty ∧ (maxSuperlevelSet μ f t)ᶜ.Nonempty
  · let E := maxSuperlevelSet μ f t
    let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) h.1 h.2
    have hcnt : Countable W.centers := W.countable.to_subtype
    refine ⟨E, fun x ↦ ⨆ c : W.centers,
        (Metric.ball c.1 (whitneyRadius E c.1)).indicator
          (fun _ ↦ ⨍ y in Metric.ball c.1 (whitneyRadius E c.1), f y ∂μ) x, inferInstance,
      measurableSet_maxSuperlevelSet μ f t,
      Measurable.iSup fun _ ↦ measurable_const.indicator Metric.isOpen_ball.measurableSet, ?_⟩
    ext x
    by_cases hx : x ∈ E
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      exact whitneyTruncation_of_mem hdoub f t h.1 h.2 hx
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact whitneyTruncation_of_notMem hdoub f t hx
  · refine ⟨∅, 0, inferInstance, MeasurableSet.empty, measurable_const, ?_⟩
    ext x
    simp [whitneyTruncation, h]

/-- Borel measurability of `f` implies Borel measurability of `whitneyTruncation hdoub f t`. -/
theorem measurable_whitneyTruncation (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf : Measurable f) (t : ℝ) :
    Measurable (whitneyTruncation hdoub f t) := by
  obtain ⟨s, u, _, hs, hu, heq⟩ := exists_measurable_piecewise_whitneyTruncation hdoub f t
  rw [heq]
  exact Measurable.piecewise hs hu hf

/-- Almost-everywhere strong measurability of `f` with respect to any measure `ν` on `X` is
preserved by `whitneyTruncation hdoub f t`. -/
theorem aestronglyMeasurable_whitneyTruncation {ν : Measure X} (hdoub : IsOpenBallDoubling cμ μ)
    {f : X → ℝ} (hf : AEStronglyMeasurable f ν) (t : ℝ) :
    AEStronglyMeasurable (whitneyTruncation hdoub f t) ν := by
  obtain ⟨s, u, _, hs, hu, heq⟩ := exists_measurable_piecewise_whitneyTruncation hdoub f t
  rw [heq]
  exact AEStronglyMeasurable.piecewise hs.nullMeasurableSet
    hu.stronglyMeasurable.aestronglyMeasurable hf.restrict

end WhitneyTruncationAPI

end Truncation

/-! ### 3. Pointwise and Maximal Domination Estimates -/

section Domination

/-- Whenever `0 ≤ t` and `maxSuperlevelSet μ f t ≠ Set.univ`, the Whitney truncation satisfies
`whitneyTruncation hdoub f t x ≤ cμ ^ 4 * t` at every point `x ∈ maxSuperlevelSet μ f t`. -/
theorem whitneyTruncation_le_on_maxSuperlevelSet {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {cμ : ℝ} {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hEt : maxSuperlevelSet μ f t ≠ Set.univ) {x : X}
    (hx : x ∈ maxSuperlevelSet μ f t) :
    whitneyTruncation hdoub f t x ≤ cμ ^ 4 * t := by
  let E := maxSuperlevelSet μ f t
  have hne : E.Nonempty := ⟨x, hx⟩
  have hc : Eᶜ.Nonempty := Set.nonempty_compl.mpr hEt
  let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne hc
  have hx_u : x ∈ ⋃ z ∈ W.centers, Metric.ball z (whitneyRadius E z) := by
    rwa [W.iUnion_ball]
  obtain ⟨c₀, hc₀, -⟩ := Set.mem_iUnion₂.mp hx_u
  have hW_ne : Nonempty W.centers := ⟨⟨c₀, hc₀⟩⟩
  have hcμ4 : 0 ≤ cμ ^ 4 := pow_nonneg hdoub.pos.le 4
  have hrhs_nn : 0 ≤ cμ ^ 4 * t := mul_nonneg hcμ4 ht
  rw [whitneyTruncation_of_mem hdoub f t hne hc hx]
  refine ciSup_le fun c ↦ ?_
  by_cases hxc : x ∈ Metric.ball c.1 (whitneyRadius E c.1)
  · rw [Set.indicator_of_mem hxc]
    let rc := whitneyRadius E c.1
    have hrc : 0 < rc := W.radius_pos c.1 c.2
    have h16rc : 0 < (2 : ℝ) ^ 4 * rc := by positivity
    let B := Metric.ball c.1 ((2 : ℝ) ^ 4 * rc)
    have hinf_lt : Metric.infDist c.1 Eᶜ < (2 : ℝ) ^ 4 * rc := by
      have heq : Metric.infDist c.1 Eᶜ = 8 * rc := by dsimp only [rc]; rw [whitneyRadius_def]; ring
      linarith
    obtain ⟨z, hzEc, hdz⟩ := (Metric.infDist_lt_iff hc).mp hinf_lt
    have hzB : z ∈ B := by rw [Metric.mem_ball, dist_comm]; exact hdz
    have hsub : Metric.ball c.1 rc ⊆ B := Metric.ball_subset_ball (by linarith)
    have hB_top : μ B ≠ ∞ := IsBorelRegularMetricMeasure.measure_ball_ne_top μ c.1 h16rc
    have hdiv_le : μ B / μ (Metric.ball c.1 rc) ≤ ENNReal.ofReal (cμ ^ 4) :=
      ENNReal.div_le_of_le_mul (hdoub.measure_ball_two_pow_mul_le 4 c.1 hrc)
    have hofReal :
        ENNReal.ofReal (⨍ y in Metric.ball c.1 rc, f y ∂μ) ≤ ENNReal.ofReal (cμ ^ 4 * t) := by
      calc ENNReal.ofReal (⨍ y in Metric.ball c.1 rc, f y ∂μ)
        _ ≤ ENNReal.ofReal |⨍ y in Metric.ball c.1 rc, f y ∂μ| :=
            ENNReal.ofReal_le_ofReal (le_abs_self _)
        _ = ‖⨍ y in Metric.ball c.1 rc, f y ∂μ‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
        _ ≤ ⨍⁻ y in Metric.ball c.1 rc, ‖f y‖ₑ ∂μ :=
            TauCeti.enorm_setAverage_le_setLAverage μ f _
        _ ≤ μ B / μ (Metric.ball c.1 rc) * ⨍⁻ y in B, ‖f y‖ₑ ∂μ :=
            TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub hB_top
        _ ≤ ENNReal.ofReal (cμ ^ 4) * TauCeti.uncenteredMaximalFunction μ f z :=
            mul_le_mul' hdiv_le (TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hzB)
        _ ≤ ENNReal.ofReal (cμ ^ 4) * ENNReal.ofReal t :=
            mul_le_mul_right (uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet hzEc) _
        _ = ENNReal.ofReal (cμ ^ 4 * t) := (ENNReal.ofReal_mul hcμ4).symm
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hofReal
  · rw [Set.indicator_of_notMem hxc]
    exact hrhs_nn

namespace IsOpenBallDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {cμ : ℝ} {μ : Measure X}

/-- **Almost-everywhere upper bound on the Whitney truncation**: for any nonnegative essentially
bounded `f : X → ℝ` with bounded support and any `0 < t` with `maxSuperlevelSet μ f t ≠ Set.univ`,
`whitneyTruncation hdoub f t x ≤ cμ ^ 4 * t` for `μ`-almost every `x : X`. -/
theorem ae_whitneyTruncation_le [OpensMeasurableSpace X] [IsBorelRegularMetricMeasure μ]
    (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ} (hf_bdd : MemLp f ⊤ μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : HasBoundedSupport f) {t : ℝ} (ht : 0 < t)
    (hEt : maxSuperlevelSet μ f t ≠ Set.univ) :
    ∀ᵐ x ∂μ, whitneyTruncation hdoub f t x ≤ cμ ^ 4 * t := by
  filter_upwards [hdoub.ae_le_toReal_uncenteredMaximalFunction hf_bdd hf_supp hf_nn] with x hx_leb
  by_cases hx : x ∈ maxSuperlevelSet μ f t
  · exact whitneyTruncation_le_on_maxSuperlevelSet hdoub ht.le hEt hx
  · rw [whitneyTruncation_of_notMem hdoub f t hx]
    have hle_t : f x ≤ t :=
      hx_leb.trans (toReal_uncenteredMaximalFunction_le_of_notMem_maxSuperlevelSet hx ht.le)
    have h1_le : 1 ≤ cμ ^ 4 := one_le_pow₀ hdoub.one_le
    nlinarith

private lemma setLIntegral_ball_inter_le_whitneyTruncation [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf_bdd : MemLp f ⊤ μ) (hf_nn : ∀ x, 0 ≤ f x) {t : ℝ}
    (hne : (maxSuperlevelSet μ f t).Nonempty) {x z : X} {r : ℝ}
    (hx : x ∉ maxSuperlevelSet μ f t) (hxz : x ∈ Metric.ball z r)
    (c : (hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne ⟨x, hx⟩).centers) :
    ∫⁻ y in Metric.ball z r ∩ Metric.ball c.1 (whitneyRadius (maxSuperlevelSet μ f t) c.1),
        ‖f y‖ₑ ∂μ ≤
      ∫⁻ y in Metric.ball z (2 * r) ∩
          Metric.ball c.1 (whitneyRadius (maxSuperlevelSet μ f t) c.1),
        ‖whitneyTruncation hdoub f t y‖ₑ ∂μ := by
  let E := maxSuperlevelSet μ f t
  let Bc := Metric.ball c.1 (whitneyRadius E c.1)
  by_cases hinter : (Metric.ball z r ∩ Bc).Nonempty
  · obtain ⟨w, hw1, hwc⟩ := hinter
    have hBc_sub : Bc ⊆ Metric.ball z (2 * r) := by
      intro y hyc
      have hinf : 8 * whitneyRadius E c.1 ≤ dist c.1 x := by
        have hle : Metric.infDist c.1 Eᶜ ≤ dist c.1 x :=
          Metric.infDist_le_dist_of_mem (show x ∈ Eᶜ from hx)
        rw [whitneyRadius_def]
        linarith
      have hd1 : dist c.1 w < whitneyRadius E c.1 := by rw [dist_comm]; exact mem_ball.mp hwc
      have hd2 : dist w z < r := mem_ball.mp hw1
      have hd3 : dist z x < r := by rw [dist_comm]; exact mem_ball.mp hxz
      have hd4 : dist y c.1 < whitneyRadius E c.1 := mem_ball.mp hyc
      rw [mem_ball]
      linarith [Metric.pos_of_mem_ball hxz, dist_triangle c.1 w x, dist_triangle w z x,
        dist_triangle y c.1 z, dist_triangle c.1 w z]
    have hrc : 0 < whitneyRadius E c.1 :=
      (hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne ⟨x, hx⟩).radius_pos c.1 c.2
    have hBc_top : μ Bc ≠ ∞ := IsBorelRegularMetricMeasure.measure_ball_ne_top μ c.1 hrc
    have hfin : IsFiniteMeasure (μ.restrict Bc) := isFiniteMeasure_restrict.mpr hBc_top
    have hf_on : IntegrableOn f Bc μ :=
      memLp_one_iff_integrable.mp ((hf_bdd.restrict Bc).mono_exponent le_top)
    have havg_eq : ∫⁻ y in Bc, ‖f y‖ₑ ∂μ = ENNReal.ofReal (⨍ y in Bc, f y ∂μ) * μ Bc := by
      have hnorm_eq : (⨍ y in Bc, ‖f y‖ ∂μ) = ⨍ y in Bc, f y ∂μ :=
        setAverage_congr_fun isOpen_ball.measurableSet
          (.of_forall fun y _ ↦ Real.norm_of_nonneg (hf_nn y))
      rw [← measure_mul_setLAverage _ hBc_top,
        TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hf_on, hnorm_eq, mul_comm]
    calc ∫⁻ y in Metric.ball z r ∩ Bc, ‖f y‖ₑ ∂μ
      _ ≤ ∫⁻ y in Bc, ‖f y‖ₑ ∂μ := lintegral_mono_set Set.inter_subset_right
      _ = ∫⁻ _y in Bc, ENNReal.ofReal (⨍ u in Bc, f u ∂μ) ∂μ := by rw [havg_eq, setLIntegral_const]
      _ ≤ ∫⁻ y in Bc, ‖whitneyTruncation hdoub f t y‖ₑ ∂μ := by
          refine setLIntegral_mono' isOpen_ball.measurableSet fun y hyc ↦ ?_
          rw [Real.eNorm_eq_ofReal (whitneyTruncation_nonneg hdoub hf_nn t y)]
          exact ENNReal.ofReal_le_ofReal
            (setAverage_le_whitneyTruncation_of_mem_ball hdoub f t hne ⟨x, hx⟩ c.2 hyc)
      _ = ∫⁻ y in Metric.ball z (2 * r) ∩ Bc, ‖whitneyTruncation hdoub f t y‖ₑ ∂μ := by
          rw [Set.inter_eq_right.mpr hBc_sub]
  · rw [Set.not_nonempty_iff_eq_empty.mp hinter]
    simp

private lemma lintegral_sdiff_add_tsum_inter_eq [OpensMeasurableSpace X]
    {E B : Set X} (W : WhitneyBallCover cμ E) (hB : MeasurableSet B) (hE : MeasurableSet E)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ y in B \ E, g y ∂μ +
        ∑' c : W.centers, ∫⁻ y in B ∩ Metric.ball c.1 (whitneyRadius E c.1), g y ∂μ =
      ∫⁻ y, ((B \ E).indicator g y +
        ∑' c : W.centers,
          (B ∩ Metric.ball c.1 (whitneyRadius E c.1)).indicator g y) ∂μ := by
  have hcnt : Countable W.centers := W.countable.to_subtype
  rw [← lintegral_indicator (hB.diff hE),
    lintegral_add_left' (hg.indicator (hB.diff hE))]
  congr 1
  rw [lintegral_tsum fun c ↦ hg.indicator (hB.inter isOpen_ball.measurableSet)]
  exact tsum_congr fun _ ↦ (lintegral_indicator (hB.inter isOpen_ball.measurableSet) g).symm

/-- **Pointwise maximal domination outside `maxSuperlevelSet μ f t`**: for any nonnegative
`f : X → ℝ` in `MemLp f ⊤ μ` and any `t : ℝ`, every `x ∉ maxSuperlevelSet μ f t` satisfies
`TauCeti.uncenteredMaximalFunction μ f x ≤ ENNReal.ofReal (cμ ^ 5) *
  TauCeti.uncenteredMaximalFunction μ (whitneyTruncation hdoub f t) x`. -/
theorem uncenteredMaximalFunction_le_mul_whitneyTruncation [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) {f : X → ℝ}
    (hf_bdd : MemLp f ⊤ μ) (hf_nn : ∀ x, 0 ≤ f x) {t : ℝ} {x : X}
    (hx : x ∉ maxSuperlevelSet μ f t) :
    TauCeti.uncenteredMaximalFunction μ f x ≤
      ENNReal.ofReal (cμ ^ 5) *
        TauCeti.uncenteredMaximalFunction μ (whitneyTruncation hdoub f t) x := by
  let E := maxSuperlevelSet μ f t
  let ft := whitneyTruncation hdoub f t
  by_cases hne : E.Nonempty
  · let W := hdoub.whitneyBallCover (isOpen_maxSuperlevelSet μ f t) hne ⟨x, hx⟩
    refine TauCeti.uncenteredMaximalFunction_le fun z r hxz ↦ ?_
    have hr : 0 < r := Metric.pos_of_mem_ball hxz
    have h2r : 0 < 2 * r := by positivity
    let B1 := Metric.ball z r
    let B2 := Metric.ball z (2 * r)
    have hxz2 : x ∈ B2 := Metric.ball_subset_ball (by linarith) hxz
    have hE_meas : MeasurableSet E := measurableSet_maxSuperlevelSet μ f t
    have hf_aem : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := hf_bdd.aestronglyMeasurable.eNorm
    have hft_aem : AEMeasurable (fun y ↦ ‖ft y‖ₑ) μ :=
      (aestronglyMeasurable_whitneyTruncation hdoub hf_bdd.aestronglyMeasurable t).eNorm
    have hdecomp :
        ∫⁻ y in B1, ‖f y‖ₑ ∂μ ≤
          ∫⁻ y in B1 \ E, ‖f y‖ₑ ∂μ +
            ∑' c : W.centers, ∫⁻ y in B1 ∩ Metric.ball c.1 (whitneyRadius E c.1), ‖f y‖ₑ ∂μ := by
      rw [lintegral_sdiff_add_tsum_inter_eq W isOpen_ball.measurableSet hE_meas hf_aem,
        ← lintegral_indicator isOpen_ball.measurableSet]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy1 : y ∈ B1
      · rw [Set.indicator_of_mem hy1]
        by_cases hyE : y ∈ E
        · have hy_u : y ∈ ⋃ c ∈ W.centers, Metric.ball c (whitneyRadius E c) := by
            rwa [W.iUnion_ball]
          obtain ⟨c, hcW, hyc⟩ := Set.mem_iUnion₂.mp hy_u
          have hy_inter : y ∈ B1 ∩ Metric.ball c (whitneyRadius E c) := ⟨hy1, hyc⟩
          rw [Set.indicator_of_notMem (fun h : y ∈ B1 \ E ↦ h.2 hyE), zero_add,
            ← Set.indicator_of_mem hy_inter (fun y ↦ ‖f y‖ₑ)]
          exact le_tsum
            (fun c' : W.centers ↦
              (B1 ∩ Metric.ball c'.1 (whitneyRadius E c'.1)).indicator (fun y ↦ ‖f y‖ₑ) y)
            (⟨c, hcW⟩ : W.centers)
        · rw [Set.indicator_of_mem (⟨hy1, hyE⟩ : y ∈ B1 \ E)]
          exact le_self_add
      · simp [B1, hy1]
    have hdiff_le : ∫⁻ y in B1 \ E, ‖f y‖ₑ ∂μ ≤ ∫⁻ y in B2 \ E, ‖ft y‖ₑ ∂μ :=
      (lintegral_mono_set (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by linarith))))
        |>.trans_eq (setLIntegral_congr_fun (isOpen_ball.measurableSet.diff hE_meas) fun y hy ↦ by
          simp [ft, whitneyTruncation_of_notMem hdoub f t hy.2])
    have hsum_ft :
        ∫⁻ y in B2 \ E, ‖ft y‖ₑ ∂μ +
            ∑' c : W.centers, ∫⁻ y in B2 ∩ Metric.ball c.1 (whitneyRadius E c.1), ‖ft y‖ₑ ∂μ ≤
          ENNReal.ofReal (cμ ^ 4) * ∫⁻ y in B2, ‖ft y‖ₑ ∂μ := by
      rw [lintegral_sdiff_add_tsum_inter_eq W isOpen_ball.measurableSet hE_meas hft_aem,
        ← lintegral_indicator isOpen_ball.measurableSet,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy2 : y ∈ B2
      · rw [Set.indicator_of_mem hy2]
        by_cases hyE : y ∈ E
        · rw [Set.indicator_of_notMem (fun h : y ∈ B2 \ E ↦ h.2 hyE), zero_add]
          have hterm : (fun c : W.centers ↦
              (B2 ∩ Metric.ball c.1 (whitneyRadius E c.1)).indicator (fun y ↦ ‖ft y‖ₑ) y) =
              fun c : W.centers ↦
                (Metric.ball c.1 (whitneyRadius E c.1)).indicator (1 : X → ℝ≥0∞) y * ‖ft y‖ₑ := by
            funext c
            by_cases hyc : y ∈ Metric.ball c.1 (whitneyRadius E c.1)
            · simp [show y ∈ B2 ∩ Metric.ball c.1 (whitneyRadius E c.1) from ⟨hy2, hyc⟩, hyc]
            · simp [show y ∉ B2 ∩ Metric.ball c.1 (whitneyRadius E c.1) from fun h ↦ hyc h.2, hyc]
          rw [hterm, ENNReal.tsum_mul_right]
          exact mul_le_mul_left (W.tsum_indicator_le y hyE) _
        · rw [Set.indicator_of_mem (⟨hy2, hyE⟩ : y ∈ B2 \ E)]
          have hzero : (∑' c : W.centers,
              (B2 ∩ Metric.ball c.1 (whitneyRadius E c.1)).indicator
                (fun y ↦ ‖ft y‖ₑ) y) = 0 := by
            refine tsum_eq_zero_iff.mpr fun c ↦ ?_
            simp [show y ∉ B2 ∩ Metric.ball c.1 (whitneyRadius E c.1) from
              fun h ↦ hyE (W.ball_subset c.1 c.2 h.2)]
          rw [hzero, add_zero]
          have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cμ ^ 4) :=
            ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hdoub.one_le)
          simpa only [one_mul] using mul_le_mul_left h1_le ‖ft y‖ₑ
      · simp [B2, hy2]
    have hball_le := setLIntegral_ball_inter_le_whitneyTruncation hdoub hf_bdd hf_nn hne hx hxz
    have hint_le : ∫⁻ y in B1, ‖f y‖ₑ ∂μ ≤ ENNReal.ofReal (cμ ^ 4) * ∫⁻ y in B2, ‖ft y‖ₑ ∂μ :=
      hdecomp.trans ((add_le_add hdiff_le (tsum_le_tsum hball_le)).trans hsum_ft)
    have hB1_zero : μ B1 ≠ 0 := IsBorelRegularMetricMeasure.measure_ball_ne_zero μ z hr
    have hB1_top : μ B1 ≠ ∞ := IsBorelRegularMetricMeasure.measure_ball_ne_top μ z hr
    have hB2_top : μ B2 ≠ ∞ := IsBorelRegularMetricMeasure.measure_ball_ne_top μ z h2r
    have hcμ_pow : ENNReal.ofReal (cμ ^ 4) * ENNReal.ofReal cμ = ENNReal.ofReal (cμ ^ 5) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hdoub.pos.le 4)]
      ring_nf
    calc ⨍⁻ y in B1, ‖f y‖ₑ ∂μ
      _ = (∫⁻ y in B1, ‖f y‖ₑ ∂μ) / μ B1 := setLAverage_eq _ _ _
      _ ≤ (ENNReal.ofReal (cμ ^ 4) * ∫⁻ y in B2, ‖ft y‖ₑ ∂μ) / μ B1 :=
          ENNReal.div_le_div_right hint_le _
      _ = (ENNReal.ofReal (cμ ^ 4) * (μ B2 * ⨍⁻ y in B2, ‖ft y‖ₑ ∂μ)) / μ B1 := by
          rw [measure_mul_setLAverage _ hB2_top]
      _ ≤ (ENNReal.ofReal (cμ ^ 4) *
            ((ENNReal.ofReal cμ * μ B1) * ⨍⁻ y in B2, ‖ft y‖ₑ ∂μ)) / μ B1 := by
          gcongr
          exact hdoub.measure_ball_two_mul_le z hr
      _ = ((ENNReal.ofReal (cμ ^ 5) * ⨍⁻ y in B2, ‖ft y‖ₑ ∂μ) * μ B1) / μ B1 := by
          rw [← hcμ_pow]
          ring_nf
      _ = ENNReal.ofReal (cμ ^ 5) * ⨍⁻ y in B2, ‖ft y‖ₑ ∂μ :=
          ENNReal.mul_div_cancel_right hB1_zero hB1_top
      _ ≤ ENNReal.ofReal (cμ ^ 5) * TauCeti.uncenteredMaximalFunction μ ft x :=
          mul_le_mul_right (TauCeti.setLAverage_le_uncenteredMaximalFunction μ ft hxz2) _
  · have hempty : maxSuperlevelSet μ f t = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cμ ^ 5) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hdoub.one_le)
    rw [whitneyTruncation_of_maxSuperlevelSet_eq_empty hdoub f hempty]
    simpa only [one_mul] using
      mul_le_mul_left h1_le (TauCeti.uncenteredMaximalFunction μ f x)

end IsOpenBallDoubling

end Domination

end Papers.arxiv_2501_17651

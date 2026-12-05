module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr V. Maslyuchenko, Ziemowit M.
   Wójcicki, "Centered Takagi--van der Waerden functions and their Lipschitz derivatives",
   arXiv:2504.06931 (v1), https://arxiv.org/abs/2504.06931v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2504_06931.CenteredTW
public import Papers.arxiv_2504_06931.Preliminaries

/-!
# Pointwise and Global Hermeticity, Separation Oscillation, and Punctured Lower-Limit Bounds

This module formalizes under standard Lean axioms the foundational theory of pointwise and global
hermeticity of metric spaces, the hermeticity of normed real vector spaces and open metric
subspaces, the canonical choice-free radius of hermeticity, the infimum-distance oscillation bound
for maximal `ε`-separated sets, and the sharp punctured lower-limit comparison for the little
Lipschitz derivative.

For a metric space $X$ and $x \in X$, we define:
- the pointwise hermeticity
  $H(X, x) = \liminf_{r \to 0^+} \frac{1}{r} \sup_{u \in B(x, r)} d(u, x) \in [0, 1]$
  (`hermeticityAt`), its bridge $H(X, x) = \mathrm{lip}\, d_x(x)$
  (`ofReal_hermeticityAt_eq_littleLipDeriv_dist`, `hermeticityAt_eq_toReal_littleLipDeriv_dist`),
  and its vanishing at isolated points (`hermeticityAt_eq_zero_of_notMem_derivedSet`,
  `mem_derivedSet_of_hermeticityAt_pos`);
- the global hermeticity $H(X) = \inf_{x \in X^d} H(X, x)$ (`hermeticity`, guarded by `1` when
  $X^d = \varnothing$ so discrete open subspaces of hermetic spaces remain hermetic) and the
  hermetic-space predicate $H(X) > 0$ (`IsHermetic`);
- hermeticity of every real normed vector space (`hermeticityAt_eq_one_of_normedSpace`,
  `hermeticity_eq_one_of_normedSpace`, `isHermetic_of_normedSpace`) and invariance of pointwise
  hermeticity on open subspaces (`hermeticityAt_subtype_eq_of_isOpen`, `IsHermetic.isOpen_subtype`);
- the canonical choice-free radius of hermeticity `hermeticRadius` (`rawHermeticRadius / 2`),
  satisfying scale-witness existence on $(0, R(X, x, \lambda)]$ and strict positivity whenever
  $0 < \lambda < H(X, x)$, together with the oscillation estimate
  $|\psi(u) - \psi(x)| \ge \lambda \varepsilon / 8$ on $\overline{B}(x, \varepsilon)$ for
  $\psi(y) = d(y, E)$ associated with a maximal $\varepsilon$-separated set $E$;
- the sharp general comparison
  $H(X, x) \cdot \liminf_{u \to x} |f(u) - f(x)| / d(u, x) \le \mathrm{lip}\, f(x)$, its unscaled
  specialization when $H(X, x) = 1$ (including nontrivial normed spaces), a continuous strictness
  witness on $\mathbb{R}$ (`oscillatingLogSin`), and a compact, perfect, hermetic subspace of
  $\mathbb{R}$ (`ShellSpace`) on which $H(X, 0) \le 2 / 3 < 1$ and the unscaled inequality does not
  hold.

## Main declarations

* `Papers.arxiv_2504_06931.hermeticityAt`, `Papers.arxiv_2504_06931.hermeticity`,
  `Papers.arxiv_2504_06931.IsHermetic`: pointwise hermeticity $H(X, x)$, global hermeticity
  $H(X)$, and hermeticity predicate $H(X) > 0$.
* `Papers.arxiv_2504_06931.ofReal_hermeticityAt_eq_littleLipDeriv_dist`,
  `Papers.arxiv_2504_06931.hermeticityAt_eq_toReal_littleLipDeriv_dist`: identity
  $H(X, x) = \mathrm{lip}\, d_x(x)$.
* `Papers.arxiv_2504_06931.hermeticityAt_eq_one_of_normedSpace`,
  `Papers.arxiv_2504_06931.hermeticity_eq_one_of_normedSpace`,
  `Papers.arxiv_2504_06931.isHermetic_of_normedSpace`: normed real vector spaces have hermeticity
  `1` and are hermetic.
* `Papers.arxiv_2504_06931.hermeticityAt_subtype_eq_of_isOpen`,
  `Papers.arxiv_2504_06931.hermeticity_le_hermeticity_subtype_of_isOpen`,
  `Papers.arxiv_2504_06931.IsHermetic.isOpen_subtype`: open subspaces preserve pointwise
  hermeticity and global hermeticity.
* `Papers.arxiv_2504_06931.rawHermeticRadius`, `Papers.arxiv_2504_06931.hermeticRadius`,
  `Papers.arxiv_2504_06931.hermeticRadius_pos`,
  `Papers.arxiv_2504_06931.exists_dist_mem_Icc_of_le_hermeticRadius`,
  `Papers.arxiv_2504_06931.exists_pos_forall_Ioc_exists_dist_mem_Icc`: canonical radius of
  hermeticity and scale-annulus point existence.
* `Papers.arxiv_2504_06931.exists_mem_closedBall_abs_infDist_sub_ge_of_forall_Ioc`,
  `Papers.arxiv_2504_06931.exists_mem_closedBall_abs_infDist_sub_ge`,
  `Papers.arxiv_2504_06931.exists_mem_closedBall_abs_infDist_sub_ge_in`: lower bound
  $\lambda \varepsilon / 8 \le |d(u, E) - d(x, E)|$ for maximal $\varepsilon$-separated sets.
* `Papers.arxiv_2504_06931.ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv`,
  `Papers.arxiv_2504_06931.liminf_punctured_le_littleLipDeriv_of_hermeticityAt_eq_one`,
  `Papers.arxiv_2504_06931.liminf_punctured_le_littleLipDeriv_of_normedSpace`: sharp punctured
  `liminf` comparison for $\mathrm{lip}\, f(x)$ and its $H(X, x) = 1$ specializations.
* `Papers.arxiv_2504_06931.oscillatingLogSin`,
  `Papers.arxiv_2504_06931.liminf_punctured_lt_littleLipDeriv_oscillatingLogSin`: continuous
  strictness witness on $\mathbb{R}$.
* `Papers.arxiv_2504_06931.shellSet`, `Papers.arxiv_2504_06931.ShellSpace`,
  `Papers.arxiv_2504_06931.isCompact_shellSet`,
  `Papers.arxiv_2504_06931.derivedSet_shellSpace_eq_univ`,
  `Papers.arxiv_2504_06931.isHermetic_shellSpace`,
  `Papers.arxiv_2504_06931.not_liminf_punctured_le_littleLipDeriv_shellInclusion`: compact,
  perfect, hermetic subspace of $\mathbb{R}$ showing the necessity of the factor $H(X, x)$ in the
  punctured `liminf` bound.

## Source correspondence

* Abstract (line 250) & Introduction (line 348) of `arXiv:2504.06931v1` — normed spaces are
  hermetic: `hermeticityAt_eq_one_of_normedSpace`, `hermeticity_eq_one_of_normedSpace`,
  `isHermetic_of_normedSpace`.
* Section 2, lines 403–408 — punctured lower-limit comparison for $\mathrm{lip}\, f(x)$ and
  strictness: `ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv`,
  `liminf_punctured_le_littleLipDeriv_of_hermeticityAt_eq_one`,
  `liminf_punctured_le_littleLipDeriv_of_normedSpace`,
  `liminf_punctured_lt_littleLipDeriv_oscillatingLogSin`,
  `not_liminf_punctured_le_littleLipDeriv_shellInclusion`.
* Section 5, lines 733–741 — definitions of $H(X, x)$, $H(X)$, hermeticity, and identity
  $H(X, x) = \mathrm{lip}\, d_x(x)$: `hermeticityAt`, `hermeticity`, `IsHermetic`,
  `ofReal_hermeticityAt_eq_littleLipDeriv_dist`, `hermeticityAt_eq_toReal_littleLipDeriv_dist`.
* `\label{rem:hermetic_as_well}` (Remark 5.1, lines 743–748) — `hermeticityAt_subtype_eq_of_isOpen`,
  `hermeticity_le_hermeticity_subtype_of_isOpen`, `IsHermetic.isOpen_subtype`.
* `\label{prop:hermeticity_equivalent}` (Proposition 5.2, lines 771–780) — `hermeticRadius`,
  `hermeticRadius_pos`, `exists_dist_mem_Icc_of_le_hermeticRadius`,
  `exists_pos_forall_Ioc_exists_dist_mem_Icc`.
* `\label{lemm:v}` (Lemma 5.3, lines 783–793) —
  `exists_mem_closedBall_abs_infDist_sub_ge_of_forall_Ioc`,
  `exists_mem_closedBall_abs_infDist_sub_ge`, `exists_mem_closedBall_abs_infDist_sub_ge_in`.

## Formalization Notes

* Section 2, lines 405–407 of `arXiv:2504.06931v1` states the unscaled inequality
  $\liminf_{u \to x} |f(u) - f(x)| / d(u, x) \le \mathrm{lip}\, f(x)$ on a general metric space $X$.
  In general metric spaces, the sharp lower bound carries the pointwise hermeticity factor $H(X, x)$
  (`ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv`), which reduces to the stated
  unscaled inequality whenever $H(X, x) = 1$ (`liminf_punctured_le_littleLipDeriv_of_normedSpace`).
  When $H(X, x) < 1$, the unscaled inequality need not hold even on a compact, perfect, hermetic
  subspace of $\mathbb{R}$: for `ShellSpace` ($X = \{0\} \cup \bigcup_{n \ge 0} [3^{-n-1},
  2 \cdot 3^{-n-1}]$) and the continuous inclusion $f(u) = u$ at $x = 0$, the punctured lower limit
  equals $1$ whereas $\mathrm{lip}\, f(0) \le 2 / 3$
  (`not_liminf_punctured_le_littleLipDeriv_shellInclusion`). This Section 2 remark is illustrative
  only and is not used in the proofs of the paper's main theorems.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06931

/-! ### Pointwise and Global Hermeticity -/

/-- Pointwise hermeticity $H(X, x) = \liminf_{r \to 0^+} \frac{1}{r} \sup_{u \in B(x, r)} d(u, x)$
of a metric space `X` at a point `x : X`. -/
noncomputable def hermeticityAt (X : Type*) [MetricSpace X] (x : X) : ℝ :=
  Filter.liminf (fun r : ℝ ↦ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) (𝓝[>] 0)

/-- Definitional unfolding of `hermeticityAt`. -/
theorem hermeticityAt_def (X : Type*) [MetricSpace X] (x : X) :
    hermeticityAt X x =
      Filter.liminf
        (fun r : ℝ ↦ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) (𝓝[>] 0) :=
  rfl

section ScaleHelpers

variable {X : Type*} [MetricSpace X]

private lemma dist_image_ball_nonempty {x : X} {r : ℝ} (hr : 0 < r) :
    ((fun u : X ↦ dist u x) '' Metric.ball x r).Nonempty :=
  ⟨dist x x, x, Metric.mem_ball_self hr, rfl⟩

private lemma bddAbove_dist_image_ball (x : X) (r : ℝ) :
    BddAbove ((fun u : X ↦ dist u x) '' Metric.ball x r) :=
  ⟨r, by rintro _ ⟨u, hu, rfl⟩; exact (Metric.mem_ball.mp hu).le⟩

private lemma sSup_dist_image_ball_nonneg {x : X} {r : ℝ} (hr : 0 < r) :
    0 ≤ sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) := by
  have hmem : (0 : ℝ) ∈ (fun u : X ↦ dist u x) '' Metric.ball x r :=
    ⟨x, Metric.mem_ball_self hr, dist_self x⟩
  exact le_csSup (bddAbove_dist_image_ball x r) hmem

private lemma sSup_dist_image_ball_le {x : X} {r : ℝ} (hr : 0 < r) :
    sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) ≤ r :=
  csSup_le (dist_image_ball_nonempty hr)
    (by rintro _ ⟨u, hu, rfl⟩; exact (Metric.mem_ball.mp hu).le)

private lemma scaleHermeticity_nonneg {x : X} {r : ℝ} (hr : 0 < r) :
    0 ≤ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) :=
  mul_nonneg (one_div_nonneg.mpr hr.le) (sSup_dist_image_ball_nonneg hr)

private lemma scaleHermeticity_le_one {x : X} {r : ℝ} (hr : 0 < r) :
    (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) ≤ 1 := by
  rw [one_div_mul_eq_div]
  exact (div_le_one hr).mpr (sSup_dist_image_ball_le hr)

private lemma isBoundedUnder_ge_scaleHermeticity (x : X) :
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) :=
  ⟨0, eventually_nhdsWithin_of_forall fun _ hr ↦ scaleHermeticity_nonneg hr⟩

private lemma isBoundedUnder_le_scaleHermeticity (x : X) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) :=
  ⟨1, eventually_nhdsWithin_of_forall fun _ hr ↦ scaleHermeticity_le_one hr⟩

private lemma isCoboundedUnder_ge_scaleHermeticity (x : X) :
    Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) :=
  (isBoundedUnder_le_scaleHermeticity x).isCoboundedUnder_ge

private lemma ofReal_scaleHermeticity_eq_lipAtScale_dist (x : X) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) =
      lipAtScale (dist x) r x := by
  rw [lipAtScale_def]
  have habs : ∀ y : X, |dist x x - dist x y| = dist y x := fun y ↦ by
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_comm]
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ ?_)
  · by_contra! hlt
    set L := ⨆ u ∈ Metric.ball x r, ENNReal.ofReal (|dist x x - dist x u| / r)
    have hL_top : L ≠ ⊤ := hlt.ne_top
    have hL_le : sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) ≤ L.toReal * r := by
      refine csSup_le (dist_image_ball_nonempty hr) ?_
      rintro _ ⟨u, hu, rfl⟩
      have huL : ENNReal.ofReal (dist u x / r) ≤ L := by
        rw [← habs u]
        exact le_biSup (fun y ↦ ENNReal.ofReal (|dist x x - dist x y| / r)) hu
      have hreal : dist u x / r ≤ L.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hL_top).mp huL
      exact (div_le_iff₀ hr).mp hreal
    have hq_le : (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) ≤ L.toReal := by
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ hr).mpr hL_le
    have hcontr : ENNReal.ofReal ((1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) ≤
        L := (ENNReal.ofReal_le_ofReal hq_le).trans_eq (ENNReal.ofReal_toReal hL_top)
    exact not_le_of_gt hlt hcontr
  · have hmem : dist u x ∈ (fun y : X ↦ dist y x) '' Metric.ball x r := ⟨u, hu, rfl⟩
    have hle : dist u x ≤ sSup ((fun y : X ↦ dist y x) '' Metric.ball x r) :=
      le_csSup (bddAbove_dist_image_ball x r) hmem
    rw [habs u, ← one_div_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hr.le))

end ScaleHelpers

private lemma ofReal_eq_biSup_Ioo {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a = ⨆ c ∈ Set.Ioo 0 a, ENNReal.ofReal c := by
  refine le_antisymm ?_ (iSup₂_le fun c hc ↦ ENNReal.ofReal_le_ofReal hc.2.le)
  by_contra! hlt
  let S : ℝ≥0∞ := ⨆ c ∈ Set.Ioo 0 a, ENNReal.ofReal c
  have hS_top : S ≠ ⊤ := hlt.ne_top
  have hS_enn : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal hS_top
  have hb_lt : S.toReal < a := (ENNReal.ofReal_lt_ofReal_iff ha).mp (by rwa [hS_enn])
  have hb_nonneg : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  have hm : (S.toReal + a) / 2 ∈ Set.Ioo 0 a := ⟨by linarith, by linarith⟩
  have hm_le : ENNReal.ofReal ((S.toReal + a) / 2) ≤ ENNReal.ofReal S.toReal := by
    rw [hS_enn]
    exact le_biSup (fun c ↦ ENNReal.ofReal c) hm
  have hmb : (S.toReal + a) / 2 ≤ S.toReal :=
    (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hm_le
  linarith

/-- Pointwise hermeticity is always nonnegative. -/
theorem hermeticityAt_nonneg (X : Type*) [MetricSpace X] (x : X) :
    0 ≤ hermeticityAt X x := by
  rw [hermeticityAt_def]
  exact le_liminf_of_le (isCoboundedUnder_ge_scaleHermeticity x)
    (eventually_nhdsWithin_of_forall fun _ hr ↦ scaleHermeticity_nonneg hr)

/-- Pointwise hermeticity never exceeds `1`. -/
theorem hermeticityAt_le_one (X : Type*) [MetricSpace X] (x : X) :
    hermeticityAt X x ≤ 1 := by
  rw [hermeticityAt_def]
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r) ≤ 1 :=
    eventually_nhdsWithin_of_forall fun _ hr ↦ scaleHermeticity_le_one hr
  exact (Filter.liminf_le_limsup (isBoundedUnder_le_scaleHermeticity x)
    (isBoundedUnder_ge_scaleHermeticity x)).trans
    (Filter.limsup_le_of_le (isBoundedUnder_ge_scaleHermeticity x).isCoboundedUnder_le h1)

/-- Pointwise hermeticity $H(X, x)$ lifted to `ℝ≥0∞` coincides with the little Lipschitz derivative
$\mathrm{lip}\, d_x(x)$ of `dist x` at `x`. -/
theorem ofReal_hermeticityAt_eq_littleLipDeriv_dist (X : Type*) [MetricSpace X] (x : X) :
    ENNReal.ofReal (hermeticityAt X x) = littleLipDeriv (dist x) x := by
  rw [littleLipDeriv_def]
  have hcongr : (fun r : ℝ ↦ lipAtScale (dist x) r x) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ENNReal.ofReal ((1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)) :=
    eventually_nhdsWithin_of_forall fun _ hr ↦
      (ofReal_scaleHermeticity_eq_lipAtScale_dist x hr).symm
  rw [Filter.liminf_congr hcongr]
  set q : ℝ → ℝ := fun r ↦ (1 / r) * sSup ((fun u : X ↦ dist u x) '' Metric.ball x r)
  refine le_antisymm ?_ ?_
  · by_cases hH : hermeticityAt X x ≤ 0
    · simp [ENNReal.ofReal_eq_zero.mpr hH]
    · push Not at hH
      rw [ofReal_eq_biSup_Ioo hH]
      refine iSup₂_le fun c hc ↦ ?_
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), c < q r :=
        eventually_lt_of_lt_liminf hc.2 (isBoundedUnder_ge_scaleHermeticity x)
      exact Filter.le_liminf_of_le (h := hev.mono fun _ hcr ↦ ENNReal.ofReal_le_ofReal hcr.le)
  · have htop : Filter.liminf (fun r ↦ ENNReal.ofReal (q r)) (𝓝[>] (0 : ℝ)) ≤ 1 := by
      refine (Filter.liminf_le_limsup).trans ?_
      refine Filter.limsup_le_of_le (h := ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      exact (ENNReal.ofReal_le_ofReal (scaleHermeticity_le_one (x := x) hr')).trans_eq
        ENNReal.ofReal_one
    have hne_top : Filter.liminf (fun r ↦ ENNReal.ofReal (q r)) (𝓝[>] (0 : ℝ)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top htop
    set L := (Filter.liminf (fun r ↦ ENNReal.ofReal (q r)) (𝓝[>] (0 : ℝ))).toReal
    have hL_enn : ENNReal.ofReal L =
        Filter.liminf (fun r ↦ ENNReal.ofReal (q r)) (𝓝[>] (0 : ℝ)) :=
      ENNReal.ofReal_toReal hne_top
    rw [← hL_enn]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    set m := (hermeticityAt X x + L) / 2
    have hm_def : m = (hermeticityAt X x + L) / 2 := rfl
    have hmL : m < L := by linarith
    have hm_pos : 0 < m := by linarith [hermeticityAt_nonneg X x]
    have hm_enn : ENNReal.ofReal m <
        Filter.liminf (fun r ↦ ENNReal.ofReal (q r)) (𝓝[>] (0 : ℝ)) := by
      rw [← hL_enn]
      exact (ENNReal.ofReal_lt_ofReal_iff (hm_pos.trans hmL)).mpr hmL
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal m < ENNReal.ofReal (q r) :=
      eventually_lt_of_lt_liminf hm_enn
    have hev_real : ∀ᶠ r in 𝓝[>] (0 : ℝ), m ≤ q r := by
      filter_upwards [hev] with r hr
      by_contra! hlt_q
      exact not_le_of_gt hr (ENNReal.ofReal_le_ofReal hlt_q.le)
    have hm_le : m ≤ hermeticityAt X x :=
      le_liminf_of_le (isCoboundedUnder_ge_scaleHermeticity x) hev_real
    linarith

/-- Real-valued identity $H(X, x) = (\mathrm{lip}\, d_x(x))^{\mathrm{toReal}}$. -/
theorem hermeticityAt_eq_toReal_littleLipDeriv_dist (X : Type*) [MetricSpace X] (x : X) :
    hermeticityAt X x = (littleLipDeriv (dist x) x).toReal := by
  rw [← ofReal_hermeticityAt_eq_littleLipDeriv_dist,
    ENNReal.toReal_ofReal (hermeticityAt_nonneg X x)]

/-- Global hermeticity $H(X) = \inf_{x \in X^d} H(X, x)$ of a metric space `X`, guarded by the top
bound `1` of `[0, 1]` when `X` has no non-isolated points so that discrete open subspaces of
hermetic spaces remain hermetic. -/
noncomputable def hermeticity (X : Type*) [MetricSpace X] : ℝ :=
  sInf (insert (1 : ℝ) (hermeticityAt X '' derivedSet (Set.univ : Set X)))

/-- Definitional unfolding of `hermeticity`. -/
theorem hermeticity_def (X : Type*) [MetricSpace X] :
    hermeticity X = sInf (insert (1 : ℝ) (hermeticityAt X '' derivedSet (Set.univ : Set X))) :=
  rfl

private lemma bddBelow_hermeticitySet {X : Type*} [MetricSpace X] :
    BddBelow (insert (1 : ℝ) (hermeticityAt X '' derivedSet (Set.univ : Set X))) := by
  refine ⟨0, ?_⟩
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact zero_le_one
  · exact hermeticityAt_nonneg X x

/-- Global hermeticity is always nonnegative. -/
theorem hermeticity_nonneg (X : Type*) [MetricSpace X] :
    0 ≤ hermeticity X := by
  rw [hermeticity_def]
  refine le_csInf (insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact zero_le_one
  · exact hermeticityAt_nonneg X x

/-- Global hermeticity never exceeds `1`. -/
theorem hermeticity_le_one (X : Type*) [MetricSpace X] :
    hermeticity X ≤ 1 :=
  csInf_le bddBelow_hermeticitySet (mem_insert _ _)

/-- A metric space `X` is *hermetic* if its global hermeticity $H(X)$ is strictly positive. -/
def IsHermetic (X : Type*) [MetricSpace X] : Prop :=
  0 < hermeticity X

/-- Definitional unfolding of `IsHermetic`. -/
theorem isHermetic_def (X : Type*) [MetricSpace X] :
    IsHermetic X = (0 < hermeticity X) :=
  rfl

section HermeticityImplicit

variable {X : Type*} [MetricSpace X]

/-- At an isolated point `x ∉ derivedSet Set.univ`, the pointwise hermeticity vanishes. -/
theorem hermeticityAt_eq_zero_of_notMem_derivedSet {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    hermeticityAt X x = 0 := by
  rw [hermeticityAt_eq_toReal_littleLipDeriv_dist,
    littleLipDeriv_eq_zero_of_notMem_derivedSet (dist x) hx, ENNReal.toReal_zero]

/-- Any point with strictly positive pointwise hermeticity is a non-isolated point of `X`. -/
theorem mem_derivedSet_of_hermeticityAt_pos {x : X} (hx : 0 < hermeticityAt X x) :
    x ∈ derivedSet (Set.univ : Set X) := by
  by_contra hnot
  linarith [hermeticityAt_eq_zero_of_notMem_derivedSet hnot]

/-- Metric ball characterization of non-isolated points `x ∈ derivedSet Set.univ`. -/
theorem mem_derivedSet_univ_iff_forall_pos {x : X} :
    x ∈ derivedSet (Set.univ : Set X) ↔ ∀ r > 0, ∃ u : X, u ≠ x ∧ dist u x < r := by
  rw [mem_derivedSet, AccPt, principal_univ, inf_top_eq,
    ← Filter.forall_mem_nonempty_iff_neBot]
  constructor
  · intro h r hr
    have hmem : Metric.ball x r ∩ {x}ᶜ ∈ 𝓝[≠] x :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)) self_mem_nhdsWithin
    obtain ⟨u, hu_ball, hu_ne⟩ := h _ hmem
    exact ⟨u, hu_ne, Metric.mem_ball.mp hu_ball⟩
  · intro h s hs
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    obtain ⟨u, hu_ne, hu_dist⟩ := h r hr
    exact ⟨u, hsub ⟨Metric.mem_ball.mpr hu_dist, hu_ne⟩⟩

/-- When `X` has at least one non-isolated point, `hermeticity X` coincides with the unguarded real
infimum `sInf (hermeticityAt X '' derivedSet Set.univ)`. -/
theorem hermeticity_eq_csInf_of_nonempty (h : (derivedSet (Set.univ : Set X)).Nonempty) :
    hermeticity X = sInf (hermeticityAt X '' derivedSet (Set.univ : Set X)) := by
  obtain ⟨x₀, hx₀⟩ := h
  have hne : (hermeticityAt X '' derivedSet (Set.univ : Set X)).Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hbdd : BddBelow (hermeticityAt X '' derivedSet (Set.univ : Set X)) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hermeticityAt_nonneg X x⟩
  rw [hermeticity_def, csInf_insert hbdd hne, inf_eq_right]
  exact (csInf_le hbdd ⟨x₀, hx₀, rfl⟩).trans (hermeticityAt_le_one X x₀)

/-- On a discrete metric space (`derivedSet Set.univ = ∅`), `hermeticity X` equals `1`. -/
theorem hermeticity_eq_one_of_derivedSet_eq_empty (h : derivedSet (Set.univ : Set X) = ∅) :
    hermeticity X = 1 := by
  simp [hermeticity_def, h]

/-- Global hermeticity bounds the pointwise hermeticity below at every non-isolated point. -/
theorem hermeticity_le_hermeticityAt {x : X} (hx : x ∈ derivedSet (Set.univ : Set X)) :
    hermeticity X ≤ hermeticityAt X x :=
  csInf_le bddBelow_hermeticitySet (mem_insert_of_mem _ ⟨x, hx, rfl⟩)

/-- For any `c ≤ 1`, `c ≤ hermeticity X` if and only if `c ≤ hermeticityAt X x` for all
non-isolated points `x ∈ derivedSet Set.univ`. -/
theorem le_hermeticity_iff {c : ℝ} (hc : c ≤ 1) :
    c ≤ hermeticity X ↔ ∀ x ∈ derivedSet (Set.univ : Set X), c ≤ hermeticityAt X x := by
  rw [hermeticity_def, le_csInf_iff bddBelow_hermeticitySet (insert_nonempty _ _)]
  constructor
  · intro h x hx
    exact h _ (mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  · rintro h _ (rfl | ⟨x, hx, rfl⟩)
    · exact hc
    · exact h x hx

@[simp, grind =]
theorem isHermetic_iff :
    IsHermetic X ↔ 0 < hermeticity X :=
  Iff.rfl

/-- At every non-isolated point of a hermetic metric space, pointwise hermeticity is strictly
positive. -/
theorem IsHermetic.hermeticityAt_pos (hX : IsHermetic X) {x : X}
    (hx : x ∈ derivedSet (Set.univ : Set X)) :
    0 < hermeticityAt X x :=
  (isHermetic_iff.mp hX).trans_le (hermeticity_le_hermeticityAt hx)

end HermeticityImplicit

/-! ### Hermeticity of Normed Vector Spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every point of a nontrivial real normed space `E`, the pointwise hermeticity equals `1`. -/
theorem hermeticityAt_eq_one_of_normedSpace [Nontrivial E] (x : E) :
    hermeticityAt E x = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsup : ∀ {r : ℝ}, 0 < r → sSup ((fun u : E ↦ dist u x) '' Metric.ball x r) = r := by
    intro r hr
    refine le_antisymm (sSup_dist_image_ball_le hr) ?_
    by_contra! hlt
    set s := sSup ((fun u : E ↦ dist u x) '' Metric.ball x r)
    have hs0 : 0 ≤ s := sSup_dist_image_ball_nonneg hr
    set m := (s + r) / 2
    have hm_def : m = (s + r) / 2 := rfl
    have hm_pos : 0 < m := by linarith
    have hmr : m < r := by linarith
    let u : E := x + (m / ‖v‖) • v
    have hdist : dist u x = m := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hm_pos.le
        hv_pos.le), div_mul_cancel₀ m hv_pos.ne']
    have hu_ball : u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, hdist]
      exact hmr
    have hm_le : m ≤ s := by
      rw [← hdist]
      exact le_csSup (bddAbove_dist_image_ball x r) ⟨u, hu_ball, rfl⟩
    linarith
  have hev : (fun r : ℝ ↦ (1 / r) * sSup ((fun u : E ↦ dist u x) '' Metric.ball x r)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [hsup hr', one_div_mul_cancel hr'.ne']
  rw [hermeticityAt_def, Filter.liminf_congr hev]
  exact Filter.liminf_const (1 : ℝ)

/-- Every real normed vector space `E` has global hermeticity `1`. -/
theorem hermeticity_eq_one_of_normedSpace :
    hermeticity E = 1 := by
  by_cases hsub : Subsingleton E
  · refine hermeticity_eq_one_of_derivedSet_eq_empty ?_
    ext x
    simp only [mem_empty_iff_false, iff_false, mem_derivedSet_univ_iff_forall_pos]
    push Not
    exact ⟨1, zero_lt_one, fun u hu ↦ False.elim (hu (hsub.elim u x))⟩
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    refine le_antisymm (hermeticity_le_one E) ((le_hermeticity_iff le_rfl).mpr fun x _ ↦ ?_)
    rw [hermeticityAt_eq_one_of_normedSpace x]

/-- Every real normed vector space `E` is a hermetic metric space. -/
theorem isHermetic_of_normedSpace :
    IsHermetic E := by
  rw [isHermetic_iff, hermeticity_eq_one_of_normedSpace]
  exact zero_lt_one

end NormedSpace

/-! ### Open Subspaces of Hermetic Spaces -/

section OpenSubspace

variable {X : Type*} [MetricSpace X]

private lemma coe_mem_derivedSet_univ_of_mem_derivedSet_univ {U : Set X} {x : U}
    (hx : x ∈ derivedSet (Set.univ : Set U)) :
    x.1 ∈ derivedSet (Set.univ : Set X) := by
  rw [mem_derivedSet_univ_iff_forall_pos] at hx ⊢
  intro r hr
  obtain ⟨u, hu_ne, hu_dist⟩ := hx r hr
  exact ⟨u.1, Subtype.coe_ne_coe.mpr hu_ne, hu_dist⟩

/-- On an open subset `U : Set X`, the pointwise hermeticity of the subspace `U` at `x : U` equals
the pointwise hermeticity of the ambient space `X` at `x.1`. -/
theorem hermeticityAt_subtype_eq_of_isOpen {U : Set X} (hU : IsOpen U) (x : U) :
    hermeticityAt U x = hermeticityAt X x.1 := by
  rw [hermeticityAt_eq_toReal_littleLipDeriv_dist, hermeticityAt_eq_toReal_littleLipDeriv_dist]
  have hdist : (dist x : U → ℝ) = U.domRestrict (dist x.1) := by
    ext u
    exact Subtype.dist_eq x u
  rw [hdist, littleLipDeriv_subtype_eq_of_isOpen hU (dist x.1) x]

/-- Global hermeticity is nondecreasing upon passing to an open subspace `U ⊆ X`. -/
theorem hermeticity_le_hermeticity_subtype_of_isOpen {U : Set X} (hU : IsOpen U) :
    hermeticity X ≤ hermeticity U := by
  refine (le_hermeticity_iff (hermeticity_le_one X)).mpr fun x hx ↦ ?_
  rw [hermeticityAt_subtype_eq_of_isOpen hU x]
  exact hermeticity_le_hermeticityAt (coe_mem_derivedSet_univ_of_mem_derivedSet_univ hx)

/-- Every open subspace of a hermetic metric space is hermetic. -/
theorem IsHermetic.isOpen_subtype (hX : IsHermetic X) {U : Set X} (hU : IsOpen U) :
    IsHermetic U :=
  isHermetic_iff.mpr ((isHermetic_iff.mp hX).trans_le
    (hermeticity_le_hermeticity_subtype_of_isOpen hU))

end OpenSubspace

/-! ### Canonical Radius of Hermeticity and Scale-Annulus Witnesses -/

/-- Supremum in `[0, 1]` of radii `R` below which every `r ∈ (0, R]` admits a point in `X` at
distance in `[lam * r, r]` from `x`. -/
noncomputable def rawHermeticRadius (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) : ℝ :=
  sSup {R : ℝ | 0 ≤ R ∧ R ≤ 1 ∧ ∀ r ∈ Set.Ioc 0 R, ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r}

/-- Definitional unfolding of `rawHermeticRadius`. -/
theorem rawHermeticRadius_def (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) :
    rawHermeticRadius X x lam =
      sSup {R : ℝ | 0 ≤ R ∧ R ≤ 1 ∧
        ∀ r ∈ Set.Ioc 0 R, ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r} :=
  rfl

/-- Canonical choice-free radius of hermeticity `R(X, x, lam) ∈ [0, 1 / 2]`, defined as half of
`rawHermeticRadius X x lam` so that the closed right endpoint `r = hermeticRadius X x lam` also
admits a scale witness. -/
noncomputable def hermeticRadius (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) : ℝ :=
  rawHermeticRadius X x lam / 2

/-- Definitional unfolding of `hermeticRadius`. -/
theorem hermeticRadius_def (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) :
    hermeticRadius X x lam = rawHermeticRadius X x lam / 2 :=
  rfl

private lemma zero_mem_rawHermeticRadiusSet {X : Type*} [MetricSpace X] (x : X) (lam : ℝ) :
    (0 : ℝ) ∈ {R : ℝ | 0 ≤ R ∧ R ≤ 1 ∧
      ∀ r ∈ Set.Ioc 0 R, ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r} :=
  ⟨le_rfl, zero_le_one, fun _ hr ↦ False.elim (lt_irrefl (0 : ℝ) (hr.1.trans_le hr.2))⟩

private lemma bddAbove_rawHermeticRadiusSet {X : Type*} [MetricSpace X] (x : X) (lam : ℝ) :
    BddAbove {R : ℝ | 0 ≤ R ∧ R ≤ 1 ∧
      ∀ r ∈ Set.Ioc 0 R, ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r} :=
  ⟨1, fun _ hR ↦ hR.2.1⟩

private lemma rawHermeticRadius_nonneg {X : Type*} [MetricSpace X] (x : X) (lam : ℝ) :
    0 ≤ rawHermeticRadius X x lam :=
  le_csSup (bddAbove_rawHermeticRadiusSet x lam) (zero_mem_rawHermeticRadiusSet x lam)

private lemma rawHermeticRadius_le_one {X : Type*} [MetricSpace X] (x : X) (lam : ℝ) :
    rawHermeticRadius X x lam ≤ 1 :=
  csSup_le ⟨0, zero_mem_rawHermeticRadiusSet x lam⟩ fun _ hR ↦ hR.2.1

/-- `hermeticRadius X x lam` is always nonnegative. -/
theorem hermeticRadius_nonneg (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) :
    0 ≤ hermeticRadius X x lam :=
  div_nonneg (rawHermeticRadius_nonneg x lam) zero_le_two

/-- `hermeticRadius X x lam` is bounded above by `1 / 2`. -/
theorem hermeticRadius_le_half (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) :
    hermeticRadius X x lam ≤ 1 / 2 := by
  rw [hermeticRadius_def]
  linarith [rawHermeticRadius_le_one x lam]

/-- `hermeticRadius X x lam` never exceeds `1`. -/
theorem hermeticRadius_le_one (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) :
    hermeticRadius X x lam ≤ 1 :=
  (hermeticRadius_le_half X x lam).trans (by norm_num)

section HermeticRadiusImplicit

variable {X : Type*} [MetricSpace X]

/-- Every scale `r ∈ (0, hermeticRadius X x lam]` admits a point `u : X` satisfying
`lam * r ≤ dist x u ≤ r`. -/
theorem exists_dist_mem_Icc_of_le_hermeticRadius {x : X} {lam r : ℝ}
    (hr : r ∈ Set.Ioc 0 (hermeticRadius X x lam)) :
    ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r := by
  obtain ⟨hr1, hr2⟩ := hr
  rw [hermeticRadius_def] at hr2
  have hlt : r < rawHermeticRadius X x lam := by linarith
  obtain ⟨R, hR, hrR⟩ :=
    (lt_csSup_iff (bddAbove_rawHermeticRadiusSet x lam)
      ⟨0, zero_mem_rawHermeticRadiusSet x lam⟩).mp hlt
  exact hR.2.2 r ⟨hr1, hrR.le⟩

/-- Whenever `0 < lam < hermeticityAt X x`, the canonical radius `hermeticRadius X x lam` is
strictly positive. -/
theorem hermeticRadius_pos {x : X} {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < hermeticityAt X x) :
    0 < hermeticRadius X x lam := by
  have hH_pos : 0 < hermeticityAt X x := hlam0.trans hlam
  have hlt : ENNReal.ofReal lam < littleLipDeriv (dist x) x := by
    rw [← ofReal_hermeticityAt_eq_littleLipDeriv_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hH_pos).mpr hlam
  rw [littleLipDeriv_def, Filter.liminf_eq_iSup_iInf] at hlt
  obtain ⟨s, hs, hlt_s⟩ := lt_biSup_iff.mp hlt
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  set R₀ := min (δ / 2) 1
  have hR₀_pos : 0 < R₀ := lt_min (half_pos hδ) zero_lt_one
  have hR₀_mem : R₀ ∈ {R : ℝ | 0 ≤ R ∧ R ≤ 1 ∧
      ∀ r ∈ Set.Ioc 0 R, ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r} := by
    refine ⟨hR₀_pos.le, min_le_right _ _, fun r hr ↦ ?_⟩
    have hrδ : r < δ := by linarith [hr.2, min_le_left (δ / 2) 1]
    have hr_scale : ENNReal.ofReal lam < lipAtScale (dist x) r x :=
      hlt_s.trans_le (biInf_le (fun r' ↦ lipAtScale (dist x) r' x) (hδs ⟨hr.1, hrδ⟩))
    rw [lipAtScale_def] at hr_scale
    obtain ⟨u, hu_ball, hu_gt⟩ := lt_biSup_iff.mp hr_scale
    have hquot : lam < |dist x x - dist x u| / r := by
      by_contra! hle
      exact not_le_of_gt hu_gt (ENNReal.ofReal_le_ofReal hle)
    have hdist_eq : |dist x x - dist x u| = dist x u := by
      rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    rw [hdist_eq] at hquot
    exact ⟨u, ((lt_div_iff₀ hr.1).mp hquot).le,
      by simpa [dist_comm] using (Metric.mem_ball.mp hu_ball).le⟩
  have hR₀_le : R₀ ≤ rawHermeticRadius X x lam :=
    le_csSup (bddAbove_rawHermeticRadiusSet x lam) hR₀_mem
  rw [hermeticRadius_def]
  linarith

/-- Whenever `0 < lam < hermeticityAt X x`, there exists `R > 0` such that every `r ∈ (0, R]` admits
a point `u : X` satisfying `lam * r ≤ dist x u ≤ r`. -/
theorem exists_pos_forall_Ioc_exists_dist_mem_Icc {x : X} {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < hermeticityAt X x) :
    ∃ R > 0, ∀ r ∈ Set.Ioc 0 R, ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r :=
  ⟨hermeticRadius X x lam, hermeticRadius_pos hlam0 hlam,
    fun _ hr ↦ exists_dist_mem_Icc_of_le_hermeticRadius hr⟩

/-- Subspace inheritance of `hermeticRadius`: if `Metric.closedBall x.1 (2 * ε) ⊆ U` and
`2 * ε ≤ hermeticRadius X x.1 lam` with `0 ≤ ε`, then `ε ≤ hermeticRadius U x lam`. -/
theorem le_hermeticRadius_subtype_of_closedBall_subset {U : Set X} (x : U) {lam ε : ℝ}
    (hε0 : 0 ≤ ε) (hεR : 2 * ε ≤ hermeticRadius X x.1 lam)
    (hsub : Metric.closedBall x.1 (2 * ε) ⊆ U) :
    ε ≤ hermeticRadius U x lam := by
  have hmem : 2 * ε ∈ {R : ℝ | 0 ≤ R ∧ R ≤ 1 ∧
      ∀ r ∈ Set.Ioc 0 R, ∃ u : U, lam * r ≤ dist x u ∧ dist x u ≤ r} := by
    refine ⟨by linarith, hεR.trans (hermeticRadius_le_one X x.1 lam), fun r hr ↦ ?_⟩
    obtain ⟨u, hu_lo, hu_hi⟩ :=
      exists_dist_mem_Icc_of_le_hermeticRadius ⟨hr.1, hr.2.trans hεR⟩
    have huU : u ∈ U :=
      hsub (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hu_hi.trans hr.2))
    exact ⟨⟨u, huU⟩, hu_lo, hu_hi⟩
  have hle : 2 * ε ≤ rawHermeticRadius U x lam :=
    le_csSup (bddAbove_rawHermeticRadiusSet x lam) hmem
  rw [hermeticRadius_def]
  linarith

end HermeticRadiusImplicit

/-! ### Infimum-Distance Oscillation for Maximal `ε`-Separated Sets -/

section SeparationOscillation

/-- General scale-annulus oscillation lemma: if `0 < lam ≤ 1`, `0 < ε ≤ R`, every `r ∈ (0, R]`
admits `u : Y` with `lam * r ≤ dist x u ≤ r`, and `E` is maximal `ε`-separated in `Y`, then some
`u ∈ Metric.closedBall x ε` satisfies `lam * ε / 8 ≤ |Metric.infDist u E - Metric.infDist x E|`. -/
theorem exists_mem_closedBall_abs_infDist_sub_ge_of_forall_Ioc {Y : Type*} [MetricSpace Y]
    {x : Y} {lam ε R : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hε0 : 0 < ε) (hεR : ε ≤ R)
    (hscale : ∀ r ∈ Set.Ioc 0 R, ∃ u : Y, lam * r ≤ dist x u ∧ dist x u ≤ r)
    {E : Set Y} (hE : IsMaxEpsSeparated ε E) :
    ∃ u ∈ Metric.closedBall x ε,
      lam * ε / 8 ≤ |Metric.infDist u E - Metric.infDist x E| := by
  have hdense : IsEpsDense ε E :=
    (isMaxEpsSeparated_iff_isEpsDense hε0 hE.isSeparatedBy).mp hE
  obtain ⟨s₀, hs₀, hxs₀⟩ := isEpsDense_iff.mp hdense x
  have hE_ne : E.Nonempty := ⟨s₀, hs₀⟩
  set α : ℝ := lam / 8
  have hα_pos : 0 < α := div_pos hlam0 (by norm_num)
  by_cases hcase : α * ε ≤ Metric.infDist x E
  · refine ⟨s₀, Metric.mem_closedBall.mpr (by simpa [dist_comm] using hxs₀.le), ?_⟩
    have hs₀_zero : Metric.infDist s₀ E = 0 := Metric.infDist_zero_of_mem hs₀
    have hnonneg : 0 ≤ Metric.infDist x E := (mul_pos hα_pos hε0).le.trans hcase
    calc
      lam * ε / 8 = α * ε := by ring
      _ ≤ Metric.infDist x E := hcase
      _ = |Metric.infDist s₀ E - Metric.infDist x E| := by
        rw [hs₀_zero, zero_sub, abs_neg, abs_of_nonneg hnonneg]
  · push Not at hcase
    obtain ⟨s, hs, hxs⟩ := (Metric.infDist_lt_iff hE_ne).mp hcase
    set r : ℝ := 3 * ε / 8
    have hr_def : r = 3 * ε / 8 := rfl
    have hr_mem : r ∈ Set.Ioc 0 R := ⟨by positivity, by linarith⟩
    obtain ⟨u, hux_lo, hux_hi⟩ := hscale r hr_mem
    have hu_ball : u ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_comm]
      linarith
    have hus_lt : dist u s < ε / 2 := by
      have htri : dist u s ≤ dist x u + dist x s := by
        rw [dist_comm x u]
        exact dist_triangle u x s
      have hα_le : α ≤ 1 / 8 := by
        dsimp [α]
        linarith
      have hαε : α * ε ≤ ε / 8 := by nlinarith
      dsimp [r] at hux_hi
      linarith
    have hus_le_inf : dist u s ≤ Metric.infDist u E := by
      refine (Metric.le_infDist hE_ne).mpr fun t ht ↦ ?_
      by_cases hts : t = s
      · rw [hts]
      · have hsep : ε ≤ dist s t :=
          Metric.isSeparatedBy_iff.mp hE.isSeparatedBy s hs t ht (Ne.symm hts)
        have htri : dist s t ≤ dist u s + dist u t := by
          rw [dist_comm u s]
          exact dist_triangle s u t
        linarith
    have hus_ge : 2 * α * ε ≤ dist u s := by
      have htri : dist x u ≤ dist x s + dist u s := by
        rw [dist_comm u s]
        exact dist_triangle x s u
      have hlr : lam * r = 3 * α * ε := by
        dsimp [r, α]
        ring
      linarith
    refine ⟨u, hu_ball, ?_⟩
    have hdiff : lam * ε / 8 ≤ Metric.infDist u E - Metric.infDist x E := by
      have hae : lam * ε / 8 = α * ε := by
        dsimp [α]
        ring
      linarith
    exact hdiff.trans (le_abs_self _)

/-- Infimum-distance oscillation bound on a metric space `Y`: if `0 < lam < hermeticityAt Y x`,
`0 < ε ≤ hermeticRadius Y x lam`, and `E` is maximal `ε`-separated in `Y`, then there exists
`u ∈ Metric.closedBall x ε` such that `lam * ε / 8 ≤ |Metric.infDist u E - Metric.infDist x E|`. -/
theorem exists_mem_closedBall_abs_infDist_sub_ge {Y : Type*} [MetricSpace Y] {x : Y} {lam ε : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < hermeticityAt Y x) (hε0 : 0 < ε)
    (hεR : ε ≤ hermeticRadius Y x lam) {E : Set Y} (hE : IsMaxEpsSeparated ε E) :
    ∃ u ∈ Metric.closedBall x ε,
      lam * ε / 8 ≤ |Metric.infDist u E - Metric.infDist x E| :=
  exists_mem_closedBall_abs_infDist_sub_ge_of_forall_Ioc hlam0
    (hlam.le.trans (hermeticityAt_le_one Y x)) hε0 le_rfl
    (fun _ hr ↦ exists_dist_mem_Icc_of_le_hermeticRadius ⟨hr.1, hr.2.trans hεR⟩) hE

private lemma infDist_subtype_preimage_eq {X : Type*} [MetricSpace X] {G S : Set X}
    (hSG : S ⊆ G) (y : G) :
    Metric.infDist y ((Subtype.val : G → X) ⁻¹' S) = Metric.infDist y.1 S := by
  have hed : Metric.infEDist y ((Subtype.val : G → X) ⁻¹' S) = Metric.infEDist y.1 S := by
    rw [Metric.infEDist, Metric.infEDist]
    refine le_antisymm (le_iInf₂ fun s hs ↦ ?_) (le_iInf₂ fun e he ↦ ?_)
    · exact iInf₂_le (⟨s, hSG hs⟩ : G) hs
    · exact iInf₂_le e.1 he
  rw [Metric.infDist, Metric.infDist, hed]

/-- Ambient-subset oscillation corollary: if `0 < lam < hermeticityAt X x`,
`0 < ε ≤ hermeticRadius X x lam`, `Metric.closedBall x ε ⊆ G`, and `S` is maximal `ε`-separated in
`G`, then there exists `u ∈ Metric.closedBall x ε` with `u ∈ G` and
`lam * ε / 8 ≤ |Metric.infDist u S - Metric.infDist x S|`. -/
theorem exists_mem_closedBall_abs_infDist_sub_ge_in {X : Type*} [MetricSpace X] {G S : Set X}
    {x : X} {lam ε : ℝ} (hlam0 : 0 < lam) (hlam : lam < hermeticityAt X x) (hε0 : 0 < ε)
    (hεR : ε ≤ hermeticRadius X x lam) (hsub : Metric.closedBall x ε ⊆ G)
    (hS : IsMaxEpsSeparatedIn ε G S) :
    ∃ u ∈ Metric.closedBall x ε,
      u ∈ G ∧ lam * ε / 8 ≤ |Metric.infDist u S - Metric.infDist x S| := by
  have hxG : x ∈ G := hsub (Metric.mem_closedBall_self hε0.le)
  let x' : G := ⟨x, hxG⟩
  obtain ⟨hSG, hE⟩ := isMaxEpsSeparatedIn_iff_subtype.mp hS
  have hscale : ∀ r ∈ Set.Ioc 0 ε, ∃ u : G, lam * r ≤ dist x' u ∧ dist x' u ≤ r := by
    intro r hr
    obtain ⟨v, hv_lo, hv_hi⟩ :=
      exists_dist_mem_Icc_of_le_hermeticRadius ⟨hr.1, hr.2.trans hεR⟩
    have hvG : v ∈ G :=
      hsub (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hv_hi.trans hr.2))
    exact ⟨⟨v, hvG⟩, hv_lo, hv_hi⟩
  obtain ⟨u', hu'_ball, hu'_osc⟩ :=
    exists_mem_closedBall_abs_infDist_sub_ge_of_forall_Ioc hlam0
      (hlam.le.trans (hermeticityAt_le_one X x)) hε0 le_rfl hscale hE
  rw [infDist_subtype_preimage_eq hSG u', infDist_subtype_preimage_eq hSG x'] at hu'_osc
  exact ⟨u'.1, hu'_ball, u'.2, hu'_osc⟩

end SeparationOscillation

/-! ### Sharp Punctured Lower-Limit Comparison for `littleLipDeriv` -/

section PuncturedLiminfComparison

/-- Sharp general lower bound relating the punctured lower limit of difference quotients at `x` to
`littleLipDeriv f x`, scaled by the pointwise hermeticity `ENNReal.ofReal (hermeticityAt X x)`. -/
theorem ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv {X : Type*} [MetricSpace X]
    (f : X → ℝ) (x : X) :
    ENNReal.ofReal (hermeticityAt X x) *
        Filter.liminf (fun u : X ↦ ENNReal.ofReal (|f u - f x| / dist u x)) (𝓝[≠] x) ≤
      littleLipDeriv f x := by
  set H := hermeticityAt X x
  set L := Filter.liminf (fun u : X ↦ ENNReal.ofReal (|f u - f x| / dist u x)) (𝓝[≠] x)
  by_cases hH : H ≤ 0
  · simp [ENNReal.ofReal_eq_zero.mpr hH]
  push Not at hH
  by_cases hL : L = 0
  · simp [hL]
  have hL_sup : L = ⨆ (c₂ : ℝ) (_ : 0 < c₂) (_ : ENNReal.ofReal c₂ < L), ENNReal.ofReal c₂ := by
    refine le_antisymm ?_ (iSup₂_le fun _ _ ↦ iSup_le fun hc₂L ↦ hc₂L.le)
    by_cases hL_top : L = ⊤
    · rw [hL_top]
      refine top_le_iff.mpr (ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_)
      set c₂ : ℝ := (M : ℝ) + 1
      have hc₂0 : 0 < c₂ := by positivity
      have hc₂_top : ENNReal.ofReal c₂ < ⊤ := ENNReal.ofReal_lt_top
      calc
        (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ ≤ ENNReal.ofReal c₂ := ENNReal.ofReal_le_ofReal (by dsimp [c₂]; linarith)
        _ ≤ ⨆ (c : ℝ) (_ : 0 < c) (_ : ENNReal.ofReal c < ⊤), ENNReal.ofReal c :=
          le_iSup₂_of_le c₂ hc₂0 (le_iSup_of_le hc₂_top le_rfl)
    · have hL_real_pos : 0 < L.toReal := ENNReal.toReal_pos hL hL_top
      calc
        L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL_top).symm
        _ = ⨆ c₂ ∈ Set.Ioo 0 L.toReal, ENNReal.ofReal c₂ := ofReal_eq_biSup_Ioo hL_real_pos
        _ ≤ ⨆ (c₂ : ℝ) (_ : 0 < c₂) (_ : ENNReal.ofReal c₂ < L), ENNReal.ofReal c₂ := by
          refine iSup₂_le fun c₂ hc₂ ↦ ?_
          have hc₂L : ENNReal.ofReal c₂ < L := by
            rw [← ENNReal.ofReal_toReal hL_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hL_real_pos).mpr hc₂.2
          exact le_iSup₂_of_le c₂ hc₂.1 (le_iSup_of_le hc₂L le_rfl)
  rw [ofReal_eq_biSup_Ioo hH, hL_sup, ENNReal.iSup_mul]
  refine iSup_le fun c₁ ↦ ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun ⟨hc₁0, hc₁H⟩ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun c₂ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hc₂0 ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hc₂L ↦ ?_
  rw [← ENNReal.ofReal_mul hc₁0.le]
  rw [show L = _ from Filter.liminf_eq_iSup_iInf] at hc₂L
  obtain ⟨V, hV, hc₂V⟩ := lt_biSup_iff.mp hc₂L
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.mp hV
  have hc₁_lt : ENNReal.ofReal c₁ < littleLipDeriv (dist x) x := by
    rw [← ofReal_hermeticityAt_eq_littleLipDeriv_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hH).mpr hc₁H
  rw [littleLipDeriv_def] at hc₁_lt ⊢
  have hev_c₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal c₁ < lipAtScale (dist x) r x :=
    eventually_lt_of_lt_liminf hc₁_lt
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ, hev_c₁] with r ⟨hr0, hrδ⟩ hr_scale
  rw [lipAtScale_def] at hr_scale
  obtain ⟨u, hu_ball, hu_gt⟩ := lt_biSup_iff.mp hr_scale
  have hdist_quot : c₁ < dist u x / r := by
    have heq : |dist x x - dist x u| = dist u x := by
      rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg, dist_comm]
    rw [heq] at hu_gt
    by_contra! hle
    exact not_le_of_gt hu_gt (ENNReal.ofReal_le_ofReal hle)
  have hc₁r_lt : c₁ * r < dist u x := (lt_div_iff₀ hr0).mp hdist_quot
  have hux_pos : 0 < dist u x := (mul_pos hc₁0 hr0).trans hc₁r_lt
  have hu_ne : u ≠ x := dist_pos.mp hux_pos
  have hu_memV : u ∈ V := hδV ⟨Metric.ball_subset_ball hrδ.le hu_ball, hu_ne⟩
  have hc₂_le_enn : ENNReal.ofReal c₂ ≤ ENNReal.ofReal (|f u - f x| / dist u x) :=
    hc₂V.le.trans (biInf_le (fun y ↦ ENNReal.ofReal (|f y - f x| / dist y x)) hu_memV)
  have hc₂_le : c₂ ≤ |f u - f x| / dist u x := by
    by_contra! hlt'
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hc₂0).mpr hlt') hc₂_le_enn
  have hfu : c₂ * dist u x ≤ |f x - f u| := by
    rw [abs_sub_comm]
    exact (le_div_iff₀ hux_pos).mp hc₂_le
  have hprod : (c₁ * c₂) * r ≤ |f x - f u| := by nlinarith
  exact ofReal_le_lipAtScale_of_mem_ball hr0 hu_ball hprod

/-- When `hermeticityAt X x = 1`, the unscaled punctured lower limit of difference quotients at `x`
is bounded above by `littleLipDeriv f x`. -/
theorem liminf_punctured_le_littleLipDeriv_of_hermeticityAt_eq_one {X : Type*} [MetricSpace X]
    (f : X → ℝ) {x : X} (hH : hermeticityAt X x = 1) :
    Filter.liminf (fun u : X ↦ ENNReal.ofReal (|f u - f x| / dist u x)) (𝓝[≠] x) ≤
      littleLipDeriv f x := by
  have h := ofReal_hermeticityAt_mul_liminf_punctured_le_littleLipDeriv f x
  rwa [hH, ENNReal.ofReal_one, one_mul] at h

/-- On every nontrivial real normed space `E`, the unscaled punctured lower limit of difference
quotients at `x` is bounded above by `littleLipDeriv f x`. -/
theorem liminf_punctured_le_littleLipDeriv_of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (f : E → ℝ) (x : E) :
    Filter.liminf (fun u : E ↦ ENNReal.ofReal (|f u - f x| / dist u x)) (𝓝[≠] x) ≤
      littleLipDeriv f x :=
  liminf_punctured_le_littleLipDeriv_of_hermeticityAt_eq_one f
    (hermeticityAt_eq_one_of_normedSpace x)

end PuncturedLiminfComparison

/-! ### Continuous Strictness Witness on `ℝ` -/

section StrictnessWitness

/-- Continuous real function `u ↦ |u * sin (log |u|)|` (extended by `0` at `0`), whose punctured
lower limit of difference quotients at `0` vanishes while `littleLipDeriv` at `0` is strictly
positive. -/
noncomputable def oscillatingLogSin (u : ℝ) : ℝ :=
  if u = 0 then 0 else |u * Real.sin (Real.log |u|)|

/-- Definitional unfolding of `oscillatingLogSin`. -/
theorem oscillatingLogSin_def (u : ℝ) :
    oscillatingLogSin u = if u = 0 then 0 else |u * Real.sin (Real.log |u|)| :=
  rfl

@[simp, grind =]
theorem oscillatingLogSin_zero : oscillatingLogSin 0 = 0 := by
  simp [oscillatingLogSin]

private lemma oscillatingLogSin_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    oscillatingLogSin u = |u * Real.sin (Real.log |u|)| := by
  rw [oscillatingLogSin_def]
  split_ifs with h
  · exact False.elim (hu h)
  · rfl

private lemma oscillatingLogSin_nonneg (u : ℝ) : 0 ≤ oscillatingLogSin u := by
  rw [oscillatingLogSin_def]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

private lemma oscillatingLogSin_le_abs (u : ℝ) : oscillatingLogSin u ≤ |u| := by
  rw [oscillatingLogSin_def]
  split_ifs with hu
  · simp [hu]
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_sin_le_one _)

/-- `oscillatingLogSin` is continuous on `ℝ`. -/
theorem continuous_oscillatingLogSin : Continuous oscillatingLogSin := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu ↦ ?_⟩
    rw [oscillatingLogSin_zero, Real.dist_eq, sub_zero, abs_of_nonneg (oscillatingLogSin_nonneg u)]
    exact (oscillatingLogSin_le_abs u).trans_lt (by simpa [Real.dist_eq] using hu)
  · have hopen : {u : ℝ | u ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
    have heq : oscillatingLogSin =ᶠ[𝓝 x] fun u : ℝ ↦ |u * Real.sin (Real.log |u|)| := by
      filter_upwards [hopen] with u hu
      exact oscillatingLogSin_of_ne_zero hu
    refine ContinuousAt.congr ?_ heq.symm
    have hlog : ContinuousAt (fun u : ℝ ↦ Real.log |u|) x :=
      (Real.continuousAt_log (abs_ne_zero.mpr hx)).comp continuous_abs.continuousAt
    exact (continuousAt_id.mul (Real.continuous_sin.continuousAt.comp hlog)).abs

/-- At `0 : ℝ`, the punctured lower limit of difference quotients of `oscillatingLogSin` equals
`0`. -/
theorem liminf_punctured_oscillatingLogSin_zero :
    Filter.liminf
        (fun u : ℝ ↦ ENNReal.ofReal (|oscillatingLogSin u - oscillatingLogSin 0| / dist u 0))
        (𝓝[≠] 0) = 0 := by
  rw [Filter.liminf_eq_iSup_iInf]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) zero_le
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (-Real.log δ / Real.pi))
  set u := Real.exp (-(((k : ℝ) + 1) * Real.pi))
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < δ := by
    have hk' : -Real.log δ / Real.pi < (k : ℝ) + 1 := by
      linarith [le_max_right (0 : ℝ) (-Real.log δ / Real.pi)]
    have hmul : -Real.log δ < ((k : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp hk'
    have hneg : -(((k : ℝ) + 1) * Real.pi) < Real.log δ := by linarith
    calc
      u < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr hneg
      _ = δ := Real.exp_log hδ
  have hu_mem : u ∈ s := hδs ⟨by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt, hu_pos.ne'⟩
  have hu_val : oscillatingLogSin u = 0 := by
    rw [oscillatingLogSin_of_ne_zero hu_pos.ne', abs_of_pos hu_pos, Real.log_exp]
    have hsin : Real.sin (-(((k : ℝ) + 1) * Real.pi)) = 0 := by
      have hint : -(((k : ℝ) + 1) * Real.pi) = ((-((k : ℤ) + 1) : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [hint, Real.sin_int_mul_pi]
    simp [hsin]
  refine (biInf_le
    (fun y : ℝ ↦ ENNReal.ofReal (|oscillatingLogSin y - oscillatingLogSin 0| / dist y 0))
    hu_mem).trans ?_
  simp [hu_val]

/-- At `0 : ℝ`, `littleLipDeriv oscillatingLogSin 0` is bounded below by `exp (-π) > 0`. -/
theorem ofReal_exp_neg_pi_le_littleLipDeriv_oscillatingLogSin_zero :
    ENNReal.ofReal (Real.exp (-Real.pi)) ≤ littleLipDeriv oscillatingLogSin 0 := by
  rw [littleLipDeriv_def]
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  set x₀ : ℝ := (Real.log r - Real.pi / 2) / Real.pi
  set m : ℤ := Int.ceil x₀ - 1
  have hm_lt : (m : ℝ) < x₀ := by
    dsimp [m]
    have hceil : (Int.ceil x₀ : ℝ) < x₀ + 1 := Int.ceil_lt_add_one x₀
    push_cast
    linarith
  have hm_ge : x₀ - 1 ≤ (m : ℝ) := by
    dsimp [m]
    have hceil : x₀ ≤ (Int.ceil x₀ : ℝ) := Int.le_ceil x₀
    push_cast
    linarith
  set t : ℝ := (m : ℝ) * Real.pi + Real.pi / 2
  have ht_lt : t < Real.log r := by
    have hmul : (m : ℝ) * Real.pi < Real.log r - Real.pi / 2 :=
      (lt_div_iff₀ Real.pi_pos).mp hm_lt
    dsimp [t]
    linarith
  have ht_ge : Real.log r - Real.pi ≤ t := by
    have hmul : Real.log r - Real.pi / 2 - Real.pi ≤ (m : ℝ) * Real.pi := by
      have h1 : (x₀ - 1) * Real.pi ≤ (m : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hm_ge Real.pi_pos.le
      have h2 : (x₀ - 1) * Real.pi = Real.log r - Real.pi / 2 - Real.pi := by
        dsimp [x₀]
        field_simp [Real.pi_pos.ne']
      linarith
    dsimp [t]
    linarith
  set u : ℝ := Real.exp t
  have hu_pos : 0 < u := Real.exp_pos t
  have hu_lt_r : u < r := (Real.exp_lt_exp.mpr ht_lt).trans_eq (Real.exp_log hr')
  have hu_ge : Real.exp (-Real.pi) * r ≤ u := by
    calc
      Real.exp (-Real.pi) * r = Real.exp (Real.log r - Real.pi) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hr', mul_comm]
      _ ≤ u := Real.exp_le_exp.mpr ht_ge
  have hu_ball : u ∈ Metric.ball (0 : ℝ) r := by
    simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt_r
  have hu_val : oscillatingLogSin u = u := by
    rw [oscillatingLogSin_of_ne_zero hu_pos.ne', abs_of_pos hu_pos, Real.log_exp, abs_mul,
      abs_of_pos hu_pos]
    have hsin : |Real.sin t| = 1 := by
      dsimp [t]
      rw [add_comm, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, abs_zpow, abs_neg,
        abs_one, one_zpow]
    rw [hsin, mul_one]
  refine ofReal_le_lipAtScale_of_mem_ball hr' hu_ball ?_
  rw [oscillatingLogSin_zero, zero_sub, abs_neg, hu_val, abs_of_pos hu_pos]
  exact hu_ge

/-- Strictness of the punctured-`liminf` bound on Euclidean `ℝ`: `oscillatingLogSin` is continuous
and satisfies strict inequality between the punctured lower limit and `littleLipDeriv` at `0`. -/
theorem liminf_punctured_lt_littleLipDeriv_oscillatingLogSin :
    Continuous oscillatingLogSin ∧
      Filter.liminf
          (fun u : ℝ ↦ ENNReal.ofReal (|oscillatingLogSin u - oscillatingLogSin 0| / dist u 0))
          (𝓝[≠] 0) <
        littleLipDeriv oscillatingLogSin 0 := by
  refine ⟨continuous_oscillatingLogSin, ?_⟩
  rw [liminf_punctured_oscillatingLogSin_zero]
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    ofReal_exp_neg_pi_le_littleLipDeriv_oscillatingLogSin_zero

end StrictnessWitness

/-! ### Compact, Perfect, Hermetic Counterexample When `hermeticityAt < 1` -/

section ShellCounterexample

/-- Union of `{0}` and the concentric intervals `[1 / 3 ^ (n + 1), 2 / 3 ^ (n + 1)]` in `ℝ`
(`n : ℕ`). -/
noncomputable def shellSet : Set ℝ :=
  {0} ∪ ⋃ n : ℕ, Set.Icc ((1 : ℝ) / 3 ^ (n + 1)) (2 / 3 ^ (n + 1))

/-- Definitional unfolding of `shellSet`. -/
theorem shellSet_def :
    shellSet = {0} ∪ ⋃ n : ℕ, Set.Icc ((1 : ℝ) / 3 ^ (n + 1)) (2 / 3 ^ (n + 1)) :=
  rfl

/-- Metric subspace `shellSet` of `ℝ`. -/
abbrev ShellSpace : Type := shellSet

/-- `0` belongs to `shellSet`. -/
theorem zero_mem_shellSet : (0 : ℝ) ∈ shellSet :=
  Or.inl rfl

/-- The origin `0` viewed as a point of `ShellSpace`. -/
noncomputable def shellZero : ShellSpace :=
  ⟨0, zero_mem_shellSet⟩

/-- Definitional unfolding of `shellZero`. -/
theorem shellZero_def : (shellZero : ShellSpace).1 = 0 :=
  rfl

/-- Continuous coordinate inclusion `ShellSpace → ℝ`. -/
def shellInclusion (u : ShellSpace) : ℝ :=
  u.1

/-- Definitional unfolding of `shellInclusion`. -/
theorem shellInclusion_def (u : ShellSpace) : shellInclusion u = u.1 :=
  rfl

/-- `shellInclusion` is continuous on `ShellSpace`. -/
theorem continuous_shellInclusion : Continuous shellInclusion :=
  continuous_subtype_val

private lemma nat_add_one_le_three_pow_succ (n : ℕ) : ((n : ℝ) + 1) ≤ 3 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hk : (1 : ℝ) ≤ 3 ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith [show 3 ^ (k + 1 + 1) = 3 * (3 : ℝ) ^ (k + 1) from pow_succ' 3 (k + 1)]

private lemma shellSet_subset_Icc : shellSet ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x (rfl | hx)
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨n, ⟨hlo, hhi⟩⟩ := Set.mem_iUnion.mp hx
    have hpow : (3 : ℝ) ≤ 3 ^ (n + 1) := by
      have h1 : (3 : ℝ) ^ 1 ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ
        (Nat.zero_le n))
      simpa using h1
    have hpos : (0 : ℝ) < 1 / 3 ^ (n + 1) := by positivity
    have hle1 : (2 : ℝ) / 3 ^ (n + 1) ≤ 1 := by
      calc
        (2 : ℝ) / 3 ^ (n + 1) ≤ 2 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
        _ ≤ 1 := by norm_num
    exact ⟨hpos.le.trans hlo, hhi.trans hle1⟩

/-- `shellSet` is a closed subset of `ℝ`. -/
theorem isClosed_shellSet : IsClosed shellSet := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.closure_subset_iff.mpr shellSet_subset_Icc hx
  by_cases hx0 : x ≤ 0
  · have hxeq : x = 0 := le_antisymm hx0 hx_Icc.1
    exact hxeq ▸ zero_mem_shellSet
  · push Not at hx0
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / x)
    set F : Set ℝ := ⋃ n ∈ Finset.range N, Set.Icc ((1 : ℝ) / 3 ^ (n + 1)) (2 / 3 ^ (n + 1))
    have hF_closed : IsClosed F :=
      (Finset.finite_toSet (Finset.range N)).isClosed_biUnion fun _ _ ↦ isClosed_Icc
    have hF_sub : F ⊆ shellSet :=
      iUnion₂_subset fun n _ _ hy ↦ Or.inr (Set.mem_iUnion.mpr ⟨n, hy⟩)
    have hinter : shellSet ∩ Metric.ball x (x / 2) ⊆ F := by
      rintro y ⟨hy_shell, hy_ball⟩
      have hy_gt : x / 2 < y := by
        have hdist : |y - x| < x / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy_ball
        linarith [(abs_lt.mp hdist).1]
      rcases hy_shell with rfl | hy_union
      · linarith
      · obtain ⟨n, hn_mem⟩ := Set.mem_iUnion.mp hy_union
        have hn_lt : n < N := by
          by_contra! hNle
          have hpow1 : (4 / x : ℝ) < (N : ℝ) + 1 := by linarith
          have hpow2 : ((N : ℝ) + 1) ≤ 3 ^ (N + 1) := nat_add_one_le_three_pow_succ N
          have hpow3 : (3 : ℝ) ^ (N + 1) ≤ 3 ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hNle 1)
          have hpow : 4 / x < 3 ^ (n + 1) := hpow1.trans_le (hpow2.trans hpow3)
          have hsmall : 2 / 3 ^ (n + 1) < x / 2 := by
            have hpos3 : (0 : ℝ) < 3 ^ (n + 1) := by positivity
            rw [div_lt_iff₀ hpos3]
            have hmul : 4 < 3 ^ (n + 1) * x := (div_lt_iff₀ hx0).mp hpow
            linarith
          linarith [hn_mem.2]
        exact Set.mem_biUnion (Finset.mem_range.mpr hn_lt) hn_mem
    have hxF : x ∈ closure F := by
      rw [mem_closure_iff_nhds]
      intro V hV
      have hV' : V ∩ Metric.ball x (x / 2) ∈ 𝓝 x :=
        inter_mem hV (Metric.ball_mem_nhds x (half_pos hx0))
      obtain ⟨y, ⟨hyV, hy_ball⟩, hy_shell⟩ := (mem_closure_iff_nhds.mp hx) _ hV'
      exact ⟨y, hyV, hinter ⟨hy_shell, hy_ball⟩⟩
    exact hF_sub (hF_closed.closure_eq ▸ hxF)

/-- `shellSet` is a compact subset of `ℝ`. -/
theorem isCompact_shellSet : IsCompact shellSet :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_shellSet, isCompact_Icc.isBounded.subset shellSet_subset_Icc⟩

private lemma one_third_le_hermeticityAt_shellSpace (y : ShellSpace) :
    (1 : ℝ) / 3 ≤ hermeticityAt ShellSpace y := by
  rcases y with ⟨yv, rfl | hyv⟩
  · rw [hermeticityAt_def]
    refine le_liminf_of_le (isCoboundedUnder_ge_scaleHermeticity _) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2 / 3)] with r ⟨hr0, hr_hi⟩
    let P : ℕ → Prop := fun k ↦ 2 / (3 : ℝ) ^ (k + 1) < r
    have hex : ∃ k : ℕ, P k := by
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / r)
      refine ⟨k, ?_⟩
      change 2 / (3 : ℝ) ^ (k + 1) < r
      have hpow : 2 / r < 3 ^ (k + 1) := by
        linarith [nat_add_one_le_three_pow_succ k]
      have hpos3 : (0 : ℝ) < 3 ^ (k + 1) := by positivity
      rw [div_lt_iff₀ hpos3]
      have hmul : 2 < 3 ^ (k + 1) * r := (div_lt_iff₀ hr0).mp hpow
      linarith
    classical
    let n : ℕ := Nat.find hex
    have hn_lt : 2 / (3 : ℝ) ^ (n + 1) < r := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0'] at hn_lt
      norm_num at hn_lt
      linarith
    have hprev_le : r ≤ 2 / (3 : ℝ) ^ n := by
      have hnot : ¬ P (n - 1) := Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one)
      dsimp [P] at hnot
      push Not at hnot
      rwa [Nat.sub_add_cancel hn_pos] at hnot
    let uval : ℝ := 2 / 3 ^ (n + 1)
    have hu_mem_set : uval ∈ shellSet := by
      refine Or.inr (Set.mem_iUnion.mpr ⟨n, ?_, le_rfl⟩)
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    let u : ShellSpace := ⟨uval, hu_mem_set⟩
    have hu_pos : 0 < uval := by positivity
    have hdist : dist u ⟨0, zero_mem_shellSet⟩ = uval := by
      change |uval - 0| = uval
      rw [sub_zero, abs_of_pos hu_pos]
    have hu_ball : u ∈ Metric.ball (⟨0, zero_mem_shellSet⟩ : ShellSpace) r := by
      rw [Metric.mem_ball, hdist]
      exact hn_lt
    have hu_le_sup : uval ≤
        sSup ((fun z : ShellSpace ↦ dist z ⟨0, zero_mem_shellSet⟩) ''
          Metric.ball ⟨0, zero_mem_shellSet⟩ r) := by
      rw [← hdist]
      exact le_csSup (bddAbove_dist_image_ball _ r) ⟨u, hu_ball, rfl⟩
    have hthird : (1 : ℝ) / 3 * r ≤ uval := by
      calc
        (1 : ℝ) / 3 * r ≤ (1 / 3) * (2 / 3 ^ n) :=
          mul_le_mul_of_nonneg_left hprev_le (by norm_num)
        _ = uval := by
          dsimp [uval]
          rw [pow_succ]
          ring
    rw [one_div_mul_eq_div, le_div_iff₀ hr0]
    exact hthird.trans hu_le_sup
  · obtain ⟨n, ⟨hlo, hhi⟩⟩ := Set.mem_iUnion.mp hyv
    set a_n : ℝ := 1 / 3 ^ (n + 1)
    set b_n : ℝ := 2 / 3 ^ (n + 1)
    have hlen_pos : 0 < (b_n - a_n) / 2 := by
      have hsub : b_n - a_n = 1 / 3 ^ (n + 1) := by
        dsimp [a_n, b_n]
        ring
      rw [hsub]
      positivity
    rw [hermeticityAt_def]
    refine le_liminf_of_le (isCoboundedUnder_ge_scaleHermeticity _) ?_
    filter_upwards [Ioo_mem_nhdsGT hlen_pos] with r ⟨hr0, hr_hi⟩
    by_cases hmid : yv ≤ (a_n + b_n) / 2
    · set uval : ℝ := yv + r / 2
      have hu_Icc : uval ∈ Set.Icc a_n b_n := ⟨by dsimp [uval]; linarith, by dsimp [uval]; linarith⟩
      let u : ShellSpace := ⟨uval, Or.inr (Set.mem_iUnion.mpr ⟨n, hu_Icc⟩)⟩
      have hdist : dist u ⟨yv, Or.inr hyv⟩ = r / 2 := by
        change |uval - yv| = r / 2
        dsimp [uval]
        rw [add_sub_cancel_left, abs_of_pos (half_pos hr0)]
      have hu_ball : u ∈ Metric.ball (⟨yv, Or.inr hyv⟩ : ShellSpace) r := by
        rw [Metric.mem_ball, hdist]
        linarith
      have hsup : r / 2 ≤
          sSup ((fun z : ShellSpace ↦ dist z ⟨yv, Or.inr hyv⟩) ''
            Metric.ball ⟨yv, Or.inr hyv⟩ r) := by
        rw [← hdist]
        exact le_csSup (bddAbove_dist_image_ball _ r) ⟨u, hu_ball, rfl⟩
      rw [one_div_mul_eq_div, le_div_iff₀ hr0]
      linarith
    · push Not at hmid
      set uval : ℝ := yv - r / 2
      have hu_Icc : uval ∈ Set.Icc a_n b_n := ⟨by dsimp [uval]; linarith, by dsimp [uval]; linarith⟩
      let u : ShellSpace := ⟨uval, Or.inr (Set.mem_iUnion.mpr ⟨n, hu_Icc⟩)⟩
      have hdist : dist u ⟨yv, Or.inr hyv⟩ = r / 2 := by
        change |uval - yv| = r / 2
        dsimp [uval]
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr0)]
      have hu_ball : u ∈ Metric.ball (⟨yv, Or.inr hyv⟩ : ShellSpace) r := by
        rw [Metric.mem_ball, hdist]
        linarith
      have hsup : r / 2 ≤
          sSup ((fun z : ShellSpace ↦ dist z ⟨yv, Or.inr hyv⟩) ''
            Metric.ball ⟨yv, Or.inr hyv⟩ r) := by
        rw [← hdist]
        exact le_csSup (bddAbove_dist_image_ball _ r) ⟨u, hu_ball, rfl⟩
      rw [one_div_mul_eq_div, le_div_iff₀ hr0]
      linarith

/-- `ShellSpace` has no isolated points (`derivedSet Set.univ = Set.univ`). -/
theorem derivedSet_shellSpace_eq_univ :
    derivedSet (Set.univ : Set ShellSpace) = Set.univ :=
  Set.eq_univ_of_forall fun y ↦
    mem_derivedSet_of_hermeticityAt_pos
      ((by norm_num : (0 : ℝ) < 1 / 3).trans_le (one_third_le_hermeticityAt_shellSpace y))

/-- Global hermeticity of `ShellSpace` is at least `1 / 3`. -/
theorem one_third_le_hermeticity_shellSpace :
    (1 : ℝ) / 3 ≤ hermeticity ShellSpace :=
  (le_hermeticity_iff (by norm_num)).mpr fun y _ ↦ one_third_le_hermeticityAt_shellSpace y

/-- `ShellSpace` is a hermetic metric space. -/
theorem isHermetic_shellSpace : IsHermetic ShellSpace :=
  isHermetic_iff.mpr ((by norm_num : (0 : ℝ) < 1 / 3).trans_le one_third_le_hermeticity_shellSpace)

/-- At `shellZero`, the punctured lower limit of difference quotients of `shellInclusion` equals
`1`. -/
theorem liminf_punctured_shellInclusion_shellZero :
    Filter.liminf
        (fun u : ShellSpace ↦
          ENNReal.ofReal (|shellInclusion u - shellInclusion shellZero| / dist u shellZero))
        (𝓝[≠] shellZero) = 1 := by
  have hmem : shellZero ∈ derivedSet (Set.univ : Set ShellSpace) := by
    rw [derivedSet_shellSpace_eq_univ]
    exact mem_univ _
  have hne : (𝓝[≠] shellZero).NeBot := by
    rwa [mem_derivedSet, AccPt, principal_univ, inf_top_eq] at hmem
  have hev : (fun u : ShellSpace ↦
      ENNReal.ofReal (|shellInclusion u - shellInclusion shellZero| / dist u shellZero)) =ᶠ[
        𝓝[≠] shellZero] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hpos : 0 < dist u shellZero := dist_pos.mpr hu
    have heq : |shellInclusion u - shellInclusion shellZero| = dist u shellZero :=
      Real.dist_eq u.1 0 |>.symm
    rw [heq, div_self hpos.ne', ENNReal.ofReal_one]
  rw [Filter.liminf_congr hev]
  exact Filter.liminf_const (1 : ℝ≥0∞)

/-- At `shellZero`, `littleLipDeriv shellInclusion shellZero` is bounded above by `2 / 3`. -/
theorem littleLipDeriv_shellInclusion_shellZero_le :
    littleLipDeriv shellInclusion shellZero ≤ ENNReal.ofReal (2 / 3) := by
  rw [littleLipDeriv_def, Filter.liminf_eq_iSup_iInf]
  refine iSup₂_le fun s hs ↦ ?_
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  set r : ℝ := 1 / 3 ^ (n + 1)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < δ := by
    have hpow : 1 / δ < 3 ^ (n + 1) := by linarith [nat_add_one_le_three_pow_succ n]
    have hpos3 : (0 : ℝ) < 3 ^ (n + 1) := by positivity
    dsimp [r]
    rw [div_lt_iff₀ hpos3]
    have hmul : 1 < 3 ^ (n + 1) * δ := (div_lt_iff₀ hδ).mp hpow
    linarith
  have hrs : r ∈ s := hδs ⟨hr_pos, hr_lt⟩
  refine (biInf_le (fun r' ↦ lipAtScale shellInclusion r' shellZero) hrs).trans ?_
  refine lipAtScale_le_iff.mpr fun u hu ↦ ?_
  have hu_lt : u.1 < r := by
    have hdist : |u.1 - 0| < r := Metric.mem_ball.mp hu
    have hnonneg : 0 ≤ u.1 := (shellSet_subset_Icc u.2).1
    rwa [sub_zero, abs_of_nonneg hnonneg] at hdist
  have hu_le : u.1 ≤ (2 / 3) * r := by
    rcases u.2 with hu0 | hu_union
    · rw [mem_singleton_iff.mp hu0]
      positivity
    · obtain ⟨k, ⟨hk_lo, hk_hi⟩⟩ := Set.mem_iUnion.mp hu_union
      have hnk : n + 1 < k + 1 := by
        by_contra! hle
        have hpow : (3 : ℝ) ^ (k + 1) ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) hle
        have hr_le : r ≤ 1 / 3 ^ (k + 1) :=
          one_div_le_one_div_of_le (by positivity) hpow
        linarith
      have hnk' : n + 2 ≤ k + 1 := hnk
      have hpow : (3 : ℝ) ^ (n + 2) ≤ 3 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hnk'
      calc
        u.1 ≤ 2 / 3 ^ (k + 1) := hk_hi
        _ ≤ 2 / 3 ^ (n + 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
        _ = (2 / 3) * r := by
          dsimp [r]
          rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
          ring
  have hnonneg : 0 ≤ u.1 := (shellSet_subset_Icc u.2).1
  have hquot : |shellInclusion shellZero - shellInclusion u| / r ≤ 2 / 3 := by
    rw [shellInclusion_def, shellInclusion_def, shellZero_def, zero_sub, abs_neg,
      abs_of_nonneg hnonneg]
    exact (div_le_iff₀ hr_pos).mpr hu_le
  exact ENNReal.ofReal_le_ofReal hquot

/-- On the compact, perfect, hermetic metric space `ShellSpace`, the continuous function
`shellInclusion` does not satisfy the unscaled punctured-`liminf` inequality at `shellZero`. -/
theorem not_liminf_punctured_le_littleLipDeriv_shellInclusion :
    ¬ (Filter.liminf
          (fun u : ShellSpace ↦
            ENNReal.ofReal (|shellInclusion u - shellInclusion shellZero| / dist u shellZero))
          (𝓝[≠] shellZero) ≤
        littleLipDeriv shellInclusion shellZero) := by
  rw [liminf_punctured_shellInclusion_shellZero]
  intro hle
  have hlt : ENNReal.ofReal (2 / 3) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact not_lt_of_ge (hle.trans littleLipDeriv_shellInclusion_shellZero_le) hlt

end ShellCounterexample

end Papers.arxiv_2504_06931

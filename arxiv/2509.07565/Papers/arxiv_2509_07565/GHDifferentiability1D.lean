module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Suhail, Tauheed, Akhlad Iqbal, "On the
   Characterization of gH-partial derivatives and gH-Product for Interval-Valued Functions",
   arXiv:2509.07565, https://arxiv.org/abs/2509.07565v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ClusterPt
public import PaperLib.Analysis.IntervalCalculus.Subdifferential
public import Papers.arxiv_2509_07565.IntervalArithmetic

/-!
# One-Dimensional Generalized Hukuhara Differentiability and Complementarity

This module formalizes one-dimensional generalized Hukuhara (gH) differentiability (Definition 2.2),
one-sided gH-derivatives, real difference quotients, right/left complementarity of endpoint
difference quotients (Definition 3.2), and D. Qiu's complete four-case characterization of 1D
gH-differentiability invoked in the proof of Theorem 3.1 of Suhail, Tauheed, and Iqbal
(`arXiv:2509.07565`).

## Main declarations

* `Papers.arxiv_2509_07565.diffQuot`: Real difference quotient $\gamma_f(x_0, t) =
  (f(x_0 + t) - f(x_0)) / t$.
* `Papers.arxiv_2509_07565.HasRightDerivAt` and `HasLeftDerivAt`: Right and left derivatives
  of a real-valued function at $x_0$, together with bridges to `HasDerivWithinAt` and `HasDerivAt`.
* `Papers.arxiv_2509_07565.ghDiffQuot`: The gH-difference quotient
  $t^{-1} \cdot (\Phi(x_0 + t) \ominus_{gH} \Phi(x_0))$.
* `Papers.arxiv_2509_07565.HasGHDerivAt`, `HasRightGHDerivAt`, `HasLeftGHDerivAt`:
  Two-sided gH-differentiability (recalled from `NonemptyInterval.HasGHDerivAt`) and one-sided
  gH-differentiability of $\Phi : \mathbb{R} \to \mathcal{I}(\mathbb{R})$ at $x_0$ (Definition 2.2).
* `Papers.arxiv_2509_07565.rightClusterSet`, `leftClusterSet`, `IsRightComplementary`,
  `IsLeftComplementary`: Right and left cluster sets and complementarity at $x_0$
  (Definition 3.2).
* `Papers.arxiv_2509_07565.hasGHDerivAt_iff`: Complete four-case characterization of 1D
  gH-differentiability (D. Qiu 2021, Theorem 2; used in Theorem 3.1).

## Source correspondence

* Definition 2.1 (`Gradient.tex`, lines 199–206).
* Definition 2.2 (`Gradient.tex`, lines 214–222).
* One-sided gH-partial derivatives, difference quotient $\gamma_f$, and Definition 3.2
  (`Gradient.tex`, lines 285–319).
* Theorem 3.1 proof reduction to D. Qiu's 1D theorem (`Gradient.tex`, lines 363–368).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2509_07565

open Filter Set Topology
open scoped NonemptyInterval

/-! ### Real difference quotients and one-sided derivatives -/

/-- Real difference quotient $\gamma_f(x_0, t) = \frac{f(x_0 + t) - f(x_0)}{t}$
(`Gradient.tex`, lines 301–305). -/
@[expose] noncomputable def diffQuot (f : ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  (f (x₀ + t) - f x₀) / t

theorem diffQuot_def (f : ℝ → ℝ) (x₀ t : ℝ) :
    diffQuot f x₀ t = (f (x₀ + t) - f x₀) / t :=
  rfl

/-- Right derivative of a real-valued function `f` at `x₀`:
$f'_+(x_0) = \lim_{t \to 0^+} \frac{f(x_0 + t) - f(x_0)}{t}$. -/
def HasRightDerivAt (f : ℝ → ℝ) (d : ℝ) (x₀ : ℝ) : Prop :=
  Tendsto (diffQuot f x₀) (𝓝[>] 0) (𝓝 d)

theorem HasRightDerivAt_def (f : ℝ → ℝ) (d : ℝ) (x₀ : ℝ) :
    HasRightDerivAt f d x₀ ↔ Tendsto (diffQuot f x₀) (𝓝[>] 0) (𝓝 d) := by
  exact Iff.rfl

/-- Left derivative of a real-valued function `f` at `x₀`:
$f'_-(x_0) = \lim_{t \to 0^-} \frac{f(x_0 + t) - f(x_0)}{t}$. -/
def HasLeftDerivAt (f : ℝ → ℝ) (d : ℝ) (x₀ : ℝ) : Prop :=
  Tendsto (diffQuot f x₀) (𝓝[<] 0) (𝓝 d)

theorem HasLeftDerivAt_def (f : ℝ → ℝ) (d : ℝ) (x₀ : ℝ) :
    HasLeftDerivAt f d x₀ ↔ Tendsto (diffQuot f x₀) (𝓝[<] 0) (𝓝 d) := by
  exact Iff.rfl

private lemma tendsto_diffQuot_within_iff {f : ℝ → ℝ} {d x₀ : ℝ} {u : Set ℝ}
    (h0 : (0 : ℝ) ∉ u) :
    Tendsto (diffQuot f x₀) (𝓝[u] 0) (𝓝 d) ↔
      HasDerivWithinAt f d ((fun t ↦ x₀ + t) '' u) x₀ := by
  set s : Set ℝ := (fun t ↦ x₀ + t) '' u
  have hs_ne : ∀ y ∈ s, y ≠ x₀ := by
    rintro y ⟨t, ht, rfl⟩ heq
    apply h0
    have : t = 0 := by linarith
    rwa [← this]
  have hmap1 : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[u] 0) (𝓝[s] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ x₀ + t) ?_ ?_
    · have hc : ContinuousAt (fun t : ℝ ↦ x₀ + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_image_of_mem _ ht
  have hmap2 : Tendsto (fun y : ℝ ↦ y - x₀) (𝓝[s] x₀) (𝓝[u] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun y : ℝ ↦ y - x₀) ?_ ?_
    · have hc : ContinuousAt (fun y : ℝ ↦ y - x₀) x₀ :=
        (continuous_id.sub continuous_const).continuousAt
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rcases hy with ⟨t, ht, rfl⟩
      simpa only [add_sub_cancel_left] using ht
  rw [hasDerivWithinAt_iff_tendsto, tendsto_iff_norm_sub_tendsto_zero]
  constructor
  · intro h
    have hcomp := h.comp hmap2
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y - x₀ ≠ 0 := sub_ne_zero.mpr (hs_ne y hy)
    simp only [Function.comp_def, diffQuot, add_sub_cancel, smul_eq_mul, Real.norm_eq_abs]
    rw [← abs_inv, ← abs_mul]
    congr 1
    field_simp
  · intro h
    have hcomp := h.comp hmap1
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := fun heq ↦ h0 (heq ▸ ht)
    simp only [Function.comp_def, diffQuot, add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs]
    rw [← abs_inv, ← abs_mul]
    congr 1
    field_simp

/-- Right differentiability at `x₀` in terms of `diffQuot` is equivalent to `HasDerivWithinAt` on
`Ioi x₀`. -/
theorem hasRightDerivAt_iff_hasDerivWithinAt {f : ℝ → ℝ} {d x₀ : ℝ} :
    HasRightDerivAt f d x₀ ↔ HasDerivWithinAt f d (Ioi x₀) x₀ := by
  have himg : (fun t ↦ x₀ + t) '' Ioi 0 = Ioi x₀ := by
    ext y
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ lt_add_of_pos_right x₀ ht,
      fun hy ↦ ⟨y - x₀, sub_pos.mpr hy, add_sub_cancel x₀ y⟩⟩
  rw [HasRightDerivAt, tendsto_diffQuot_within_iff (lt_irrefl 0), himg]

/-- Left differentiability at `x₀` in terms of `diffQuot` is equivalent to `HasDerivWithinAt` on
`Iio x₀`. -/
theorem hasLeftDerivAt_iff_hasDerivWithinAt {f : ℝ → ℝ} {d x₀ : ℝ} :
    HasLeftDerivAt f d x₀ ↔ HasDerivWithinAt f d (Iio x₀) x₀ := by
  have himg : (fun t ↦ x₀ + t) '' Iio 0 = Iio x₀ := by
    ext y
    simp only [mem_image, mem_Iio]
    exact ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ add_lt_of_neg_right x₀ ht,
      fun hy ↦ ⟨y - x₀, sub_neg.mpr hy, add_sub_cancel x₀ y⟩⟩
  rw [HasLeftDerivAt, tendsto_diffQuot_within_iff (lt_irrefl 0), himg]

/-- Punctured two-sided convergence of `diffQuot f x₀` at `0` is equivalent to `HasDerivAt`. -/
theorem tendsto_diffQuot_iff_hasDerivAt {f : ℝ → ℝ} {d x₀ : ℝ} :
    Tendsto (diffQuot f x₀) (𝓝[≠] 0) (𝓝 d) ↔ HasDerivAt f d x₀ := by
  have himg : (fun t ↦ x₀ + t) '' ({0}ᶜ : Set ℝ) = {x₀}ᶜ := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨t, ht, heq⟩ h ↦ ht (by linarith),
      fun hy ↦ ⟨y - x₀, sub_ne_zero.mpr hy, add_sub_cancel x₀ y⟩⟩
  rw [tendsto_diffQuot_within_iff (notMem_compl_iff.mpr rfl), himg, Set.compl_eq_univ_sdiff,
    hasDerivWithinAt_sdiff_singleton, hasDerivWithinAt_univ]

/-- Two-sided convergence of `diffQuot f x₀` as `t → 0` (`t ≠ 0`) holds if and only if both
one-sided derivatives exist and agree. -/
theorem tendsto_diffQuot_iff_right_and_left {f : ℝ → ℝ} {d x₀ : ℝ} :
    Tendsto (diffQuot f x₀) (𝓝[≠] 0) (𝓝 d) ↔
      HasRightDerivAt f d x₀ ∧ HasLeftDerivAt f d x₀ := by
  rw [HasRightDerivAt, HasLeftDerivAt]
  have hunion : ({0}ᶜ : Set ℝ) = Ioi 0 ∪ Iio 0 := by
    ext t
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Ioi, mem_Iio,
      ne_iff_lt_or_gt, or_comm]
  rw [hunion, nhdsWithin_union, tendsto_sup]

/-! ### 1D gH-difference quotients and gH-differentiability -/

/-- Generalized Hukuhara difference quotient
$t^{-1} \cdot (\Phi(x_0 + t) \ominus_{gH} \Phi(x_0))$ for an interval-valued function
$\Phi : \mathbb{R} \to \mathcal{I}(\mathbb{R})$. -/
noncomputable def ghDiffQuot (Φ : ℝ → NonemptyInterval ℝ) (x₀ t : ℝ) : NonemptyInterval ℝ :=
  ((Φ (x₀ + t)).ghSub (Φ x₀)).smulReal t⁻¹

theorem ghDiffQuot_def (Φ : ℝ → NonemptyInterval ℝ) (x₀ t : ℝ) :
    ghDiffQuot Φ x₀ t = ((Φ (x₀ + t)).ghSub (Φ x₀)).smulReal t⁻¹ := by
  rfl

/-- For all $t \ne 0$, the lower endpoint of the gH-difference quotient of $\Phi$ equals
$\min\{\gamma_{\Phi^L}(x_0, t), \gamma_{\Phi^U}(x_0, t)\}$. -/
theorem fst_ghDiffQuot (Φ : ℝ → NonemptyInterval ℝ) (x₀ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (ghDiffQuot Φ x₀ t).fst =
      min (diffQuot (fun x => (Φ x).fst) x₀ t) (diffQuot (fun x => (Φ x).snd) x₀ t) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hinv : t⁻¹ ≤ 0 := (inv_lt_zero.mpr hlt).le
    rw [ghDiffQuot_def, NonemptyInterval.fst_smulReal_of_nonpos hinv, NonemptyInterval.snd_ghSub,
      diffQuot, diffQuot]
    have hmul :
        t⁻¹ * max ((Φ (x₀ + t)).fst - (Φ x₀).fst) ((Φ (x₀ + t)).snd - (Φ x₀).snd) =
          min (t⁻¹ * ((Φ (x₀ + t)).fst - (Φ x₀).fst))
            (t⁻¹ * ((Φ (x₀ + t)).snd - (Φ x₀).snd)) := by
      rcases le_total ((Φ (x₀ + t)).fst - (Φ x₀).fst)
          ((Φ (x₀ + t)).snd - (Φ x₀).snd) with h | h
      · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hinv)]
      · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hinv)]
    rw [hmul]
    simp [div_eq_inv_mul]
  · exact (ht rfl).elim
  · have hinv : 0 ≤ t⁻¹ := (inv_pos.mpr hgt).le
    rw [ghDiffQuot_def, NonemptyInterval.fst_smulReal_of_nonneg hinv, NonemptyInterval.fst_ghSub,
      diffQuot, diffQuot, mul_min_of_nonneg _ _ hinv]
    simp [div_eq_inv_mul]

/-- For all $t \ne 0$, the upper endpoint of the gH-difference quotient of $\Phi$ equals
$\max\{\gamma_{\Phi^L}(x_0, t), \gamma_{\Phi^U}(x_0, t)\}$. -/
theorem snd_ghDiffQuot (Φ : ℝ → NonemptyInterval ℝ) (x₀ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (ghDiffQuot Φ x₀ t).snd =
      max (diffQuot (fun x => (Φ x).fst) x₀ t) (diffQuot (fun x => (Φ x).snd) x₀ t) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hinv : t⁻¹ ≤ 0 := (inv_lt_zero.mpr hlt).le
    rw [ghDiffQuot_def, NonemptyInterval.snd_smulReal_of_nonpos hinv, NonemptyInterval.fst_ghSub,
      diffQuot, diffQuot]
    have hmul :
        t⁻¹ * min ((Φ (x₀ + t)).fst - (Φ x₀).fst) ((Φ (x₀ + t)).snd - (Φ x₀).snd) =
          max (t⁻¹ * ((Φ (x₀ + t)).fst - (Φ x₀).fst))
            (t⁻¹ * ((Φ (x₀ + t)).snd - (Φ x₀).snd)) := by
      rcases le_total ((Φ (x₀ + t)).fst - (Φ x₀).fst)
          ((Φ (x₀ + t)).snd - (Φ x₀).snd) with h | h
      · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h hinv)]
      · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h hinv)]
    rw [hmul]
    simp [div_eq_inv_mul]
  · exact (ht rfl).elim
  · have hinv : 0 ≤ t⁻¹ := (inv_pos.mpr hgt).le
    rw [ghDiffQuot_def, NonemptyInterval.snd_smulReal_of_nonneg hinv, NonemptyInterval.snd_ghSub,
      diffQuot, diffQuot, mul_max_of_nonneg _ _ hinv]
    simp [div_eq_inv_mul]

/-- **Definition 2.2** (Stefanini & Bede 2009, `Gradient.tex`, lines 214–222):
$\Phi : \mathbb{R} \to \mathcal{I}(\mathbb{R})$ is gH-differentiable at $x_0$ with gH-derivative
$L \in \mathcal{I}(\mathbb{R})$ if $\lim_{t \to 0} t^{-1} \cdot (\Phi(x_0 + t) \ominus_{gH}
\Phi(x_0)) = L$ in the Hausdorff metric $d_H$, recalled from `NonemptyInterval.HasGHDerivAt`. -/
abbrev HasGHDerivAt (Φ : ℝ → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x₀ : ℝ) : Prop :=
  NonemptyInterval.HasGHDerivAt Φ L x₀

/-- Right gH-differentiability of $\Phi$ at $x_0$ ($t \to 0^+$). -/
def HasRightGHDerivAt (Φ : ℝ → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x₀ : ℝ) : Prop :=
  Tendsto (ghDiffQuot Φ x₀) (𝓝[>] 0) (𝓝 L)

theorem HasRightGHDerivAt_def (Φ : ℝ → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x₀ : ℝ) :
    HasRightGHDerivAt Φ L x₀ ↔ Tendsto (ghDiffQuot Φ x₀) (𝓝[>] 0) (𝓝 L) := by
  exact Iff.rfl

/-- Left gH-differentiability of $\Phi$ at $x_0$ ($t \to 0^-$). -/
def HasLeftGHDerivAt (Φ : ℝ → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x₀ : ℝ) : Prop :=
  Tendsto (ghDiffQuot Φ x₀) (𝓝[<] 0) (𝓝 L)

theorem HasLeftGHDerivAt_def (Φ : ℝ → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x₀ : ℝ) :
    HasLeftGHDerivAt Φ L x₀ ↔ Tendsto (ghDiffQuot Φ x₀) (𝓝[<] 0) (𝓝 L) := by
  exact Iff.rfl

/-- Equivalence between `HasGHDerivAt` and restricting increments $t$ to stay inside an open
interval $(a, b)$ containing $x_0$ (Definition 2.2). -/
theorem hasGHDerivAt_iff_within_Ioo {Φ : ℝ → NonemptyInterval ℝ} {L : NonemptyInterval ℝ}
    {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    HasGHDerivAt Φ L x₀ ↔
      Tendsto (ghDiffQuot Φ x₀) (𝓝[{t | x₀ + t ∈ Ioo a b ∧ t ≠ 0}] 0) (𝓝 L) := by
  have hnhds : {t | x₀ + t ∈ Ioo a b} ∈ 𝓝 (0 : ℝ) := by
    refine Filter.mem_of_superset
      (Ioo_mem_nhds (sub_neg.mpr hx₀.1) (sub_pos.mpr hx₀.2)) ?_
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq : 𝓝[{t : ℝ | x₀ + t ∈ Ioo a b ∧ t ≠ 0}] (0 : ℝ) = 𝓝[≠] 0 := by
    have hset : {t : ℝ | x₀ + t ∈ Ioo a b ∧ t ≠ 0} = {0}ᶜ ∩ {t | x₀ + t ∈ Ioo a b} := by
      ext t
      simp [mem_compl_iff, and_comm]
    rw [hset, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hnhds)]
  rw [heq]
  exact Iff.rfl

/-- Two-sided gH-differentiability holds if and only if both right and left gH-derivatives exist
and agree. -/
theorem hasGHDerivAt_iff_right_and_left {Φ : ℝ → NonemptyInterval ℝ}
    {L : NonemptyInterval ℝ} {x₀ : ℝ} :
    HasGHDerivAt Φ L x₀ ↔ HasRightGHDerivAt Φ L x₀ ∧ HasLeftGHDerivAt Φ L x₀ := by
  have hunion : ({0}ᶜ : Set ℝ) = Ioi 0 ∪ Iio 0 := by
    ext t
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Ioi, mem_Iio,
      ne_iff_lt_or_gt, or_comm]
  rw [HasRightGHDerivAt, HasLeftGHDerivAt]
  change Tendsto (ghDiffQuot Φ x₀) (𝓝[≠] 0) (𝓝 L) ↔ _
  rw [hunion, nhdsWithin_union, tendsto_sup]

/-- Characterization of right gH-differentiability in terms of $\min$ and $\max$ of endpoint
difference quotients. -/
theorem hasRightGHDerivAt_iff_min_max {Φ : ℝ → NonemptyInterval ℝ}
    {L : NonemptyInterval ℝ} {x₀ : ℝ} :
    HasRightGHDerivAt Φ L x₀ ↔
      Tendsto (fun t => min (diffQuot (fun x => (Φ x).fst) x₀ t)
          (diffQuot (fun x => (Φ x).snd) x₀ t)) (𝓝[>] 0) (𝓝 L.fst) ∧
        Tendsto (fun t => max (diffQuot (fun x => (Φ x).fst) x₀ t)
          (diffQuot (fun x => (Φ x).snd) x₀ t)) (𝓝[>] 0) (𝓝 L.snd) := by
  rw [HasRightGHDerivAt, NonemptyInterval.tendsto_iff_tendsto_endpoints]
  refine and_congr (tendsto_congr' ?_) (tendsto_congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fst_ghDiffQuot Φ x₀ (ne_of_gt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact snd_ghDiffQuot Φ x₀ (ne_of_gt ht)

/-- Characterization of left gH-differentiability in terms of $\min$ and $\max$ of endpoint
difference quotients. -/
theorem hasLeftGHDerivAt_iff_min_max {Φ : ℝ → NonemptyInterval ℝ}
    {L : NonemptyInterval ℝ} {x₀ : ℝ} :
    HasLeftGHDerivAt Φ L x₀ ↔
      Tendsto (fun t => min (diffQuot (fun x => (Φ x).fst) x₀ t)
          (diffQuot (fun x => (Φ x).snd) x₀ t)) (𝓝[<] 0) (𝓝 L.fst) ∧
        Tendsto (fun t => max (diffQuot (fun x => (Φ x).fst) x₀ t)
          (diffQuot (fun x => (Φ x).snd) x₀ t)) (𝓝[<] 0) (𝓝 L.snd) := by
  rw [HasLeftGHDerivAt, NonemptyInterval.tendsto_iff_tendsto_endpoints]
  refine and_congr (tendsto_congr' ?_) (tendsto_congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fst_ghDiffQuot Φ x₀ (ne_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact snd_ghDiffQuot Φ x₀ (ne_of_lt ht)

/-! ### Cluster sets and right / left complementarity (Definition 3.2) -/

/-- Set of right cluster points $C_{R(x_0)}(g)$ of $g$ as $t \to 0^+$ (`Gradient.tex`,
line 312). -/
def rightClusterSet (g : ℝ → ℝ) (x₀ : ℝ) : Set ℝ :=
  {y | MapClusterPt y (𝓝[>] 0) (fun t => g (x₀ + t))}

theorem rightClusterSet_def (g : ℝ → ℝ) (x₀ : ℝ) :
    rightClusterSet g x₀ = {y | MapClusterPt y (𝓝[>] 0) (fun t => g (x₀ + t))} := by
  rfl

/-- Set of left cluster points $C_{L(x_0)}(g)$ of $g$ as $t \to 0^-$ (`Gradient.tex`,
line 318). -/
def leftClusterSet (g : ℝ → ℝ) (x₀ : ℝ) : Set ℝ :=
  {y | MapClusterPt y (𝓝[<] 0) (fun t => g (x₀ + t))}

theorem leftClusterSet_def (g : ℝ → ℝ) (x₀ : ℝ) :
    leftClusterSet g x₀ = {y | MapClusterPt y (𝓝[<] 0) (fun t => g (x₀ + t))} := by
  rfl

/-- **Definition 3.2 (right complementary)** (D. Qiu 2021, `Gradient.tex`, lines 308–317):
Two real-valued functions $g_1, g_2$ are *right complementary* at $x_0$ with bounds
$k^L < k^U$ if
(i) $C_{R(x_0)}(g_1) = C_{R(x_0)}(g_2) = \{k^L, k^U\}$, and
(ii) $\lim_{t \to 0^+} \min\{g_1(x_0 + t), g_2(x_0 + t)\} = k^L$ and
$\lim_{t \to 0^+} \max\{g_1(x_0 + t), g_2(x_0 + t)\} = k^U$. -/
def IsRightComplementary (g₁ g₂ : ℝ → ℝ) (x₀ kL kU : ℝ) : Prop :=
  kL < kU ∧
    rightClusterSet g₁ x₀ = {kL, kU} ∧
    rightClusterSet g₂ x₀ = {kL, kU} ∧
    Tendsto (fun t => min (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[>] 0) (𝓝 kL) ∧
    Tendsto (fun t => max (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[>] 0) (𝓝 kU)

theorem IsRightComplementary_def (g₁ g₂ : ℝ → ℝ) (x₀ kL kU : ℝ) :
    IsRightComplementary g₁ g₂ x₀ kL kU ↔
      kL < kU ∧
        rightClusterSet g₁ x₀ = {kL, kU} ∧
        rightClusterSet g₂ x₀ = {kL, kU} ∧
        Tendsto (fun t => min (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[>] 0) (𝓝 kL) ∧
        Tendsto (fun t => max (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[>] 0) (𝓝 kU) := by
  exact Iff.rfl

/-- **Definition 3.2 (left complementary)** (`Gradient.tex`, line 318):
Symmetric analogue of `IsRightComplementary` as $t \to 0^-$. -/
def IsLeftComplementary (g₁ g₂ : ℝ → ℝ) (x₀ kL kU : ℝ) : Prop :=
  kL < kU ∧
    leftClusterSet g₁ x₀ = {kL, kU} ∧
    leftClusterSet g₂ x₀ = {kL, kU} ∧
    Tendsto (fun t => min (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[<] 0) (𝓝 kL) ∧
    Tendsto (fun t => max (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[<] 0) (𝓝 kU)

theorem IsLeftComplementary_def (g₁ g₂ : ℝ → ℝ) (x₀ kL kU : ℝ) :
    IsLeftComplementary g₁ g₂ x₀ kL kU ↔
      kL < kU ∧
        leftClusterSet g₁ x₀ = {kL, kU} ∧
        leftClusterSet g₂ x₀ = {kL, kU} ∧
        Tendsto (fun t => min (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[<] 0) (𝓝 kL) ∧
        Tendsto (fun t => max (g₁ (x₀ + t)) (g₂ (x₀ + t))) (𝓝[<] 0) (𝓝 kU) := by
  exact Iff.rfl

theorem IsRightComplementary.lt {g₁ g₂ : ℝ → ℝ} {x₀ kL kU : ℝ}
    (h : IsRightComplementary g₁ g₂ x₀ kL kU) :
    kL < kU :=
  h.1

theorem IsLeftComplementary.lt {g₁ g₂ : ℝ → ℝ} {x₀ kL kU : ℝ}
    (h : IsLeftComplementary g₁ g₂ x₀ kL kU) :
    kL < kU :=
  h.1

/-! ### Complete 1D characterization of gH-differentiability (D. Qiu 2021, Theorem 2) -/

private lemma mapClusterPt_real_iff {l : Filter ℝ} {u : ℝ → ℝ} {y : ℝ} :
    MapClusterPt y l u ↔ ∀ ε > 0, ∃ᶠ t in l, |u t - y| < ε := by
  rw [mapClusterPt_def, clusterPt_iff_frequently]
  constructor
  · intro h ε hε
    have hmem : Metric.ball y ε ∈ 𝓝 y := Metric.ball_mem_nhds y hε
    simpa [Metric.mem_ball, Real.dist_eq, frequently_map] using h (Metric.ball y ε) hmem
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_map]
    exact (h ε hε).mono fun t ht => hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)

private lemma cluster_subset_of_min_max_tendsto {l : Filter ℝ} {u₁ u₂ : ℝ → ℝ} {kL kU : ℝ}
    (hmin : Tendsto (fun t => min (u₁ t) (u₂ t)) l (𝓝 kL))
    (hmax : Tendsto (fun t => max (u₁ t) (u₂ t)) l (𝓝 kU)) :
    {y | MapClusterPt y l u₁} ⊆ {kL, kU} := by
  intro y hy
  by_contra hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  have hε1 : 0 < |y - kL| := abs_pos.mpr (sub_ne_zero.mpr hnot.1)
  have hε2 : 0 < |y - kU| := abs_pos.mpr (sub_ne_zero.mpr hnot.2)
  set ε := min |y - kL| |y - kU| / 2
  have hε : 0 < ε := half_pos (lt_min hε1 hε2)
  have hev1 : ∀ᶠ t in l, |min (u₁ t) (u₂ t) - kL| < ε := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmin ε hε
  have hev2 : ∀ᶠ t in l, |max (u₁ t) (u₂ t) - kU| < ε := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmax ε hε
  have hfreq : ∃ᶠ t in l, |u₁ t - y| < ε := mapClusterPt_real_iff.mp hy ε hε
  obtain ⟨t, ht_ball, ht1, ht2⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
  have hε_le1 : ε ≤ |y - kL| / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε_le2 : ε ≤ |y - kU| / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  rcases le_total (u₁ t) (u₂ t) with hle | hle
  · rw [min_eq_left hle] at ht1
    have htri : |y - kL| ≤ |u₁ t - y| + |u₁ t - kL| := by
      have : y - kL = (u₁ t - kL) - (u₁ t - y) := by ring
      rw [this]
      calc
        |(u₁ t - kL) - (u₁ t - y)| ≤ |u₁ t - kL| + |u₁ t - y| := abs_sub _ _
        _ = |u₁ t - y| + |u₁ t - kL| := add_comm _ _
    linarith
  · rw [max_eq_left hle] at ht2
    have htri : |y - kU| ≤ |u₁ t - y| + |u₁ t - kU| := by
      have : y - kU = (u₁ t - kU) - (u₁ t - y) := by ring
      rw [this]
      calc
        |(u₁ t - kU) - (u₁ t - y)| ≤ |u₁ t - kU| + |u₁ t - y| := abs_sub _ _
        _ = |u₁ t - y| + |u₁ t - kU| := add_comm _ _
    linarith

private lemma tendsto_right_of_not_cluster_left {l : Filter ℝ} {u₁ u₂ : ℝ → ℝ} {kL kU : ℝ}
    (hlt : kL < kU)
    (hmin : Tendsto (fun t => min (u₁ t) (u₂ t)) l (𝓝 kL))
    (hmax : Tendsto (fun t => max (u₁ t) (u₂ t)) l (𝓝 kU))
    (hnot : ¬MapClusterPt kL l u₁) :
    Tendsto u₁ l (𝓝 kU) ∧ Tendsto u₂ l (𝓝 kL) := by
  rw [mapClusterPt_real_iff] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hev₀⟩ := hnot
  have h1 : Tendsto u₁ l (𝓝 kU) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min (min ε ε₀) ((kU - kL) / 2)
    have hδ : 0 < δ := lt_min (lt_min hε hε₀) (half_pos (sub_pos.mpr hlt))
    have hev_min : ∀ᶠ t in l, |min (u₁ t) (u₂ t) - kL| < δ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmin δ hδ
    have hev_max : ∀ᶠ t in l, |max (u₁ t) (u₂ t) - kU| < δ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmax δ hδ
    filter_upwards [hev₀, hev_min, hev_max] with t ht0 htmin htmax
    have hδ_le_ε₀ : δ ≤ ε₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_ε : δ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
    have hne : u₁ t ≠ min (u₁ t) (u₂ t) := by
      intro heq
      rw [← heq] at htmin
      linarith
    have hmax_eq : max (u₁ t) (u₂ t) = u₁ t := by
      rcases le_total (u₁ t) (u₂ t) with hle | hle
      · exact (hne (min_eq_left hle).symm).elim
      · exact max_eq_left hle
    rw [Real.dist_eq]
    rw [hmax_eq] at htmax
    exact lt_of_lt_of_le htmax hδ_le_ε
  have h2 : Tendsto u₂ l (𝓝 kL) := by
    have hev_gt : ∀ᶠ t in l, (kL + kU) / 2 < u₁ t := by
      have hpos : 0 < (kU - kL) / 2 := half_pos (sub_pos.mpr hlt)
      have := Metric.tendsto_nhds.mp h1 ((kU - kL) / 2) hpos
      filter_upwards [this] with t ht
      rw [Real.dist_eq, abs_sub_lt_iff] at ht
      linarith
    have hev_lt : ∀ᶠ t in l, min (u₁ t) (u₂ t) < (kL + kU) / 2 := by
      have hpos : 0 < (kU - kL) / 2 := half_pos (sub_pos.mpr hlt)
      have := Metric.tendsto_nhds.mp hmin ((kU - kL) / 2) hpos
      filter_upwards [this] with t ht
      rw [Real.dist_eq, abs_sub_lt_iff] at ht
      linarith
    refine hmin.congr' ?_
    filter_upwards [hev_gt, hev_lt] with t ht1 ht2
    rcases le_total (u₁ t) (u₂ t) with hle | hle
    · rw [min_eq_left hle] at ht2
      linarith
    · exact min_eq_right hle
  exact ⟨h1, h2⟩

private lemma swap_cluster_of_min_max_tendsto {l : Filter ℝ} {u₁ u₂ : ℝ → ℝ} {kL kU : ℝ}
    (hlt : kL < kU)
    (hmin : Tendsto (fun t => min (u₁ t) (u₂ t)) l (𝓝 kL))
    (hmax : Tendsto (fun t => max (u₁ t) (u₂ t)) l (𝓝 kU)) :
    (MapClusterPt kL l u₁ → MapClusterPt kU l u₂) ∧
      (MapClusterPt kU l u₁ → MapClusterPt kL l u₂) := by
  refine ⟨?_, ?_⟩
  · intro hkL
    rw [mapClusterPt_real_iff] at hkL ⊢
    intro ε hε
    set δ := min ε ((kU - kL) / 2)
    have hδ : 0 < δ := lt_min hε (half_pos (sub_pos.mpr hlt))
    have hev_max : ∀ᶠ t in l, |max (u₁ t) (u₂ t) - kU| < δ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmax δ hδ
    have hfreq := (hkL δ hδ).and_eventually hev_max
    refine hfreq.mono fun t ⟨ht1, htmax⟩ => ?_
    have hδ_half : δ ≤ (kU - kL) / 2 := min_le_right _ _
    have hδ_ε : δ ≤ ε := min_le_left _ _
    have hu1_lt : u₁ t < (kL + kU) / 2 := by
      rw [abs_sub_lt_iff] at ht1
      linarith
    have hmax_gt : (kL + kU) / 2 < max (u₁ t) (u₂ t) := by
      rw [abs_sub_lt_iff] at htmax
      linarith
    have hmax_eq : max (u₁ t) (u₂ t) = u₂ t := by
      rcases le_total (u₁ t) (u₂ t) with hle | hle
      · exact max_eq_right hle
      · rw [max_eq_left hle] at hmax_gt
        linarith
    rw [hmax_eq] at htmax
    exact lt_of_lt_of_le htmax hδ_ε
  · intro hkU
    rw [mapClusterPt_real_iff] at hkU ⊢
    intro ε hε
    set δ := min ε ((kU - kL) / 2)
    have hδ : 0 < δ := lt_min hε (half_pos (sub_pos.mpr hlt))
    have hev_min : ∀ᶠ t in l, |min (u₁ t) (u₂ t) - kL| < δ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmin δ hδ
    have hfreq := (hkU δ hδ).and_eventually hev_min
    refine hfreq.mono fun t ⟨ht2, htmin⟩ => ?_
    have hδ_half : δ ≤ (kU - kL) / 2 := min_le_right _ _
    have hδ_ε : δ ≤ ε := min_le_left _ _
    have hu1_gt : (kL + kU) / 2 < u₁ t := by
      rw [abs_sub_lt_iff] at ht2
      linarith
    have hmin_lt : min (u₁ t) (u₂ t) < (kL + kU) / 2 := by
      rw [abs_sub_lt_iff] at htmin
      linarith
    have hmin_eq : min (u₁ t) (u₂ t) = u₂ t := by
      rcases le_total (u₁ t) (u₂ t) with hle | hle
      · rw [min_eq_left hle] at hmin_lt
        linarith
      · exact min_eq_right hle
    rw [hmin_eq] at htmin
    exact lt_of_lt_of_le htmin hδ_ε

private lemma one_sided_dichotomy {l : Filter ℝ} {u₁ u₂ : ℝ → ℝ}
    {L : NonemptyInterval ℝ}
    (hmin : Tendsto (fun t => min (u₁ t) (u₂ t)) l (𝓝 L.fst))
    (hmax : Tendsto (fun t => max (u₁ t) (u₂ t)) l (𝓝 L.snd)) :
    (∃ d₁ d₂, Tendsto u₁ l (𝓝 d₁) ∧ Tendsto u₂ l (𝓝 d₂) ∧
      L = ⟨(min d₁ d₂, max d₁ d₂), min_le_max⟩) ∨
    (L.fst < L.snd ∧
      {y | MapClusterPt y l u₁} = {L.fst, L.snd} ∧
      {y | MapClusterPt y l u₂} = {L.fst, L.snd} ∧
      Tendsto (fun t => min (u₁ t) (u₂ t)) l (𝓝 L.fst) ∧
      Tendsto (fun t => max (u₁ t) (u₂ t)) l (𝓝 L.snd)) := by
  rcases eq_or_lt_of_le L.fst_le_snd with heq | hlt
  · left
    refine ⟨L.fst, L.fst, ?_, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin (heq ▸ hmax) ?_ ?_
      · exact Eventually.of_forall fun t => min_le_left _ _
      · exact Eventually.of_forall fun t => le_max_left _ _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin (heq ▸ hmax) ?_ ?_
      · exact Eventually.of_forall fun t => min_le_right _ _
      · exact Eventually.of_forall fun t => le_max_right _ _
    · ext
      · simp
      · simp [heq]
  · by_cases hkL : MapClusterPt L.fst l u₁
    · by_cases hkU : MapClusterPt L.snd l u₁
      · right
        have hsub1 := cluster_subset_of_min_max_tendsto hmin hmax
        have hmin' : Tendsto (fun t => min (u₂ t) (u₁ t)) l (𝓝 L.fst) := by
          simpa [min_comm] using hmin
        have hmax' : Tendsto (fun t => max (u₂ t) (u₁ t)) l (𝓝 L.snd) := by
          simpa [max_comm] using hmax
        have hsub2 := cluster_subset_of_min_max_tendsto hmin' hmax'
        have hswap := swap_cluster_of_min_max_tendsto hlt hmin hmax
        have hset1 : {y | MapClusterPt y l u₁} = {L.fst, L.snd} := by
          refine Subset.antisymm hsub1 ?_
          intro y hy
          rcases hy with rfl | rfl
          · exact hkL
          · exact hkU
        have hset2 : {y | MapClusterPt y l u₂} = {L.fst, L.snd} := by
          refine Subset.antisymm hsub2 ?_
          intro y hy
          rcases hy with rfl | rfl
          · exact hswap.2 hkU
          · exact hswap.1 hkL
        exact ⟨hlt, hset1, hset2, hmin, hmax⟩
      · left
        have hmin' : Tendsto (fun t => min (u₂ t) (u₁ t)) l (𝓝 L.fst) := by
          simpa [min_comm] using hmin
        have hmax' : Tendsto (fun t => max (u₂ t) (u₁ t)) l (𝓝 L.snd) := by
          simpa [max_comm] using hmax
        have hnot_u2 : ¬MapClusterPt L.fst l u₂ := fun h =>
          hkU ((swap_cluster_of_min_max_tendsto hlt hmin' hmax').1 h)
        obtain ⟨hu2, hu1⟩ := tendsto_right_of_not_cluster_left hlt hmin' hmax' hnot_u2
        refine ⟨L.fst, L.snd, hu1, hu2, ?_⟩
        ext
        · simp [min_eq_left hlt.le]
        · simp [max_eq_right hlt.le]
    · left
      obtain ⟨hu1, hu2⟩ := tendsto_right_of_not_cluster_left hlt hmin hmax hkL
      refine ⟨L.snd, L.fst, hu1, hu2, ?_⟩
      ext
      · simp [min_eq_right hlt.le]
      · simp [max_eq_left hlt.le]

/-- **Complete 1D gH-differentiability characterization** (D. Qiu 2021, Theorem 2; invoked in the
proof of Theorem 3.1 of `arXiv:2509.07565`, `Gradient.tex`, lines 363–368):
An interval-valued function $\Phi : \mathbb{R} \to \mathcal{I}(\mathbb{R})$ is
gH-differentiable at $x_0$ with gH-derivative $L$ if and only if one of the four cases holds:
(i) all four one-sided derivatives $(\Phi^L)'_+(x_0), (\Phi^U)'_+(x_0), (\Phi^L)'_-(x_0),
(\Phi^U)'_-(x_0)$ exist and yield the same interval $L$;
(ii) right derivatives exist and $\gamma_{\Phi^L}(x_0, \cdot), \gamma_{\Phi^U}(x_0, \cdot)$ are
left complementary at $0$ with bounds $k^L < k^U$ and $L = [k^L, k^U]$;
(iii) left derivatives exist and $\gamma_{\Phi^L}(x_0, \cdot), \gamma_{\Phi^U}(x_0, \cdot)$ are
right complementary at $0$ with bounds $k^L < k^U$ and $L = [k^L, k^U]$;
(iv) $\gamma_{\Phi^L}(x_0, \cdot)$ and $\gamma_{\Phi^U}(x_0, \cdot)$ are both left and right
complementary at $0$ with bounds $k^L < k^U$ and $L = [k^L, k^U]$. -/
theorem hasGHDerivAt_iff (Φ : ℝ → NonemptyInterval ℝ) (L : NonemptyInterval ℝ) (x₀ : ℝ) :
    HasGHDerivAt Φ L x₀ ↔
      (∃ dLp dUp dLm dUm,
        HasRightDerivAt (fun x => (Φ x).fst) dLp x₀ ∧
        HasRightDerivAt (fun x => (Φ x).snd) dUp x₀ ∧
        HasLeftDerivAt (fun x => (Φ x).fst) dLm x₀ ∧
        HasLeftDerivAt (fun x => (Φ x).snd) dUm x₀ ∧
        L = ⟨(min dLp dUp, max dLp dUp), min_le_max⟩ ∧
        L = ⟨(min dLm dUm, max dLm dUm), min_le_max⟩) ∨
      (∃ dLp dUp kL kU,
        HasRightDerivAt (fun x => (Φ x).fst) dLp x₀ ∧
        HasRightDerivAt (fun x => (Φ x).snd) dUp x₀ ∧
        IsLeftComplementary (diffQuot (fun x => (Φ x).fst) x₀)
          (diffQuot (fun x => (Φ x).snd) x₀) 0 kL kU ∧
        L = ⟨(min dLp dUp, max dLp dUp), min_le_max⟩ ∧
        L.fst = kL ∧ L.snd = kU) ∨
      (∃ dLm dUm kL kU,
        HasLeftDerivAt (fun x => (Φ x).fst) dLm x₀ ∧
        HasLeftDerivAt (fun x => (Φ x).snd) dUm x₀ ∧
        IsRightComplementary (diffQuot (fun x => (Φ x).fst) x₀)
          (diffQuot (fun x => (Φ x).snd) x₀) 0 kL kU ∧
        L = ⟨(min dLm dUm, max dLm dUm), min_le_max⟩ ∧
        L.fst = kL ∧ L.snd = kU) ∨
      (∃ kL kU,
        IsRightComplementary (diffQuot (fun x => (Φ x).fst) x₀)
          (diffQuot (fun x => (Φ x).snd) x₀) 0 kL kU ∧
        IsLeftComplementary (diffQuot (fun x => (Φ x).fst) x₀)
          (diffQuot (fun x => (Φ x).snd) x₀) 0 kL kU ∧
        L.fst = kL ∧ L.snd = kU) := by
  rw [hasGHDerivAt_iff_right_and_left, hasRightGHDerivAt_iff_min_max,
    hasLeftGHDerivAt_iff_min_max]
  constructor
  · rintro ⟨⟨hr_min, hr_max⟩, ⟨hl_min, hl_max⟩⟩
    have hr := one_sided_dichotomy hr_min hr_max
    have hl := one_sided_dichotomy hl_min hl_max
    rcases hr with ⟨dLp, dUp, hLp, hUp, hLr⟩ | ⟨hlt, hcr1, hcr2, hminr, hmaxr⟩
    · rcases hl with ⟨dLm, dUm, hLm, hUm, hLl⟩ | ⟨hlt, hcl1, hcl2, hminl, hmaxl⟩
      · left
        exact ⟨dLp, dUp, dLm, dUm, hLp, hUp, hLm, hUm, hLr, hLl⟩
      · right; left
        have hcompL : IsLeftComplementary (diffQuot (fun x => (Φ x).fst) x₀)
            (diffQuot (fun x => (Φ x).snd) x₀) 0 L.fst L.snd := by
          refine ⟨hlt, ?_, ?_, ?_, ?_⟩
          · simpa [leftClusterSet] using hcl1
          · simpa [leftClusterSet] using hcl2
          · simpa using hminl
          · simpa using hmaxl
        exact ⟨dLp, dUp, L.fst, L.snd, hLp, hUp, hcompL, hLr, rfl, rfl⟩
    · rcases hl with ⟨dLm, dUm, hLm, hUm, hLl⟩ | ⟨_, hcl1, hcl2, hminl, hmaxl⟩
      · right; right; left
        have hcompR : IsRightComplementary (diffQuot (fun x => (Φ x).fst) x₀)
            (diffQuot (fun x => (Φ x).snd) x₀) 0 L.fst L.snd := by
          refine ⟨hlt, ?_, ?_, ?_, ?_⟩
          · simpa [rightClusterSet] using hcr1
          · simpa [rightClusterSet] using hcr2
          · simpa using hminr
          · simpa using hmaxr
        exact ⟨dLm, dUm, L.fst, L.snd, hLm, hUm, hcompR, hLl, rfl, rfl⟩
      · right; right; right
        have hcompR : IsRightComplementary (diffQuot (fun x => (Φ x).fst) x₀)
            (diffQuot (fun x => (Φ x).snd) x₀) 0 L.fst L.snd := by
          refine ⟨hlt, ?_, ?_, ?_, ?_⟩
          · simpa [rightClusterSet] using hcr1
          · simpa [rightClusterSet] using hcr2
          · simpa using hminr
          · simpa using hmaxr
        have hcompL : IsLeftComplementary (diffQuot (fun x => (Φ x).fst) x₀)
            (diffQuot (fun x => (Φ x).snd) x₀) 0 L.fst L.snd := by
          refine ⟨hlt, ?_, ?_, ?_, ?_⟩
          · simpa [leftClusterSet] using hcl1
          · simpa [leftClusterSet] using hcl2
          · simpa using hminl
          · simpa using hmaxl
        exact ⟨L.fst, L.snd, hcompR, hcompL, rfl, rfl⟩
  · rintro (⟨dLp, dUp, dLm, dUm, hLp, hUp, hLm, hUm, hLr, hLl⟩ |
      ⟨dLp, dUp, kL, kU, hLp, hUp, hcompL, hLr, hLkL, hLkU⟩ |
      ⟨dLm, dUm, kL, kU, hLm, hUm, hcompR, hLl, hLkL, hLkU⟩ |
      ⟨kL, kU, hcompR, hcompL, hLkL, hLkU⟩)
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hLr]
        exact hLp.min hUp
      · rw [hLr]
        exact hLp.max hUp
      · rw [hLl]
        exact hLm.min hUm
      · rw [hLl]
        exact hLm.max hUm
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hLr]
        exact hLp.min hUp
      · rw [hLr]
        exact hLp.max hUp
      · rw [hLkL]
        simpa using hcompL.2.2.2.1
      · rw [hLkU]
        simpa using hcompL.2.2.2.2
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hLkL]
        simpa using hcompR.2.2.2.1
      · rw [hLkU]
        simpa using hcompR.2.2.2.2
      · rw [hLl]
        exact hLm.min hUm
      · rw [hLl]
        exact hLm.max hUm
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hLkL]
        simpa using hcompR.2.2.2.1
      · rw [hLkU]
        simpa using hcompR.2.2.2.2
      · rw [hLkL]
        simpa using hcompL.2.2.2.1
      · rw [hLkU]
        simpa using hcompL.2.2.2.2

end Papers.arxiv_2509_07565

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.Basic

/-!
# Sharpness Counterexamples for the Inexact Subdifferential Bridge (`lemma:smooth-epsilon-bound`)

Explicit counterexample and universal regime-necessity theorems under standard Lean axioms showing
why the $\beta$ lower bound in `lemma:smooth-epsilon-bound`
($\beta \ge (c + 2\sqrt{c} + 2)/(c + 2\sqrt{c} + 3)$, which equals $5/6$ for $c = 1$ and
$\rho \ge M$, complementing the one-step gradient regime $\beta \in (0, 1/2]$ in
`prop:connection-NGD`) in Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated proximal
bundle method for convex optimization* (`arXiv:2512.04523v2`) cannot be relaxed to arbitrary
$\beta \in (0, 1)$.

Specifically, at $\beta = 63 / 100 \in (1 / 2, 5 / 6)$ with $M = \rho = 1$ on
$f(x) = \frac{1}{2} x^2$, the proximal descent subroutine `ProxDescent` can terminate after one
null step with an iterate failing the A-HPE relative-error bound
$2 \varepsilon \le \rho \|x_{\text{next}} - y_k\|^2$.

## Main declarations

* `Papers.«arxiv-2512.04523».intermediate_beta_inexact_subdiff_counterexample`:
  explicit two-step quadratic counterexample over `ℝ` with `M = 1`, `ρ = 1`, and
  `β = 63 / 100 ∈ (1 / 2, 5 / 6)`.
* `Papers.«arxiv-2512.04523».not_forall_beta_bundle_step_inexact_subdiff`:
  universal negation showing that the per-step model-gap relative error bound cannot hold for
  unrestricted `β ∈ (0, 1)` at inner iteration `j ≥ 1`.
* `Papers.«arxiv-2512.04523».not_forall_beta_proxDescent_inexact_subdiff`:
  universal negation showing why `lemma:smooth-epsilon-bound` cannot hold for unrestricted
  `β ∈ (0, 1)` with `ρ ≥ M`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section InexactBridgeSharpness

private abbrev quadFn (x : ℝ) : ℝ := (1 / 2) * x ^ 2

private lemma quadFn_eq_half_norm_sq : (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = quadFn := by
  ext x; rw [Real.norm_eq_abs, sq_abs]

private lemma quadFn_convex : ConvexOn ℝ univ quadFn := by
  rw [← quadFn_eq_half_norm_sq]
  exact convexOn_half_mul_norm_sq (E := ℝ) (M := 1) zero_le_one

private lemma quadFn_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 quadFn (fun x : ℝ ↦ x) := by
  have hg : (fun x : ℝ ↦ (1 : ℝ) • x) = fun x : ℝ ↦ x := by ext x; rw [one_smul]
  rw [← quadFn_eq_half_norm_sq, ← hg]
  exact hasLipschitzGrad_half_mul_norm_sq (E := ℝ) (M := 1) zero_le_one

private lemma quad_grad_mem (z : ℝ) : z ∈ realSubdiff quadFn z :=
  grad_mem_realSubdiff_of_convexOn quadFn_convex quadFn_hasLipschitzGrad z

private lemma convexOn_affineSub (a b : ℝ) : ConvexOn ℝ univ (fun y : ℝ ↦ a * y - b) := by
  refine ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ ?_⟩
  simp only [smul_eq_mul]; nlinarith [show (s + t - 1) * b = 0 by rw [hst]; ring]

private def quadTailStep (yₖ zInit : ℝ) (fInit : ℝ → ℝ) : ℕ → ℝ × (ℝ → ℝ)
  | 0 => (twoCutModelMin quadFn fInit 1 yₖ zInit zInit, twoCutModel quadFn fInit 1 yₖ zInit zInit)
  | n + 1 =>
    let st := quadTailStep yₖ zInit fInit n
    (twoCutModelMin quadFn st.2 1 yₖ st.1 st.1, twoCutModel quadFn st.2 1 yₖ st.1 st.1)

private lemma quadTailStep_props (yₖ zInit : ℝ) (fInit : ℝ → ℝ)
    (hconvInit : ConvexOn ℝ univ fInit)
    (hminInit : IsProxSubproblemMinimizer fInit 1 yₖ zInit)
    (hlowInit : ∀ y : ℝ, fInit y ≤ quadFn y) (n : ℕ) :
    ConvexOn ℝ univ (quadTailStep yₖ zInit fInit n).2 ∧
    IsProxSubproblemMinimizer (quadTailStep yₖ zInit fInit n).2 1 yₖ
      (quadTailStep yₖ zInit fInit n).1 ∧
    (∀ y : ℝ, (quadTailStep yₖ zInit fInit n).2 y ≤ quadFn y) := by
  induction n with
  | zero =>
    refine ⟨convexOn_twoCutModel quadFn fInit 1 yₖ zInit zInit,
      isProxSubproblemMinimizer_twoCutModelMin quadFn fInit zero_lt_one yₖ zInit zInit, fun y ↦ ?_⟩
    simp only [quadTailStep, twoCutModel_def]
    have hsub := (isProxSubproblemMinimizer_iff_mem_realSubdiff hconvInit zero_lt_one).mp hminInit
    exact max_le (mem_realSubdiff_iff.mp (quad_grad_mem zInit) y)
      ((mem_realSubdiff_iff.mp hsub y).trans (hlowInit y))
  | succ n ih =>
    rcases ih with ⟨hconv, hmin, hlow⟩
    refine ⟨convexOn_twoCutModel quadFn _ 1 yₖ _ _,
      isProxSubproblemMinimizer_twoCutModelMin quadFn _ zero_lt_one yₖ _ _, fun y ↦ ?_⟩
    simp only [quadTailStep, twoCutModel_def]
    have hsub := (isProxSubproblemMinimizer_iff_mem_realSubdiff hconv zero_lt_one).mp hmin
    exact max_le (mem_realSubdiff_iff.mp (quad_grad_mem _) y)
      ((mem_realSubdiff_iff.mp hsub y).trans (hlow y))

private lemma bundleModelSeq_quad_twoStep {yₖ z₁ z₂ : ℝ} {f₀ f₁ : ℝ → ℝ}
    (hconv0 : ConvexOn ℝ univ f₀) (hconv1 : ConvexOn ℝ univ f₁)
    (hmin0 : IsProxSubproblemMinimizer f₀ 1 yₖ z₁)
    (hmin1 : IsProxSubproblemMinimizer f₁ 1 yₖ z₂)
    (hlow0 : ∀ y, f₀ y ≤ quadFn y) (hlow1 : ∀ y, f₁ y ≤ quadFn y)
    (hsub0 : ∀ y, quadFn yₖ + ⟪yₖ, y - yₖ⟫ ≤ f₀ y)
    (hsub1 : ∀ y, quadFn z₁ + ⟪z₁, y - z₁⟫ ≤ f₁ y)
    (hagg0 : ∀ y, f₀ z₁ + ⟪(1 : ℝ) • (yₖ - z₁), y - z₁⟫ ≤ f₁ y) :
    let zSeq : ℕ → ℝ
      | 0 => yₖ | 1 => z₁ | 2 => z₂ | n + 3 => (quadTailStep yₖ z₂ f₁ n).1
    let fSeq : ℕ → ℝ → ℝ
      | 0 => f₀ | 1 => f₁ | n + 2 => (quadTailStep yₖ z₂ f₁ n).2
    IsBundleModelSeq quadFn 1 yₖ zSeq fSeq := by
  intro zSeq fSeq
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rcases j with _ | _ | n <;> first
      | exact hconv0 | exact hconv1 | exact (quadTailStep_props yₖ z₂ f₁ hconv1 hmin1 hlow1 _).1
  · intro j; rcases j with _ | _ | n <;> first
      | exact hmin0 | exact hmin1 | exact (quadTailStep_props yₖ z₂ f₁ hconv1 hmin1 hlow1 _).2.1
  · intro j y; rcases j with _ | _ | n <;> first
      | exact hlow0 y | exact hlow1 y
      | exact (quadTailStep_props yₖ z₂ f₁ hconv1 hmin1 hlow1 _).2.2 y
  · intro j; rcases j with _ | _ | n
    · exact ⟨yₖ, quad_grad_mem yₖ, hsub0⟩
    · exact ⟨z₁, quad_grad_mem z₁, hsub1⟩
    · refine ⟨zSeq (n + 2), quad_grad_mem (zSeq (n + 2)), fun y ↦ ?_⟩
      cases n <;> (simp only [fSeq, quadTailStep, twoCutModel_def]; exact le_max_left _ _)
  · intro j y; rcases j with _ | _ | n <;> first
      | exact hagg0 y
      | (simp only [fSeq, zSeq, quadTailStep, twoCutModel_def]; exact le_max_right _ _)

private lemma quadTwoStep_witness :
    let f₀ : ℝ → ℝ := fun y ↦ max (y - 1 / 2) (-y / 2 - 1 / 8)
    let f₁ : ℝ → ℝ := fun y ↦ max (y / 4 - 1 / 32) (3 * y / 4 - 7 / 16)
    let zSeq : ℕ → ℝ
      | 0 => 1 | 1 => 1 / 4 | 2 => 3 / 4 | n + 3 => (quadTailStep 1 (3 / 4) f₁ n).1
    let fSeq : ℕ → ℝ → ℝ
      | 0 => f₀ | 1 => f₁ | n + 2 => (quadTailStep 1 (3 / 4) f₁ n).2
    IsBundleModelSeq quadFn 1 1 zSeq fSeq ∧
    ¬ SatisfiesDescentTest quadFn f₀ (63 / 100) 1 (1 / 4) ∧
    SatisfiesDescentTest quadFn f₁ (63 / 100) 1 (3 / 4) := by
  intro f₀ f₁ zSeq fSeq
  have hconv0 : ConvexOn ℝ univ f₀ := by
    convert (convexOn_affineSub 1 (1 / 2)).sup (convexOn_affineSub (-1 / 2) (1 / 8)) using 1
    ext y; simp only [f₀, Pi.sup_apply]
    rw [show y - 1 / 2 = 1 * y - 1 / 2 by ring,
      show -y / 2 - 1 / 8 = -1 / 2 * y - 1 / 8 by ring]
  have hconv1 : ConvexOn ℝ univ f₁ := by
    convert (convexOn_affineSub (1 / 4) (1 / 32)).sup (convexOn_affineSub (3 / 4) (7 / 16))
      using 1
    ext y; simp only [f₁, Pi.sup_apply]
    rw [show y / 4 - 1 / 32 = 1 / 4 * y - 1 / 32 by ring,
      show 3 * y / 4 - 7 / 16 = 3 / 4 * y - 7 / 16 by ring]
  have hmin0 : IsProxSubproblemMinimizer f₀ 1 1 (1 / 4) := by
    rw [isProxSubproblemMinimizer_iff]
    intro y; simp only [f₀, Real.norm_eq_abs, sq_abs]
    rw [max_eq_right (by norm_num : (1 / 4 : ℝ) - 1 / 2 ≤ -(1 / 4) / 2 - 1 / 8)]
    rcases le_total (y - 1 / 4) 0 with hle | hge
    · have := le_max_right (y - 1 / 2) (-y / 2 - 1 / 8); nlinarith [sq_nonneg (y - 1 / 4)]
    · have := le_max_left (y - 1 / 2) (-y / 2 - 1 / 8); nlinarith [sq_nonneg (y - 1 / 4)]
  have hmin1 : IsProxSubproblemMinimizer f₁ 1 1 (3 / 4) := by
    rw [isProxSubproblemMinimizer_iff]
    intro y; simp only [f₁, Real.norm_eq_abs, sq_abs]
    rw [max_eq_left (by norm_num : 3 * (3 / 4 : ℝ) / 4 - 7 / 16 ≤ (3 / 4) / 4 - 1 / 32)]
    have := le_max_left (y / 4 - 1 / 32) (3 * y / 4 - 7 / 16)
    nlinarith [sq_nonneg (y - 3 / 4)]
  have hlow0 : ∀ y, f₀ y ≤ quadFn y := fun y ↦
    max_le (by dsimp [quadFn]; nlinarith [sq_nonneg (y - 1)])
      (by dsimp [quadFn]; nlinarith [sq_nonneg (y + 1 / 2)])
  have hlow1 : ∀ y, f₁ y ≤ quadFn y := fun y ↦
    max_le (by dsimp [quadFn]; nlinarith [sq_nonneg (y - 1 / 4)])
      (by dsimp [quadFn]; nlinarith [sq_nonneg (y - 3 / 4)])
  have hsub0 : ∀ y, quadFn 1 + ⟪(1 : ℝ), y - 1⟫ ≤ f₀ y := fun y ↦ by
    simp only [f₀, quadFn, RCLike.inner_apply, conj_trivial]
    exact (le_of_eq (by ring)).trans (le_max_left _ _)
  have hsub1 : ∀ y, quadFn (1 / 4) + ⟪(1 / 4 : ℝ), y - 1 / 4⟫ ≤ f₁ y := fun y ↦ by
    simp only [f₁, quadFn, RCLike.inner_apply, conj_trivial]
    exact (le_of_eq (by ring)).trans (le_max_left _ _)
  have hagg0 : ∀ y, f₀ (1 / 4) + ⟪(1 : ℝ) • ((1 : ℝ) - 1 / 4), y - 1 / 4⟫ ≤ f₁ y := fun y ↦ by
    simp only [f₀, f₁, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [max_eq_right (by norm_num : (1 / 4 : ℝ) - 1 / 2 ≤ -(1 / 4) / 2 - 1 / 8)]
    exact (le_of_eq (by ring)).trans (le_max_right _ _)
  have hfail0 : ¬ SatisfiesDescentTest quadFn f₀ (63 / 100) 1 (1 / 4) := by
    rw [satisfiesDescentTest_iff]; simp only [quadFn, f₀]; norm_num
  have hpass1 : SatisfiesDescentTest quadFn f₁ (63 / 100) 1 (3 / 4) := by
    rw [satisfiesDescentTest_iff]; simp only [quadFn, f₁]; norm_num
  exact ⟨bundleModelSeq_quad_twoStep hconv0 hconv1 hmin0 hmin1 hlow0 hlow1 hsub0 hsub1 hagg0,
    hfail0, hpass1⟩

/-- Explicit quadratic sharpness counterexample showing why `lemma:smooth-epsilon-bound` requires
a lower bound on `β` (namely `β ≥ 5 / 6` for `c = 1`, `ρ ≥ M`, complementing `β ≤ 1 / 2` in
`prop:connection-NGD`): on the convex `1`-smooth quadratic `f x = (1 / 2) * x ^ 2` over `ℝ` with
`M = 1`, `ρ = 1`, `β = 63 / 100 ∈ (1 / 2, 5 / 6)`, and center `yₖ = 1`, the valid bundle models
`fModel 0 y = max (y - 1 / 2) (-y / 2 - 1 / 8)` (`z 1 = 1 / 4`, null step) and
`fModel 1 y = max (y / 4 - 1 / 32) (3 * y / 4 - 7 / 16)` (`z 2 = 3 / 4`, descent step)
terminate `ProxDescent` at `xNext = 3 / 4` (`numNullSteps = 1`), yet no `(eps, v)` with
`3 / 4 = 1 - 1⁻¹ • v` and `v ∈ realEpsSubdiff f eps (3 / 4)` satisfies
`2 * eps ≤ 1 * ‖(3 / 4 : ℝ) - 1‖ ^ 2`. -/
theorem intermediate_beta_inexact_subdiff_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let g : ℝ → ℝ := fun x ↦ x
    let β : ℝ := 63 / 100
    let ρ : ℝ := 1
    let yₖ : ℝ := 1
    let xNext : ℝ := 3 / 4
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad 1 f g ∧
    IsProxDescentOutput f β ρ yₖ xNext 1 ∧
    ¬ ∃ (eps : ℝ) (v : ℝ),
        0 ≤ eps ∧ v ∈ realEpsSubdiff f eps xNext ∧
        xNext = yₖ - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2 := by
  dsimp only
  obtain ⟨hbm, hfail0, hpass1⟩ := quadTwoStep_witness
  refine ⟨quadFn_convex, quadFn_hasLipschitzGrad, ⟨_, _, hbm, fun j hj ↦ ?_, hpass1, rfl⟩, ?_⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact hfail0
  · rintro ⟨eps, v, _, hv, hstep, hbound⟩
    have hv_eq : v = 1 / 4 := by simp only [inv_one, one_smul] at hstep; linarith
    have hsub := mem_realEpsSubdiff_iff.mp hv (1 / 4)
    rw [hv_eq] at hsub
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hsub hbound
    norm_num at hsub hbound; linarith

/-- Universal regime-necessity theorem for inner bundle steps (`j ≥ 1`): the per-step relative
model-gap inequality `2 * (f (z (j + 1)) - fModel j (z (j + 1))) ≤ ρ * ‖z (j + 1) - yₖ‖ ^ 2`
cannot hold for unrestricted `β ∈ (0, 1)` with `ρ ≥ M`, failing at `E = ℝ`,
`f x = (1 / 2) * x ^ 2`, `M = 1`, `ρ = 1`, `β = 63 / 100 ∈ (1 / 2, 5 / 6)`, `yₖ = 1`, and
`j = 1`, where `2 * (f (z 2) - fModel 1 (z 2)) = 1 / 4 > 1 / 16 = ρ * ‖z 2 - yₖ‖ ^ 2`. -/
theorem not_forall_beta_bundle_step_inexact_subdiff :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (g : E → E) (M ρ β : ℝ),
      ConvexOn ℝ univ f →
      TauCeti.HasLipschitzGrad M f g →
      (optSet f).Nonempty →
      0 < M → 0 < β → β < 1 → 0 < ρ → M ≤ ρ →
      ∀ (yₖ : E) (z : ℕ → E) (fModel : ℕ → E → ℝ),
        IsBundleModelSeq f ρ yₖ z fModel →
        ∀ j : ℕ, 1 ≤ j →
          (∀ i < j, ¬ SatisfiesDescentTest f (fModel i) β yₖ (z (i + 1))) →
          2 * (f (z (j + 1)) - fModel j (z (j + 1))) ≤ ρ * ‖z (j + 1) - yₖ‖ ^ 2) := by
  intro h
  obtain ⟨hbm, hfail0, _⟩ := quadTwoStep_witness
  have hopt : (optSet quadFn).Nonempty :=
    ⟨0, mem_optSet_iff.mpr fun y ↦ by dsimp only [quadFn]; norm_num; positivity⟩
  have hbound := h ℝ quadFn (fun x : ℝ ↦ x) 1 1 (63 / 100) quadFn_convex quadFn_hasLipschitzGrad
    hopt zero_lt_one (by norm_num) (by norm_num) zero_lt_one le_rfl 1 _ _ hbm 1 le_rfl
    fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hfail0
  simp only [quadFn, Real.norm_eq_abs, sq_abs] at hbound
  norm_num at hbound

/-- Universal sharpness theorem showing why `lemma:smooth-epsilon-bound` cannot hold for
unrestricted `β ∈ (0, 1)` with `ρ ≥ M`: without the lower threshold `β ≥ 5 / 6` (for `c = 1`),
the A-HPE relative-error condition `2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2` fails for `ProxDescent` at
`β = 63 / 100 ∈ (1 / 2, 5 / 6)`. -/
theorem not_forall_beta_proxDescent_inexact_subdiff :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (g : E → E) (M ρ β : ℝ),
      ConvexOn ℝ univ f →
      TauCeti.HasLipschitzGrad M f g →
      (optSet f).Nonempty →
      0 < M → 0 < β → β < 1 → 0 < ρ → M ≤ ρ →
      ∀ (yₖ xNext : E) (numNullSteps : ℕ),
        IsProxDescentOutput f β ρ yₖ xNext numNullSteps →
        ∃ (eps : ℝ) (v : E),
          0 ≤ eps ∧ v ∈ realEpsSubdiff f eps xNext ∧
          xNext = yₖ - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2) := by
  intro h
  obtain ⟨hconv, hsmooth, hout, hno⟩ := intermediate_beta_inexact_subdiff_counterexample
  have hopt : (optSet (fun x : ℝ ↦ (1 / 2) * x ^ 2)).Nonempty :=
    ⟨0, mem_optSet_iff.mpr fun y ↦ by norm_num; positivity⟩
  exact hno (h ℝ (fun x : ℝ ↦ (1 / 2) * x ^ 2) (fun x : ℝ ↦ x) 1 1 (63 / 100) hconv hsmooth
    hopt zero_lt_one (by norm_num) (by norm_num) zero_lt_one le_rfl 1 (3 / 4) 1 hout)

end InexactBridgeSharpness

end Papers.arxiv_2512_04523

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemayehu Negash, Meaza Bogale, "Weakly
   Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions",
   arXiv:2507.00035 (v1), https://arxiv.org/abs/2507.00035v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00035.Defs
public import Papers.arxiv_2507_00035.ControlLemmas
public import Papers.arxiv_2507_00035.Introduction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 3: Main Results, Corollaries, Remarks, and Examples

This module formalizes Section 3 (Main Results) of Alemayehu Negash and Meaza Bogale,
*"Weakly Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions"*
(`arXiv:2507.00035v1`), under standard Lean axioms:

* **Theorem 3.1** (`theorem_3_1`): unique common fixed point for three self-maps `T`, `f`, `g` on
  a nonempty subset `K` of a metric space under the symmetric min-max control contraction,
  completeness of `closure (T '' K)`, `f '' K`, or `g '' K`, and weak compatibility of `(T, f)`
  and `(T, g)`.
* **Corollary 3.2** (`corollary_3_2_usc`): relaxation of the control function in Theorem 3.1 from
  continuous monotone to upper semicontinuous (`IsUSCControlFunction`), without requiring `φ 0 = 0`.
* **Example 3.3** (`example_3_3`): explicit three-map example on `X = (0, 1)`, `K = (1/3, 1)`
  with USC control function `ex33Phi`, continuous majorant `ex33Psi t = (2/3) * t`, and unique
  common fixed point `2/3`.
* **Corollary 3.4** (`corollary_3_4`) and **Remark 3.5** (`remark_3_5`): two-map specialization
  (`g = f`) and its image-inclusion variant `T '' K ⊆ f '' K`.
* **Example 3.6** (`example_3_6`): two-map example on `X = (0, 1]`, `K = (1/3, 1)` satisfying
  Corollary 3.4 with `φ(t) = (1/2) * t` and unique common fixed point `2/3`, while failing
  compatibility, reciprocal continuity, and all `f`-contraction bounds `r < 1`.
* **Remark 3.7** (`remark_3_7_example_3_6_fails_1_7`, `remark_3_7_small_c1_implies_3_4`,
  `errata_remark_3_7_counterexample_1_7_not_implies_3_4`): Example 3.6 fails the three-term
  contraction of Theorem 1.7 for every `c₁ < 1`; for `0 ≤ c₁ < 1/2`, Theorem 1.7's inequality
  implies Corollary 3.4's inequality with `φ(t) = (2 * c₁) * t`; whereas for `c₁ = 1/2`, a
  three-point counterexample satisfies all hypotheses of Theorem 1.7 yet admits no control
  function for Corollary 3.4.
* **Remark 3.8 & Example 3.9** (`example_3_9`, `example_3_9_closure_not_subset`,
  `remark_3_8_completeness_essential_strict`): necessity of the completeness hypothesis on both
  `{0} ∪ {(1/2)^n}` and the punctured space `{(1/2)^n}`.
-/

public noncomputable section

namespace Papers.arxiv_2507_00035

open Filter Topology Set Function

variable {X : Type*}

/-! ## Theorem 3.1 and Corollary 3.2 -/

/-- **Theorem 3.1** (Main Result): let `K` be a nonempty subset of a metric space `(X, d)` and
`T, f, g : X → X` be self-maps of `K` satisfying `closure (T '' K) ⊆ f '' K ∩ g '' K` and the
symmetric min-max contractive inequality `d(Tx, Ty) ≤ ψ(negashBogaleMinMax T f g x y)` on `K`
for a continuous monotone control function `ψ`. If at least one of `closure (T '' K)`, `f '' K`,
or `g '' K` is complete and `(T, f)` and `(T, g)` are weakly compatible on `K`, then there exists
a unique `z ∈ K` such that `F(T) ∩ F(f) ∩ F(g) = {z}`. -/
theorem theorem_3_1 [MetricSpace X] {K : Set X} {T f g : X → X} {ψ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (negashBogaleMinMax T f g x y))
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (g '' K))
    (hwf : WeaklyCompatibleOn K T f) (hwg : WeaklyCompatibleOn K T g) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = {z} := by
  have hhyb : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f g x y) := by
    intro x hx y hy
    exact le_trans (hcontr x hx y hy)
      (hψ.monotoneOn (negashBogaleMinMax_nonneg T f g x y) (hybridMax_nonneg T f g x y)
        (negashBogaleMinMax_le_left T f g x y))
  exact unique_commonFixedPt_of_hybridMax_control hK hTK hfK hgK hsub hψ hhyb hcomp hwf hwg

private lemma eq_of_hybridMax_eq_zero [MetricSpace X] {T f g : X → X} {x y : X}
    (h : hybridMax T f g x y = 0) : T x = T y := by
  have hfg : dist (f x) (g y) = 0 :=
    le_antisymm (h ▸ dist_fg_le_hybridMax T f g x y) dist_nonneg
  have hTf : dist (T x) (f x) = 0 :=
    le_antisymm (h ▸ dist_Tf_le_hybridMax T f g x y) dist_nonneg
  have hTg : dist (T y) (g y) = 0 :=
    le_antisymm (h ▸ dist_Tg_le_hybridMax T f g x y) dist_nonneg
  exact (dist_eq_zero.mp hTf).trans ((dist_eq_zero.mp hfg).trans (dist_eq_zero.mp hTg).symm)

/-- **Corollary 3.2**: relaxation of Theorem 3.1 replacing the continuous monotone control
function `ψ` by an upper semicontinuous control function `φ` (`IsUSCControlFunction φ`), with
no assumption on `φ 0`. -/
theorem corollary_3_2_usc [MetricSpace X] {K : Set X} {T f g : X → X} {φ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hφ : IsUSCControlFunction φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (negashBogaleMinMax T f g x y))
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (g '' K))
    (hwf : WeaklyCompatibleOn K T f) (hwg : WeaklyCompatibleOn K T g) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = {z} := by
  obtain ⟨ψ, hψ, hφ_le⟩ := lemma_2_10_usc_control_pos hφ
  have hcontr_ψ : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (negashBogaleMinMax T f g x y) := by
    intro x hx y hy
    rcases eq_or_lt_of_le (negashBogaleMinMax_nonneg T f g x y) with hm0 | hm_pos
    · have hm : negashBogaleMinMax T f g x y = 0 := hm0.symm
      rw [negashBogaleMinMax_apply] at hm
      have hTeq : T x = T y := by
        rcases min_cases (hybridMax T f g x y) (hybridMaxSwap T f g x y) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact eq_of_hybridMax_eq_zero (hmin.symm.trans hm)
        · have hswap : hybridMaxSwap T f g x y = 0 := hmin.symm.trans hm
          rw [hybridMaxSwap_eq_hybridMax] at hswap
          exact eq_of_hybridMax_eq_zero hswap
      rw [hTeq, dist_self]
      exact hψ.nonneg (negashBogaleMinMax_nonneg T f g x y)
    · exact le_trans (hcontr x hx y hy) (hφ_le _ hm_pos)
  exact theorem_3_1 hK hTK hfK hgK hsub hψ hcontr_ψ hcomp hwf hwg

/-! ## Example 3.3 -/

/-- The subset `K = (1/3, 1)` inside the metric space `X = (0, 1)` for Example 3.3. -/
def ex33K : Set (Ioo (0 : ℝ) 1) :=
  {x | (1 / 3 : ℝ) < x.1}

lemma ex33K_def : ex33K = {x : Ioo (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1} := by rfl

@[simp]
lemma mem_ex33K_iff {x : Ioo (0 : ℝ) 1} : x ∈ ex33K ↔ (1 / 3 : ℝ) < x.1 := by rfl

/-- The self-map `T` of Example 3.3 on `X = (0, 1)`. -/
def ex33T (x : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if x.1 < 2 / 3 then ⟨1 / 2, by norm_num⟩ else ⟨2 / 3, by norm_num⟩

lemma ex33T_def :
    ex33T = fun x : Ioo (0 : ℝ) 1 ↦
      if x.1 < 2 / 3 then ⟨1 / 2, by norm_num⟩ else ⟨2 / 3, by norm_num⟩ := by rfl

@[simp]
lemma ex33T_apply (x : Ioo (0 : ℝ) 1) :
    ex33T x = if x.1 < 2 / 3 then ⟨1 / 2, by norm_num⟩ else ⟨2 / 3, by norm_num⟩ := by rfl

/-- The self-map `f` of Example 3.3 on `X = (0, 1)`. -/
def ex33f (x : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if h : x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
  else ⟨4 / 3 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩

lemma ex33f_def :
    ex33f = fun x : Ioo (0 : ℝ) 1 ↦
      if h : x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
      else ⟨4 / 3 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

@[simp]
lemma ex33f_apply (x : Ioo (0 : ℝ) 1) :
    ex33f x =
      if h : x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
      else ⟨4 / 3 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

/-- The self-map `g` of Example 3.3 on `X = (0, 1)`. -/
def ex33g (x : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
  else if x.1 = 2 / 3 then ⟨2 / 3, by norm_num⟩
  else ⟨1 / 2, by norm_num⟩

lemma ex33g_def :
    ex33g = fun x : Ioo (0 : ℝ) 1 ↦
      if x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
      else if x.1 = 2 / 3 then ⟨2 / 3, by norm_num⟩
      else ⟨1 / 2, by norm_num⟩ := by rfl

@[simp]
lemma ex33g_apply (x : Ioo (0 : ℝ) 1) :
    ex33g x =
      if x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
      else if x.1 = 2 / 3 then ⟨2 / 3, by norm_num⟩
      else ⟨1 / 2, by norm_num⟩ := by rfl

/-- The upper semicontinuous control function `φ` of Example 3.3. -/
def ex33Phi (t : ℝ) : ℝ :=
  if t < 1 then (1 / 2 : ℝ) * t
  else if t = 1 then 2 / 3
  else if t < 2 then -(1 / 2 : ℝ) * t + 1
  else 0

lemma ex33Phi_def :
    ex33Phi = fun t : ℝ ↦
      if t < 1 then (1 / 2 : ℝ) * t
      else if t = 1 then 2 / 3
      else if t < 2 then -(1 / 2 : ℝ) * t + 1
      else 0 := by rfl

@[simp]
lemma ex33Phi_apply (t : ℝ) :
    ex33Phi t =
      if t < 1 then (1 / 2 : ℝ) * t
      else if t = 1 then 2 / 3
      else if t < 2 then -(1 / 2 : ℝ) * t + 1
      else 0 := by rfl

/-- The continuous monotone majorant `ψ(t) = (2/3) t` of Example 3.3. -/
def ex33Psi (t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * t

lemma ex33Psi_def : ex33Psi = fun t : ℝ ↦ (2 / 3 : ℝ) * t := by rfl

@[simp]
lemma ex33Psi_apply (t : ℝ) : ex33Psi t = (2 / 3 : ℝ) * t := by rfl

private lemma ex33Phi_le_two_thirds (t : ℝ) : ex33Phi t ≤ 2 / 3 := by
  rw [ex33Phi_apply]
  split_ifs <;> linarith

private lemma ex33_isUSCControlFunction : IsUSCControlFunction ex33Phi := by
  rw [isUSCControlFunction_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t (ht : 0 ≤ t)
    rw [mem_Ici, ex33Phi_apply]
    split_ifs <;> linarith
  · intro t _ y hy
    rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hcont : ContinuousAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) t :=
        continuousAt_const.mul continuousAt_id
      have hlt_y : (1 / 2 : ℝ) * t < y := by
        simpa only [ex33Phi_apply, hlt1, ↓reduceIte] using hy
      have hev1 : ∀ᶠ s in 𝓝[Ici 0] t, (1 / 2 : ℝ) * s < y :=
        eventually_nhdsWithin_of_eventually_nhds (hcont.eventually (isOpen_Iio.mem_nhds hlt_y))
      have hev2 : ∀ᶠ s in 𝓝[Ici 0] t, s < 1 :=
        eventually_nhdsWithin_of_eventually_nhds (isOpen_Iio.mem_nhds hlt1)
      filter_upwards [hev1, hev2] with s hs1 hs2
      simpa only [ex33Phi_apply, hs2, ↓reduceIte] using hs1
    · have hy_gt : (2 / 3 : ℝ) < y := by
        simpa only [ex33Phi_apply, lt_irrefl, ↓reduceIte] using hy
      exact Filter.Eventually.of_forall fun s ↦ lt_of_le_of_lt (ex33Phi_le_two_thirds s) hy_gt
    · have hcont : ContinuousAt (fun s : ℝ ↦ max (0 : ℝ) (-(1 / 2 : ℝ) * s + 1)) t :=
        continuousAt_const.max ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      have heq_on : ∀ s : ℝ, 1 < s → ex33Phi s = max 0 (-(1 / 2 : ℝ) * s + 1) := by
        intro s hs
        rw [ex33Phi_apply]
        have hnot1 : ¬ s < 1 := not_lt.mpr (le_of_lt hs)
        have hne1 : s ≠ 1 := ne_of_gt hs
        simp only [hnot1, hne1, ↓reduceIte]
        split_ifs with hlt2
        · exact (max_eq_right (by linarith)).symm
        · exact (max_eq_left (by linarith)).symm
      have hlt_y : max (0 : ℝ) (-(1 / 2 : ℝ) * t + 1) < y := by rwa [← heq_on t hgt1]
      have hev1 : ∀ᶠ s in 𝓝[Ici 0] t, max (0 : ℝ) (-(1 / 2 : ℝ) * s + 1) < y :=
        eventually_nhdsWithin_of_eventually_nhds (hcont.eventually (isOpen_Iio.mem_nhds hlt_y))
      have hev2 : ∀ᶠ s in 𝓝[Ici 0] t, 1 < s :=
        eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.mem_nhds hgt1)
      filter_upwards [hev1, hev2] with s hs1 hs2
      rwa [heq_on s hs2]
  · intro t ht
    rw [ex33Phi_apply]
    split_ifs <;> linarith

private lemma ex33_dist_contr :
    ∀ x ∈ ex33K, ∀ y ∈ ex33K,
      dist (ex33T x) (ex33T y) ≤ ex33Psi (negashBogaleMinMax ex33T ex33f ex33g x y) := by
  intro x _ y _
  rw [ex33Psi_apply]
  by_cases hx : x.1 < 2 / 3 <;> by_cases hy : y.1 < 2 / 3
  · have heq : ex33T x = ex33T y := by simp [ex33T_apply, hx, hy]
    rw [heq, dist_self]
    exact mul_nonneg (by norm_num) (negashBogaleMinMax_nonneg _ _ _ _ _)
  · have hdist : dist (ex33T x) (ex33T y) = 1 / 6 := by
      simp only [Subtype.dist_eq, ex33T_apply, hx, hy, ↓reduceIte, Real.dist_eq]
      norm_num
    have hTf : dist (ex33T x) (ex33f x) = 1 / 3 := by
      simp only [Subtype.dist_eq, ex33T_apply, ex33f_apply, hx, ↓reduceIte, Real.dist_eq]
      norm_num
    have hTg : dist (ex33T x) (ex33g x) = 1 / 3 := by
      simp only [Subtype.dist_eq, ex33T_apply, ex33g_apply, hx, ↓reduceIte, Real.dist_eq]
      norm_num
    have h1 : (1 / 3 : ℝ) ≤ hybridMax ex33T ex33f ex33g x y :=
      hTf ▸ dist_Tf_le_hybridMax ex33T ex33f ex33g x y
    have h2 : (1 / 3 : ℝ) ≤ hybridMaxSwap ex33T ex33f ex33g x y := by
      rw [hybridMaxSwap_eq_hybridMax]
      exact hTg ▸ dist_Tf_le_hybridMax ex33T ex33g ex33f x y
    have hm : (1 / 3 : ℝ) ≤ negashBogaleMinMax ex33T ex33f ex33g x y := by
      rw [negashBogaleMinMax_apply]
      exact le_min h1 h2
    linarith
  · have hdist : dist (ex33T x) (ex33T y) = 1 / 6 := by
      simp only [Subtype.dist_eq, ex33T_apply, hx, hy, ↓reduceIte, Real.dist_eq]
      norm_num
    have hTg : dist (ex33T y) (ex33g y) = 1 / 3 := by
      simp only [Subtype.dist_eq, ex33T_apply, ex33g_apply, hy, ↓reduceIte, Real.dist_eq]
      norm_num
    have hTf : dist (ex33T y) (ex33f y) = 1 / 3 := by
      simp only [Subtype.dist_eq, ex33T_apply, ex33f_apply, hy, ↓reduceIte, Real.dist_eq]
      norm_num
    have h1 : (1 / 3 : ℝ) ≤ hybridMax ex33T ex33f ex33g x y :=
      hTg ▸ dist_Tg_le_hybridMax ex33T ex33f ex33g x y
    have h2 : (1 / 3 : ℝ) ≤ hybridMaxSwap ex33T ex33f ex33g x y := by
      rw [hybridMaxSwap_eq_hybridMax]
      exact hTf ▸ dist_Tg_le_hybridMax ex33T ex33g ex33f x y
    have hm : (1 / 3 : ℝ) ≤ negashBogaleMinMax ex33T ex33f ex33g x y := by
      rw [negashBogaleMinMax_apply]
      exact le_min h1 h2
    linarith
  · have heq : ex33T x = ex33T y := by simp [ex33T_apply, hx, hy]
    rw [heq, dist_self]
    exact mul_nonneg (by norm_num) (negashBogaleMinMax_nonneg _ _ _ _ _)

/-- **Example 3.3**: complete verification of all properties stated in Example 3.3 on
`X = (0, 1)` and `K = (1/3, 1)`, including USC control majorization, exact images, completeness of
`closure (ex33T '' ex33K)`, weak compatibility, the min-max contraction, and the unique common
fixed point `2/3`. -/
theorem example_3_3 :
    IsUSCControlFunction ex33Phi ∧
      IsControlFunction ex33Psi ∧
      (∀ t ≥ 0, ex33Phi t ≤ ex33Psi t) ∧
      MapsTo ex33T ex33K ex33K ∧
      MapsTo ex33f ex33K ex33K ∧
      MapsTo ex33g ex33K ex33K ∧
      closure (ex33T '' ex33K) = {⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩} ∧
      ex33f '' ex33K =
        {x : Ioo (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1 ∧ x.1 ≤ 2 / 3} ∪ {⟨5 / 6, by norm_num⟩} ∧
      ex33g '' ex33K =
        {⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩, ⟨5 / 6, by norm_num⟩} ∧
      closure (ex33T '' ex33K) ⊆ ex33f '' ex33K ∩ ex33g '' ex33K ∧
      IsComplete (closure (ex33T '' ex33K)) ∧
      WeaklyCompatibleOn ex33K ex33T ex33f ∧
      WeaklyCompatibleOn ex33K ex33T ex33g ∧
      (∀ x ∈ ex33K, ∀ y ∈ ex33K,
        dist (ex33T x) (ex33T y) ≤ ex33Psi (negashBogaleMinMax ex33T ex33f ex33g x y)) ∧
      fixedPointsOn ex33K ex33T ∩ fixedPointsOn ex33K ex33f ∩ fixedPointsOn ex33K ex33g =
        {⟨2 / 3, by norm_num⟩} := by
  have hPsi : IsControlFunction ex33Psi := by
    rw [ex33Psi_def]
    exact isControlFunction_const_mul (by norm_num) (by norm_num)
  have hPhi_le : ∀ t ≥ 0, ex33Phi t ≤ ex33Psi t := by
    intro t ht
    rw [ex33Phi_apply, ex33Psi_apply]
    split_ifs <;> linarith
  have hTK : MapsTo ex33T ex33K ex33K := by
    intro x _
    rw [mem_ex33K_iff, ex33T_apply]
    split_ifs <;> norm_num
  have hfK : MapsTo ex33f ex33K ex33K := by
    intro x _
    rw [mem_ex33K_iff, ex33f_apply]
    split_ifs
    · norm_num
    · linarith [x.2.2]
  have hgK : MapsTo ex33g ex33K ex33K := by
    intro x _
    rw [mem_ex33K_iff, ex33g_apply]
    split_ifs <;> norm_num
  have hT_img : ex33T '' ex33K = {⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩} := by
    ext y
    simp only [mem_image, mem_ex33K_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [ex33T_apply]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨1 / 2, by norm_num⟩, by norm_num, Subtype.ext (by norm_num [ex33T_apply])⟩
      · exact ⟨⟨2 / 3, by norm_num⟩, by norm_num, Subtype.ext (by norm_num [ex33T_apply])⟩
  have hT_cl : closure (ex33T '' ex33K) = {⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩} := by
    rw [hT_img]
    exact (Set.toFinite _).isClosed.closure_eq
  have hf_img :
      ex33f '' ex33K =
        {x : Ioo (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1 ∧ x.1 ≤ 2 / 3} ∪ {⟨5 / 6, by norm_num⟩} := by
    ext y
    simp only [mem_image, mem_ex33K_iff, mem_union, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [ex33f_apply]
      split_ifs with hx
      · exact Or.inr rfl
      · exact Or.inl ⟨by linarith [x.2.2], by linarith⟩
    · rintro (⟨hy1, hy2⟩ | rfl)
      · refine ⟨⟨4 / 3 - y.1, by constructor <;> linarith⟩, by dsimp; linarith, ?_⟩
        have hnot : ¬ (4 / 3 - y.1 < 2 / 3) := by linarith
        apply Subtype.ext
        simp only [ex33f_apply, hnot, ↓reduceDIte]
        ring
      · exact ⟨⟨1 / 2, by norm_num⟩, by norm_num, Subtype.ext (by norm_num [ex33f_apply])⟩
  have hg_img :
      ex33g '' ex33K = {⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩, ⟨5 / 6, by norm_num⟩} := by
    ext y
    simp only [mem_image, mem_ex33K_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [ex33g_apply]
      split_ifs <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨3 / 4, by norm_num⟩, by norm_num, Subtype.ext (by norm_num [ex33g_apply])⟩
      · exact ⟨⟨2 / 3, by norm_num⟩, by norm_num, Subtype.ext (by norm_num [ex33g_apply])⟩
      · exact ⟨⟨1 / 2, by norm_num⟩, by norm_num, Subtype.ext (by norm_num [ex33g_apply])⟩
  have hsub : closure (ex33T '' ex33K) ⊆ ex33f '' ex33K ∩ ex33g '' ex33K := by
    rw [hT_cl, hf_img, hg_img]
    rintro y (rfl | rfl) <;> simp <;> norm_num
  have hcomp : IsComplete (closure (ex33T '' ex33K)) := by
    rw [hT_cl]
    exact (Set.toFinite _).isCompact.isComplete
  have hwf : WeaklyCompatibleOn ex33K ex33T ex33f := by
    rw [weaklyCompatibleOn_iff]
    intro x _ heq
    have hval := congrArg Subtype.val heq
    simp only [ex33T_apply, ex33f_apply] at hval
    by_cases hx : x.1 < 2 / 3
    · simp only [hx, ↓reduceIte, ↓reduceDIte] at hval
      norm_num at hval
    · simp only [hx, ↓reduceIte, ↓reduceDIte] at hval
      have hx_eq : x = ⟨2 / 3, by norm_num⟩ := Subtype.ext (by linarith)
      subst hx_eq
      apply Subtype.ext
      norm_num [ex33T_apply, ex33f_apply]
  have hwg : WeaklyCompatibleOn ex33K ex33T ex33g := by
    rw [weaklyCompatibleOn_iff]
    intro x _ heq
    have hval := congrArg Subtype.val heq
    simp only [ex33T_apply, ex33g_apply] at hval
    by_cases hx : x.1 < 2 / 3
    · simp only [hx, ↓reduceIte] at hval
      norm_num at hval
    · by_cases hx2 : x.1 = 2 / 3
      · have hx_eq : x = ⟨2 / 3, by norm_num⟩ := Subtype.ext hx2
        subst hx_eq
        apply Subtype.ext
        norm_num [ex33T_apply, ex33g_apply]
      · simp only [hx, hx2, ↓reduceIte] at hval
        norm_num at hval
  have hfix :
      fixedPointsOn ex33K ex33T ∩ fixedPointsOn ex33K ex33f ∩ fixedPointsOn ex33K ex33g =
        {⟨2 / 3, by norm_num⟩} := by
    have hK_ne : ex33K.Nonempty := ⟨⟨2 / 3, by norm_num⟩, by rw [mem_ex33K_iff]; norm_num⟩
    obtain ⟨z, ⟨_, hz_eq⟩, _⟩ :=
      theorem_3_1 hK_ne hTK hfK hgK hsub hPsi ex33_dist_contr (Or.inl hcomp) hwf hwg
    have hmem : (⟨2 / 3, by norm_num⟩ : Ioo (0 : ℝ) 1) ∈
        fixedPointsOn ex33K ex33T ∩ fixedPointsOn ex33K ex33f ∩ fixedPointsOn ex33K ex33g := by
      simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_ex33K_iff]
      refine ⟨⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩, ⟨by norm_num, ?_⟩⟩ <;>
        (apply Subtype.ext; norm_num [ex33T_apply, ex33f_apply, ex33g_apply])
    rw [hz_eq, mem_singleton_iff] at hmem
    rwa [← hmem] at hz_eq
  exact ⟨ex33_isUSCControlFunction, hPsi, hPhi_le, hTK, hfK, hgK, hT_cl, hf_img, hg_img, hsub,
    hcomp, hwf, hwg, ex33_dist_contr, hfix⟩

/-! ## Corollary 3.4 and Remark 3.5 -/

/-- **Corollary 3.4**: two-map specialization (`g = f`) of Theorem 3.1. Let `K` be a nonempty
subset of a metric space `(X, d)` and `T, f : X → X` be self-maps of `K` with
`closure (T '' K) ⊆ f '' K` satisfying `d(Tx, Ty) ≤ φ(pairMax T f x y)` on `K` for a control
function `φ`. If `closure (T '' K)` or `f '' K` is complete and `(T, f)` is weakly compatible
on `K`, then there exists a unique `z ∈ K` such that `F(T) ∩ F(f) = {z}`. -/
theorem corollary_3_4 [MetricSpace X] {K : Set X} {T f : X → X} {φ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : closure (T '' K) ⊆ f '' K)
    (hφ : IsControlFunction φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (pairMax T f x y))
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K))
    (hwf : WeaklyCompatibleOn K T f) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f = {z} := by
  have hsub' : closure (T '' K) ⊆ f '' K ∩ f '' K := by rwa [inter_self]
  have hcontr' : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (negashBogaleMinMax T f f x y) := by
    simpa only [negashBogaleMinMax_self] using hcontr
  have hcomp' : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (f '' K) :=
    hcomp.imp_right Or.inl
  obtain ⟨z, ⟨hzK, hset⟩, huniq⟩ :=
    theorem_3_1 hK hTK hfK hfK hsub' hφ hcontr' hcomp' hwf hwf
  rw [inter_assoc, inter_self] at hset
  refine ⟨z, ⟨hzK, hset⟩, fun w ⟨hwK, hw_set⟩ ↦ huniq w ⟨hwK, ?_⟩⟩
  rwa [inter_assoc, inter_self]

/-- **Remark 3.5**: in Corollary 3.4 it suffices to assume `T '' K ⊆ f '' K` and completeness of
either `T '' K` or `f '' K`. -/
theorem remark_3_5 [MetricSpace X] {K : Set X} {T f : X → X} {φ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : T '' K ⊆ f '' K)
    (hφ : IsControlFunction φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (pairMax T f x y))
    (hcomp : IsComplete (T '' K) ∨ IsComplete (f '' K))
    (hwf : WeaklyCompatibleOn K T f) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f = {z} :=
  unique_commonFixedPt_of_pairMax_control_image_subset hK hTK hfK hsub hφ hcontr hcomp hwf

/-! ## Example 3.6 and Remark 3.7 -/

/-- The subset `K = (1/3, 1)` inside the metric space `X = (0, 1]` for Example 3.6. -/
def ex36K : Set (Ioc (0 : ℝ) 1) :=
  {x | (1 / 3 : ℝ) < x.1 ∧ x.1 < 1}

lemma ex36K_def : ex36K = {x : Ioc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1 ∧ x.1 < 1} := by rfl

@[simp]
lemma mem_ex36K_iff {x : Ioc (0 : ℝ) 1} : x ∈ ex36K ↔ (1 / 3 : ℝ) < x.1 ∧ x.1 < 1 := by rfl

/-- The self-map `T` of Example 3.6 on `X = (0, 1]`. -/
def ex36T (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  if h : x.1 < 2 / 3 then ⟨1 / 2, by norm_num⟩
  else ⟨1 - (1 / 2 : ℝ) * x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩

lemma ex36T_def :
    ex36T = fun x : Ioc (0 : ℝ) 1 ↦
      if h : x.1 < 2 / 3 then ⟨1 / 2, by norm_num⟩
      else ⟨1 - (1 / 2 : ℝ) * x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

@[simp]
lemma ex36T_apply (x : Ioc (0 : ℝ) 1) :
    ex36T x =
      if h : x.1 < 2 / 3 then ⟨1 / 2, by norm_num⟩
      else ⟨1 - (1 / 2 : ℝ) * x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

/-- The self-map `f` of Example 3.6 on `X = (0, 1]`. -/
def ex36f (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  if h : x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
  else ⟨4 / 3 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩

lemma ex36f_def :
    ex36f = fun x : Ioc (0 : ℝ) 1 ↦
      if h : x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
      else ⟨4 / 3 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

@[simp]
lemma ex36f_apply (x : Ioc (0 : ℝ) 1) :
    ex36f x =
      if h : x.1 < 2 / 3 then ⟨5 / 6, by norm_num⟩
      else ⟨4 / 3 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

private lemma ex36_dist_contr :
    ∀ x ∈ ex36K, ∀ y ∈ ex36K,
      dist (ex36T x) (ex36T y) ≤ (1 / 2 : ℝ) * pairMax ex36T ex36f x y := by
  intro x hx y hy
  rw [mem_ex36K_iff] at hx hy
  by_cases hxl : x.1 < 2 / 3 <;> by_cases hyl : y.1 < 2 / 3
  · have heq : ex36T x = ex36T y := by simp [ex36T_apply, hxl, hyl]
    rw [heq, dist_self]
    exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
  · have hdist : dist (ex36T x) (ex36T y) ≤ 1 / 6 := by
      simp only [Subtype.dist_eq, ex36T_apply, hxl, hyl, ↓reduceDIte, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith
    have hTf : dist (ex36T x) (ex36f x) = 1 / 3 := by
      simp only [Subtype.dist_eq, ex36T_apply, ex36f_apply, hxl, ↓reduceDIte, Real.dist_eq]
      norm_num
    have hle : (1 / 3 : ℝ) ≤ pairMax ex36T ex36f x y := by
      rw [pairMax_def]
      exact hTf ▸ dist_Tf_le_hybridMax ex36T ex36f ex36f x y
    linarith
  · have hdist : dist (ex36T x) (ex36T y) ≤ 1 / 6 := by
      simp only [Subtype.dist_eq, ex36T_apply, hxl, hyl, ↓reduceDIte, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith
    have hTf : dist (ex36T y) (ex36f y) = 1 / 3 := by
      simp only [Subtype.dist_eq, ex36T_apply, ex36f_apply, hyl, ↓reduceDIte, Real.dist_eq]
      norm_num
    have hle : (1 / 3 : ℝ) ≤ pairMax ex36T ex36f x y := by
      rw [pairMax_def]
      exact hTf ▸ dist_Tg_le_hybridMax ex36T ex36f ex36f x y
    linarith
  · have hdist : dist (ex36T x) (ex36T y) = (1 / 2 : ℝ) * dist (ex36f x) (ex36f y) := by
      simp only [Subtype.dist_eq, ex36T_apply, ex36f_apply, hxl, hyl, ↓reduceDIte, Real.dist_eq]
      have harg : (1 - (1 / 2 : ℝ) * x.1) - (1 - (1 / 2 : ℝ) * y.1) =
          (1 / 2 : ℝ) * ((4 / 3 - x.1) - (4 / 3 - y.1)) := by ring
      rw [harg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hle : dist (ex36f x) (ex36f y) ≤ pairMax ex36T ex36f x y := by
      rw [pairMax_def]
      exact dist_fg_le_hybridMax ex36T ex36f ex36f x y
    linarith

private lemma ex36_seq_witness :
    ∃ x : ℕ → Ioc (0 : ℝ) 1,
      (∀ n, x n ∈ ex36K) ∧
      Tendsto (fun n ↦ ex36T (x n)) atTop (𝓝 ⟨2 / 3, by norm_num⟩) ∧
      Tendsto (fun n ↦ ex36f (x n)) atTop (𝓝 ⟨2 / 3, by norm_num⟩) ∧
      (∀ n, ex36T (ex36f (x n)) = ⟨1 / 2, by norm_num⟩) ∧
      (∀ n, ex36f (ex36T (x n)) = ⟨5 / 6, by norm_num⟩) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 5)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_lt : ∀ n : ℕ, a n < 1 / 3 := fun n ↦ by
    dsimp only [a]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_def, a]
    push_cast
    ring_nf
  let x : ℕ → Ioc (0 : ℝ) 1 := fun n ↦
    ⟨2 / 3 + a n, by constructor <;> linarith [ha_pos n, ha_lt n]⟩
  have hx_ge : ∀ n : ℕ, ¬ (x n).1 < 2 / 3 := fun n ↦ by
    dsimp only [x]
    linarith [ha_pos n]
  have hTx_val : ∀ n : ℕ, (ex36T (x n)).1 = 2 / 3 - a n / 2 := fun n ↦ by
    simp only [ex36T_apply, hx_ge n, ↓reduceDIte]
    dsimp only [x]
    ring
  have hfx_val : ∀ n : ℕ, (ex36f (x n)).1 = 2 / 3 - a n := fun n ↦ by
    simp only [ex36f_apply, hx_ge n, ↓reduceDIte]
    dsimp only [x]
    ring
  refine ⟨x, fun n ↦ ⟨by dsimp [x]; linarith [ha_pos n], by dsimp [x]; linarith [ha_lt n]⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [tendsto_subtype_rng]
    simpa only [Function.comp_def, hTx_val, zero_div, sub_zero] using
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub (ha_tend.div_const 2)
  · rw [tendsto_subtype_rng]
    simpa only [Function.comp_def, hfx_val, sub_zero] using
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub ha_tend
  · intro n
    have hlt : (ex36f (x n)).1 < 2 / 3 := by rw [hfx_val n]; linarith [ha_pos n]
    simp only [ex36T_apply, hlt, ↓reduceDIte]
  · intro n
    have hlt : (ex36T (x n)).1 < 2 / 3 := by rw [hTx_val n]; linarith [ha_pos n]
    simp only [ex36f_apply, hlt, ↓reduceDIte]

/-- **Example 3.6**: complete verification of Example 3.6 on `X = (0, 1]`, `K = (1/3, 1)`, showing
that Corollary 3.4 / Remark 3.5 applies with `φ(t) = (1/2) * t` and unique common fixed point
`2/3`, while `(T, f)` is neither compatible nor reciprocally continuous on `K`, and fails every
`f`-contraction bound `r < 1`. -/
theorem example_3_6 :
    MapsTo ex36T ex36K ex36K ∧
      MapsTo ex36f ex36K ex36K ∧
      ex36T '' ex36K = {x : Ioc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ x.1 ∧ x.1 ≤ 2 / 3} ∧
      ex36T '' ex36K ⊆ ex36f '' ex36K ∧
      IsComplete (ex36T '' ex36K) ∧
      WeaklyCompatibleOn ex36K ex36T ex36f ∧
      (∀ x ∈ ex36K, ∀ y ∈ ex36K,
        dist (ex36T x) (ex36T y) ≤ (1 / 2 : ℝ) * pairMax ex36T ex36f x y) ∧
      fixedPointsOn ex36K ex36T ∩ fixedPointsOn ex36K ex36f = {⟨2 / 3, by norm_num⟩} ∧
      ¬ CompatibleOn ex36K ex36T ex36f ∧
      ¬ ReciprocalContinuousOn ex36K ex36T ex36f ∧
      ∀ r < 1, ¬ IsFContractionOn ex36K r ex36T ex36f := by
  have hTK : MapsTo ex36T ex36K ex36K := by
    intro x hx
    rw [mem_ex36K_iff] at hx ⊢
    rw [ex36T_apply]
    split_ifs
    · constructor <;> norm_num
    · constructor <;> linarith
  have hfK : MapsTo ex36f ex36K ex36K := by
    intro x hx
    rw [mem_ex36K_iff] at hx ⊢
    rw [ex36f_apply]
    split_ifs
    · constructor <;> norm_num
    · constructor <;> linarith
  have hT_img : ex36T '' ex36K = {x : Ioc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ x.1 ∧ x.1 ≤ 2 / 3} := by
    ext y
    simp only [mem_image, mem_ex36K_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      rw [ex36T_apply]
      split_ifs
      · constructor <;> norm_num
      · constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      rcases eq_or_lt_of_le hy1 with heq | hlt
      · refine ⟨⟨1 / 2, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Subtype.ext ?_⟩
        simp only [ex36T_apply, show (1 / 2 : ℝ) < 2 / 3 by norm_num, ↓reduceDIte]
        exact heq
      · refine ⟨⟨2 - 2 * y.1, by constructor <;> linarith⟩,
          ⟨by dsimp; linarith, by dsimp; linarith⟩, Subtype.ext ?_⟩
        have hnot : ¬ (2 - 2 * y.1 < 2 / 3) := by linarith
        simp only [ex36T_apply, hnot, ↓reduceDIte]
        ring
  have hsub : ex36T '' ex36K ⊆ ex36f '' ex36K := by
    rw [hT_img]
    rintro y ⟨hy1, hy2⟩
    refine ⟨⟨4 / 3 - y.1, by constructor <;> linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩,
      Subtype.ext ?_⟩
    have hnot : ¬ (4 / 3 - y.1 < 2 / 3) := by linarith
    simp only [ex36f_apply, hnot, ↓reduceDIte]
    ring
  have hcomp : IsComplete (ex36T '' ex36K) := by
    rw [hT_img]
    let ι : Icc (1 / 2 : ℝ) (2 / 3) → Ioc (0 : ℝ) 1 :=
      fun t ↦ ⟨t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩
    have hcont : Continuous ι := continuous_subtype_val.subtype_mk _
    have hrange : range ι = {x : Ioc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ x.1 ∧ x.1 ≤ 2 / 3} := by
      ext y
      simp only [mem_range, mem_ofPred_eq]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hy ↦ ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩⟩
    rw [← hrange]
    exact (isCompact_range hcont).isComplete
  have hwf : WeaklyCompatibleOn ex36K ex36T ex36f := by
    rw [weaklyCompatibleOn_iff]
    intro x _ heq
    have hval := congrArg Subtype.val heq
    simp only [ex36T_apply, ex36f_apply] at hval
    by_cases hx : x.1 < 2 / 3
    · simp only [hx, ↓reduceDIte] at hval
      norm_num at hval
    · simp only [hx, ↓reduceDIte] at hval
      have hx_eq : x = ⟨2 / 3, by norm_num⟩ := Subtype.ext (by linarith)
      subst hx_eq
      apply Subtype.ext
      norm_num [ex36T_apply, ex36f_apply]
  have hfix : fixedPointsOn ex36K ex36T ∩ fixedPointsOn ex36K ex36f = {⟨2 / 3, by norm_num⟩} := by
    have hK_ne : ex36K.Nonempty := ⟨⟨2 / 3, by norm_num⟩, by rw [mem_ex36K_iff]; norm_num⟩
    have hφ : IsControlFunction (fun t : ℝ ↦ (1 / 2 : ℝ) * t) :=
      isControlFunction_const_mul (by norm_num) (by norm_num)
    obtain ⟨z, ⟨_, hz_eq⟩, _⟩ :=
      remark_3_5 hK_ne hTK hfK hsub hφ ex36_dist_contr (Or.inl hcomp) hwf
    have hmem : (⟨2 / 3, by norm_num⟩ : Ioc (0 : ℝ) 1) ∈
        fixedPointsOn ex36K ex36T ∩ fixedPointsOn ex36K ex36f := by
      simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_ex36K_iff]
      refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;>
        (apply Subtype.ext; norm_num [ex36T_apply, ex36f_apply])
    rw [hz_eq, mem_singleton_iff] at hmem
    rwa [← hmem] at hz_eq
  obtain ⟨x, hxK, hTx_tend, hfx_tend, hTfx, hfTx⟩ := ex36_seq_witness
  have hnot_compat : ¬ CompatibleOn ex36K ex36T ex36f := by
    rw [compatibleOn_iff]
    intro hcompat
    have hlim := hcompat x ⟨2 / 3, by norm_num⟩ hxK (by rw [mem_ex36K_iff]; norm_num)
      hTx_tend hfx_tend
    have hconst : (fun n ↦ dist (ex36T (ex36f (x n))) (ex36f (ex36T (x n)))) =
        fun _ ↦ (1 / 3 : ℝ) := by
      funext n
      rw [hTfx n, hfTx n, Subtype.dist_eq, Real.dist_eq]
      norm_num
    rw [hconst] at hlim
    have hzero : (1 / 3 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at hzero
  have hnot_recip : ¬ ReciprocalContinuousOn ex36K ex36T ex36f := by
    rw [reciprocalContinuousOn_iff]
    intro hrecip
    have hlim := (hrecip x ⟨2 / 3, by norm_num⟩ hxK (by rw [mem_ex36K_iff]; norm_num)
      hTx_tend hfx_tend).1
    have hconst : (fun n ↦ ex36T (ex36f (x n))) = fun _ ↦ (⟨1 / 2, by norm_num⟩ : Ioc (0 : ℝ) 1) :=
      funext hTfx
    rw [hconst] at hlim
    have heq := congrArg Subtype.val (tendsto_nhds_unique tendsto_const_nhds hlim)
    simp only [ex36T_apply, show ¬ ((2 / 3 : ℝ) < 2 / 3) by norm_num, ↓reduceDIte] at heq
    norm_num at heq
  have hnot_fcontr : ∀ r < 1, ¬ IsFContractionOn ex36K r ex36T ex36f := by
    intro r hr hfc
    obtain ⟨_, _, hdist⟩ := isFContractionOn_iff.mp hfc
    have hstep := hdist ⟨2 / 3, by norm_num⟩ (by rw [mem_ex36K_iff]; norm_num)
      ⟨1 / 2, by norm_num⟩ (by rw [mem_ex36K_iff]; norm_num)
    simp only [Subtype.dist_eq, ex36T_apply, ex36f_apply,
      show ¬ ((2 / 3 : ℝ) < 2 / 3) by norm_num, show (1 / 2 : ℝ) < 2 / 3 by norm_num,
      ↓reduceDIte, Real.dist_eq] at hstep
    norm_num at hstep
    linarith
  exact ⟨hTK, hfK, hT_img, hsub, hcomp, hwf, ex36_dist_contr, hfix, hnot_compat, hnot_recip,
    hnot_fcontr⟩

/-- **Remark 3.7 (part 1)**: in Example 3.6, at `x = 2/3` and `y = 1/2`, both `d(Tx, Ty)` and
`max {d(Tx, fy), d(Ty, fx), d(fx, fy)}` equal `1/6`, so the three-term contractive condition of
Theorem 1.7 fails for every `c₁ < 1`. -/
theorem remark_3_7_example_3_6_fails_1_7 :
    ∀ c₁ < (1 : ℝ),
      ¬ ∀ x ∈ ex36K, ∀ y ∈ ex36K,
        dist (ex36T x) (ex36T y) ≤
          c₁ * max (dist (ex36T x) (ex36f y))
            (max (dist (ex36T y) (ex36f x)) (dist (ex36f x) (ex36f y))) := by
  intro c₁ hc₁ hcontr
  have hstep := hcontr ⟨2 / 3, by norm_num⟩ (by rw [mem_ex36K_iff]; norm_num)
    ⟨1 / 2, by norm_num⟩ (by rw [mem_ex36K_iff]; norm_num)
  simp only [Subtype.dist_eq, ex36T_apply, ex36f_apply,
    show ¬ ((2 / 3 : ℝ) < 2 / 3) by norm_num, show (1 / 2 : ℝ) < 2 / 3 by norm_num,
    ↓reduceDIte, Real.dist_eq] at hstep
  norm_num at hstep
  linarith

/-- **Remark 3.7 (part 2 — sharp positive regime)**: when `0 ≤ c₁ < 1/2`, the three-term
contractive inequality of Theorem 1.7 implies the four-term `pairMax` contraction of Corollary 3.4
with the linear control function `φ(t) = (2 * c₁) * t`. -/
theorem remark_3_7_small_c1_implies_3_4 [PseudoMetricSpace X] {K : Set X} {T f : X → X} {c₁ : ℝ}
    (hc₀ : 0 ≤ c₁) (hc₁ : c₁ < 1 / 2)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K,
      dist (T x) (T y) ≤
        c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y)))) :
    IsControlFunction (fun t ↦ (2 * c₁) * t) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ (2 * c₁) * pairMax T f x y := by
  refine ⟨isControlFunction_const_mul (by linarith) (by linarith), fun x hx y hy ↦ ?_⟩
  have h1 : dist (T x) (f y) ≤ 2 * pairMax T f x y := by
    have hhalf : (dist (T x) (f y) + dist (T y) (f x)) / 2 ≤ pairMax T f x y := by
      rw [pairMax_def]
      exact half_add_dist_le_hybridMax T f f x y
    linarith [dist_nonneg (x := T y) (y := f x)]
  have h2 : dist (T y) (f x) ≤ 2 * pairMax T f x y := by
    have hhalf : (dist (T x) (f y) + dist (T y) (f x)) / 2 ≤ pairMax T f x y := by
      rw [pairMax_def]
      exact half_add_dist_le_hybridMax T f f x y
    linarith [dist_nonneg (x := T x) (y := f y)]
  have h3 : dist (f x) (f y) ≤ 2 * pairMax T f x y := by
    have hfg : dist (f x) (f y) ≤ pairMax T f x y := by
      rw [pairMax_def]
      exact dist_fg_le_hybridMax T f f x y
    linarith [pairMax_nonneg T f x y]
  have hmax : max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))) ≤
      2 * pairMax T f x y := max_le h1 (max_le h2 h3)
  calc dist (T x) (T y)
      ≤ c₁ * max (dist (T x) (f y)) (max (dist (T y) (f x)) (dist (f x) (f y))) :=
        hcontr x hx y hy
    _ ≤ c₁ * (2 * pairMax T f x y) := mul_le_mul_of_nonneg_left hmax hc₀
    _ = (2 * c₁) * pairMax T f x y := by ring

/-- **Remark 3.7 (errata counterexample)**: the literal claim that Theorem 1.7's inequality
implies Corollary 3.4's inequality fails at `c₁ = 1/2`. On `X = {0, 1, 2} ⊆ ℝ` with `f = id` and
`T(0) = 0, T(1) = 0, T(2) = 1`, every hypothesis of Theorem 1.7 holds with `c₁ = 1/2`, yet at
`x = 1, y = 2` we have `d(T 1, T 2) = 1 = pairMax T f 1 2`, so no control function `φ`
(`IsControlFunction φ`) can satisfy Corollary 3.4's inequality. -/
theorem errata_remark_3_7_counterexample_1_7_not_implies_3_4 :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (T f : X → X),
      range T ⊆ range f ∧
      Function.WeaklyCompatible T f ∧
      IsComplete (range T) ∧
      IsComplete (range f) ∧
      (∀ x y : X,
        dist (T x) (T y) ≤
          (1 / 2 : ℝ) * max (dist (T x) (f y))
            (max (dist (T y) (f x)) (dist (f x) (f y)))) ∧
      ¬ ∃ φ : ℝ → ℝ, IsControlFunction φ ∧
        ∀ x y : X, dist (T x) (T y) ≤ φ (pairMax T f x y) := by
  let S : Set ℝ := {0, 1, 2}
  let p0 : S := ⟨0, by simp [S]⟩
  let p1 : S := ⟨1, by simp [S]⟩
  let p2 : S := ⟨2, by simp [S]⟩
  let T : S → S := fun x ↦ if x.1 = 2 then p1 else p0
  let f : S → S := id
  have hS_fin : Finite S := Set.Finite.to_subtype (Set.toFinite S)
  refine ⟨S, inferInstance, ⟨p0⟩, T, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    exact ⟨y, rfl⟩
  · intro x _
    simp only [f, id_eq]
  · exact (Set.toFinite (range T)).isCompact.isComplete
  · exact (Set.toFinite (range f)).isCompact.isComplete
  · intro x y
    have hx : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
      simpa only [S, mem_insert_iff, mem_singleton_iff] using x.2
    have hy : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 := by
      simpa only [S, mem_insert_iff, mem_singleton_iff] using y.2
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      · simp only [Subtype.dist_eq, T, f, id_eq, p0, p1, hx, hy, Real.dist_eq]
        norm_num
  · rintro ⟨φ, hφ, hcontr⟩
    have hstep := hcontr p1 p2
    have hdist : dist (T p1) (T p2) = 1 := by
      simp only [Subtype.dist_eq, T, p0, p1, p2, Real.dist_eq]
      norm_num
    have hpm : pairMax T f p1 p2 = 1 := by
      simp only [pairMax_apply, Subtype.dist_eq, T, f, id_eq, p0, p1, p2, Real.dist_eq]
      norm_num
    rw [hdist, hpm] at hstep
    exact absurd (hφ.lt_self zero_lt_one) (not_lt_of_ge hstep)

/-! ## Remark 3.8 and Example 3.9 -/

/-- The underlying set `{0} ∪ {(1/2)^n : n ∈ ℕ}` of Example 3.9. -/
def ex39Set : Set ℝ :=
  {0} ∪ range (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)

lemma ex39Set_def : ex39Set = {0} ∪ range (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by rfl

@[simp]
lemma mem_ex39Set_iff {r : ℝ} :
    r ∈ ex39Set ↔ r = 0 ∨ ∃ n : ℕ, (1 / 2 : ℝ) ^ n = r := by
  simp only [ex39Set, mem_union, mem_singleton_iff, mem_range]

private lemma ex39_div_two_mem {x : ex39Set} (hx : x.1 ≠ 0) : x.1 / 2 ∈ ex39Set := by
  rcases mem_ex39Set_iff.mp x.2 with h0 | ⟨n, hn⟩
  · exact absurd h0 hx
  · rw [mem_ex39Set_iff]
    refine Or.inr ⟨n + 1, ?_⟩
    rw [pow_succ, hn]
    ring

private lemma ex39_div_four_mem {x : ex39Set} (hx : x.1 ≠ 0) : x.1 / 4 ∈ ex39Set := by
  rcases mem_ex39Set_iff.mp x.2 with h0 | ⟨n, hn⟩
  · exact absurd h0 hx
  · rw [mem_ex39Set_iff]
    refine Or.inr ⟨n + 2, ?_⟩
    rw [pow_add, hn]
    ring

/-- The self-map `T` of Example 3.9: `T 0 = 1/4` and `T x = x / 4` for `x ≠ 0`. -/
def ex39T (x : ex39Set) : ex39Set :=
  if hx : x.1 = 0 then ⟨1 / 4, mem_ex39Set_iff.mpr (Or.inr ⟨2, by norm_num⟩)⟩
  else ⟨x.1 / 4, ex39_div_four_mem hx⟩

@[simp]
lemma ex39T_val (x : ex39Set) : (ex39T x).1 = if x.1 = 0 then 1 / 4 else x.1 / 4 := by
  dsimp [ex39T]
  split_ifs <;> rfl

/-- The self-map `f` of Example 3.9: `f 0 = 1/2` and `f x = x / 2` for `x ≠ 0`. -/
def ex39f (x : ex39Set) : ex39Set :=
  if hx : x.1 = 0 then ⟨1 / 2, mem_ex39Set_iff.mpr (Or.inr ⟨1, by norm_num⟩)⟩
  else ⟨x.1 / 2, ex39_div_two_mem hx⟩

@[simp]
lemma ex39f_val (x : ex39Set) : (ex39f x).1 = if x.1 = 0 then 1 / 2 else x.1 / 2 := by
  dsimp [ex39f]
  split_ifs <;> rfl

private lemma ex39f_val_pos (x : ex39Set) : 0 < (ex39f x).1 := by
  rw [ex39f_val]
  split_ifs with hx
  · norm_num
  · rcases mem_ex39Set_iff.mp x.2 with h0 | ⟨n, hn⟩
    · exact absurd h0 hx
    · rw [← hn]
      positivity

private lemma ex39T_val_eq_half_f (x : ex39Set) : (ex39T x).1 = (ex39f x).1 / 2 := by
  rw [ex39T_val, ex39f_val]
  split_ifs
  · norm_num
  · ring

private lemma ex39T_eq_f_comp_f (x : ex39Set) : ex39T x = ex39f (ex39f x) := by
  apply Subtype.ext
  have hne : (ex39f x).1 ≠ 0 := ne_of_gt (ex39f_val_pos x)
  rw [ex39T_val_eq_half_f, ex39f_val (ex39f x)]
  simp only [hne, ↓reduceIte]

private lemma ex39_zero_notMem_range_f :
    (⟨0, mem_ex39Set_iff.mpr (Or.inl rfl)⟩ : ex39Set) ∉ range ex39f := by
  rintro ⟨x, hx⟩
  have hpos := ex39f_val_pos x
  have hval := congrArg Subtype.val hx
  linarith

private lemma ex39_seq_tendsto_zero :
    let u : ℕ → ex39Set :=
      fun n ↦ ⟨(1 / 2 : ℝ) ^ (n + 2), mem_ex39Set_iff.mpr (Or.inr ⟨n + 2, rfl⟩)⟩
    (∀ n, u n ∈ range ex39T) ∧
      Tendsto u atTop (𝓝 ⟨0, mem_ex39Set_iff.mpr (Or.inl rfl)⟩) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · refine ⟨⟨(1 / 2 : ℝ) ^ n, mem_ex39Set_iff.mpr (Or.inr ⟨n, rfl⟩)⟩, Subtype.ext ?_⟩
    have hne : ((1 / 2 : ℝ) ^ n) ≠ 0 := by positivity
    simp only [ex39T_val, hne, ↓reduceIte]
    rw [pow_add]
    ring
  · rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0.comp (tendsto_add_atTop_nat 2)

/-- **Example 3.9**: on `X = {0} ∪ {(1/2)^n : n ∈ ℕ}` with `T` and `f` as defined, `T(X) ⊆ f(X)`,
`(T, f)` is weakly compatible, and the contraction (3.4.1) holds with `φ(t) = (1/2) * t`, while
neither `range T` nor `range f` is complete and `T` and `f` have no common fixed points. -/
theorem example_3_9 :
    range ex39T ⊆ range ex39f ∧
      Function.WeaklyCompatible ex39T ex39f ∧
      (∀ x y : ex39Set,
        dist (ex39T x) (ex39T y) ≤ (1 / 2 : ℝ) * pairMax ex39T ex39f x y) ∧
      ¬ IsComplete (range ex39T) ∧
      ¬ IsComplete (range ex39f) ∧
      Function.fixedPoints ex39T ∩ Function.fixedPoints ex39f = ∅ := by
  have hsub : range ex39T ⊆ range ex39f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ex39f x, (ex39T_eq_f_comp_f x).symm⟩
  have hwc : Function.WeaklyCompatible ex39T ex39f := by
    intro x _
    rw [ex39T_eq_f_comp_f, ex39T_eq_f_comp_f]
  have hcontr : ∀ x y : ex39Set,
      dist (ex39T x) (ex39T y) ≤ (1 / 2 : ℝ) * pairMax ex39T ex39f x y := by
    intro x y
    have hdist : dist (ex39T x) (ex39T y) = (1 / 2 : ℝ) * dist (ex39f x) (ex39f y) := by
      simp only [Subtype.dist_eq, Real.dist_eq, ex39T_val_eq_half_f]
      have harg : (ex39f x).1 / 2 - (ex39f y).1 / 2 = (1 / 2 : ℝ) * ((ex39f x).1 - (ex39f y).1) :=
        by ring
      rw [harg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hle : dist (ex39f x) (ex39f y) ≤ pairMax ex39T ex39f x y := by
      rw [pairMax_def]
      exact dist_fg_le_hybridMax ex39T ex39f ex39f x y
    linarith
  obtain ⟨hu_mem, hu_tend⟩ := ex39_seq_tendsto_zero
  have hu_cauchy := hu_tend.cauchySeq
  have hnot_comp_f : ¬ IsComplete (range ex39f) := by
    intro hcomp
    obtain ⟨z, hz_mem, hz_tend⟩ :=
      cauchySeq_tendsto_of_isComplete hcomp (fun n ↦ hsub (hu_mem n)) hu_cauchy
    have hz0 : z = ⟨0, mem_ex39Set_iff.mpr (Or.inl rfl)⟩ := tendsto_nhds_unique hz_tend hu_tend
    exact ex39_zero_notMem_range_f (hz0 ▸ hz_mem)
  have hnot_comp_T : ¬ IsComplete (range ex39T) := by
    intro hcomp
    obtain ⟨z, hz_mem, hz_tend⟩ := cauchySeq_tendsto_of_isComplete hcomp hu_mem hu_cauchy
    have hz0 : z = ⟨0, mem_ex39Set_iff.mpr (Or.inl rfl)⟩ := tendsto_nhds_unique hz_tend hu_tend
    exact ex39_zero_notMem_range_f (hsub (hz0 ▸ hz_mem))
  have hfix : Function.fixedPoints ex39T ∩ Function.fixedPoints ex39f = ∅ := by
    ext x
    simp only [mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hfx⟩
    have hval := congrArg Subtype.val hfx
    rw [ex39f_val] at hval
    split_ifs at hval with hx0
    · linarith
    · rcases mem_ex39Set_iff.mp x.2 with h0 | ⟨n, hn⟩
      · exact absurd h0 hx0
      · have hpos : (0 : ℝ) < x.1 := by rw [← hn]; positivity
        linarith
  exact ⟨hsub, hwc, hcontr, hnot_comp_T, hnot_comp_f, hfix⟩

/-- Supplement to Example 3.9: in `ex39Set`, `0` belongs to `closure (range ex39T) \ range ex39f`,
so Remark 3.5's inclusion `range T ⊆ range f` holds while Corollary 3.4's stricter inclusion
`closure (range T) ⊆ range f` fails at `0`. -/
theorem example_3_9_closure_not_subset :
    (⟨0, mem_ex39Set_iff.mpr (Or.inl rfl)⟩ : ex39Set) ∈ closure (range ex39T) \ range ex39f := by
  obtain ⟨hu_mem, hu_tend⟩ := ex39_seq_tendsto_zero
  exact ⟨mem_closure_of_tendsto hu_tend (Filter.Eventually.of_forall hu_mem),
    ex39_zero_notMem_range_f⟩

/-- The punctured metric space `X' = {(1/2)^n : n ∈ ℕ}` (omitting `0`) for Remark 3.8. -/
def ex38Set : Set ℝ :=
  range (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)

lemma ex38Set_def : ex38Set = range (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by rfl

@[simp]
lemma mem_ex38Set_iff {r : ℝ} : r ∈ ex38Set ↔ ∃ n : ℕ, (1 / 2 : ℝ) ^ n = r := by
  simp only [ex38Set, mem_range]

private lemma ex38_div_two_mem (x : ex38Set) : x.1 / 2 ∈ ex38Set := by
  obtain ⟨n, hn⟩ := mem_ex38Set_iff.mp x.2
  refine mem_ex38Set_iff.mpr ⟨n + 1, ?_⟩
  rw [pow_succ, hn]
  ring

private lemma ex38_div_four_mem (x : ex38Set) : x.1 / 4 ∈ ex38Set := by
  obtain ⟨n, hn⟩ := mem_ex38Set_iff.mp x.2
  refine mem_ex38Set_iff.mpr ⟨n + 2, ?_⟩
  rw [pow_add, hn]
  ring

/-- The self-map `T x = x / 4` on the punctured space `ex38Set` for Remark 3.8. -/
def ex38T (x : ex38Set) : ex38Set :=
  ⟨x.1 / 4, ex38_div_four_mem x⟩

@[simp]
lemma ex38T_val (x : ex38Set) : (ex38T x).1 = x.1 / 4 := by rfl

/-- The self-map `f x = x / 2` on the punctured space `ex38Set` for Remark 3.8. -/
def ex38f (x : ex38Set) : ex38Set :=
  ⟨x.1 / 2, ex38_div_two_mem x⟩

@[simp]
lemma ex38f_val (x : ex38Set) : (ex38f x).1 = x.1 / 2 := by rfl

private lemma ex38_isolated (y : ex38Set) :
    ∃ r > (0 : ℝ), ∀ z : ex38Set, dist z y < r → z = y := by
  obtain ⟨k, hk⟩ := mem_ex38Set_iff.mp y.2
  refine ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity, fun z hz ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_ex38Set_iff.mp z.2
  by_contra hne
  have hmk : m ≠ k := fun h ↦ hne (Subtype.ext (by rw [← hm, ← hk, h]))
  rw [Subtype.dist_eq, Real.dist_eq, ← hm, ← hk] at hz
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have hle : m + 1 ≤ k := hlt
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have h2 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m / 2 := by rw [pow_succ]; ring
    have h2k : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [abs_of_nonneg (by linarith)] at hz
    linarith
  · have hle : k + 1 ≤ m := hgt
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have h2k : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by rw [pow_succ]; ring
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [abs_of_nonpos (by linarith)] at hz
    linarith

/-- **Remark 3.8 (strict completeness necessity)**: on the punctured metric space
`X' = {(1/2)^n : n ∈ ℕ}` with `T x = x / 4` and `f x = x / 2`, every subset is closed, so
`closure (range T) = range T ⊆ range f`, `(T, f)` is weakly compatible, and Corollary 3.4's
contraction holds with `φ(t) = (1/2) * t`, yet neither `closure (range T)` nor `range f` is
complete and `T` and `f` have no common fixed points. -/
theorem remark_3_8_completeness_essential_strict :
    closure (range ex38T) = range ex38T ∧
      closure (range ex38T) ⊆ range ex38f ∧
      Function.WeaklyCompatible ex38T ex38f ∧
      (∀ x y : ex38Set,
        dist (ex38T x) (ex38T y) ≤ (1 / 2 : ℝ) * pairMax ex38T ex38f x y) ∧
      ¬ IsComplete (closure (range ex38T)) ∧
      ¬ IsComplete (range ex38f) ∧
      Function.fixedPoints ex38T ∩ Function.fixedPoints ex38f = ∅ := by
  have hclosed : IsClosed (range ex38T) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro y hy
    obtain ⟨r, hr, hiso⟩ := ex38_isolated y
    exact ⟨r, hr, fun z hz ↦ (hiso z (Metric.mem_ball.mp hz)) ▸ hy⟩
  have hcl : closure (range ex38T) = range ex38T := hclosed.closure_eq
  have hsub : range ex38T ⊆ range ex38f := by
    rintro _ ⟨x, rfl⟩
    refine ⟨ex38f x, Subtype.ext ?_⟩
    simp only [ex38T_val, ex38f_val]
    ring
  have hwc : Function.WeaklyCompatible ex38T ex38f := by
    intro x _
    apply Subtype.ext
    simp only [ex38T_val, ex38f_val]
    ring
  have hcontr : ∀ x y : ex38Set,
      dist (ex38T x) (ex38T y) ≤ (1 / 2 : ℝ) * pairMax ex38T ex38f x y := by
    intro x y
    have hdist : dist (ex38T x) (ex38T y) = (1 / 2 : ℝ) * dist (ex38f x) (ex38f y) := by
      simp only [Subtype.dist_eq, Real.dist_eq, ex38T_val, ex38f_val]
      have harg : x.1 / 4 - y.1 / 4 = (1 / 2 : ℝ) * (x.1 / 2 - y.1 / 2) := by ring
      rw [harg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hle : dist (ex38f x) (ex38f y) ≤ pairMax ex38T ex38f x y := by
      rw [pairMax_def]
      exact dist_fg_le_hybridMax ex38T ex38f ex38f x y
    linarith
  let v : ℕ → ex38Set := fun n ↦ ⟨(1 / 2 : ℝ) ^ (n + 2), mem_ex38Set_iff.mpr ⟨n + 2, rfl⟩⟩
  have hv_mem : ∀ n, v n ∈ range ex38T := fun n ↦ by
    refine ⟨⟨(1 / 2 : ℝ) ^ n, mem_ex38Set_iff.mpr ⟨n, rfl⟩⟩, Subtype.ext ?_⟩
    simp only [v, ex38T_val]
    rw [pow_add]
    ring
  have hv_val_tend : Tendsto (fun n ↦ (v n).1) atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0.comp (tendsto_add_atTop_nat 2)
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_val_tend.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa only [Subtype.dist_eq] using hN m hm n hn⟩
  have hv_no_lim : ∀ z : ex38Set, ¬ Tendsto v atTop (𝓝 z) := by
    intro z hz
    have hval : Tendsto (fun n ↦ (v n).1) atTop (𝓝 z.1) := tendsto_subtype_rng.mp hz
    have hz0 : z.1 = 0 := tendsto_nhds_unique hval hv_val_tend
    obtain ⟨k, hk⟩ := mem_ex38Set_iff.mp z.2
    have hpos : (0 : ℝ) < z.1 := by rw [← hk]; positivity
    linarith
  have hnot_comp_T : ¬ IsComplete (closure (range ex38T)) := by
    rw [hcl]
    intro hcomp
    obtain ⟨z, _, hz⟩ := cauchySeq_tendsto_of_isComplete hcomp hv_mem hv_cauchy
    exact hv_no_lim z hz
  have hnot_comp_f : ¬ IsComplete (range ex38f) := by
    intro hcomp
    obtain ⟨z, _, hz⟩ := cauchySeq_tendsto_of_isComplete hcomp (fun n ↦ hsub (hv_mem n)) hv_cauchy
    exact hv_no_lim z hz
  have hfix : Function.fixedPoints ex38T ∩ Function.fixedPoints ex38f = ∅ := by
    ext x
    simp only [mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt, mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hfx⟩
    have hval := congrArg Subtype.val hfx
    simp only [ex38f_val] at hval
    obtain ⟨n, hn⟩ := mem_ex38Set_iff.mp x.2
    have hpos : (0 : ℝ) < x.1 := by rw [← hn]; positivity
    linarith
  exact ⟨hcl, by rwa [hcl], hwc, hcontr, hnot_comp_T, hnot_comp_f, hfix⟩

end Papers.arxiv_2507_00035

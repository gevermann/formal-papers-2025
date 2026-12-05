module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Dual Constraint Cones and Weak$^\star$ Closure of $\Lambda + \{0\} \times \mathbb{R}_+$

This module develops the convex-cone structure and weak$^\star$ closure properties of the dual
constraint sets $\Lambda$ and $K = \Lambda + \mathrm{epi}\,\sigma_C$ from Nguyen Dinh, Miguel A.
Goberna, and Michel Volle, *Primal and Dual Characterizations for Farkas type Lemmas in Terms of
Closedness Criteria* (`arXiv:2503.04226v1`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

Given locally convex real topological vector spaces $X$ and $Y$, a continuous linear map
$\mathbb{A} : X \to Y$, and subsets $C \subseteq X$ and $D \subseteq Y$, we establish vertical ray
invariance of real epigraphs, the pointed convex-cone structure of
$\Lambda + (\{0_{X'}\} \times \mathbb{R}_+)$ and $K = \Lambda + \mathrm{epi}\,\sigma_C$, the
cone-hull identity $K = \mathrm{cone}(\mathrm{epi}\,\sigma_C \cup \Lambda)$, the unconditional
inclusion $\overline{K} \subseteq \mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D) \cap C}$, and the
weak$^\star$ closure formula
$\overline{\Lambda + \{0_{X'}\} \times \mathbb{R}_+} = \mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D)}$.

## Main declarations

- `Papers.arxiv_2503_04226.epigraph_add_zero_prod_Ici`,
  `Papers.arxiv_2503_04226.zero_prod_Ici_add_epigraph`: vertical ray absorption of real
  epigraphs under Minkowski addition with $\{0\} \times \mathbb{R}_+$.
- `Papers.arxiv_2503_04226.zero_mem_dualSetLambda_add_ray`,
  `Papers.arxiv_2503_04226.add_mem_dualSetLambda_add_ray`,
  `Papers.arxiv_2503_04226.smul_mem_dualSetLambda_add_ray`,
  `Papers.arxiv_2503_04226.convex_dualSetLambda_add_ray`,
  `Papers.arxiv_2503_04226.dualSetLambdaAddRayCone`,
  `Papers.arxiv_2503_04226.dualSetLambda_subset_epigraph_supportFun_preimage`: pointed
  convex-cone structure of $\Lambda + (\{0_{X'}\} \times \mathbb{R}_+)$ and the inclusion
  $\Lambda \subseteq \mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D)}$.
- `Papers.arxiv_2503_04226.dualConeK_eq_dualSetLambda_add_ray_add_epigraph`,
  `Papers.arxiv_2503_04226.add_mem_dualConeK`, `Papers.arxiv_2503_04226.smul_mem_dualConeK`,
  `Papers.arxiv_2503_04226.convex_dualConeK`, `Papers.arxiv_2503_04226.dualConeKPointedCone`,
  `Papers.arxiv_2503_04226.dualConeK_eq_pointedCone_hull`,
  `Papers.arxiv_2503_04226.closure_dualConeK_subset_epigraph_supportFun_inter`: pointed
  convex-cone structure of $K$, the identity $K = \mathrm{cone}(\mathrm{epi}\,\sigma_C \cup
  \Lambda)$, and the inclusion $\overline{K} \subseteq \mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D)
  \cap C}$.
- `Papers.arxiv_2503_04226.closure_dualSetLambda_add_ray_eq_epigraph_supportFun`: weak$^\star$
  closure identity $\overline{\Lambda + \{0_{X'}\} \times \mathbb{R}_+} =
  \mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D)}$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 3,
lines 1488–1649):

- Equation `(3)` (`\label{3}`, lines 1504–1507): `zero_mem_dualSetLambda_add_ray`,
  `add_mem_dualSetLambda_add_ray`, `smul_mem_dualSetLambda_add_ray`,
  `convex_dualSetLambda_add_ray`, `dualSetLambdaAddRayCone`.
- Equation `(4)` (`\label{4}`, lines 1519–1540): `supportFun_preimage_weakDualMap_le`,
  `dualSetLambda_subset_epigraph_supportFun_preimage`, `epigraph_add_zero_prod_Ici`.
- Lemma 1 (`\label{lemma1}`, lines 1509–1604):
  `closure_dualSetLambda_add_ray_eq_epigraph_supportFun`.
- Lemma 2 (`\label{lemma2}`, lines 1623–1649): `add_mem_dualConeK`, `smul_mem_dualConeK`,
  `convex_dualConeK`, `dualConeKPointedCone`, `dualConeK_eq_pointedCone_hull`, together with
  `closure_dualConeK_subset_epigraph_supportFun_inter`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Vertical ray absorption of epigraphs -/

section EpigraphVerticalRay

/-- Adding the vertical nonnegative ray $\{0\} \times \mathbb{R}_+$ leaves the real epigraph of
any extended-real function invariant. -/
theorem epigraph_add_zero_prod_Ici {Z : Type*} [AddCommGroup Z] (g : Z → EReal) :
    epigraph g + (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) = epigraph g := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, r⟩, hzr, ⟨w, θ⟩, hwθ, rfl⟩
    rcases hwθ with ⟨rfl : w = 0, hθ : 0 ≤ θ⟩
    change (z + 0, r + θ) ∈ epigraph g
    rw [add_zero, mem_epigraph_iff]
    exact (mem_epigraph_iff.mp hzr).trans (EReal.coe_le_coe_iff.mpr (by linarith))
  · rintro ⟨z, r⟩ hzr
    have h0 : ((0 : Z), (0 : ℝ)) ∈ (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) :=
      ⟨rfl, le_rfl⟩
    simpa using Set.add_mem_add hzr h0

/-- Left-hand Minkowski addition by the vertical nonnegative ray $\{0\} \times \mathbb{R}_+$ leaves
the real epigraph of any extended-real function invariant. -/
theorem zero_prod_Ici_add_epigraph {Z : Type*} [AddCommGroup Z] (g : Z → EReal) :
    (({(0 : Z)} : Set Z) ×ˢ Set.Ici (0 : ℝ)) + epigraph g = epigraph g := by
  rw [add_comm, epigraph_add_zero_prod_Ici]

end EpigraphVerticalRay

/-! ### Convex-cone structure of $\Lambda + \{0\} \times \mathbb{R}_+$, $K$, and dual inclusions -/

section ConeAndInclusion

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

private lemma nonempty_of_mem_dualSetLambda {A : X →L[ℝ] Y} {D : Set Y}
    {p : WeakDual ℝ X × ℝ} (hp : p ∈ dualSetLambda A D) : D.Nonempty := by
  rw [mem_dualSetLambda_iff] at hp
  rcases hp with ⟨y', _, hy'⟩
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · rw [supportFun_empty] at hy'
    exact absurd hy'.symm (EReal.coe_ne_bot p.2)
  · exact hDne

/-- When $D$ is nonempty, the origin $(0, 0)$ belongs to
`dualSetLambda A D + ({0} ×ˢ Set.Ici 0)`. -/
theorem zero_mem_dualSetLambda_add_ray {A : X →L[ℝ] Y} {D : Set Y} (hDne : D.Nonempty) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
      dualSetLambda A D +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by
  have h0 : ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := ⟨rfl, le_rfl⟩
  simpa using Set.add_mem_add (zero_mem_dualSetLambda hDne) h0

/-- The Minkowski sum `dualSetLambda A D + ({0} ×ˢ Set.Ici 0)` is closed under vector addition. -/
theorem add_mem_dualSetLambda_add_ray {A : X →L[ℝ] Y} {D : Set Y}
    {p₁ p₂ : WeakDual ℝ X × ℝ}
    (hp₁ : p₁ ∈ dualSetLambda A D +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)))
    (hp₂ : p₂ ∈ dualSetLambda A D +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ))) :
    p₁ + p₂ ∈ dualSetLambda A D +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by
  rcases hp₁ with ⟨q₁, hq₁, ⟨w₁, θ₁⟩, ⟨rfl : w₁ = 0, hθ₁ : 0 ≤ θ₁⟩, rfl⟩
  rcases hp₂ with ⟨q₂, hq₂, ⟨w₂, θ₂⟩, ⟨rfl : w₂ = 0, hθ₂ : 0 ≤ θ₂⟩, rfl⟩
  have hDne : D.Nonempty := nonempty_of_mem_dualSetLambda hq₁
  rw [mem_dualSetLambda_iff] at hq₁ hq₂
  rcases hq₁ with ⟨y₁', hq₁_1, hq₁_2⟩
  rcases hq₂ with ⟨y₂', hq₂_1, hq₂_2⟩
  have hle : supportFun (TauCeti.weakDualPairing ℝ Y).flip D (y₁' + y₂') ≤
      ((q₁.2 + q₂.2 : ℝ) : EReal) := by
    rw [supportFun_le_iff]
    intro y hy
    have h₁ : (((TauCeti.weakDualPairing ℝ Y).flip y y₁' : ℝ) : EReal) ≤ (q₁.2 : EReal) := by
      rw [← hq₁_2]
      exact le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hy y₁'
    have h₂ : (((TauCeti.weakDualPairing ℝ Y).flip y y₂' : ℝ) : EReal) ≤ (q₂.2 : EReal) := by
      rw [← hq₂_2]
      exact le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hy y₂'
    rw [map_add ((TauCeti.weakDualPairing ℝ Y).flip y), EReal.coe_add]
    exact add_le_add h₁ h₂
  have htop : supportFun (TauCeti.weakDualPairing ℝ Y).flip D (y₁' + y₂') ≠ ⊤ :=
    ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))
  have hbot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D (y₁' + y₂') ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip hDne (y₁' + y₂')
  let s : ℝ := (supportFun (TauCeti.weakDualPairing ℝ Y).flip D (y₁' + y₂')).toReal
  have hs_eq : supportFun (TauCeti.weakDualPairing ℝ Y).flip D (y₁' + y₂') = (s : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  have hs_le : s ≤ q₁.2 + q₂.2 := by
    rw [hs_eq] at hle
    exact EReal.coe_le_coe_iff.mp hle
  refine ⟨(A.weakDualMap (y₁' + y₂'), s), ?_, (0, (q₁.2 + q₂.2 - s) + θ₁ + θ₂),
    ⟨rfl, by change 0 ≤ (q₁.2 + q₂.2 - s) + θ₁ + θ₂; linarith⟩, ?_⟩
  · rw [mem_dualSetLambda_iff]
    exact ⟨y₁' + y₂', rfl, hs_eq⟩
  · ext
    · simp [hq₁_1, hq₂_1, map_add]
    · dsimp
      linarith

/-- The Minkowski sum `dualSetLambda A D + ({0} ×ˢ Set.Ici 0)` is closed under nonnegative real
scalar multiplication. -/
theorem smul_mem_dualSetLambda_add_ray {A : X →L[ℝ] Y} {D : Set Y}
    {c : ℝ} {p : WeakDual ℝ X × ℝ} (hc : 0 ≤ c)
    (hp : p ∈ dualSetLambda A D +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ))) :
    c • p ∈ dualSetLambda A D +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by
  rcases hp with ⟨q, hq, ⟨w, θ⟩, ⟨rfl : w = 0, hθ : 0 ≤ θ⟩, rfl⟩
  have hDne : D.Nonempty := nonempty_of_mem_dualSetLambda hq
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]
    exact zero_mem_dualSetLambda_add_ray hDne
  · rw [mem_dualSetLambda_iff] at hq
    rcases hq with ⟨y', hq₁, hq₂⟩
    refine ⟨(A.weakDualMap (c • y'), c * q.2), ?_, (0, c * θ),
      ⟨rfl, mul_nonneg hc hθ⟩, ?_⟩
    · rw [mem_dualSetLambda_iff]
      refine ⟨c • y', rfl, ?_⟩
      rw [supportFun_smul_pos (TauCeti.weakDualPairing ℝ Y).flip hc_pos D y', hq₂, EReal.coe_mul]
    · ext
      · simp [hq₁, map_smul]
      · dsimp
        ring

/-- The Minkowski sum `dualSetLambda A D + ({0} ×ˢ Set.Ici 0)` is convex in
$\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
theorem convex_dualSetLambda_add_ray (A : X →L[ℝ] Y) (D : Set Y) :
    Convex ℝ (dualSetLambda A D +
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ))) :=
  fun _ hp₁ _ hp₂ _ _ ha hb _ ↦
    add_mem_dualSetLambda_add_ray
      (smul_mem_dualSetLambda_add_ray ha hp₁)
      (smul_mem_dualSetLambda_add_ray hb hp₂)

/-- The pointed convex cone in $\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ with underlying
set $\Lambda + (\{0_{X'}\} \times \mathbb{R}_+)$ when $D$ is nonempty. -/
noncomputable def dualSetLambdaAddRayCone (A : X →L[ℝ] Y) {D : Set Y} (hDne : D.Nonempty) :
    PointedCone ℝ (WeakDual ℝ X × ℝ) :=
  PointedCone.ofConeComb
    (dualSetLambda A D + (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)))
    ⟨(0, 0), zero_mem_dualSetLambda_add_ray hDne⟩
    fun _ hp₁ _ hp₂ _ ha _ hb ↦
      add_mem_dualSetLambda_add_ray
        (smul_mem_dualSetLambda_add_ray ha hp₁)
        (smul_mem_dualSetLambda_add_ray hb hp₂)

/-- Definitional unfolding of `dualSetLambdaAddRayCone`. -/
theorem dualSetLambdaAddRayCone_def (A : X →L[ℝ] Y) {D : Set Y} (hDne : D.Nonempty) :
    (dualSetLambdaAddRayCone A hDne : Set (WeakDual ℝ X × ℝ)) =
      dualSetLambda A D +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by rfl

@[simp]
theorem coe_dualSetLambdaAddRayCone (A : X →L[ℝ] Y) {D : Set Y} (hDne : D.Nonempty) :
    (dualSetLambdaAddRayCone A hDne : Set (WeakDual ℝ X × ℝ)) =
      dualSetLambda A D +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by rfl

@[simp, grind =]
theorem mem_dualSetLambdaAddRayCone_iff {A : X →L[ℝ] Y} {D : Set Y} (hDne : D.Nonempty)
    {p : WeakDual ℝ X × ℝ} :
    p ∈ dualSetLambdaAddRayCone A hDne ↔
      p ∈ dualSetLambda A D +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)) := by rfl

/-- For every continuous linear map $\mathbb{A} : X \to Y$, subset $D \subseteq Y$, and dual
functional $y' \in \mathrm{WeakDual}\,\mathbb{R}\,Y$, the support function of
$\mathbb{A}^{-1}(D)$ at $\mathbb{A}^\# y'$ does not exceed $\sigma_D(y')$. -/
theorem supportFun_preimage_weakDualMap_le (A : X →L[ℝ] Y) (D : Set Y) (y' : WeakDual ℝ Y) :
    supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D) (A.weakDualMap y') ≤
      supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' := by
  rw [supportFun_le_iff]
  intro x hx
  rw [TauCeti.weakDualPairing_flip_apply, A.weakDualMap_apply,
    ← TauCeti.weakDualPairing_flip_apply]
  exact le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hx y'

/-- The dual image set $\Lambda$ is contained in the epigraph of the support function of the
preimage $\mathbb{A}^{-1}(D)$. -/
theorem dualSetLambda_subset_epigraph_supportFun_preimage (A : X →L[ℝ] Y) (D : Set Y) :
    dualSetLambda A D ⊆
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D)) := by
  intro p hp
  rw [mem_dualSetLambda_iff] at hp
  rcases hp with ⟨y', hp₁, hp₂⟩
  rw [mem_epigraph_iff, hp₁, ← hp₂]
  exact supportFun_preimage_weakDualMap_le A D y'

private lemma zero_mem_epigraph_supportFun (C : Set X) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
  rw [mem_epigraph_iff, supportFun_le_iff]
  intro x _
  rw [TauCeti.weakDualPairing_flip_apply]
  have h0 : (0 : WeakDual ℝ X) x = 0 := rfl
  simp [h0]

private lemma add_mem_epigraph_supportFun {C : Set X} {p₁ p₂ : WeakDual ℝ X × ℝ}
    (hp₁ : p₁ ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C))
    (hp₂ : p₂ ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C)) :
    p₁ + p₂ ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
  rw [mem_epigraph_iff] at hp₁ hp₂ ⊢
  rw [supportFun_le_iff]
  intro x hx
  have h₁ : (((TauCeti.weakDualPairing ℝ X).flip x p₁.1 : ℝ) : EReal) ≤ (p₁.2 : EReal) :=
    (le_supportFun (TauCeti.weakDualPairing ℝ X).flip hx p₁.1).trans hp₁
  have h₂ : (((TauCeti.weakDualPairing ℝ X).flip x p₂.1 : ℝ) : EReal) ≤ (p₂.2 : EReal) :=
    (le_supportFun (TauCeti.weakDualPairing ℝ X).flip hx p₂.1).trans hp₂
  change (((TauCeti.weakDualPairing ℝ X).flip x (p₁.1 + p₂.1) : ℝ) : EReal) ≤
    ((p₁.2 + p₂.2 : ℝ) : EReal)
  rw [map_add ((TauCeti.weakDualPairing ℝ X).flip x), EReal.coe_add]
  exact add_le_add h₁ h₂

private lemma smul_mem_epigraph_supportFun {C : Set X} {c : ℝ} {p : WeakDual ℝ X × ℝ}
    (hc : 0 ≤ c) (hp : p ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C)) :
    c • p ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
  rw [mem_epigraph_iff] at hp ⊢
  rw [supportFun_le_iff]
  intro x hx
  have hreal : p.1 x ≤ p.2 := by
    have h := (le_supportFun (TauCeti.weakDualPairing ℝ X).flip hx p.1).trans hp
    rw [TauCeti.weakDualPairing_flip_apply] at h
    exact EReal.coe_le_coe_iff.mp h
  rw [TauCeti.weakDualPairing_flip_apply]
  change (((c • p.1) x : ℝ) : EReal) ≤ ((c * p.2 : ℝ) : EReal)
  have hsmul : (c • p.1) x = c * p.1 x := rfl
  rw [hsmul]
  exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hreal hc)

/-- Decomposition of `dualConeK A C D` as the Minkowski sum of
`dualSetLambda A D + ({0} ×ˢ Set.Ici 0)` and
`epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C)`. -/
theorem dualConeK_eq_dualSetLambda_add_ray_add_epigraph
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    dualConeK A C D =
      (dualSetLambda A D +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ))) +
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
  rw [dualConeK_def, add_assoc, zero_prod_Ici_add_epigraph]

/-- The characteristic dual set $K = \Lambda + \mathrm{epi}\,\sigma_C$ is closed under vector
addition. -/
theorem add_mem_dualConeK {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {p₁ p₂ : WeakDual ℝ X × ℝ}
    (hp₁ : p₁ ∈ dualConeK A C D) (hp₂ : p₂ ∈ dualConeK A C D) :
    p₁ + p₂ ∈ dualConeK A C D := by
  rw [dualConeK_eq_dualSetLambda_add_ray_add_epigraph] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨q₁, hq₁, e₁, he₁, rfl⟩
  rcases hp₂ with ⟨q₂, hq₂, e₂, he₂, rfl⟩
  have hrearr : (q₁ + e₁) + (q₂ + e₂) = (q₁ + q₂) + (e₁ + e₂) := add_add_add_comm q₁ e₁ q₂ e₂
  rw [hrearr]
  exact Set.add_mem_add
    (add_mem_dualSetLambda_add_ray hq₁ hq₂)
    (add_mem_epigraph_supportFun he₁ he₂)

/-- The characteristic dual set $K = \Lambda + \mathrm{epi}\,\sigma_C$ is closed under nonnegative
real scalar multiplication. -/
theorem smul_mem_dualConeK {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {c : ℝ} {p : WeakDual ℝ X × ℝ} (hc : 0 ≤ c) (hp : p ∈ dualConeK A C D) :
    c • p ∈ dualConeK A C D := by
  rw [dualConeK_eq_dualSetLambda_add_ray_add_epigraph] at hp ⊢
  rcases hp with ⟨q, hq, e, he, rfl⟩
  rw [smul_add]
  exact Set.add_mem_add
    (smul_mem_dualSetLambda_add_ray hc hq)
    (smul_mem_epigraph_supportFun hc he)

/-- The characteristic dual set $K = \Lambda + \mathrm{epi}\,\sigma_C$ is convex in
$\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
theorem convex_dualConeK (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    Convex ℝ (dualConeK A C D) :=
  fun _ hp₁ _ hp₂ _ _ ha hb _ ↦
    add_mem_dualConeK (smul_mem_dualConeK ha hp₁) (smul_mem_dualConeK hb hp₂)

/-- The pointed convex cone in $\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ with underlying
set $K = \Lambda + \mathrm{epi}\,\sigma_C$ for nonempty $C$ and $D$. -/
noncomputable def dualConeKPointedCone (A : X →L[ℝ] Y) {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    PointedCone ℝ (WeakDual ℝ X × ℝ) :=
  PointedCone.ofConeComb (dualConeK A C D)
    ⟨(0, 0), zero_mem_dualConeK hCne hDne⟩
    fun _ hp₁ _ hp₂ _ ha _ hb ↦
      add_mem_dualConeK (smul_mem_dualConeK ha hp₁) (smul_mem_dualConeK hb hp₂)

/-- Definitional unfolding of `dualConeKPointedCone`. -/
theorem dualConeKPointedCone_def (A : X →L[ℝ] Y) {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    (dualConeKPointedCone A hCne hDne : Set (WeakDual ℝ X × ℝ)) = dualConeK A C D := by rfl

@[simp]
theorem coe_dualConeKPointedCone (A : X →L[ℝ] Y) {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    (dualConeKPointedCone A hCne hDne : Set (WeakDual ℝ X × ℝ)) = dualConeK A C D := by rfl

@[simp, grind =]
theorem mem_dualConeKPointedCone_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hDne : D.Nonempty) {p : WeakDual ℝ X × ℝ} :
    p ∈ dualConeKPointedCone A hCne hDne ↔ p ∈ dualConeK A C D := by rfl

/-- For nonempty $C \subseteq X$ and $D \subseteq Y$, the characteristic dual set
$K = \Lambda + \mathrm{epi}\,\sigma_C$ equals the pointed convex cone generated by
$\mathrm{epi}\,\sigma_C \cup \Lambda$. -/
theorem dualConeK_eq_pointedCone_hull {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    dualConeK A C D =
      (PointedCone.hull ℝ
        (epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) ∪ dualSetLambda A D) :
          Set (WeakDual ℝ X × ℝ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [dualConeK_def]
    rintro _ ⟨q, hq, e, he, rfl⟩
    have hq_mem : q ∈ PointedCone.hull ℝ
        (epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) ∪ dualSetLambda A D) :=
      PointedCone.subset_hull (Or.inr hq)
    have he_mem : e ∈ PointedCone.hull ℝ
        (epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) ∪ dualSetLambda A D) :=
      PointedCone.subset_hull (Or.inl he)
    exact add_mem hq_mem he_mem
  · have hle : PointedCone.hull ℝ
        (epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) ∪ dualSetLambda A D) ≤
        dualConeKPointedCone A hCne hDne := by
      refine Submodule.span_le.mpr ?_
      rw [coe_dualConeKPointedCone]
      rintro p (hpC | hpL)
      · rw [dualConeK_def]
        have h0L : (0 : WeakDual ℝ X × ℝ) ∈ dualSetLambda A D := zero_mem_dualSetLambda hDne
        simpa [zero_add] using Set.add_mem_add h0L hpC
      · rw [dualConeK_def]
        have h0C : (0 : WeakDual ℝ X × ℝ) ∈
            epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) :=
          zero_mem_epigraph_supportFun C
        simpa [add_zero] using Set.add_mem_add hpL h0C
    exact hle

/-- Unconditional inclusion $\overline{K} \subseteq \mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D) \cap
C}$ in $\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
theorem closure_dualConeK_subset_epigraph_supportFun_inter
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    closure (dualConeK A C D) ⊆
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D ∩ C)) := by
  have hcl : IsClosed
      (epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D ∩ C))) := by
    rw [← fenchelConjugate_charIndicator (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D ∩ C),
      epigraph_def]
    exact TauCeti.isClosed_epigraph_fenchelConjugate_weakDual (charIndicator (A ⁻¹' D ∩ C))
  rw [hcl.closure_subset_iff, dualConeK_def]
  rintro _ ⟨q, hq, e, he, rfl⟩
  have hqB : q ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D)) :=
    dualSetLambda_subset_epigraph_supportFun_preimage A D hq
  have hqBC : q ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D ∩ C)) := by
    rw [mem_epigraph_iff] at hqB ⊢
    exact (supportFun_mono (TauCeti.weakDualPairing ℝ X).flip Set.inter_subset_left q.1).trans
      hqB
  have heBC : e ∈ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D ∩ C)) := by
    rw [mem_epigraph_iff] at he ⊢
    exact (supportFun_mono (TauCeti.weakDualPairing ℝ X).flip Set.inter_subset_right e.1).trans
      he
  exact add_mem_epigraph_supportFun hqBC heBC

end ConeAndInclusion

/-! ### Weak$^\star$ closure of $\Lambda + \{0\} \times \mathbb{R}_+$ -/

section PreimageSupportClosure

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- For any closed convex set $D \subseteq Y$ in a locally convex real topological vector space
such that $B := \mathbb{A}^{-1}(D)$ is nonempty, the weak$^\star$ closure of
$\Lambda + (\{0_{X'}\} \times \mathbb{R}_+)$ equals $\mathrm{epi}\,\sigma_{\mathbb{A}^{-1}(D)}$. -/
theorem closure_dualSetLambda_add_ray_eq_epigraph_supportFun
    {A : X →L[ℝ] Y} {D : Set Y}
    (hDconv : Convex ℝ D) (hDcl : IsClosed D) (hBne : (A ⁻¹' D).Nonempty) :
    closure (dualSetLambda A D +
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ))) =
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (A ⁻¹' D)) := by
  let B : Set X := A ⁻¹' D
  let ray : Set (WeakDual ℝ X × ℝ) :=
    ({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ)
  let M : Set (WeakDual ℝ X × ℝ) := closure (dualSetLambda A D + ray)
  obtain ⟨x₀, hx₀B⟩ := hBne
  have hDne : D.Nonempty := ⟨A x₀, hx₀B⟩
  refine Set.Subset.antisymm ?_ ?_
  · have hcl : IsClosed (epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip B)) := by
      rw [← fenchelConjugate_charIndicator (TauCeti.weakDualPairing ℝ X).flip B, epigraph_def]
      exact TauCeti.isClosed_epigraph_fenchelConjugate_weakDual (charIndicator B)
    rw [hcl.closure_subset_iff]
    calc
      dualSetLambda A D + ray
          ⊆ epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip B) + ray :=
            Set.add_subset_add_right (dualSetLambda_subset_epigraph_supportFun_preimage A D)
      _ = epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip B) :=
            epigraph_add_zero_prod_Ici (supportFun (TauCeti.weakDualPairing ℝ X).flip B)
  · have hM_conv : Convex ℝ M := (convex_dualSetLambda_add_ray A D).closure
    rintro ⟨x', s⟩ hxs
    by_contra hnot
    obtain ⟨Φ, α, hM_lt, hα_lt⟩ :=
      geometric_hahn_banach_closed_point hM_conv isClosed_closure hnot
    let L : StrongDual ℝ (WeakDual ℝ X) :=
      Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ)
    obtain ⟨a, ha⟩ := WeakDual.exists_forall_apply_eq_apply L
    let r : ℝ := Φ (0, 1)
    have hΦ_apply : ∀ (u' : WeakDual ℝ X) (t : ℝ), Φ (u', t) = u' a + r * t := by
      intro u' t
      have hdecomp : ((u', t) : WeakDual ℝ X × ℝ) =
          (u', 0) + t • ((0 : WeakDual ℝ X), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
      change L u' + t * r = u' a + r * t
      rw [ha u', mul_comm]
    have hxs_gt : α < x' a + r * s := by rwa [hΦ_apply] at hα_lt
    have hsep : ∀ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D, ∀ θ : ℝ, 0 ≤ θ →
        y' (A a) + r * ((supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal + θ) < α := by
      intro y' hy' θ hθ
      have hmemL : (A.weakDualMap y',
          (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal) ∈
          dualSetLambda A D := by
        rw [mem_dualSetLambda_iff_barrierCone hDne]
        exact ⟨y', hy', rfl⟩
      have hmemR : ((0 : WeakDual ℝ X), θ) ∈ ray := ⟨rfl, hθ⟩
      have hsum : (A.weakDualMap y',
          (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal + θ) ∈ M := by
        simpa using subset_closure (Set.add_mem_add hmemL hmemR)
      have hlt := hM_lt _ hsum
      rwa [hΦ_apply, A.weakDualMap_apply] at hlt
    have hr_nonpos : r ≤ 0 := by
      by_contra hr_not
      have hr_pos : 0 < r := lt_of_not_ge hr_not
      let θ : ℝ := max 0 (α / r + 1)
      have hθ0 : 0 ≤ θ := le_max_left _ _
      have h0_barr : (0 : WeakDual ℝ Y) ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D :=
        zero_mem_barrierCone (TauCeti.weakDualPairing ℝ Y).flip D
      have hlt := hsep 0 h0_barr θ hθ0
      rw [supportFun_zero_right (TauCeti.weakDualPairing ℝ Y).flip hDne] at hlt
      have h0a : (0 : WeakDual ℝ Y) (A a) = 0 := rfl
      rw [h0a] at hlt
      simp only [EReal.toReal_zero, zero_add] at hlt
      have hθ_ge : α / r + 1 ≤ θ := le_max_right _ _
      have hmul : (α / r + 1) * r ≤ θ * r := mul_le_mul_of_nonneg_right hθ_ge hr_pos.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne'] at hmul
      linarith
    rcases eq_or_lt_of_le hr_nonpos with hr_zero | hr_neg
    · simp only [hr_zero, zero_mul, add_zero] at hxs_gt hsep
      have hiSup_le :
          (⨆ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D, ((y' (A a) : ℝ) : EReal)) ≤
            (α : EReal) :=
        iSup₂_le fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hsep y' hy' 0 le_rfl).le
      rw [iSup_barrierCone_eq_charIndicator_recessionCone hDne hDconv hDcl (A a)] at hiSup_le
      have hne_top : charIndicator (Set.recessionCone ℝ D : Set Y) (A a) ≠ ⊤ :=
        ne_of_lt (hiSup_le.trans_lt (EReal.coe_lt_top α))
      have hrec : A a ∈ (Set.recessionCone ℝ D : Set Y) :=
        not_not.mp (charIndicator_eq_top_iff.not.mp hne_top)
      rw [charIndicator_of_mem hrec] at hiSup_le
      have hα_nonneg : 0 ≤ α := EReal.coe_nonneg.mp hiSup_le
      have hxa_pos : 0 < x' a := by linarith
      let t : ℝ := max 0 ((s - x' x₀) / x' a + 1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have hmemB : x₀ + t • a ∈ B := by
        change A (x₀ + t • a) ∈ D
        rw [map_add, map_smul]
        exact Set.mem_recessionCone.mp hrec (A x₀) hx₀B t ht0
      have hbd : ((x' (x₀ + t • a) : ℝ) : EReal) ≤ (s : EReal) := by
        simpa [TauCeti.weakDualPairing_flip_apply] using
          (le_supportFun (TauCeti.weakDualPairing ℝ X).flip hmemB x').trans
            (mem_epigraph_iff.mp hxs)
      have hbd_real : x' x₀ + t * x' a ≤ s := by
        simpa [map_add, map_smul, smul_eq_mul] using EReal.coe_le_coe_iff.mp hbd
      have ht_ge : (s - x' x₀) / x' a + 1 ≤ t := le_max_right _ _
      have hmul : ((s - x' x₀) / x' a + 1) * x' a ≤ t * x' a :=
        mul_le_mul_of_nonneg_right ht_ge hxa_pos.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hxa_pos.ne'] at hmul
      linarith
    · let c : ℝ := -r
      have hc_pos : 0 < c := neg_pos.mpr hr_neg
      let x₁ : X := c⁻¹ • a
      have hx'_a : x' a = c * x' x₁ := by
        simp [x₁, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']
      have hy'_Aa : ∀ y' : WeakDual ℝ Y, y' (A a) = c * y' (A x₁) := by
        intro y'
        simp [x₁, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']
      have hxs_div : α / c < x' x₁ - s := by
        rw [div_lt_iff₀ hc_pos]
        linarith [hxs_gt]
      have hbiconj :=
        fenchelConjugate_flip_supportFun_eq_charIndicator
          (B := (TauCeti.weakDualPairing ℝ Y).flip)
          (LocallyConvex.weakDualPairing_flip_surjective (E := Y)) hDconv hDcl
      have hchar_le : charIndicator D (A x₁) ≤ ((α / c : ℝ) : EReal) := by
        rw [← hbiconj, TauCeti.fenchelConjugate_apply]
        refine iSup_le fun y' ↦ ?_
        by_cases hy' : y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D
        · have hlt := hsep y' hy' 0 le_rfl
          rw [hy'_Aa y', add_zero] at hlt
          have hdiv : y' (A x₁) -
              (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal ≤ α / c := by
            rw [le_div_iff₀ hc_pos]
            linarith
          have hy'_top : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊤ := by
            rwa [mem_barrierCone_iff] at hy'
          have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
            supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip hDne y'
          rw [LinearMap.flip_apply, TauCeti.weakDualPairing_flip_apply,
            ← EReal.coe_toReal hy'_top hy'_bot, ← EReal.coe_sub]
          exact EReal.coe_le_coe_iff.mpr hdiv
        · rw [mem_barrierCone_iff, not_not] at hy'
          simp [hy']
      have hne_top : charIndicator D (A x₁) ≠ ⊤ :=
        ne_of_lt (hchar_le.trans_lt (EReal.coe_lt_top _))
      have hAx₁D : A x₁ ∈ D := not_not.mp (charIndicator_eq_top_iff.not.mp hne_top)
      rw [charIndicator_of_mem hAx₁D] at hchar_le
      have hαc_nonneg : 0 ≤ α / c := EReal.coe_nonneg.mp hchar_le
      have hx₁B : x₁ ∈ B := hAx₁D
      have hle_s : ((x' x₁ : ℝ) : EReal) ≤ (s : EReal) := by
        simpa [TauCeti.weakDualPairing_flip_apply] using
          (le_supportFun (TauCeti.weakDualPairing ℝ X).flip hx₁B x').trans
            (mem_epigraph_iff.mp hxs)
      have hx₁_le : x' x₁ ≤ s := EReal.coe_le_coe_iff.mp hle_s
      linarith

end PreimageSupportClosure

end Papers.arxiv_2503_04226

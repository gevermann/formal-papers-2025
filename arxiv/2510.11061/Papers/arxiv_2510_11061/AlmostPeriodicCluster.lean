module

public import PaperLib.Analysis.Fourier.BohrAlmostPeriodic
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2510_11061.Multiset

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Almost Periodic Discrete Sets and Multisets from Bohr Almost Periodic Convolutions

Combinatorial-analytic bridge under standard Lean axioms turning Bohr almost periodicity of smooth
compactly supported convolutions of a discrete measure into almost periodicity of its supporting
discrete set or multiset. This proves both Favorov (2019, Lemma 3) on uniformly discrete sets
(`Metric.IsUniformlyDiscrete`) with complex masses bounded away from zero and Favorov–Kolbasina
(2010) on general discrete sets and positive-integer multisets.

## Main declarations

- **Symmetric-relation Cantor–Schröder–Bernstein**:
  `Papers.arxiv_2510_11061.exists_equiv_of_rel_embeddings`.
- **Uniformly discrete sets (`Metric.IsUniformlyDiscrete`) and Favorov's criterion**:
  `Papers.arxiv_2510_11061.isLocallyFiniteSet_of_isUniformlyDiscrete`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_uniformlyDiscrete_bohrAlmostPeriodic`.
- **Favorov–Kolbasina multi-cluster criterion and corollaries**:
  `Papers.arxiv_2510_11061.isRelativelyDense_almostPeriods_of_bohrAlmostPeriodic_schwartz_sum`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_bohrAlmostPeriodic_schwartz_sum`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMultiset_of_bohrAlmostPeriodic_schwartz_sum`,
  `Papers.arxiv_2510_11061.exists_enum_isAlmostPeriodicMultiset_of_posInt`.

## Source correspondence

Corresponds to the external almost-periodicity criteria invoked in
`PPF63.tex` (`arXiv:2510.11061`), Section 5 (`lines 620–645`):
- Favorov–Kolbasina (`\cite{FK}`, `lines 621–622`, `639–641`):
  `Papers.arxiv_2510_11061.isRelativelyDense_almostPeriods_of_bohrAlmostPeriodic_schwartz_sum`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_bohrAlmostPeriodic_schwartz_sum`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMultiset_of_bohrAlmostPeriodic_schwartz_sum`,
  `Papers.arxiv_2510_11061.exists_enum_isAlmostPeriodicMultiset_of_posInt`.
- Favorov (`\cite[Lemma 3]{F0}`, `lines 643–644`):
  `Metric.IsUniformlyDiscrete`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicSet_of_uniformlyDiscrete_bohrAlmostPeriodic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open scoped BigOperators SchwartzMap

/-! ### Symmetric-relation Cantor–Schröder–Bernstein -/

/-- Symmetric-relation Cantor–Schröder–Bernstein theorem: if `f, g : α → α` are injective maps
such that `R x (f x)` and `R (g y) y` hold for all `x, y : α`, then there exists a bijection
`σ : α ≃ α` satisfying `R x (σ x)` for every `x : α`. -/
theorem exists_equiv_of_rel_embeddings {α : Type*} {R : α → α → Prop}
    {f g : α → α} (hf_inj : Function.Injective f) (hg_inj : Function.Injective g)
    (hfR : ∀ x, R x (f x)) (hgR : ∀ y, R (g y) y) :
    ∃ σ : α ≃ α, ∀ x, R x (σ x) := by
  classical
  let A : Set α := ⋃ k : ℕ, (g ∘ f)^[k] '' (Set.range g)ᶜ
  have hcompl_sub : (Set.range g)ᶜ ⊆ A := fun x hx ↦
    Set.mem_iUnion.mpr ⟨0, x, hx, rfl⟩
  have hgf_mem : ∀ x : α, g (f x) ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro hgfx
      obtain ⟨k, u, hu, hku⟩ := Set.mem_iUnion.mp hgfx
      cases k with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hku
        exact False.elim (hu ⟨f x, hku.symm⟩)
      | succ k' =>
        rw [Function.iterate_succ_apply'] at hku
        have hEq : (g ∘ f)^[k'] u = x := hf_inj (hg_inj hku)
        exact Set.mem_iUnion.mpr ⟨k', u, hu, hEq⟩
    · intro hx
      obtain ⟨k, u, hu, hku⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨k + 1, u, hu, by rw [Function.iterate_succ_apply', hku]; rfl⟩
  have hmem_range : ∀ x : α, x ∉ A → x ∈ Set.range g := fun x hx ↦ by
    by_contra hnot
    exact hx (hcompl_sub hnot)
  let σFun : α → α := fun x ↦
    if hx : x ∈ A then f x else Classical.choose (hmem_range x hx)
  have hσFun_notA : ∀ x : α, (hx : x ∉ A) → g (σFun x) = x := fun x hx ↦ by
    simp only [σFun, hx, ↓reduceDIte]
    exact Classical.choose_spec (hmem_range x hx)
  have hσ_inj : Function.Injective σFun := by
    intro x₁ x₂ hEq
    by_cases h₁ : x₁ ∈ A <;> by_cases h₂ : x₂ ∈ A
    · simp only [σFun, h₁, h₂, ↓reduceDIte] at hEq
      exact hf_inj hEq
    · exfalso
      have hfx : f x₁ = σFun x₂ := by simpa only [σFun, h₁, ↓reduceDIte] using hEq
      have hgfx : g (f x₁) = x₂ := by rw [hfx, hσFun_notA x₂ h₂]
      exact h₂ (hgfx ▸ (hgf_mem x₁).mpr h₁)
    · exfalso
      have hfx : f x₂ = σFun x₁ := by simpa only [σFun, h₂, ↓reduceDIte] using hEq.symm
      have hgfx : g (f x₂) = x₁ := by rw [hfx, hσFun_notA x₁ h₁]
      exact h₁ (hgfx ▸ (hgf_mem x₂).mpr h₂)
    · rw [← hσFun_notA x₁ h₁, ← hσFun_notA x₂ h₂, hEq]
  have hσ_surj : Function.Surjective σFun := by
    intro y
    by_cases hgy : g y ∈ A
    · obtain ⟨k, u, hu, hku⟩ := Set.mem_iUnion.mp hgy
      cases k with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hku
        exact False.elim (hu ⟨y, hku.symm⟩)
      | succ k' =>
        rw [Function.iterate_succ_apply'] at hku
        let x : α := (g ∘ f)^[k'] u
        have hxA : x ∈ A := Set.mem_iUnion.mpr ⟨k', u, hu, rfl⟩
        have hfx : f x = y := hg_inj hku
        exact ⟨x, by simp only [σFun, hxA, ↓reduceDIte, hfx]⟩
    · refine ⟨g y, ?_⟩
      exact hg_inj (hσFun_notA (g y) hgy)
  refine ⟨Equiv.ofBijective σFun ⟨hσ_inj, hσ_surj⟩, fun x ↦ ?_⟩
  change R x (σFun x)
  by_cases hx : x ∈ A
  · simp only [σFun, hx, ↓reduceDIte]
    exact hfR x
  · have hgx : g (σFun x) = x := hσFun_notA x hx
    have hR := hgR (σFun x)
    rwa [hgx] at hR

/-! ### Private bump-to-Schwartz utilities -/

private noncomputable def bumpToSchwartz {d : ℕ} (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ (b x : ℂ))
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private lemma bumpToSchwartz_apply {d : ℕ} (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    bumpToSchwartz b x = (b x : ℂ) :=
  rfl

private lemma bumpToSchwartz_hasCompactSupport {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    HasCompactSupport (bumpToSchwartz b : EuclideanSpace ℝ (Fin d) → ℂ) :=
  b.hasCompactSupport.comp_left Complex.ofReal_zero

private noncomputable def clusterProfile {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - ∏ g ∈ J, (1 - b (y - g))

private lemma clusterProfile_le_one {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    clusterProfile b J y ≤ 1 := by
  have hprod_nonneg : 0 ≤ ∏ g ∈ J, (1 - b (y - g)) :=
    Finset.prod_nonneg fun g _ ↦ by linarith [b.le_one (x := y - g)]
  unfold clusterProfile
  linarith

private lemma clusterProfile_eq_one_of_exists_mem_closedBall {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {J : Finset (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)}
    (h : ∃ g ∈ J, ‖y - g‖ ≤ b.rIn) :
    clusterProfile b J y = 1 := by
  obtain ⟨g, hgJ, hle⟩ := h
  have hbg : b (y - g) = 1 := by
    apply b.one_of_mem_closedBall
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hprod : ∏ g' ∈ J, (1 - b (y - g')) = 0 :=
    Finset.prod_eq_zero hgJ (by rw [hbg, sub_self])
  unfold clusterProfile
  rw [hprod, sub_zero]

private lemma exists_mem_ball_of_clusterProfile_ne_zero {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {J : Finset (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)}
    (hne : clusterProfile b J y ≠ 0) :
    ∃ g ∈ J, ‖y - g‖ < b.rOut := by
  by_contra hall
  push Not at hall
  have hprod : ∏ g ∈ J, (1 - b (y - g)) = 1 := by
    refine Finset.prod_eq_one fun g hg ↦ ?_
    have hzero : b (y - g) = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hall g hg)
    rw [hzero, sub_zero]
  apply hne
  unfold clusterProfile
  rw [hprod, sub_self]

private lemma clusterProfile_contDiff {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ (⊤ : ℕ∞) (clusterProfile b J) := by
  unfold clusterProfile
  refine contDiff_const.sub (contDiff_prod fun g _ ↦ ?_)
  exact contDiff_const.sub (b.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma clusterProfile_hasCompactSupport {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) :
    HasCompactSupport (clusterProfile b J) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := ⋃ g ∈ J, Metric.closedBall g b.rOut
  have hK : IsCompact K := J.finite_toSet.isCompact_biUnion fun g _ ↦ isCompact_closedBall g b.rOut
  refine HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ ?_
  obtain ⟨g, hgJ, hlt⟩ := exists_mem_ball_of_clusterProfile_ne_zero b hy
  exact Set.mem_iUnion₂.mpr ⟨g, hgJ, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le⟩

private noncomputable def reflectedClusterSchwartz {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (clusterProfile b J (-y) : ℂ))
    (((clusterProfile_hasCompactSupport b J).comp_homeomorph (Homeomorph.neg _)).comp_left
      Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp ((clusterProfile_contDiff b J).comp contDiff_neg))

private lemma reflectedClusterSchwartz_apply {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    reflectedClusterSchwartz b J y = (clusterProfile b J (-y) : ℂ) :=
  rfl

private lemma reflectedClusterSchwartz_hasCompactSupport {d : ℕ}
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (J : Finset (EuclideanSpace ℝ (Fin d))) :
    HasCompactSupport (reflectedClusterSchwartz b J : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ((clusterProfile_hasCompactSupport b J).comp_homeomorph (Homeomorph.neg _)).comp_left
    Complex.ofReal_zero

/-! ### Uniformly discrete sets and Favorov's Lemma 3 -/

/-- Every uniformly discrete subset of `ℝ^d` is locally finite. -/
theorem isLocallyFiniteSet_of_isUniformlyDiscrete {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : Metric.IsUniformlyDiscrete Λ) :
    ProbabilityTheory.IsLocallyFiniteSet Λ := by
  classical
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isUniformlyDiscrete_iff.mp hΛ
  rw [isLocallyFiniteSet_iff_forall_ball_finite]
  intro x r
  have htb : TotallyBounded (Metric.closedBall x r) := (isCompact_closedBall x r).totallyBounded
  obtain ⟨C, hCfin, hCcov⟩ := Metric.totallyBounded_iff.mp htb (δ / 2) (half_pos hδ_pos)
  have hsub : Λ ∩ Metric.ball x r ⊆ ⋃ c ∈ C, Λ ∩ Metric.ball c (δ / 2) := by
    intro y ⟨hyΛ, hyB⟩
    have hyC := hCcov (Metric.ball_subset_closedBall hyB)
    simp only [Set.mem_iUnion] at hyC ⊢
    obtain ⟨c, hcC, hyc⟩ := hyC
    exact ⟨c, hcC, hyΛ, hyc⟩
  refine (hCfin.biUnion fun c _ ↦ ?_).subset hsub
  refine Set.Subsingleton.finite fun y₁ hy₁ y₂ hy₂ ↦ ?_
  by_contra hne
  have hsep : δ ≤ dist y₁ y₂ := hδ y₁ hy₁.1 y₂ hy₂.1 hne
  have h1 : dist y₁ c < δ / 2 := hy₁.2
  have h2 : dist y₂ c < δ / 2 := hy₂.2
  have htri : dist y₁ y₂ < δ := by
    calc dist y₁ y₂ ≤ dist y₁ c + dist c y₂ := dist_triangle y₁ c y₂
      _ = dist y₁ c + dist y₂ c := by rw [dist_comm c y₂]
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  linarith

/-- **Favorov's criterion (2019, Lemma 3)** under standard Lean axioms: if `a : ℝ^d → ℂ` has
uniformly discrete support `Λ = Function.support a`, satisfies `inf_{x ∈ Λ} ‖a x‖ > 0`, and its
convolution with every compactly supported Schwartz function `φ : 𝓢(ℝ^d, ℂ)` is Bohr almost
periodic, then `Λ` is an almost periodic discrete set. -/
theorem isAlmostPeriodicSet_of_uniformlyDiscrete_bohrAlmostPeriodic {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΛ_ud : Metric.IsUniformlyDiscrete (Function.support a))
    (hinf : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Function.support a, c ≤ ‖a x‖)
    (hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑' y : Function.support a, a y * φ (x - y))) :
    IsAlmostPeriodicSet (Function.support a) := by
  classical
  let Λ : Set (EuclideanSpace ℝ (Fin d)) := Function.support a
  refine ⟨isLocallyFiniteSet_of_isUniformlyDiscrete hΛ_ud, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isUniformlyDiscrete_iff.mp hΛ_ud
  obtain ⟨c, hc_pos, hc⟩ := hinf
  let η : ℝ := min (ε / 2) (δ / 4)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by positivity)
  have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
  have hη_le_δ : η ≤ δ / 4 := min_le_right _ _
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := η / 2
      rOut := η
      rIn_pos := half_pos hη_pos
      rIn_lt_rOut := half_lt_self hη_pos }
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := bumpToSchwartz b
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∑' y : Λ, a y * φ (x - y)
  have hf_bohr : Fourier.IsBohrAlmostPeriodic f := hbohr φ (bumpToSchwartz_hasCompactSupport b)
  have hφ_zero : ∀ z : EuclideanSpace ℝ (Fin d), η ≤ ‖z‖ → φ z = 0 := by
    intro z hz
    rw [bumpToSchwartz_apply]
    have hb0 : b z = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
    simp [hb0]
  have hφ_one : φ 0 = 1 := by
    rw [bumpToSchwartz_apply]
    have hb1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [hb1]
  have hf_at_mem : ∀ y : Λ, f y = a y := by
    intro y
    have hsingle : (∑' z : Λ, a z * φ ((y : EuclideanSpace ℝ (Fin d)) - z)) =
        a y * φ ((y : EuclideanSpace ℝ (Fin d)) - y) := by
      refine tsum_eq_single y fun z hz ↦ ?_
      have hne : (y : EuclideanSpace ℝ (Fin d)) ≠ z := fun h ↦ hz (Subtype.ext h).symm
      have hsep : δ ≤ ‖(y : EuclideanSpace ℝ (Fin d)) - z‖ := by
        rw [← dist_eq_norm]
        exact hδ y y.2 z z.2 hne
      have hge : η ≤ ‖(y : EuclideanSpace ℝ (Fin d)) - z‖ := le_trans (by linarith) hsep
      rw [hφ_zero _ hge, mul_zero]
    change (∑' z : Λ, a z * φ ((y : EuclideanSpace ℝ (Fin d)) - z)) = a y
    rw [hsingle, sub_self, hφ_one, mul_one]
  have hexists_of_ne_zero : ∀ x : EuclideanSpace ℝ (Fin d), f x ≠ 0 →
      ∃ y : Λ, ‖x - (y : EuclideanSpace ℝ (Fin d))‖ < η := by
    intro x hfx
    by_contra hall
    push Not at hall
    apply hfx
    change (∑' y : Λ, a y * φ (x - y)) = 0
    have hzero : ∀ y : Λ, a y * φ (x - y) = 0 := fun y ↦ by
      rw [hφ_zero _ (hall y), mul_zero]
    simp [hzero]
  have hmatch_of_ap : ∀ (τ : EuclideanSpace ℝ (Fin d)),
      (∀ x : EuclideanSpace ℝ (Fin d), ‖f (x + τ) - f x‖ < c / 2) →
      ∀ y : Λ, ∃! z : Λ,
        ‖(y : EuclideanSpace ℝ (Fin d)) + τ - (z : EuclideanSpace ℝ (Fin d))‖ < η := by
    intro τ hτ y
    have hne : f ((y : EuclideanSpace ℝ (Fin d)) + τ) ≠ 0 := by
      intro h0
      have hlt := hτ (y : EuclideanSpace ℝ (Fin d))
      rw [h0, zero_sub, norm_neg, hf_at_mem y] at hlt
      linarith [hc y y.2]
    obtain ⟨z, hz⟩ := hexists_of_ne_zero _ hne
    refine ⟨z, hz, fun z' hz' ↦ ?_⟩
    by_contra hne'
    have hsep : δ ≤ ‖(z : EuclideanSpace ℝ (Fin d)) - (z' : EuclideanSpace ℝ (Fin d))‖ := by
      rw [← dist_eq_norm]
      exact hδ z z.2 z' z'.2 (fun h ↦ hne' (Subtype.ext h).symm)
    have htri : ‖(z : EuclideanSpace ℝ (Fin d)) - (z' : EuclideanSpace ℝ (Fin d))‖ < 2 * η := by
      have hsplit : (z : EuclideanSpace ℝ (Fin d)) - (z' : EuclideanSpace ℝ (Fin d)) =
          ((y : EuclideanSpace ℝ (Fin d)) + τ - (z' : EuclideanSpace ℝ (Fin d))) -
          ((y : EuclideanSpace ℝ (Fin d)) + τ - (z : EuclideanSpace ℝ (Fin d))) := by abel
      rw [hsplit]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    linarith
  refine (hf_bohr.2 (c / 2) (half_pos hc_pos)).mono fun τ hτ ↦ ?_
  have hnegτ : ∀ x : EuclideanSpace ℝ (Fin d), ‖f (x + (-τ)) - f x‖ < c / 2 := fun x ↦ by
    have h := hτ (x - τ)
    rw [sub_add_cancel, norm_sub_rev] at h
    simpa only [sub_eq_add_neg] using h
  let σFun : Λ → Λ := fun y ↦ Classical.choose (hmatch_of_ap τ hτ y).exists
  have hσFun : ∀ y : Λ,
      ‖(y : EuclideanSpace ℝ (Fin d)) + τ - (σFun y : EuclideanSpace ℝ (Fin d))‖ < η :=
    fun y ↦ Classical.choose_spec (hmatch_of_ap τ hτ y).exists
  have hσ_inj : Function.Injective σFun := by
    intro y₁ y₂ hEq
    by_contra hne
    have hsep : δ ≤ ‖(y₁ : EuclideanSpace ℝ (Fin d)) - (y₂ : EuclideanSpace ℝ (Fin d))‖ := by
      rw [← dist_eq_norm]
      exact hδ y₁ y₁.2 y₂ y₂.2 (fun h ↦ hne (Subtype.ext h))
    have hsplit : (y₁ : EuclideanSpace ℝ (Fin d)) - (y₂ : EuclideanSpace ℝ (Fin d)) =
        ((y₁ : EuclideanSpace ℝ (Fin d)) + τ - (σFun y₁ : EuclideanSpace ℝ (Fin d))) -
        ((y₂ : EuclideanSpace ℝ (Fin d)) + τ - (σFun y₂ : EuclideanSpace ℝ (Fin d))) := by
      rw [hEq]; abel
    have htri : ‖(y₁ : EuclideanSpace ℝ (Fin d)) - (y₂ : EuclideanSpace ℝ (Fin d))‖ < 2 * η := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans_lt (by linarith [hσFun y₁, hσFun y₂])
    linarith
  have hσ_surj : Function.Surjective σFun := by
    intro z
    obtain ⟨y, hy⟩ := (hmatch_of_ap (-τ) hnegτ z).exists
    have hy' : ‖(y : EuclideanSpace ℝ (Fin d)) + τ - (z : EuclideanSpace ℝ (Fin d))‖ < η := by
      rw [← norm_neg]
      simpa only [neg_sub, show (z : EuclideanSpace ℝ (Fin d)) + -τ -
        (y : EuclideanSpace ℝ (Fin d)) = -((y : EuclideanSpace ℝ (Fin d)) + τ -
        (z : EuclideanSpace ℝ (Fin d))) by abel] using hy
    refine ⟨y, ?_⟩
    exact (hmatch_of_ap τ hτ y).unique (hσFun y) hy'
  refine ⟨Equiv.ofBijective σFun ⟨hσ_inj, hσ_surj⟩, fun y ↦ ?_⟩
  exact lt_of_lt_of_le (hσFun y) (by linarith)

/-! ### Private `2δ`-cluster decomposition lemmas -/

private lemma exists_boundary_edge_of_eqvGen {d : ℕ} {ι : Type*}
    (p : ι → EuclideanSpace ℝ (Fin d)) {δ : ℝ}
    {i₀ : ι} {T : Finset ι} (hi₀ : i₀ ∈ T)
    {z : ι} (hz : Relation.EqvGen (fun i j ↦ ‖p i - p j‖ < 2 * δ) i₀ z) (hzT : z ∉ T) :
    ∃ j : ι, Relation.EqvGen (fun i j ↦ ‖p i - p j‖ < 2 * δ) i₀ j ∧
      j ∉ T ∧ ∃ i ∈ T, ‖p i - p j‖ < 2 * δ := by
  let adj : ι → ι → Prop := fun i j ↦ ‖p i - p j‖ < 2 * δ
  let eqv : ι → ι → Prop := Relation.EqvGen adj
  have hsymm : ∀ a b, adj a b → adj b a := fun a b h ↦ by
    change ‖p b - p a‖ < 2 * δ
    rwa [norm_sub_rev]
  have hboth : ∀ a b : ι, eqv a b →
      ((eqv i₀ a → a ∈ T → b ∉ T → ∃ j : ι, eqv i₀ j ∧ j ∉ T ∧ ∃ i ∈ T, adj i j) ∧
       (eqv i₀ b → b ∈ T → a ∉ T → ∃ j : ι, eqv i₀ j ∧ j ∉ T ∧ ∃ i ∈ T, adj i j)) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      exact ⟨fun hx hxT hyT ↦
          ⟨y, Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ hxy), hyT, x, hxT, hxy⟩,
        fun hy hyT hxT ↦
          ⟨x, Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.rel _ _ (hsymm x y hxy)),
            hxT, y, hyT, hsymm x y hxy⟩⟩
    | refl x =>
      exact ⟨fun _ hxT hxnotT ↦ False.elim (hxnotT hxT),
        fun _ hxT hxnotT ↦ False.elim (hxnotT hxT)⟩
    | symm x y _ ih =>
      exact ⟨ih.2, ih.1⟩
    | trans x y z' hxy hyz ih1 ih2 =>
      refine ⟨fun hx hxT hz'T ↦ ?_, fun hz' hz'T hxT ↦ ?_⟩
      · by_cases hyT : y ∈ T
        · exact ih2.1 (Relation.EqvGen.trans _ _ _ hx hxy) hyT hz'T
        · exact ih1.1 hx hxT hyT
      · by_cases hyT : y ∈ T
        · exact ih1.2 (Relation.EqvGen.trans _ _ _ hz' (Relation.EqvGen.symm _ _ hyz)) hyT hxT
        · exact ih2.2 hz' hz'T hyT
  exact (hboth i₀ z hz).1 (Relation.EqvGen.refl i₀) hi₀ hzT

private lemma eqvGen_symm_rel_iff_list_chain {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ a b, r a b → r b a) {x y : α} :
    Relation.EqvGen r x y ↔
      ∃ L : List α, L ≠ [] ∧ L.head? = some x ∧ L.getLast? = some y ∧ L.IsChain r := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      refine ⟨[a, b], by simp, rfl, rfl, ?_⟩
      simp [hab]
    | refl a =>
      exact ⟨[a], by simp, rfl, rfl, by simp⟩
    | symm a b _ ih =>
      obtain ⟨L, hne, hhead, hlast, hchain⟩ := ih
      refine ⟨L.reverse, by simpa using hne, ?_, ?_, ?_⟩
      · simpa only [List.head?_reverse] using hlast
      · simpa only [List.getLast?_reverse] using hhead
      · exact List.isChain_reverse.mpr (hchain.imp fun u v huv ↦ hsymm u v huv)
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨L₁, hne1, hhead1, hlast1, hchain1⟩ := ih1
      obtain ⟨L₂, hne2, hhead2, hlast2, hchain2⟩ := ih2
      cases L₂ with
      | nil => exact False.elim (hne2 rfl)
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead2
        subst hhead2
        refine ⟨L₁ ++ tl, by simp [hne1], ?_, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hne1, hhead1]
        · cases tl with
          | nil =>
            simp only [List.append_nil]
            simpa only [List.getLast?_singleton] using hlast1.trans hlast2
          | cons hd' tl' =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simpa only [List.getLast?_cons_cons] using hlast2
        · refine List.IsChain.append hchain1 hchain2.tail fun u hu v hv ↦ ?_
          rw [hlast1, Option.mem_some_iff] at hu
          subst hu
          cases tl with
          | nil => simp at hv
          | cons hd' tl' =>
            simp only [List.head?_cons, Option.mem_some_iff] at hv
            subst hv
            exact (List.isChain_cons_cons.mp hchain2).1
  · rintro ⟨L, hne, hhead, hlast, hchain⟩
    induction L generalizing x with
    | nil => exact False.elim (hne rfl)
    | cons a tl ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact Relation.EqvGen.refl a
      | cons b tl' =>
        obtain ⟨hxb, hchain'⟩ := List.isChain_cons_cons.mp hchain
        have hlast' : (b :: tl').getLast? = some y := by
          simpa only [List.getLast?_cons_cons] using hlast
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hxb)
          (ih (List.cons_ne_nil b tl') rfl hlast' hchain')

private lemma dist_le_of_isChain_norm_lt {d : ℕ} {ι : Type*}
    (p : ι → EuclideanSpace ℝ (Fin d)) {r : ℝ}
    {L : List ι} {x y : ι} (hhead : L.head? = some x) (hlast : L.getLast? = some y)
    (hchain : L.IsChain (fun i j ↦ ‖p i - p j‖ < r)) :
    ‖p x - p y‖ ≤ ((L.length - 1 : ℕ) : ℝ) * r := by
  induction L generalizing x with
  | nil => simp at hhead
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons b tl' =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      have hlast' : (b :: tl').getLast? = some y := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hrec := ih rfl hlast' hchain'
      have htri : ‖p a - p y‖ ≤ ‖p a - p b‖ + ‖p b - p y‖ := by
        have := norm_add_le (p a - p b) (p b - p y)
        rwa [sub_add_sub_cancel] at this
      have hlen : ((a :: b :: tl').length - 1 : ℕ) = ((b :: tl').length - 1 : ℕ) + 1 := by
        simp
      rw [hlen]
      push_cast
      linarith

private lemma exists_nodup_chain_subset {α : Type*} {r : α → α → Prop}
    {L : List α} {x y : α} (hhead : L.head? = some x) (hlast : L.getLast? = some y)
    (hchain : L.IsChain r) :
    ∃ L' : List α, L'.Nodup ∧ L'.head? = some x ∧ L'.getLast? = some y ∧
      L'.IsChain r ∧ ∀ u ∈ L', u ∈ L := by
  classical
  induction hlen : L.length using Nat.strong_induction_on generalizing L x with
  | ind n ih =>
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hhead, hlast, hchain, fun _ hu ↦ hu⟩
    · cases L with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [List.nodup_cons] at hnd
        by_cases ha : a ∈ tl
        · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
          have hchain_sub : (a :: t).IsChain r := by
            have h1 : (a :: (s ++ a :: t)) = (a :: s) ++ (a :: t) := rfl
            rw [h1, List.isChain_append] at hchain
            exact hchain.2.1
          have hlast_sub : (a :: t).getLast? = some y := by
            have h1 : (a :: (s ++ a :: t)) = (a :: s) ++ (a :: t) := rfl
            rw [h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
            exact hlast
          have hlen_lt : (a :: t).length < n := by
            rw [← hlen]
            simp
          obtain ⟨L', hL'nd, hL'head, hL'last, hL'chain, hL'sub⟩ :=
            ih (a :: t).length hlen_lt rfl hlast_sub hchain_sub rfl
          refine ⟨L', hL'nd, hL'head, hL'last, hL'chain, fun u hu ↦ ?_⟩
          have hu' := hL'sub u hu
          simp only [List.mem_cons, List.mem_append] at hu' ⊢
          rcases hu' with rfl | hut
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr hut))
        · have htl_not_nd : ¬ tl.Nodup := fun h ↦ hnd ⟨ha, h⟩
          cases tl with
          | nil => exact False.elim (htl_not_nd List.nodup_nil)
          | cons b tl' =>
            obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
            have hlast' : (b :: tl').getLast? = some y := by
              simpa only [List.getLast?_cons_cons] using hlast
            have hlen_lt : (b :: tl').length < n := by
              rw [← hlen]; simp
            obtain ⟨L', hL'nd, hL'head, hL'last, hL'chain, hL'sub⟩ :=
              ih (b :: tl').length hlen_lt rfl hlast' hchain' rfl
            have haL' : a ∉ L' := fun ha' ↦ ha (hL'sub a ha')
            refine ⟨a :: L', List.nodup_cons.mpr ⟨haL', hL'nd⟩, rfl, ?_, ?_, fun u hu ↦ ?_⟩
            · cases L' with
              | nil => simp at hL'head
              | cons c cs =>
                simpa only [List.getLast?_cons_cons] using hL'last
            · cases L' with
              | nil => simp at hL'head
              | cons c cs =>
                simp only [List.head?_cons, Option.some.injEq] at hL'head
                subst hL'head
                exact List.isChain_cons_cons.mpr ⟨hab, hL'chain⟩
            · rcases List.mem_cons.mp hu with rfl | hu'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (hL'sub u hu')

private lemma exists_uniform_closedBall_card_bound {d : ℕ} {ι : Type*}
    (p : ι → EuclideanSpace ℝ (Fin d))
    (hloc : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {i : ι | p i ∈ Metric.ball x r}.Finite)
    (hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑' i : ι, φ (x - p i))) :
    ∃ M : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), {i : ι | p i ∈ Metric.closedBall x 1}.ncard ≤ M := by
  classical
  have hloc_closed : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      {i : ι | p i ∈ Metric.closedBall x r}.Finite := fun x r ↦
    (hloc x (r + 1)).subset fun i hi ↦ Metric.closedBall_subset_ball (by linarith) hi
  let b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  let φ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := bumpToSchwartz b₀
  obtain ⟨B, _, hB⟩ := (hbohr φ₀ (bumpToSchwartz_hasCompactSupport b₀)).exists_bound
  refine ⟨Nat.floor B + 1, fun x ↦ ?_⟩
  let S₂ : Finset ι := (hloc x 2).toFinset
  let S₁ : Finset ι := (hloc_closed x 1).toFinset
  have hS₁_sub : S₁ ⊆ S₂ := by
    intro i hi
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact Metric.closedBall_subset_ball one_lt_two hi
  have htsum : (∑' i : ι, φ₀ (x - p i)) = ∑ i ∈ S₂, (b₀ (x - p i) : ℂ) := by
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [bumpToSchwartz_apply]
    have hge : 2 ≤ ‖x - p i‖ := by
      by_contra hlt
      push Not at hlt
      apply hi
      rw [Set.Finite.mem_toFinset]
      change p i ∈ Metric.ball x 2
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hlt
    have hb0 : b₀ (x - p i) = 0 := b₀.zero_of_le_dist (by rw [dist_zero_right]; exact hge)
    simp [hb0]
  have hcard_le_sum : (S₁.card : ℝ) ≤ ∑ i ∈ S₂, b₀ (x - p i) := by
    calc (S₁.card : ℝ) = ∑ _i ∈ S₁, (1 : ℝ) := by simp
      _ = ∑ i ∈ S₁, b₀ (x - p i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Set.Finite.mem_toFinset] at hi
          symm
          apply b₀.one_of_mem_closedBall
          rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
          exact Metric.mem_closedBall.mp hi |> fun h ↦ by rwa [dist_eq_norm] at h
      _ ≤ ∑ i ∈ S₂, b₀ (x - p i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun i _ _ ↦ b₀.nonneg
  have hsum_le_B : ∑ i ∈ S₂, b₀ (x - p i) ≤ B := by
    have hre : (∑' i : ι, φ₀ (x - p i)).re = ∑ i ∈ S₂, b₀ (x - p i) := by
      rw [htsum, ← Complex.ofReal_sum, Complex.ofReal_re]
    calc ∑ i ∈ S₂, b₀ (x - p i) = (∑' i : ι, φ₀ (x - p i)).re := hre.symm
      _ ≤ ‖∑' i : ι, φ₀ (x - p i)‖ := Complex.re_le_norm _
      _ ≤ B := hB x
  rw [Set.ncard_eq_toFinset_card _ (hloc_closed x 1)]
  have hlt_M : (S₁.card : ℝ) < ((Nat.floor B + 1 : ℕ) : ℝ) := by
    have hB_lt : B < ((Nat.floor B + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one B
    linarith
  exact le_of_lt (by exact_mod_cast hlt_M)

private lemma cluster_finite_card_diam {d : ℕ} {ι : Type*}
    (p : ι → EuclideanSpace ℝ (Fin d))
    (hloc : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {i : ι | p i ∈ Metric.ball x r}.Finite)
    {M : ℕ} (hM_bound : ∀ x : EuclideanSpace ℝ (Fin d),
      {i : ι | p i ∈ Metric.closedBall x 1}.ncard ≤ M)
    {δ : ℝ} (hδ_pos : 0 < δ) (h2Mδ_lt_one : 2 * (M : ℝ) * δ < 1) :
    let eqv : ι → ι → Prop := Relation.EqvGen fun i j ↦ ‖p i - p j‖ < 2 * δ
    (∀ i₀ : ι, {j : ι | eqv i₀ j}.Finite ∧ {j : ι | eqv i₀ j}.ncard ≤ M) ∧
    (∀ i₀ i₁ i₂ : ι, eqv i₀ i₁ → eqv i₀ i₂ → ‖p i₁ - p i₂‖ < 2 * (M : ℝ) * δ) := by
  classical
  intro eqv
  have hloc_closed : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      {i : ι | p i ∈ Metric.closedBall x r}.Finite := fun x r ↦
    (hloc x (r + 1)).subset fun i hi ↦ Metric.closedBall_subset_ball (by linarith) hi
  have hadj_symm : ∀ i j : ι, ‖p i - p j‖ < 2 * δ → ‖p j - p i‖ < 2 * δ := fun i j h ↦ by
    rwa [norm_sub_rev]
  have hfin_card : ∀ i₀ : ι, {j : ι | eqv i₀ j}.Finite ∧ {j : ι | eqv i₀ j}.ncard ≤ M := by
    intro i₀
    have hcard_le : ∀ T : Finset ι, (T : Set ι) ⊆ {j : ι | eqv i₀ j} → T.card ≤ M := by
      intro T hTC
      by_contra hgt
      have hge : M + 1 ≤ T.card := Nat.lt_of_not_ge hgt
      have hbfs : ∀ k : ℕ, 1 ≤ k → k ≤ M + 1 →
          ∃ U : Finset ι, (U : Set ι) ⊆ {j : ι | eqv i₀ j} ∧ i₀ ∈ U ∧ U.card = k ∧
            ∀ j ∈ U, ‖p j - p i₀‖ ≤ 2 * ((k : ℝ) - 1) * δ := by
        intro k hk hkle
        induction k with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero =>
            refine ⟨{i₀}, fun j hj ↦ ?_, Finset.mem_singleton_self i₀,
              Finset.card_singleton i₀, fun j hj ↦ ?_⟩
            · rw [Finset.mem_coe, Finset.mem_singleton] at hj
              rw [hj]
              exact Relation.EqvGen.refl i₀
            · rw [Finset.mem_singleton] at hj
              rw [hj]
              simp
          | succ m' =>
            obtain ⟨U, hUC, hi₀U, hUcard, hUdist⟩ := ih (Nat.succ_pos m') (by omega)
            have hex : ∃ z ∈ T, z ∉ U := by
              by_contra hall
              push Not at hall
              have := Finset.card_le_card (show T ⊆ U from fun z hz ↦ hall z hz)
              omega
            obtain ⟨z, hzT, hzU⟩ := hex
            obtain ⟨j, hjC, hjU, i, hiU, hij⟩ :=
              exists_boundary_edge_of_eqvGen p hi₀U (hTC hzT) hzU
            refine ⟨insert j U, ?_, Finset.mem_insert_of_mem hi₀U, ?_, fun u hu ↦ ?_⟩
            · intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huU
              · exact hjC
              · exact hUC huU
            · rw [Finset.card_insert_of_notMem hjU, hUcard]
            · rcases Finset.mem_insert.mp hu with rfl | huU
              · have htri : ‖p u - p i₀‖ ≤ ‖p u - p i‖ + ‖p i - p i₀‖ := by
                  have := norm_add_le (p u - p i) (p i - p i₀)
                  rwa [sub_add_sub_cancel] at this
                have hji : ‖p u - p i‖ < 2 * δ := by rwa [norm_sub_rev]
                have hi0 : ‖p i - p i₀‖ ≤ 2 * (((m' + 1 : ℕ) : ℝ) - 1) * δ := hUdist i hiU
                have hcast : (((m' + 1 + 1 : ℕ) : ℝ) - 1) = (((m' + 1 : ℕ) : ℝ) - 1) + 1 := by
                  push_cast; ring
                rw [hcast]
                linarith
              · have hu0 : ‖p u - p i₀‖ ≤ 2 * (((m' + 1 : ℕ) : ℝ) - 1) * δ := hUdist u huU
                have hcast : (((m' + 1 : ℕ) : ℝ) - 1) ≤ (((m' + 1 + 1 : ℕ) : ℝ) - 1) := by
                  push_cast; linarith
                nlinarith
      obtain ⟨U, _, _, hUcard, hUdist⟩ := hbfs (M + 1) (Nat.succ_pos M) le_rfl
      have hU_sub : (U : Set ι) ⊆ {j : ι | p j ∈ Metric.closedBall (p i₀) 1} := by
        intro j hj
        change p j ∈ Metric.closedBall (p i₀) 1
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hj' := hUdist j hj
        have hcast : (((M + 1 : ℕ) : ℝ) - 1) = (M : ℝ) := by push_cast; ring
        rw [hcast] at hj'
        exact hj'.trans h2Mδ_lt_one.le
      have hUle : U.card ≤ {j : ι | p j ∈ Metric.closedBall (p i₀) 1}.ncard := by
        rw [← Set.ncard_coe_finset U]
        exact Set.ncard_le_ncard hU_sub (hloc_closed (p i₀) 1)
      have hbound := hM_bound (p i₀)
      omega
    have hfin : {j : ι | eqv i₀ j}.Finite := by
      by_contra hinf
      obtain ⟨T, hTC, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
      have := hcard_le T hTC
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact hcard_le hfin.toFinset (by simp)
  refine ⟨hfin_card, fun i₀ i₁ i₂ hi₁ hi₂ ↦ ?_⟩
  have heqv12 : eqv i₁ i₂ := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi₁) hi₂
  obtain ⟨L, _, hhead, hlast, hchain⟩ := (eqvGen_symm_rel_iff_list_chain hadj_symm).mp heqv12
  obtain ⟨L', hnd, hhead', hlast', hchain', _⟩ := exists_nodup_chain_subset hhead hlast hchain
  have hL'_sub : ∀ u ∈ L', eqv i₀ u := by
    intro u hu
    have hreach : eqv i₁ u := by
      obtain ⟨s, t, hEq⟩ := List.append_of_mem hu
      have hprefix_chain : (s ++ [u]).IsChain (fun i j ↦ ‖p i - p j‖ < 2 * δ) := by
        have hsplit : L' = s ++ u :: t := hEq
        rw [hsplit] at hchain'
        exact (List.isChain_append.mp (by simpa [List.append_assoc] using hchain')).1
      have hprefix_head : (s ++ [u]).head? = some i₁ := by
        cases s with
        | nil =>
          simp only [List.nil_append, List.head?_cons] at hEq hhead' ⊢
          rw [hEq] at hhead'
          simpa only [List.head?_cons] using hhead'
        | cons hd tl =>
          rw [hEq] at hhead'
          simpa only [List.cons_append, List.head?_cons] using hhead'
      exact (eqvGen_symm_rel_iff_list_chain hadj_symm).mpr
        ⟨s ++ [u], by simp, hprefix_head, by simp, hprefix_chain⟩
    exact Relation.EqvGen.trans _ _ _ hi₁ hreach
  have hL'_card : L'.length ≤ M := by
    have hfin := (hfin_card i₀).1
    have hle := (hfin_card i₀).2
    rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (fun u hu ↦ ?_) hfin).trans hle
    exact hL'_sub u (List.mem_toFinset.mp (Finset.mem_coe.mp hu))
  have hL'_pos : 1 ≤ L'.length := by
    cases L' with
    | nil => simp at hhead'
    | cons _ _ => simp
  have hdist := dist_le_of_isChain_norm_lt p hhead' hlast' hchain'
  have hlen_lt : ((L'.length - 1 : ℕ) : ℝ) < (M : ℝ) := by
    exact_mod_cast (by omega : L'.length - 1 < M)
  calc ‖p i₁ - p i₂‖ ≤ ((L'.length - 1 : ℕ) : ℝ) * (2 * δ) := hdist
    _ < (M : ℝ) * (2 * δ) := mul_lt_mul_of_pos_right hlen_lt (by positivity)
    _ = 2 * (M : ℝ) * δ := by ring

private lemma exists_shift_embedding_of_cluster_ap {d : ℕ} {ι : Type*}
    (p : ι → EuclideanSpace ℝ (Fin d))
    (hloc : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {i : ι | p i ∈ Metric.ball x r}.Finite)
    {M : ℕ} {δ ε : ℝ} (hδ_pos : 0 < δ) (h2Mδ_eps : 3 * δ / 4 + 2 * (M : ℝ) * δ < ε)
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF_cover : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 2 * (M : ℝ) * δ →
      ∃ g ∈ F, ‖v - g‖ < δ / 8)
    (b₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hb₁_in : b₁.rIn = δ / 4) (hb₁_out : b₁.rOut = δ / 2)
    (hcluster_fin : ∀ i₀ : ι,
      {j : ι | Relation.EqvGen (fun i j ↦ ‖p i - p j‖ < 2 * δ) i₀ j}.Finite)
    (hcluster_diam : ∀ i₀ i₁ i₂ : ι,
      Relation.EqvGen (fun i j ↦ ‖p i - p j‖ < 2 * δ) i₀ i₁ →
      Relation.EqvGen (fun i j ↦ ‖p i - p j‖ < 2 * δ) i₀ i₂ →
      ‖p i₁ - p i₂‖ < 2 * (M : ℝ) * δ)
    {τ' : EuclideanSpace ℝ (Fin d)}
    (hτ' : ∀ J ∈ F.powerset, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖(∑' i : ι, reflectedClusterSchwartz b₁ J (x + τ' - p i)) -
        (∑' i : ι, reflectedClusterSchwartz b₁ J (x - p i))‖ < 1 / 2) :
    ∃ f : ι → ι, Function.Injective f ∧ ∀ i : ι, ‖p (f i) - (p i + τ')‖ < ε := by
  classical
  let adj : ι → ι → Prop := fun i j ↦ ‖p i - p j‖ < 2 * δ
  let eqv : ι → ι → Prop := Relation.EqvGen adj
  let cluster : ι → Set ι := fun i₀ ↦ {j : ι | eqv i₀ j}
  have hcluster_sep : ∀ i₀ : ι, ∀ i₁ ∈ cluster i₀, ∀ j ∉ cluster i₀,
      2 * δ ≤ ‖p i₁ - p j‖ := by
    intro i₀ i₁ hi₁ j hj
    by_contra hlt
    push Not at hlt
    exact hj (Relation.EqvGen.trans _ _ _ hi₁ (Relation.EqvGen.rel _ _ hlt))
  let hMap : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun J x ↦ ∑' i : ι, reflectedClusterSchwartz b₁ J (x - p i)
  let s : Setoid ι := ⟨eqv, Relation.EqvGen.is_equivalence adj⟩
  let Q := Quotient s
  let rep : Q → ι := Quotient.out
  let Cq : Q → Set ι := fun q ↦ cluster (rep q)
  let xq : Q → EuclideanSpace ℝ (Fin d) := fun q ↦ p (rep q)
  let Jq : Q → Finset (EuclideanSpace ℝ (Fin d)) := fun q ↦
    F.filter fun g ↦ ∃ i ∈ Cq q, ‖(p i - xq q) - g‖ ≤ δ / 4
  let Wq : Q → Set ι := fun q ↦
    {k : ι | ∃ i ∈ Cq q, ‖p k - (p i + τ')‖ < 3 * δ / 4}
  have hJq_mem : ∀ q : Q, Jq q ∈ F.powerset := fun q ↦
    Finset.mem_powerset.mpr (Finset.filter_subset _ F)
  have hCq_eval : ∀ q : Q, hMap (Jq q) (xq q) = ((Cq q).ncard : ℂ) := by
    intro q
    have hfinC : (Cq q).Finite := hcluster_fin (rep q)
    have htsum : hMap (Jq q) (xq q) =
        ∑ i ∈ hfinC.toFinset, reflectedClusterSchwartz b₁ (Jq q) (xq q - p i) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hkC : k ∉ Cq q := fun hmem ↦ hk (hfinC.mem_toFinset.mpr hmem)
      rw [reflectedClusterSchwartz_apply, neg_sub]
      have hzero : clusterProfile b₁ (Jq q) (p k - xq q) = 0 := by
        by_contra hne
        obtain ⟨g, hgJ, hlt⟩ := exists_mem_ball_of_clusterProfile_ne_zero b₁ hne
        rw [hb₁_out] at hlt
        obtain ⟨_, i, hiC, hig⟩ := Finset.mem_filter.mp hgJ
        have hsep : 2 * δ ≤ ‖p i - p k‖ := hcluster_sep (rep q) i hiC k hkC
        have hsplit : p i - p k = ((p i - xq q) - g) - ((p k - xq q) - g) := by abel
        have htri : ‖p i - p k‖ < δ / 4 + δ / 2 := by
          rw [hsplit]
          exact (norm_sub_le _ _).trans_lt (add_lt_add_of_le_of_lt hig hlt)
        linarith
      simp [hzero]
    rw [htsum, Set.ncard_eq_toFinset_card _ hfinC]
    have hsum1 : ∑ i ∈ hfinC.toFinset, reflectedClusterSchwartz b₁ (Jq q) (xq q - p i) =
        ∑ _i ∈ hfinC.toFinset, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiC : i ∈ Cq q := hfinC.mem_toFinset.mp hi
      rw [reflectedClusterSchwartz_apply, neg_sub]
      have hnorm_le : ‖p i - xq q‖ ≤ 2 * (M : ℝ) * δ :=
        (hcluster_diam (rep q) i (rep q) hiC (Relation.EqvGen.refl _)).le
      obtain ⟨g, hgF, hgv⟩ := hF_cover (p i - xq q) hnorm_le
      have hgJ : g ∈ Jq q := Finset.mem_filter.mpr ⟨hgF, i, hiC, by linarith⟩
      have hone : clusterProfile b₁ (Jq q) (p i - xq q) = 1 :=
        clusterProfile_eq_one_of_exists_mem_closedBall b₁ ⟨g, hgJ, by rw [hb₁_in]; linarith⟩
      simp [hone]
    rw [hsum1]
    simp
  have hWq_fin : ∀ q : Q, (Wq q).Finite := by
    intro q
    have hsub : Wq q ⊆ ⋃ i ∈ Cq q, {k : ι | p k ∈ Metric.ball (p i + τ') (3 * δ / 4)} := by
      intro k ⟨i, hiC, hik⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hiC,
        by rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]; exact hik⟩
    exact ((hcluster_fin (rep q)).biUnion fun i _ ↦ hloc (p i + τ') (3 * δ / 4)).subset hsub
  have hWq_eval_le : ∀ q : Q, (hMap (Jq q) (xq q + τ')).re ≤ ((Wq q).ncard : ℝ) := by
    intro q
    have hfinW : (Wq q).Finite := hWq_fin q
    have htsum : hMap (Jq q) (xq q + τ') =
        ∑ k ∈ hfinW.toFinset, reflectedClusterSchwartz b₁ (Jq q) (xq q + τ' - p k) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hkW : k ∉ Wq q := fun hmem ↦ hk (hfinW.mem_toFinset.mpr hmem)
      rw [reflectedClusterSchwartz_apply, neg_sub]
      have hzero : clusterProfile b₁ (Jq q) (p k - (xq q + τ')) = 0 := by
        by_contra hne
        obtain ⟨g, hgJ, hlt⟩ := exists_mem_ball_of_clusterProfile_ne_zero b₁ hne
        rw [hb₁_out] at hlt
        obtain ⟨_, i, hiC, hig⟩ := Finset.mem_filter.mp hgJ
        apply hkW
        refine ⟨i, hiC, ?_⟩
        have hsplit : p k - (p i + τ') = ((p k - (xq q + τ')) - g) - ((p i - xq q) - g) := by
          abel
        rw [hsplit]
        have htri : ‖((p k - (xq q + τ')) - g) - ((p i - xq q) - g)‖ < δ / 2 + δ / 4 :=
          (norm_sub_le _ _).trans_lt (add_lt_add_of_lt_of_le hlt hig)
        linarith
      simp [hzero]
    rw [htsum, Set.ncard_eq_toFinset_card _ hfinW]
    have hre : (∑ k ∈ hfinW.toFinset, reflectedClusterSchwartz b₁ (Jq q) (xq q + τ' - p k)).re =
        ∑ k ∈ hfinW.toFinset, clusterProfile b₁ (Jq q) (p k - (xq q + τ')) := by
      simp only [reflectedClusterSchwartz_apply, neg_sub, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hre]
    calc ∑ k ∈ hfinW.toFinset, clusterProfile b₁ (Jq q) (p k - (xq q + τ'))
        ≤ ∑ _k ∈ hfinW.toFinset, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ clusterProfile_le_one b₁ (Jq q) _
      _ = (hfinW.toFinset.card : ℝ) := by simp
  have hcard_Cq_le_Wq : ∀ q : Q, (Cq q).ncard ≤ (Wq q).ncard := by
    intro q
    have hdiff : ‖hMap (Jq q) (xq q + τ') - hMap (Jq q) (xq q)‖ < 1 / 2 :=
      hτ' (Jq q) (hJq_mem q) (xq q)
    have hre_diff : |(hMap (Jq q) (xq q + τ')).re - ((Cq q).ncard : ℝ)| < 1 / 2 := by
      have h1 : (hMap (Jq q) (xq q + τ') - hMap (Jq q) (xq q)).re =
          (hMap (Jq q) (xq q + τ')).re - ((Cq q).ncard : ℝ) := by
        rw [Complex.sub_re, hCq_eval q, Complex.natCast_re]
      rw [← h1]
      exact (Complex.abs_re_le_norm _).trans_lt hdiff
    have hlo : ((Cq q).ncard : ℝ) - 1 / 2 < (hMap (Jq q) (xq q + τ')).re := by
      linarith [(abs_lt.mp hre_diff).1]
    have hlt : ((Cq q).ncard : ℝ) < ((Wq q).ncard : ℝ) + 1 := by
      linarith [hWq_eval_le q]
    have hnat : (Cq q).ncard < (Wq q).ncard + 1 := by exact_mod_cast hlt
    omega
  have hWq_disj : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → Disjoint (Wq q₁) (Wq q₂) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨i₁, hi₁, hdist₁⟩ := hk₁
    obtain ⟨i₂, hi₂, hdist₂⟩ := hk₂
    have hi₂_not : i₂ ∉ Cq q₁ := by
      intro hi₂C₁
      apply hne
      have heqv12 : eqv (rep q₁) (rep q₂) :=
        Relation.EqvGen.trans _ _ _ hi₂C₁ (Relation.EqvGen.symm _ _ hi₂)
      calc q₁ = Quotient.mk s (rep q₁) := (Quotient.out_eq q₁).symm
        _ = Quotient.mk s (rep q₂) := Quotient.sound heqv12
        _ = q₂ := Quotient.out_eq q₂
    have hsep : 2 * δ ≤ ‖p i₁ - p i₂‖ := hcluster_sep (rep q₁) i₁ hi₁ i₂ hi₂_not
    have hsplit : p i₁ - p i₂ = (p k - (p i₂ + τ')) - (p k - (p i₁ + τ')) := by abel
    have htri : ‖p i₁ - p i₂‖ < 3 * δ / 4 + 3 * δ / 4 := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans_lt (add_lt_add hdist₂ hdist₁)
    linarith
  have hex_emb : ∀ q : Q, Nonempty (Cq q ↪ Wq q) := by
    intro q
    let hfinC := hcluster_fin (rep q)
    let hfinW := hWq_fin q
    let eC : Cq q ≃ hfinC.toFinset :=
      { toFun := fun x ↦ ⟨x.1, hfinC.mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, hfinC.mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eW : hfinW.toFinset ≃ Wq q :=
      { toFun := fun x ↦ ⟨x.1, hfinW.mem_toFinset.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, hfinW.mem_toFinset.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hle : Fintype.card hfinC.toFinset ≤ Fintype.card hfinW.toFinset := by
      rw [Fintype.card_coe, Fintype.card_coe,
        ← Set.ncard_eq_toFinset_card _ hfinC, ← Set.ncard_eq_toFinset_card _ hfinW]
      exact hcard_Cq_le_Wq q
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨(eC.toEmbedding.trans g).trans eW.toEmbedding⟩
  let emb : ∀ q : Q, Cq q ↪ Wq q := fun q ↦ Classical.choice (hex_emb q)
  have hmem_Cq : ∀ i : ι, i ∈ Cq (Quotient.mk s i) := fun i ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk s i))
  let f : ι → ι := fun i ↦ (emb (Quotient.mk s i) ⟨i, hmem_Cq i⟩ : ι)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    have hf1W : f i₁ ∈ Wq (Quotient.mk s i₁) := (emb (Quotient.mk s i₁) ⟨i₁, hmem_Cq i₁⟩).2
    have hf2W : f i₂ ∈ Wq (Quotient.mk s i₂) := (emb (Quotient.mk s i₂) ⟨i₂, hmem_Cq i₂⟩).2
    have hqEq : Quotient.mk s i₁ = Quotient.mk s i₂ := by
      by_contra hqne
      exact Set.disjoint_left.mp (hWq_disj _ _ hqne) hf1W (hEq ▸ hf2W)
    have haux : ∀ (q₁ q₂ : Q) (h : q₁ = q₂) (x₁ : Cq q₁) (x₂ : Cq q₂),
        (emb q₁ x₁ : ι) = (emb q₂ x₂ : ι) → (x₁ : ι) = (x₂ : ι) := by
      rintro q₁ _ rfl x₁ x₂ hval
      exact congrArg Subtype.val ((emb q₁).injective (Subtype.ext hval))
    exact haux (Quotient.mk s i₁) (Quotient.mk s i₂) hqEq ⟨i₁, hmem_Cq i₁⟩ ⟨i₂, hmem_Cq i₂⟩ hEq
  have hf_dist : ∀ i : ι, ‖p (f i) - (p i + τ')‖ < ε := by
    intro i
    let q : Q := Quotient.mk s i
    have hfiW : f i ∈ Wq q := (emb q ⟨i, hmem_Cq i⟩).2
    obtain ⟨j, hjC, hdist⟩ := hfiW
    have hji : ‖p j - p i‖ < 2 * (M : ℝ) * δ := hcluster_diam (rep q) j i hjC (hmem_Cq i)
    have hsplit : p (f i) - (p i + τ') = (p (f i) - (p j + τ')) + (p j - p i) := by abel
    rw [hsplit]
    calc ‖(p (f i) - (p j + τ')) + (p j - p i)‖
        ≤ ‖p (f i) - (p j + τ')‖ + ‖p j - p i‖ := norm_add_le _ _
      _ < 3 * δ / 4 + 2 * (M : ℝ) * δ := add_lt_add hdist hji
      _ < ε := h2Mδ_eps
  exact ⟨f, hf_inj, hf_dist⟩

/-! ### Favorov–Kolbasina multi-cluster theorem -/

/-- **Favorov–Kolbasina multi-cluster theorem** under standard Lean axioms: let `p : ι → ℝ^d` be
a locally finite indexed family of points in `ℝ^d` (possibly with repetitions/multiplicities). If
the convolution `x ↦ ∑' i : ι, φ (x - p i)` is Bohr almost periodic for every compactly supported
Schwartz function `φ : 𝓢(ℝ^d, ℂ)`, then for every `ε > 0` the set of `ε`-almost periods
`{τ | ∃ σ : ι ≃ ι, ∀ i, ‖p i + τ - p (σ i)‖ < ε}` is relatively dense in `ℝ^d`. -/
theorem isRelativelyDense_almostPeriods_of_bohrAlmostPeriodic_schwartz_sum
    {d : ℕ} {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin d))
    (hloc : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), {i : ι | p i ∈ Metric.ball x r}.Finite)
    (hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑' i : ι, φ (x - p i))) :
    ∀ ε > 0, Fourier.IsRelativelyDense
      {τ : EuclideanSpace ℝ (Fin d) | ∃ σ : ι ≃ ι, ∀ i : ι, ‖p i + τ - p (σ i)‖ < ε} := by
  classical
  obtain ⟨M, hM_bound⟩ := exists_uniform_closedBall_card_bound p hloc hbohr
  intro ε hε
  let δ : ℝ := min (ε / (4 * (M : ℝ) + 4)) (1 / (4 * (M : ℝ) + 4))
  have hdenom_pos : 0 < 4 * (M : ℝ) + 4 := by positivity
  have hδ_pos : 0 < δ := lt_min (div_pos hε hdenom_pos) (div_pos zero_lt_one hdenom_pos)
  have h2Mδ_lt_one : 2 * (M : ℝ) * δ < 1 := by
    have h1 : δ * (4 * (M : ℝ) + 4) ≤ 1 := (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
    nlinarith
  have h2Mδ_eps : 3 * δ / 4 + 2 * (M : ℝ) * δ < ε := by
    have h1 : δ * (4 * (M : ℝ) + 4) ≤ ε := (le_div_iff₀ hdenom_pos).mp (min_le_left _ _)
    nlinarith
  obtain ⟨hcluster_fin_card, hcluster_diam⟩ :=
    cluster_finite_card_diam p hloc hM_bound hδ_pos h2Mδ_lt_one
  have hKtb : TotallyBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * (M : ℝ) * δ)) :=
    (isCompact_closedBall _ _).totallyBounded
  obtain ⟨Fset, hFfin, hFcov⟩ := Metric.totallyBounded_iff.mp hKtb (δ / 8) (by positivity)
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hFfin.toFinset
  have hF_cover : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 2 * (M : ℝ) * δ →
      ∃ g ∈ F, ‖v - g‖ < δ / 8 := by
    intro v hv
    have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * (M : ℝ) * δ) := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hmem := hFcov hv_mem
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hmem
    obtain ⟨g, hgF, hgv⟩ := hmem
    exact ⟨g, hFfin.mem_toFinset.mpr hgF, hgv⟩
  let b₁ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let hMap : Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun J x ↦ ∑' i : ι, reflectedClusterSchwartz b₁ J (x - p i)
  have hhMap_bohr : ∀ J ∈ F.powerset, Fourier.IsBohrAlmostPeriodic (hMap J) := fun J _ ↦
    hbohr (reflectedClusterSchwartz b₁ J) (reflectedClusterSchwartz_hasCompactSupport b₁ J)
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    {τ : EuclideanSpace ℝ (Fin d) | ∀ J ∈ F.powerset, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖hMap J (x + τ) - hMap J x‖ < 1 / 2}
  have hT_rd : Fourier.IsRelativelyDense T :=
    Fourier.isRelativelyDense_finset_almostPeriods F.powerset hhMap_bohr (by norm_num)
  refine hT_rd.mono fun τ hτ ↦ ?_
  have hnegτ : -τ ∈ T := by
    intro J hJ x
    have h := hτ J hJ (x - τ)
    rw [sub_add_cancel, norm_sub_rev] at h
    simpa only [sub_eq_add_neg] using h
  obtain ⟨f, hf_inj, hf_dist⟩ := exists_shift_embedding_of_cluster_ap p hloc hδ_pos h2Mδ_eps
    hF_cover b₁ rfl rfl (fun i₀ ↦ (hcluster_fin_card i₀).1) hcluster_diam hτ
  obtain ⟨g, hg_inj, hg_dist⟩ := exists_shift_embedding_of_cluster_ap p hloc hδ_pos h2Mδ_eps
    hF_cover b₁ rfl rfl (fun i₀ ↦ (hcluster_fin_card i₀).1) hcluster_diam hnegτ
  refine exists_equiv_of_rel_embeddings (R := fun i k ↦ ‖p i + τ - p k‖ < ε) hf_inj hg_inj
    (fun i ↦ ?_) (fun k ↦ ?_)
  · rw [norm_sub_rev]
    exact hf_dist i
  · have hk := hg_dist k
    have hsplit : p (g k) + τ - p k = p (g k) - (p k + -τ) := by abel
    rwa [hsplit]

/-! ### Immediate corollaries for discrete sets and multisets -/

/-- **Favorov–Kolbasina theorem for discrete sets**: if `Λ ⊆ ℝ^d` is locally finite and
`x ↦ ∑' y : Λ, φ (x - y)` is Bohr almost periodic for every compactly supported Schwartz function
`φ : 𝓢(ℝ^d, ℂ)`, then `Λ` is an almost periodic discrete set. -/
theorem isAlmostPeriodicSet_of_bohrAlmostPeriodic_schwartz_sum {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : ProbabilityTheory.IsLocallyFiniteSet Λ)
    (hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑' y : Λ, φ (x - (y : EuclideanSpace ℝ (Fin d))))) :
    IsAlmostPeriodicSet Λ := by
  refine ⟨hΛ, isRelativelyDense_almostPeriods_of_bohrAlmostPeriodic_schwartz_sum
    (Subtype.val : Λ → EuclideanSpace ℝ (Fin d)) (fun x r ↦ ?_) hbohr⟩
  exact ((inter_ball_finite_of_isLocallyFiniteSet hΛ x r).preimage
    Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.2, hy⟩

/-- **Favorov–Kolbasina theorem for discrete multisets**: if `a : ℕ → ℝ^d` is a discrete multiset
and `x ↦ ∑' n : ℕ, φ (x - a n)` is Bohr almost periodic for every compactly supported Schwartz
function `φ : 𝓢(ℝ^d, ℂ)`, then `a` is an almost periodic discrete multiset. -/
theorem isAlmostPeriodicMultiset_of_bohrAlmostPeriodic_schwartz_sum {d : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin d)} (ha : IsDiscreteMultiset a)
    (hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑' n : ℕ, φ (x - a n))) :
    IsAlmostPeriodicMultiset a :=
  ⟨ha, isRelativelyDense_almostPeriods_of_bohrAlmostPeriodic_schwartz_sum a ha hbohr⟩

/-- **Positive-integer multiplicity enumeration theorem**: let `d ≥ 1` and let `m : ℝ^d → ℕ` have
nonempty locally finite support `Λ = Function.support m`. If the weighted convolution
`x ↦ ∑' y : Λ, (m y : ℂ) * φ (x - y)` is Bohr almost periodic for every compactly supported
Schwartz function `φ : 𝓢(ℝ^d, ℂ)`, then there exists a sequence `a : ℕ → ℝ^d` such that `a` is an
almost periodic discrete multiset and for every bounded set `S ⊆ ℝ^d`,
`multisetCard a S = ∑ y ∈ (hloc hS).toFinset, m y`. -/
theorem exists_enum_isAlmostPeriodicMultiset_of_posInt {d : ℕ} [NeZero d]
    {m : EuclideanSpace ℝ (Fin d) → ℕ}
    (hloc : ProbabilityTheory.IsLocallyFiniteSet (Function.support m))
    (hne : (Function.support m).Nonempty)
    (hbohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑' y : Function.support m, (m y : ℂ) * φ (x - y))) :
    ∃ a : ℕ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicMultiset a ∧
      ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : Bornology.IsBounded S),
        multisetCard a S =
          ∑ y ∈ (ProbabilityTheory.isLocallyFiniteSet_iff.mp hloc hS).toFinset, m y := by
  classical
  let Λ : Set (EuclideanSpace ℝ (Fin d)) := Function.support m
  let ι := Σ y : Λ, Fin (m y)
  let p : ι → EuclideanSpace ℝ (Fin d) := fun q ↦ (q.1 : EuclideanSpace ℝ (Fin d))
  have hp_loc : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      {q : ι | p q ∈ Metric.ball x r}.Finite := by
    intro x r
    have hfinSub : {y : Λ | (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x r}.Finite :=
      ((inter_ball_finite_of_isLocallyFiniteSet hloc x r).preimage
        Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.2, hy⟩
    let S : Finset ι := hfinSub.toFinset.sigma fun y ↦ Finset.univ
    refine S.finite_toSet.subset fun q hq ↦ ?_
    change q ∈ hfinSub.toFinset.sigma fun y ↦ Finset.univ
    rw [Finset.mem_sigma]
    exact ⟨hfinSub.mem_toFinset.mpr hq, Finset.mem_univ _⟩
  have hp_tsum : ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (hφ : HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ))
      (x : EuclideanSpace ℝ (Fin d)),
      (∑' q : ι, φ (x - p q)) =
        ∑' y : Λ, (m y : ℂ) * φ (x - (y : EuclideanSpace ℝ (Fin d))) := by
    intro φ hφ x
    obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    have hsupp_ball : ∀ z : EuclideanSpace ℝ (Fin d), φ z ≠ 0 → ‖z‖ < R := fun z hz ↦ by
      have hzK : z ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) := subset_tsupport _ hz
      simpa only [Metric.mem_ball, dist_zero_right] using hR hzK
    have hfinΛ : {y : Λ | (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x R}.Finite :=
      ((inter_ball_finite_of_isLocallyFiniteSet hloc x R).preimage
        Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.2, hy⟩
    let FΛ : Finset Λ := hfinΛ.toFinset
    let Fι : Finset ι := FΛ.sigma fun y ↦ Finset.univ
    have hleft : (∑' q : ι, φ (x - p q)) = ∑ q ∈ Fι, φ (x - p q) := by
      refine tsum_eq_sum fun q hq ↦ ?_
      by_contra hne0
      apply hq
      change q ∈ FΛ.sigma fun y ↦ Finset.univ
      rw [Finset.mem_sigma]
      refine ⟨hfinΛ.mem_toFinset.mpr ?_, Finset.mem_univ _⟩
      change p q ∈ Metric.ball x R
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hsupp_ball (x - p q) hne0
    have hright : (∑' y : Λ, (m y : ℂ) * φ (x - (y : EuclideanSpace ℝ (Fin d)))) =
        ∑ y ∈ FΛ, (m y : ℂ) * φ (x - (y : EuclideanSpace ℝ (Fin d))) := by
      refine tsum_eq_sum fun y hy ↦ ?_
      by_contra hne0
      have hφne : φ (x - (y : EuclideanSpace ℝ (Fin d))) ≠ 0 := right_ne_zero_of_mul hne0
      apply hy
      rw [Set.Finite.mem_toFinset]
      change (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x R
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hsupp_ball _ hφne
    rw [hleft, hright, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [p]
  have hp_bohr : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) →
      Fourier.IsBohrAlmostPeriodic (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑' q : ι, φ (x - p q)) :=
    fun φ hφ ↦ (hbohr φ hφ).congr fun x ↦ (hp_tsum φ hφ x).symm
  have hp_ap : ∀ ε > 0, Fourier.IsRelativelyDense
      {τ : EuclideanSpace ℝ (Fin d) | ∃ σ : ι ≃ ι, ∀ q : ι, ‖p q + τ - p (σ q)‖ < ε} :=
    isRelativelyDense_almostPeriods_of_bohrAlmostPeriodic_schwartz_sum p hp_loc hp_bohr
  -- Show `ι` is countable and infinite, hence bijective with `ℕ`.
  have hCount_Λ : Countable Λ := (countable_of_isLocallyFiniteSet hloc).to_subtype
  have hCount_ι : Countable ι := inferInstance
  have hInf_ι : Infinite ι := by
    obtain ⟨y₀, hy₀⟩ := hne
    have hm₀ : 0 < m y₀ := Nat.pos_of_ne_zero hy₀
    let q₀ : ι := ⟨⟨y₀, hy₀⟩, ⟨0, hm₀⟩⟩
    obtain ⟨R, _, hR⟩ := (hp_ap 1 zero_lt_one).exists_pos
    have hnotfin : ¬ Finite ι := by
      intro hfin
      let _ : Fintype ι := Fintype.ofFinite ι
      let S : Finset ℝ := Finset.univ.image fun q : ι ↦ ‖p q‖
      have hSne : S.Nonempty := ⟨‖p q₀‖, Finset.mem_image.mpr ⟨q₀, Finset.mem_univ q₀, rfl⟩⟩
      let M₀ : ℝ := S.max' hSne
      let e₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      let target : EuclideanSpace ℝ (Fin d) :=
        EuclideanSpace.single e₀ (M₀ + ‖p q₀‖ + R + 2)
      obtain ⟨τ, ⟨σ, hσ⟩, hτB⟩ := hR target
      rw [Metric.mem_ball, dist_eq_norm] at hτB
      have hnorm_target : ‖target‖ = M₀ + ‖p q₀‖ + R + 2 := by
        have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (p q₀)).trans
          (Finset.le_max' S _ (Finset.mem_image.mpr ⟨q₀, Finset.mem_univ q₀, rfl⟩))
        have hpos : 0 ≤ M₀ + ‖p q₀‖ + R + 2 := by linarith [norm_nonneg (p q₀)]
        simp only [target, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hpos]
      have hnorm_τ : M₀ + ‖p q₀‖ + 2 < ‖τ‖ := by
        have htri : ‖target‖ ≤ ‖τ - target‖ + ‖τ‖ := by
          have := norm_sub_le τ (τ - target)
          rw [sub_sub_cancel] at this
          linarith [norm_sub_rev τ target]
        linarith
      have hnorm_pσ : ‖p (σ q₀)‖ ≤ M₀ :=
        Finset.le_max' S _ (Finset.mem_image.mpr ⟨σ q₀, Finset.mem_univ _, rfl⟩)
      have hstep : ‖p q₀ + τ - p (σ q₀)‖ < 1 := hσ q₀
      have htri2 : ‖τ‖ ≤ ‖p q₀ + τ - p (σ q₀)‖ + ‖p (σ q₀)‖ + ‖p q₀‖ := by
        have h1 : τ = (p q₀ + τ - p (σ q₀)) + p (σ q₀) - p q₀ := by abel
        calc ‖τ‖ = ‖(p q₀ + τ - p (σ q₀)) + p (σ q₀) - p q₀‖ := by rw [← h1]
          _ ≤ ‖(p q₀ + τ - p (σ q₀)) + p (σ q₀)‖ + ‖p q₀‖ := norm_sub_le _ _
          _ ≤ (‖p q₀ + τ - p (σ q₀)‖ + ‖p (σ q₀)‖) + ‖p q₀‖ :=
              add_le_add_left (norm_add_le _ _) _
      linarith
    exact not_finite_iff_infinite.mp hnotfin
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  let a : ℕ → EuclideanSpace ℝ (Fin d) := p ∘ e
  have ha_disc : IsDiscreteMultiset a := fun x r ↦ by
    have hpre : {n : ℕ | a n ∈ Metric.ball x r} = e ⁻¹' {q : ι | p q ∈ Metric.ball x r} := rfl
    rw [hpre]
    exact (hp_loc x r).preimage e.injective.injOn
  have ha_ap : IsAlmostPeriodicMultiset a := by
    refine ⟨ha_disc, fun ε hε ↦ ?_⟩
    obtain ⟨R, hR⟩ := hp_ap ε hε
    refine ⟨R, fun b ↦ ?_⟩
    obtain ⟨τ, ⟨σ, hσ⟩, hτB⟩ := hR b
    refine ⟨τ, ⟨e.trans (σ.trans e.symm), fun n ↦ ?_⟩, hτB⟩
    have hEq : a ((e.trans (σ.trans e.symm)) n) = p (σ (e n)) := by
      simp [a]
    rw [hEq]
    exact hσ (e n)
  refine ⟨a, ha_ap, fun S hS ↦ ?_⟩
  rw [multisetCard_def]
  have hcard_e : (a ⁻¹' S).ncard = (p ⁻¹' S).ncard := by
    have hset : a ⁻¹' S = e.symm '' (p ⁻¹' S) := by
      ext n
      simp only [Set.mem_preimage, Set.mem_image, a, Function.comp_apply]
      exact ⟨fun hn ↦ ⟨e n, hn, e.symm_apply_apply n⟩,
        fun ⟨q, hq, hqn⟩ ↦ by subst hqn; simpa using hq⟩
    rw [hset, Set.ncard_image_of_injective _ e.symm.injective]
  rw [hcard_e]
  let hfinΛS := ProbabilityTheory.isLocallyFiniteSet_iff.mp hloc hS
  let hfinSub : {y : Λ | (y : EuclideanSpace ℝ (Fin d)) ∈ S}.Finite :=
    (hfinΛS.preimage Subtype.val_injective.injOn).subset fun y hy ↦ ⟨y.2, hy⟩
  let FιS : Finset ι := hfinSub.toFinset.sigma fun y ↦ Finset.univ
  have hpre_eq : p ⁻¹' S = (FιS : Set ι) := by
    ext q
    change p q ∈ S ↔ q ∈ hfinSub.toFinset.sigma fun y ↦ Finset.univ
    rw [Finset.mem_sigma]
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, and_true, p]
  rw [hpre_eq, Set.ncard_coe_finset, Finset.card_sigma]
  have hsum_sub : ∑ y ∈ hfinSub.toFinset, (Finset.univ : Finset (Fin (m y))).card =
      ∑ y ∈ hfinSub.toFinset, m (y : EuclideanSpace ℝ (Fin d)) := by
    refine Finset.sum_congr rfl fun y _ ↦ by simp
  rw [hsum_sub]
  refine Finset.sum_bij (fun (y : Λ) _ ↦ (y : EuclideanSpace ℝ (Fin d))) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    exact ⟨y.2, hy⟩
  · intro y₁ _ y₂ _ hEq
    exact Subtype.ext hEq
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact ⟨⟨x, hx.1⟩, hfinSub.mem_toFinset.mpr hx.2, rfl⟩
  · intro _ _
    rfl

end Papers.arxiv_2510_11061

end

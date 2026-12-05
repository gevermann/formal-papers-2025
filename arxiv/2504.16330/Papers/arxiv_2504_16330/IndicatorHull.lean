module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2504_16330.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed Convex Hulls for Zero-Indicator and Pure Sign-Indicator Sets

This module develops shared Hahn–Banach and perspective-minimization tools for closed convex
hulls of indicator-constrained rank-one quadratic sets, and characterizes the closed convex hulls
of the zero-indicator sets `indicatorOneSet` ($\mathcal{Y}_1$), `indicatorRankOneSet d`
($\mathcal{Y}_{R1}$), and the pure sign-indicator set `signIndicatorSet n`
($\mathcal{X}_\emptyset$).

## Main declarations

* `Papers.arxiv_2504_16330.closure_convexHull_indicatorOneSet`,
  `Papers.arxiv_2504_16330.closure_convexHull_indicatorRankOneSet`:
  closed convex hulls of the one-dimensional and rank-one zero-indicator epigraph sets.
* `Papers.arxiv_2504_16330.closure_convexHull_signIndicatorSet`:
  closed convex hull of the pure sign-indicator set `signIndicatorSet n` (without quadratic term).

## Source correspondence

Corresponds to `arXiv:2504.16330v1` (`main.tex`), Section 3:
* `prop:indicatorHull` (`eq:indPerspective`, `eq:indR1`):
  `closure_convexHull_indicatorOneSet`, `closure_convexHull_indicatorRankOneSet`.
* `𝒳_∅` corollary (Section 3, line 330): `closure_convexHull_signIndicatorSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_16330

/-! ### Convex-hull, Hahn–Banach, and perspective helpers (shared with `RankOneHull`) -/

lemma eq_closure_convexHull_of_closed_convex_of_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S K : Set E} (hSK : S ⊆ K) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hsupp : ∀ (f : StrongDual ℝ E) (c : ℝ), (∀ p ∈ S, c ≤ f p) → ∀ p ∈ K, c ≤ f p) :
    closure (convexHull ℝ S) = K := by
  refine Subset.antisymm (closure_minimal (convexHull_min hSK hKconv) hKc) ?_
  intro p hpK
  by_contra hpcl
  obtain ⟨f, u, hfp, hfS⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S).closure isClosed_closure hpcl
  exact (hsupp f u (fun q hq ↦ (hfS q (subset_closure (subset_convexHull ℝ S hq))).le)
    p hpK).not_gt hfp

lemma cle_image_eq_preimage {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]
    (e : E ≃L[ℝ] F) (s : Set E) : ⇑e '' s = ⇑e.symm ⁻¹' s :=
  e.toEquiv.image_eq_preimage_symm s

lemma cle_image_closure_convexHull {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (e : E ≃L[ℝ] F) (s : Set E) :
    ⇑e '' closure (convexHull ℝ s) = closure (convexHull ℝ (⇑e '' s)) := by
  have h1 : ⇑e '' closure (convexHull ℝ s) = closure (⇑e '' convexHull ℝ s) :=
    e.toHomeomorph.image_closure _
  have h2 : ⇑e '' convexHull ℝ s = convexHull ℝ (⇑e '' s) :=
    e.toLinearMap.toAffineMap.image_convexHull _
  rw [h1, h2]

private lemma strongDual_triple_eq {n : Type*} [Fintype n] [DecidableEq n]
    (f : StrongDual ℝ ((n → ℝ) × (n → ℝ) × ℝ)) (x z : n → ℝ) (t : ℝ) :
    f (x, z, t) = dotProduct (fun i ↦ f (Pi.single i 1, 0, 0)) x +
      dotProduct (fun i ↦ f (0, Pi.single i 1, 0)) z + f (0, 0, 1) * t := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hz : z = ∑ i, z i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  let fx : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ f (u, 0, 0),
      map_add' := fun u v ↦ by simpa using f.map_add (u, 0, 0) (v, 0, 0),
      map_smul' := fun c u ↦ by simpa using f.map_smul c (u, 0, 0) }
  let fz : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ f (0, u, 0),
      map_add' := fun u v ↦ by simpa using f.map_add (0, u, 0) (0, v, 0),
      map_smul' := fun c u ↦ by simpa using f.map_smul c (0, u, 0) }
  have hp : (x, z, t) = (x, (0 : n → ℝ), (0 : ℝ)) + ((0 : n → ℝ), z, (0 : ℝ)) +
      t • ((0 : n → ℝ), (0 : n → ℝ), (1 : ℝ)) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hfx : f (x, 0, 0) = dotProduct (fun i ↦ f (Pi.single i 1, 0, 0)) x := by
    change fx x = _; conv_lhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, fx]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hfz : f (0, z, 0) = dotProduct (fun i ↦ f (0, Pi.single i 1, 0)) z := by
    change fz z = _; conv_lhs => rw [hz, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, fz]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hp, map_add, map_add, map_smul, smul_eq_mul, hfx, hfz, mul_comm t]

lemma sum_binary_eq_zero_or_ge_one {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) :
    (∀ i ∈ s, u i = 0) ∨ 1 ≤ ∑ i ∈ s, u i := by
  by_cases h : ∀ i ∈ s, u i = 0
  · exact Or.inl h
  · right; push Not at h; obtain ⟨i, his, hi0⟩ := h
    have hi1 : u i = 1 := (hu i).resolve_left hi0
    have hnn : ∀ j ∈ s, 0 ≤ u j := fun j _ ↦ by rcases hu j with hj | hj <;> linarith
    calc (1 : ℝ) = u i := hi1.symm
      _ ≤ ∑ j ∈ s, u j := Finset.single_le_sum hnn his

lemma combo_sq_le_mul {a b x₁ x₂ t₁ t₂ r₁ r₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : x₁ ^ 2 ≤ t₁ * r₁) (h₂ : x₂ ^ 2 ≤ t₂ * r₂) :
    (a * x₁ + b * x₂) ^ 2 ≤ (a * t₁ + b * t₂) * (a * r₁ + b * r₂) := by
  have hsq : (2 * x₁ * x₂) ^ 2 ≤ (t₁ * r₂ + t₂ * r₁) ^ 2 := by
    have hmul := mul_le_mul h₁ h₂ (sq_nonneg x₂) (mul_nonneg ht₁ hr₁)
    nlinarith [sq_nonneg (t₁ * r₂ - t₂ * r₁)]
  have hcross : 2 * x₁ * x₂ ≤ t₁ * r₂ + t₂ * r₁ := by
    nlinarith [abs_le_of_sq_le_sq' hsq (by positivity), le_abs_self (2 * x₁ * x₂)]
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a), mul_le_mul_of_nonneg_left h₂ (sq_nonneg b),
    mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)]

lemma combo_min_one_le {a b s₁ s₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * min 1 s₁ + b * min 1 s₂ ≤ min 1 (a * s₁ + b * s₂) :=
  le_min (by nlinarith [min_le_left 1 s₁, min_le_left 1 s₂])
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))

lemma inUnitBox_convex {n : Type*} : Convex ℝ {z : n → ℝ | InUnitBox z} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by positivity [(hz₁ i).1, (hz₂ i).1], by nlinarith [(hz₁ i).2, (hz₂ i).2]⟩

lemma isClosed_inUnitBox {n : Type*} : IsClosed {z : n → ℝ | InUnitBox z} := by
  have heq : {z : n → ℝ | InUnitBox z} = ⋂ i : n, {z : n → ℝ | 0 ≤ z i ∧ z i ≤ 1} := by
    ext z; simp [inUnitBox_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

lemma quadratic_perspective_lower_bound {η u t r : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hsq : u ^ 2 ≤ t * r) :
    -(η ^ 2 / 4) * r ≤ η * u + t := by
  rcases hr.eq_or_lt with rfl | hrpos
  · have hu : u = 0 := by nlinarith [sq_nonneg u]
    simp [hu, ht]
  · have hmul : 0 ≤ r * (η * u + t + η ^ 2 / 4 * r) := by
      have hid : r * (η * u + t + η ^ 2 / 4 * r) = (t * r - u ^ 2) + (u + η / 2 * r) ^ 2 := by
        ring
      rw [hid]; exact add_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
    linarith [nonneg_of_mul_nonneg_right hmul hrpos]

private lemma le_dotProduct_sub_mul_min_one_sum {n : Type*} [Fintype n]
    {β : n → ℝ} {κ c : ℝ}
    (hbin : ∀ u : n → ℝ, IsBinary u → c ≤ dotProduct β u - κ * min 1 (∑ i, u i))
    {z : n → ℝ} (hz : InUnitBox z) :
    c ≤ dotProduct β z - κ * min 1 (∑ i, z i) := by
  classical
  by_cases hsum : ∑ i, z i ≤ 1
  · rw [min_eq_right hsum]
    have hz_sum_nonneg : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ ↦ (hz i).1
    have hc0 : c ≤ 0 := by simpa [dotProduct] using hbin 0 (fun _ ↦ Or.inl rfl)
    have hci : ∀ i, c ≤ β i - κ := fun i ↦ by
      have hsingle : IsBinary (Pi.single i (1 : ℝ)) := fun j ↦ by
        by_cases hj : j = i <;> simp [hj]
      simpa [dotProduct, Pi.single_apply] using hbin (Pi.single i 1) hsingle
    have hlin : ∑ i, z i * c ≤ ∑ i, z i * (β i - κ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hci i) (hz i).1
    have hcomb : c ≤ (∑ i, z i) * c := by nlinarith
    have hrhs : ∑ i, z i * (β i - κ) = dotProduct β z - κ * ∑ i, z i := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) ?_
      rw [← Finset.sum_mul, mul_comm]
    calc c ≤ ∑ i, z i * c := by simpa [← Finset.sum_mul] using hcomb
      _ ≤ ∑ i, z i * (β i - κ) := hlin
      _ = dotProduct β z - κ * ∑ i, z i := hrhs
  · push Not at hsum
    rw [min_eq_left hsum.le]
    let P : Finset n := Finset.univ.filter (fun i ↦ β i < 0)
    by_cases hP : P.Nonempty
    · let u : n → ℝ := fun i ↦ if i ∈ P then 1 else 0
      have hu_bin : IsBinary u := fun i ↦ by by_cases hi : i ∈ P <;> simp [u, hi]
      have hu_sum : 1 ≤ ∑ i, u i := by
        rcases hP with ⟨i₀, hi₀⟩
        calc (1 : ℝ) = u i₀ := by simp [u, hi₀]
          _ ≤ ∑ i, u i := Finset.single_le_sum (fun i _ ↦ by
            by_cases hi : i ∈ P <;> simp [u, hi]) (Finset.mem_univ i₀)
      have hbin_u := hbin u hu_bin
      rw [min_eq_left hu_sum] at hbin_u
      have hle_z : dotProduct β u ≤ dotProduct β z := Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : i ∈ P
        · simp only [u, hi, ↓reduceIte, mul_one]; nlinarith [(Finset.mem_filter.mp hi).2, (hz i).2]
        · have hβi : 0 ≤ β i := not_lt.mp fun hlt ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          simp only [u, hi, ↓reduceIte, mul_zero]; exact mul_nonneg hβi (hz i).1
      linarith
    · have hβ_nonneg : ∀ i, 0 ≤ β i := fun i ↦ by
        by_contra hlt; exact hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩⟩
      have hne : (Finset.univ : Finset n).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hsum; linarith
      obtain ⟨j, -, hjmin⟩ := Finset.exists_min_image Finset.univ β hne
      have hsingle : IsBinary (Pi.single j (1 : ℝ)) := fun k ↦ by
        by_cases hk : k = j <;> simp [hk]
      have hbin_j := hbin (Pi.single j 1) hsingle
      simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, min_self] at hbin_j
      have hβj_nonneg : 0 ≤ β j := hβ_nonneg j
      have h1 : β j ≤ β j * ∑ i, z i := by nlinarith
      have h2 : ∑ i, β j * z i ≤ ∑ i, β i * z i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hjmin i (Finset.mem_univ i)) (hz i).1
      rw [← Finset.mul_sum] at h2
      linarith [show dotProduct β z = ∑ i, β i * z i from rfl]

lemma eta_perspective_step {n : Type*} [Fintype n] [DecidableEq n] {d β : n → ℝ}
    {S : Set ((n → ℝ) × (n → ℝ) × ℝ)} {η c' : ℝ} (hd : ∀ i, d i ≠ 0)
    (hmem' : ∀ x' z' t', (x', z', t') ∈ S → c' ≤ η * dotProduct d x' + dotProduct β z' + t')
    (hbin0 : ∀ u : n → ℝ, IsBinary u → ((0 : n → ℝ), u, (0 : ℝ)) ∈ S)
    (hbin1 : ∀ (j : n) (u : n → ℝ), IsBinary u → u j = 1 →
      (Pi.single j ((-η / 2) / d j), u, (η / 2) ^ 2) ∈ S)
    {z : n → ℝ} (hz : InUnitBox z) {t u : ℝ} (ht : 0 ≤ t)
    (hsq : u ^ 2 ≤ t * min 1 (∑ i, z i)) :
    c' ≤ η * u + dotProduct β z + t := by
  have hbin : ∀ v : n → ℝ, IsBinary v → c' ≤ dotProduct β v - (η ^ 2 / 4) * min 1 (∑ i, v i) := by
    intro v hv
    rcases sum_binary_eq_zero_or_ge_one Finset.univ hv with hv0 | hge1
    · have hv0' : v = 0 := funext fun i ↦ hv0 i (Finset.mem_univ i)
      simpa [dotProduct, hv0'] using hmem' 0 v 0 (hbin0 v hv)
    · have hne0 : ∃ j, v j ≠ 0 := by
        by_contra hall; push Not at hall; simp [hall] at hge1; linarith
      obtain ⟨j, hj⟩ := hne0
      have hj1 : v j = 1 := (hv j).resolve_left hj
      have hdot_star : dotProduct d (Pi.single j ((-η / 2) / d j)) = -η / 2 := by
        simp [dotProduct_single, mul_div_cancel₀ _ (hd j)]
      have hle := hmem' _ _ _ (hbin1 j v hv hj1)
      rw [hdot_star] at hle
      rw [min_eq_left hge1, mul_one]
      linarith
  have hz_bound := le_dotProduct_sub_mul_min_one_sum hbin hz
  have hpersp := quadratic_perspective_lower_bound (η := η)
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz i).1)) ht hsq
  linarith

lemma support_linear_reduction {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) (S : Set ((n → ℝ) × (n → ℝ) × ℝ))
    (h0t : ∀ s : ℝ, 0 ≤ s → ((0 : n → ℝ), (0 : n → ℝ), s) ∈ S)
    (hbin : ∀ u : n → ℝ, IsBinary u → ((0 : n → ℝ), u, (0 : ℝ)) ∈ S)
    (hray : ∀ i, (∃ z : n → ℝ, ∀ s : ℝ, 0 < s →
        (Pi.single i s, z, (dotProduct d (Pi.single i s)) ^ 2) ∈ S) ∧
      (∃ z : n → ℝ, ∀ s : ℝ, 0 < s →
        (Pi.single i (-s), z, (dotProduct d (Pi.single i (-s))) ^ 2) ∈ S))
    (hratio_witness : ∀ i j, i ≠ j → ∃ z : n → ℝ, ∀ s : ℝ, 0 < s →
      ((s / d i) • Pi.single i 1 - (s / d j) • Pi.single j 1, z, (0 : ℝ)) ∈ S)
    (f : StrongDual ℝ ((n → ℝ) × (n → ℝ) × ℝ)) (c : ℝ) (hf : ∀ p ∈ S, c ≤ f p) :
    (∀ x z t, InUnitBox z → c ≤ f (x, z, t)) ∨
      ∃ (γ η : ℝ), 0 < γ ∧
        (∀ x' z' t', (x', z', t') ∈ S →
          γ⁻¹ * c ≤ η * dotProduct d x' +
            dotProduct (γ⁻¹ • fun i ↦ f (0, Pi.single i 1, 0)) z' + t') ∧
        (∀ x z t,
          γ⁻¹ * c ≤ η * dotProduct d x +
            dotProduct (γ⁻¹ • fun i ↦ f (0, Pi.single i 1, 0)) z + t →
          c ≤ f (x, z, t)) := by
  let α : n → ℝ := fun i ↦ f (Pi.single i 1, 0, 0)
  let β : n → ℝ := fun i ↦ f (0, Pi.single i 1, 0)
  let γ : ℝ := f (0, 0, 1)
  have hf_eval : ∀ x' z' t', f (x', z', t') = dotProduct α x' + dotProduct β z' + γ * t' :=
    fun x' z' t' ↦ strongDual_triple_eq f x' z' t'
  have hmem_eval : ∀ x' z' t', (x', z', t') ∈ S →
      c ≤ dotProduct α x' + dotProduct β z' + γ * t' := fun x' z' t' hmem ↦ by
    rw [← hf_eval]; exact hf _ hmem
  rcases lt_trichotomy γ 0 with hγneg | hγ0 | hγpos
  · exfalso
    let s : ℝ := (|c| + 1) / (-γ)
    have hle := hmem_eval 0 0 s (h0t s (div_nonneg (by positivity) (by linarith)))
    have hcalc : γ * s = -(|c| + 1) := by dsimp [s]; field_simp [hγneg.ne]
    simp only [dotProduct_zero, add_zero, hcalc] at hle
    linarith [neg_abs_le c]
  · left
    have hα : α = 0 := by
      ext i; rw [Pi.zero_apply]; by_contra hαi
      rcases lt_or_gt_of_ne hαi with hlt | hgt
      · obtain ⟨z, hz⟩ := (hray i).1
        let s : ℝ := (|c| + |dotProduct β z| + 1) / (-α i)
        have hle := hmem_eval _ _ _ (hz s (div_pos (by positivity) (by linarith)))
        have hcalc : α i * s = -(|c| + |dotProduct β z| + 1) := by dsimp [s]; field_simp [hlt.ne]
        rw [dotProduct_single, hcalc, hγ0, zero_mul, add_zero] at hle
        linarith [neg_abs_le c, le_abs_self (dotProduct β z)]
      · obtain ⟨z, hz⟩ := (hray i).2
        let s : ℝ := (|c| + |dotProduct β z| + 1) / α i
        have hle := hmem_eval _ _ _ (hz s (div_pos (by positivity) hgt))
        have hcalc : α i * (-s) = -(|c| + |dotProduct β z| + 1) := by
          dsimp [s]; field_simp [hgt.ne']
        rw [dotProduct_single, hcalc, hγ0, zero_mul, add_zero] at hle
        linarith [neg_abs_le c, le_abs_self (dotProduct β z)]
    intro x z t hz
    let zStar : n → ℝ := fun i ↦ if β i < 0 then 1 else 0
    have hle := hmem_eval 0 zStar 0 (hbin zStar fun i ↦ by by_cases h : β i < 0 <;> simp [zStar, h])
    have hβ_le : dotProduct β zStar ≤ dotProduct β z := Finset.sum_le_sum fun i _ ↦ by
      by_cases h : β i < 0
      · simp only [zStar, h, ↓reduceIte, mul_one]; nlinarith [(hz i).2]
      · have h0 : 0 ≤ β i := not_lt.mp h
        simp only [zStar, h, ↓reduceIte, mul_zero]; exact mul_nonneg h0 (hz i).1
    rw [hf_eval, hα]
    simp only [dotProduct_zero, zero_dotProduct, zero_add, hγ0, zero_mul, add_zero] at hle ⊢
    exact hle.trans hβ_le
  · right
    let α' : n → ℝ := γ⁻¹ • α
    let β' : n → ℝ := γ⁻¹ • β
    let c' : ℝ := γ⁻¹ * c
    have hmem' : ∀ x' z' t', (x', z', t') ∈ S →
        c' ≤ dotProduct α' x' + dotProduct β' z' + t' := fun x' z' t' hmem ↦ by
      have hmul : γ⁻¹ * c ≤ γ⁻¹ * (dotProduct α x' + dotProduct β z' + γ * t') :=
        mul_le_mul_of_nonneg_left (hmem_eval x' z' t' hmem) (inv_nonneg.mpr hγpos.le)
      simpa [c', α', β', dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_add, hγpos.ne'] using
        hmul
    have hratio : ∀ i j, α' i / d i = α' j / d j := by
      intro i j; by_contra hne
      suffices ∀ i₀ j₀, α' i₀ / d i₀ < α' j₀ / d j₀ → False by
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> [exact this i j hlt; exact this j i hgt]
      intro i₀ j₀ hlt
      have hij : i₀ ≠ j₀ := fun heq ↦ by subst heq; exact hlt.false
      obtain ⟨z, hz⟩ := hratio_witness i₀ j₀ hij
      let s : ℝ := (|c'| + |dotProduct β' z| + 1) / (α' j₀ / d j₀ - α' i₀ / d i₀)
      have hle := hmem' _ _ _ (hz s (div_pos (by positivity) (sub_pos.mpr hlt)))
      have hαdot : dotProduct α' ((s / d i₀) • Pi.single i₀ 1 - (s / d j₀) • Pi.single j₀ 1) =
          -(|c'| + |dotProduct β' z| + 1) := by
        have h1 : dotProduct α' ((s / d i₀) • Pi.single i₀ 1 - (s / d j₀) • Pi.single j₀ 1) =
            s * (α' i₀ / d i₀ - α' j₀ / d j₀) := by
          simp [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single]; ring
        rw [h1]; dsimp [s]
        have hdiff : α' j₀ / d j₀ - α' i₀ / d i₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hdiff]; ring
      rw [hαdot, add_zero] at hle
      linarith [neg_abs_le c', le_abs_self (dotProduct β' z)]
    have hex_eta : ∃ η : ℝ, α' = η • d := by
      by_cases hne : Nonempty n
      · obtain ⟨i₀⟩ := hne
        refine ⟨α' i₀ / d i₀, funext fun i ↦ ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, ← hratio i i₀]; field_simp [hd i]
      · exact ⟨0, funext fun i ↦ (hne ⟨i⟩).elim⟩
    obtain ⟨η, hη⟩ := hex_eta
    refine ⟨γ, η, hγpos, fun x' z' t' hmem ↦ ?_, fun x z t hle ↦ ?_⟩
    · have h1 := hmem' x' z' t' hmem
      rwa [hη, smul_dotProduct, smul_eq_mul] at h1
    · have hmul : γ * c' ≤ γ * (η * dotProduct d x + dotProduct β' z + t) :=
        mul_le_mul_of_nonneg_left hle hγpos.le
      rw [hf_eval]
      have hα_eq : dotProduct α x = γ * (η * dotProduct d x) := by
        have h1 : α = γ • α' := by simp [α', hγpos.ne']
        rw [h1, hη, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hβ_eq : dotProduct β z = γ * dotProduct β' z := by
        have h1 : β = γ • β' := by simp [β', hγpos.ne']
        rw [h1, smul_dotProduct, smul_eq_mul]
      have hc_eq : γ * c' = c := by simp [c', hγpos.ne']
      linarith

/-! ### Zero-indicator rank-one and one-dimensional convex hulls -/

private noncomputable def indicatorRankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    Set ((n → ℝ) × (n → ℝ) × ℝ) :=
  {p | InUnitBox p.2.1 ∧
    ((quadDiv (dotProduct d p.1) (min 1 (∑ i, p.2.1 i)) : ℝ≥0∞) : EReal) ≤ (p.2.2 : EReal)}

private lemma mem_indicatorRankOneHullSet_iff_ineqs {n : Type*} [Fintype n] (d : n → ℝ)
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ indicatorRankOneHullSet d ↔
      InUnitBox z ∧ 0 ≤ t ∧ (dotProduct d x) ^ 2 ≤ t * min 1 (∑ i, z i) := by
  simp only [indicatorRankOneHullSet, Set.mem_ofPred_eq]
  exact and_congr_right fun hz ↦ quadDiv_coe_le_coe_iff _
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz i).1)) t

private lemma isClosed_indicatorRankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    IsClosed (indicatorRankOneHullSet d) := by
  have heq : indicatorRankOneHullSet d =
      {p : (n → ℝ) × (n → ℝ) × ℝ | InUnitBox p.2.1} ∩
      {p : (n → ℝ) × (n → ℝ) × ℝ | 0 ≤ p.2.2} ∩
      {p : (n → ℝ) × (n → ℝ) × ℝ | (dotProduct d p.1) ^ 2 ≤ p.2.2 * min 1 (∑ i, p.2.1 i)} := by
    ext ⟨x, z, t⟩
    rw [mem_indicatorRankOneHullSet_iff_ineqs]
    simp [and_assoc]
  rw [heq]
  have hcont_dot : Continuous (fun p : (n → ℝ) × (n → ℝ) × ℝ ↦ (dotProduct d p.1) ^ 2) := by
    simp only [dotProduct]; fun_prop
  have hcont_den : Continuous (fun p : (n → ℝ) × (n → ℝ) × ℝ ↦ min 1 (∑ i, p.2.1 i)) := by
    fun_prop
  exact ((isClosed_inUnitBox.preimage (continuous_fst.comp continuous_snd)).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))).inter
    (isClosed_le hcont_dot (continuous_snd.snd.mul hcont_den))

private lemma convex_indicatorRankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    Convex ℝ (indicatorRankOneHullSet d) := by
  rintro ⟨x₁, z₁, t₁⟩ h₁ ⟨x₂, z₂, t₂⟩ h₂ a b ha hb hab
  rw [mem_indicatorRankOneHullSet_iff_ineqs] at h₁ h₂
  rcases h₁ with ⟨hz₁, ht₁, hsq₁⟩; rcases h₂ with ⟨hz₂, ht₂, hsq₂⟩
  change (a • x₁ + b • x₂, a • z₁ + b • z₂, a * t₁ + b * t₂) ∈ indicatorRankOneHullSet d
  rw [mem_indicatorRankOneHullSet_iff_ineqs]
  have ht : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  refine ⟨inUnitBox_convex hz₁ hz₂ ha hb hab, ht, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcombo := combo_sq_le_mul ha hb ht₁ ht₂
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz₁ i).1))
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz₂ i).1)) hsq₁ hsq₂
  have hsum_z : ∑ i, (a • z₁ + b • z₂) i = a * (∑ i, z₁ i) + b * (∑ i, z₂ i) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hr_le : a * min 1 (∑ i, z₁ i) + b * min 1 (∑ i, z₂ i) ≤
      min 1 (∑ i, (a • z₁ + b • z₂) i) := by
    rw [hsum_z]; exact combo_min_one_le ha hb hab
  exact hcombo.trans (mul_le_mul_of_nonneg_left hr_le ht)

/-- Closed convex hull of the rank-one quadratic epigraph set `indicatorRankOneSet d` when every
entry of `d` is nonzero. -/
theorem closure_convexHull_indicatorRankOneSet {n : Type*} [Fintype n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    closure (convexHull ℝ (indicatorRankOneSet d)) =
      {p : (n → ℝ) × (n → ℝ) × ℝ | InUnitBox p.2.1 ∧
        ((quadDiv (dotProduct d p.1) (min 1 (∑ i, p.2.1 i)) : ℝ≥0∞) : EReal) ≤
          (p.2.2 : EReal)} := by
  classical
  change closure (convexHull ℝ (indicatorRankOneSet d)) = indicatorRankOneHullSet d
  refine eq_closure_convexHull_of_closed_convex_of_support ?_
    (isClosed_indicatorRankOneHullSet d) (convex_indicatorRankOneHullSet d) ?_
  · rintro ⟨x, z, t⟩ hmem
    rw [mem_indicatorRankOneSet] at hmem; rcases hmem with ⟨hz, ht, hzero⟩
    rw [mem_indicatorRankOneHullSet_iff_ineqs]
    refine ⟨hz.inUnitBox, (sq_nonneg _).trans ht, ?_⟩
    rcases sum_binary_eq_zero_or_ge_one Finset.univ hz with hz0 | hge1
    · have hx0 : ∀ i, x i = 0 := fun i ↦
        (zeroIndicator_iff_of_isBinary hz).mp hzero i (hz0 i (Finset.mem_univ i))
      simp [dotProduct, hx0, hz0]
    · rw [min_eq_left hge1, mul_one]; exact ht
  · intro f c hf ⟨x, z, t⟩ hp
    rw [mem_indicatorRankOneHullSet_iff_ineqs] at hp; rcases hp with ⟨hz, ht, hsq⟩
    have hred := support_linear_reduction hd (indicatorRankOneSet d)
      (fun s hs ↦ (mem_indicatorRankOneSet).mpr ⟨fun _ ↦ Or.inl rfl, by simpa using hs,
        fun _ ↦ by simp⟩)
      (fun u hu ↦ (mem_indicatorRankOneSet).mpr ⟨hu, by simp, fun _ ↦ by simp⟩)
      (fun i ↦ ⟨⟨fun _ ↦ 1, fun _ _ ↦ (mem_indicatorRankOneSet).mpr
          ⟨fun _ ↦ Or.inr rfl, le_rfl, fun _ ↦ by simp⟩⟩,
        ⟨fun _ ↦ 1, fun _ _ ↦ (mem_indicatorRankOneSet).mpr
          ⟨fun _ ↦ Or.inr rfl, le_rfl, fun _ ↦ by simp⟩⟩⟩)
      (fun i j _ ↦ ⟨fun _ ↦ 1, fun _ _ ↦ (mem_indicatorRankOneSet).mpr
        ⟨fun _ ↦ Or.inr rfl, by
          simp [dotProduct_sub, dotProduct_smul, smul_eq_mul, hd i, hd j], fun _ ↦ by simp⟩⟩)
      f c hf
    rcases hred with hγ0 | ⟨γ, η, _, hmem', hback⟩
    · exact hγ0 x z t hz
    · exact hback x z t (eta_perspective_step hd hmem'
        (fun u hu ↦ (mem_indicatorRankOneSet).mpr ⟨hu, by simp, fun _ ↦ by simp⟩)
        (fun j u hu hj1 ↦ (mem_indicatorRankOneSet).mpr ⟨hu,
          by simp [dotProduct_single, mul_div_cancel₀ _ (hd j)]; ring_nf; rfl,
          fun k ↦ by by_cases hk : k = j <;> simp [hk, hj1]⟩) hz ht hsq)

/-- Closed convex hull of the one-dimensional quadratic epigraph set `indicatorOneSet` with
zero-indicator constraint. -/
theorem closure_convexHull_indicatorOneSet :
    closure (convexHull ℝ indicatorOneSet) =
      {p : ℝ × ℝ × ℝ |
        0 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ ((quadDiv p.1 p.2.1 : ℝ≥0∞) : EReal) ≤ (p.2.2 : EReal)} := by
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ) :=
    { toFun := fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2.1, p.2.2),
      invFun := fun q ↦ (q.1 0, q.2.1 0, q.2.2),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun ⟨_, _, _⟩ ↦ rfl,
      right_inv := fun ⟨x, z, t⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl),
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have he_symm : ∀ q, e.symm q = (q.1 0, q.2.1 0, q.2.2) := fun _ ↦ rfl
  have hS : ⇑e '' indicatorOneSet = indicatorRankOneSet (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext ⟨x, z, t⟩; rw [cle_image_eq_preimage]
    simp [he_symm, mem_indicatorRankOneSet, mem_indicatorOneSet, isBinary_def, zeroIndicator_def,
      Fin.forall_fin_one, dotProduct]
  have hK : ⇑e '' {p : ℝ × ℝ × ℝ |
        0 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ ((quadDiv p.1 p.2.1 : ℝ≥0∞) : EReal) ≤ (p.2.2 : EReal)} =
      {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ | InUnitBox p.2.1 ∧
        ((quadDiv (dotProduct (fun _ : Fin 1 ↦ (1 : ℝ)) p.1) (min 1 (∑ i, p.2.1 i)) : ℝ≥0∞) :
          EReal) ≤ (p.2.2 : EReal)} := by
    ext ⟨x, z, t⟩; rw [cle_image_eq_preimage]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, inUnitBox_def, Fin.forall_fin_one, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, he_symm]
    constructor <;> [rintro ⟨h0, h1, hq⟩; rintro ⟨⟨h0, h1⟩, hq⟩]
    · exact ⟨⟨h0, h1⟩, by simpa [min_eq_right h1] using hq⟩
    · exact ⟨h0, h1, by simpa [min_eq_right h1] using hq⟩
  have he_hull := cle_image_closure_convexHull e indicatorOneSet
  rw [hS, closure_convexHull_indicatorRankOneSet (fun _ ↦ one_ne_zero), ← hK] at he_hull
  exact Set.image_injective.mpr e.injective he_hull

/-! ### Pure sign-indicator convex hull (`𝒳_∅`) -/

private lemma closure_convexHull_signIndicatorSet_one :
    closure (convexHull ℝ
        {p : ℝ × ℝ | (p.2 = 0 ∨ p.2 = 1) ∧ 0 ≤ p.1 * p.2 ∧ p.1 * (1 - p.2) ≤ 0}) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (p.2 = 0 ∨ p.2 = 1) ∧ 0 ≤ p.1 * p.2 ∧ p.1 * (1 - p.2) ≤ 0}
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}
  have hSK : S ⊆ K := fun p hp ↦ by rcases hp.1 with h | h <;> simp [K, h]
  have hKc : IsClosed K :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hKconv : Convex ℝ K := fun ⟨x₁, z₁⟩ h1 ⟨x₂, z₂⟩ h2 a b ha hb hab ↦ by
    simp only [K, Set.mem_ofPred_eq] at h1 h2 ⊢
    exact ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), by
      change a * z₁ + b * z₂ ≤ 1; nlinarith [h1.2, h2.2]⟩
  refine Subset.antisymm (closure_minimal (convexHull_min hSK hKconv) hKc) ?_
  rintro ⟨x, z⟩ ⟨hz0, hz1⟩
  have h0_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
  rcases hz0.eq_or_lt with rfl | hz0_lt
  · by_cases hx : x ≤ 0
    · exact subset_closure (subset_convexHull ℝ S ⟨Or.inl rfl, by simp, by simpa using hx⟩)
    · push Not at hx
      let seq : ℕ → ℝ × ℝ := fun k ↦ (x, 1 / ((k : ℝ) + 2))
      have hmem : ∀ k : ℕ, seq k ∈ convexHull ℝ S := fun k ↦ by
        let ε : ℝ := 1 / ((k : ℝ) + 2)
        have hε0 : 0 < ε := by positivity
        have hε1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith
        have hp1 : (x / ε, (1 : ℝ)) ∈ S :=
          ⟨Or.inr rfl, by simpa using (div_pos hx hε0).le, by simp⟩
        have hcomb : ε • (x / ε, (1 : ℝ)) + (1 - ε) • ((0 : ℝ), (0 : ℝ)) = seq k :=
          Prod.ext (by simp only [seq, ε, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
            add_zero]; exact mul_div_cancel₀ _ hε0.ne') (by simp [seq, ε])
        rw [← hcomb]
        exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hp1)
          (subset_convexHull ℝ S ⟨Or.inl rfl, by simp, by simp⟩)
          hε0.le (sub_nonneg.mpr hε1) (by ring)
      have htend : Tendsto seq atTop (𝓝 (x, (0 : ℝ))) := by
        rw [nhds_prod_eq]; exact (tendsto_const_nhds (x := x)).prodMk h0_nat
      exact isClosed_closure.mem_of_tendsto htend
        (Eventually.of_forall fun k ↦ subset_closure (hmem k))
  · rcases hz1.eq_or_lt with rfl | hz1_lt
    · by_cases hx : 0 ≤ x
      · exact subset_closure (subset_convexHull ℝ S ⟨Or.inr rfl, by simpa using hx, by simp⟩)
      · push Not at hx
        let seq : ℕ → ℝ × ℝ := fun k ↦ (x, 1 - 1 / ((k : ℝ) + 2))
        have hmem : ∀ k : ℕ, seq k ∈ convexHull ℝ S := fun k ↦ by
          let ε : ℝ := 1 / ((k : ℝ) + 2)
          have hε0 : 0 < ε := by positivity
          have hε1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith
          have hp0 : (x / ε, (0 : ℝ)) ∈ S :=
            ⟨Or.inl rfl, by simp, by simpa using (div_neg_of_neg_of_pos hx hε0).le⟩
          have hcomb : ε • (x / ε, (0 : ℝ)) + (1 - ε) • ((0 : ℝ), (1 : ℝ)) = seq k :=
            Prod.ext (by simp only [seq, ε, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero,
              add_zero]; exact mul_div_cancel₀ _ hε0.ne') (by simp [seq, ε])
          rw [← hcomb]
          exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hp0)
            (subset_convexHull ℝ S ⟨Or.inr rfl, by simp, by simp⟩) hε0.le (sub_nonneg.mpr hε1)
            (by ring)
        have htend : Tendsto seq atTop (𝓝 (x, (1 : ℝ))) := by
          rw [nhds_prod_eq]
          exact (tendsto_const_nhds (x := x)).prodMk (by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0_nat)
        exact isClosed_closure.mem_of_tendsto htend
          (Eventually.of_forall fun k ↦ subset_closure (hmem k))
    · have hp1 : (posPart x / z, (1 : ℝ)) ∈ S :=
        ⟨Or.inr rfl, by simpa using div_nonneg (posPart_nonneg x) hz0_lt.le, by simp⟩
      have hp0 : (negPart x / (1 - z), (0 : ℝ)) ∈ S :=
        ⟨Or.inl rfl, by simp,
          by simpa using div_nonpos_of_nonpos_of_nonneg (negPart_nonpos x) (by linarith)⟩
      have hcomb : z • (posPart x / z, (1 : ℝ)) + (1 - z) • (negPart x / (1 - z), (0 : ℝ)) =
          (x, z) := by
        ext <;> [simp [mul_div_cancel₀ _ hz0_lt.ne', mul_div_cancel₀ _ (sub_pos.mpr hz1_lt).ne',
          posPart_add_negPart]; simp]
      rw [← hcomb]
      exact subset_closure ((convex_convexHull ℝ S) (subset_convexHull ℝ S hp1)
        (subset_convexHull ℝ S hp0) hz0_lt.le (sub_nonneg.mpr hz1_lt.le) (by ring))

private lemma closure_convexHull_signIndicatorSet_finite {n : Type*} [Finite n] :
    closure (convexHull ℝ (signIndicatorSet n)) = {p : (n → ℝ) × (n → ℝ) | InUnitBox p.2} := by
  let e : ((n → ℝ) × (n → ℝ)) ≃L[ℝ] (n → ℝ × ℝ) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i), invFun := fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have he_symm : ∀ q, e.symm q = (fun i ↦ (q i).1, fun i ↦ (q i).2) := fun _ ↦ rfl
  let S₁ : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (p.2 = 0 ∨ p.2 = 1) ∧ 0 ≤ p.1 * p.2 ∧ p.1 * (1 - p.2) ≤ 0}
  have hS : ⇑e '' signIndicatorSet n = Set.univ.pi (fun _ : n ↦ S₁) := by
    ext q; rw [cle_image_eq_preimage]
    simp only [Set.mem_preimage, he_symm, mem_signIndicatorSet, isBinary_def, signIndicator_def,
      Set.mem_pi, Set.mem_univ, true_implies, S₁, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hK : ⇑e '' {p : (n → ℝ) × (n → ℝ) | InUnitBox p.2} =
      Set.univ.pi (fun _ : n ↦ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
    ext q; rw [cle_image_eq_preimage]; simp [he_symm, inUnitBox_def, Set.mem_pi]
  have he_hull := cle_image_closure_convexHull e (signIndicatorSet n)
  rw [hS, convexHull_pi, closure_pi_set] at he_hull
  have hpi : Set.univ.pi (fun _ : n ↦ closure (convexHull ℝ S₁)) =
      Set.univ.pi (fun _ : n ↦ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}) :=
    Set.pi_congr rfl fun _ _ ↦ closure_convexHull_signIndicatorSet_one
  rw [hpi, ← hK] at he_hull
  exact Set.image_injective.mpr e.injective he_hull

/-- Closed convex hull of the pure sign-indicator set `signIndicatorSet n` (without quadratic
epigraph constraints). -/
theorem closure_convexHull_signIndicatorSet {n : Type*} :
    closure (convexHull ℝ (signIndicatorSet n)) = {p : (n → ℝ) × (n → ℝ) | InUnitBox p.2} := by
  classical
  have hsub : signIndicatorSet n ⊆ {p : (n → ℝ) × (n → ℝ) | InUnitBox p.2} :=
    fun _ h ↦ h.1.inUnitBox
  have hKconv : Convex ℝ {p : (n → ℝ) × (n → ℝ) | InUnitBox p.2} :=
    fun _ h₁ _ h₂ a b ha hb hab ↦ inUnitBox_convex h₁ h₂ ha hb hab
  refine Subset.antisymm
    (closure_minimal (convexHull_min hsub hKconv) (isClosed_inUnitBox.preimage continuous_snd)) ?_
  rintro ⟨x, z⟩ hz
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU; rcases hU with ⟨Ux, hUx, Uz, hUz, hsub_U⟩
  rw [nhds_pi, Filter.mem_pi'] at hUx hUz
  rcases hUx with ⟨Ix, tx, htx, htx_sub⟩; rcases hUz with ⟨Iz, tz, htz, htz_sub⟩
  let I : Finset n := Ix ∪ Iz
  let extMap : ((I → ℝ) × (I → ℝ)) →L[ℝ] ((n → ℝ) × (n → ℝ)) :=
    { toFun := fun p ↦ (fun i ↦ if h : i ∈ I then p.1 ⟨i, h⟩ else 0,
        fun i ↦ if h : i ∈ I then p.2 ⟨i, h⟩ else 0)
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ by simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp)
        (funext fun i ↦ by simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp)
        (funext fun i ↦ by
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp)
      cont := by
        refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun i ↦ ?_ <;>
          split_ifs with h <;> fun_prop }
  let xI : I → ℝ := fun i ↦ x i.1
  let zI : I → ℝ := fun i ↦ z i.1
  have hzI : (xI, zI) ∈ closure (convexHull ℝ (signIndicatorSet I)) := by
    rw [closure_convexHull_signIndicatorSet_finite]; exact fun i ↦ hz i.1
  have hext_nhds : U ∈ 𝓝 (extMap (xI, zI)) := by
    refine Filter.mem_of_superset ?_ hsub_U
    rw [nhds_prod_eq]
    refine Filter.prod_mem_prod ?_ ?_
    · rw [nhds_pi]
      refine Filter.mem_pi'.mpr ⟨Ix, fun i ↦ if i ∈ Ix then tx i else Set.univ, fun i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ Ix
        · have hiI : i ∈ I := Finset.mem_union_left Iz hi
          have heq : (extMap (xI, zI)).1 i = x i := by
            change (if h : i ∈ I then xI ⟨i, h⟩ else 0) = x i
            rw [dite_eq_left hiI]
          dsimp only
          rw [ite_eq_left hi, heq]
          exact htx i
        · dsimp only
          rw [ite_eq_right hi]
          exact Filter.univ_mem
      · intro u hu
        refine htx_sub fun i hi ↦ ?_
        have hui := hu i (Finset.mem_coe.mpr hi)
        dsimp only at hui
        rwa [ite_eq_left (Finset.mem_coe.mp hi)] at hui
    · rw [nhds_pi]
      refine Filter.mem_pi'.mpr ⟨Iz, fun i ↦ if i ∈ Iz then tz i else Set.univ, fun i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ Iz
        · have hiI : i ∈ I := Finset.mem_union_right Ix hi
          have heq : (extMap (xI, zI)).2 i = z i := by
            change (if h : i ∈ I then zI ⟨i, h⟩ else 0) = z i
            rw [dite_eq_left hiI]
          dsimp only
          rw [ite_eq_left hi, heq]
          exact htz i
        · dsimp only
          rw [ite_eq_right hi]
          exact Filter.univ_mem
      · intro u hu
        refine htz_sub fun i hi ↦ ?_
        have hui := hu i (Finset.mem_coe.mpr hi)
        dsimp only at hui
        rwa [ite_eq_left (Finset.mem_coe.mp hi)] at hui
  rw [mem_closure_iff_nhds] at hzI
  obtain ⟨q, hqU, hq_hull⟩ := hzI _ (extMap.continuous.continuousAt.preimage_mem_nhds hext_nhds)
  refine ⟨extMap q, hqU, ?_⟩
  have himg_sub : ⇑extMap '' signIndicatorSet I ⊆ signIndicatorSet n := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_signIndicatorSet, isBinary_def, signIndicator_def] at hab ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hi : i ∈ I
    · simpa only [extMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        dite_eq_left hi] using hab.1 ⟨i, hi⟩
    · simp [extMap, hi]
    · simpa only [extMap, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        dite_eq_left hi] using hab.2 ⟨i, hi⟩
    · simp [extMap, hi]
  refine convexHull_mono himg_sub ?_
  have himg_conv : ⇑extMap '' convexHull ℝ (signIndicatorSet I) =
      convexHull ℝ (⇑extMap '' signIndicatorSet I) :=
    extMap.toLinearMap.toAffineMap.image_convexHull _
  rw [← himg_conv]
  exact ⟨q, hq_hull, rfl⟩

end Papers.arxiv_2504_16330

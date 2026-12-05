module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko Mäkelä,
   "On invex functions with same {\eta} in single and multivalued nonsmooth optimization with
   Clarke's subdifferential", arXiv:2502.06479, https://arxiv.org/abs/2502.06479. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.IntegerProgramming.Farkas

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weak Continuity, Cone Sublinearity, and Theorems of the Alternative

Formalization of weak continuity, `S`-convexity, `S`-sublinearity, Craven and Glover's lemma of
alternative, Gordan's lemmas of alternative A and B, and Gale's lemma of alternative from Rinne,
Nikulin, and Mäkelä
(`arXiv:2502.06479`).

## Main declarations

- `Papers.arxiv_2502_06479.IsWeaklySeqContinuous`,
  `Papers.arxiv_2502_06479.isWeaklySeqContinuous_of_continuous`.
- `Papers.arxiv_2502_06479.IsClosedConvexCone`,
  `Papers.arxiv_2502_06479.dualRay`,
  `Papers.arxiv_2502_06479.IsConeConvex`,
  `Papers.arxiv_2502_06479.IsConeSublinear`,
  `Papers.arxiv_2502_06479.craven_glover_alternative`.
- `Papers.arxiv_2502_06479.gordan_alternative_a`,
  `Papers.arxiv_2502_06479.gordan_alternative_a_gt`,
  `Papers.arxiv_2502_06479.gordan_alternative_b`,
  `Papers.arxiv_2502_06479.gordan_alternative_b_ge`,
  `Papers.arxiv_2502_06479.gale_alternative`.

## Source correspondence

- `main.tex` (`\label{WC}`, lines 146–162):
  `IsWeaklySeqContinuous`, `isWeaklySeqContinuous_of_continuous`.
- `main.tex` (`\label{Scon}`,
  lines 168–190): `IsClosedConvexCone`, `dualRay`, `IsConeConvex`, `IsConeSublinear`,
  `craven_glover_alternative`.
- `main.tex` (`\label{theoremGordan}`, lines 274–282):
  `gordan_alternative_a`, `gordan_alternative_a_gt`.
- `main.tex` (`\label{Gordan's lemma of alternative B}`,
  lines 311–319): `gordan_alternative_b`, `gordan_alternative_b_ge`.
- `main.tex`
  (`\label{Gale's lemma of alternative for linear inequalities}`, lines 336–346):
  `gale_alternative`.

## Formalization Notes

- In Lemma `\ref{Gordan's lemma of alternative B}` (line 314), the primal system is stated as
  `A x ≤ 0` with `x ∈ ℝ^n \ {0}`; for `A = 0` (`1 × 1`), both `x = 1 ≠ 0` and `λ = 1 > 0`
  satisfy the respective systems. The standard Stiemke form requires `A x ≤ 0` and `A x ≠ 0`.
- In Gale's lemma (line 340), the primal system is stated with `x ∈ ℝ^n \ {0}`; for
  `A = [[1], [-1]]` and `b = [0, 0]^T`, `x = 0` is the unique solution of `A x ≤ b` while
  `b^T λ = -1` has no solution. The standard Gale alternative quantifies over `x ∈ ℝ^n`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2502_06479

/-! ### Weak Continuity in Finite Dimensions -/

section WeakContinuity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Sequential weak continuity of `f : H → ℝ`: whenever `ℓ (xSeq k) → ℓ x` for every continuous
linear functional `ℓ : StrongDual ℝ H`, we have `f (xSeq k) → f x`. -/
def IsWeaklySeqContinuous (f : H → ℝ) : Prop :=
  ∀ (xSeq : ℕ → H) (x : H),
    (∀ ℓ : StrongDual ℝ H, Tendsto (fun k ↦ ℓ (xSeq k)) atTop (𝓝 (ℓ x))) →
      Tendsto (fun k ↦ f (xSeq k)) atTop (𝓝 (f x))

/-- Definitional unfolding of `IsWeaklySeqContinuous`. -/
theorem isWeaklySeqContinuous_def (f : H → ℝ) :
    IsWeaklySeqContinuous f ↔
      ∀ (xSeq : ℕ → H) (x : H),
        (∀ ℓ : StrongDual ℝ H, Tendsto (fun k ↦ ℓ (xSeq k)) atTop (𝓝 (ℓ x))) →
          Tendsto (fun k ↦ f (xSeq k)) atTop (𝓝 (f x)) := Iff.rfl

/-- In a finite-dimensional real normed space, every continuous (in particular locally Lipschitz)
function is sequentially weakly continuous. -/
theorem isWeaklySeqContinuous_of_continuous [FiniteDimensional ℝ H] {f : H → ℝ}
    (hf : Continuous f) : IsWeaklySeqContinuous f := by
  intro xSeq x hweak
  let b := Module.finBasis ℝ H
  let e : H ≃ₗ[ℝ] (Fin (Module.finrank ℝ H) → ℝ) :=
    b.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (Module.finrank ℝ H)))
  have hcoord : ∀ i, Tendsto (fun k ↦ e (xSeq k) i) atTop (𝓝 (e x i)) := by
    intro i
    let ℓ : StrongDual ℝ H := ((LinearMap.proj i).comp e.toLinearMap).toContinuousLinearMap
    simpa [ℓ] using hweak ℓ
  have hrepr : Tendsto (fun k ↦ e (xSeq k)) atTop (𝓝 (e x)) :=
    tendsto_pi_nhds.2 hcoord
  have hnorm : Tendsto xSeq atTop (𝓝 x) := by
    have hcont : Continuous e.symm :=
      e.symm.toLinearMap.continuous_of_finiteDimensional
    have h1 := (hcont.tendsto (e x)).comp hrepr
    simp only [Function.comp_def, LinearEquiv.symm_apply_apply] at h1
    exact h1
  exact (hf.tendsto x).comp hnorm

/-- Every locally Lipschitz function on a finite-dimensional real normed space is sequentially
weakly continuous. -/
theorem LocallyLipschitz.isWeaklySeqContinuous [FiniteDimensional ℝ H] {f : H → ℝ}
    (hf : LocallyLipschitz f) : IsWeaklySeqContinuous f :=
  isWeaklySeqContinuous_of_continuous hf.continuous

end WeakContinuity

/-! ### Cones in `ℝ`, Cone Sublinearity, and Craven–Glover's Lemma of Alternative -/

section CravenGlover

/-- A nonempty closed convex cone `S ⊆ ℝ`: `0 ∈ S`, `Convex ℝ S`, `IsClosed S`, and closure under
nonnegative scalar multiplication. -/
@[expose] def IsClosedConvexCone (S : Set ℝ) : Prop :=
  (0 : ℝ) ∈ S ∧ Convex ℝ S ∧ IsClosed S ∧ ∀ c ≥ (0 : ℝ), ∀ y ∈ S, c * y ∈ S

/-- Definitional unfolding of `IsClosedConvexCone`. -/
theorem isClosedConvexCone_def (S : Set ℝ) :
    IsClosedConvexCone S ↔
      (0 : ℝ) ∈ S ∧ Convex ℝ S ∧ IsClosed S ∧ ∀ c ≥ (0 : ℝ), ∀ y ∈ S, c * y ∈ S := Iff.rfl

/-- Logical characterization of `IsClosedConvexCone`. -/
@[simp, grind =] theorem isClosedConvexCone_iff {S : Set ℝ} :
    IsClosedConvexCone S ↔
      (0 : ℝ) ∈ S ∧ Convex ℝ S ∧ IsClosed S ∧ ∀ c ≥ (0 : ℝ), ∀ y ∈ S, c * y ∈ S := Iff.rfl

/-- The one-dimensional dual ray `{lam : ℝ | ∀ y ∈ S, 0 ≤ lam * y}` of a set `S ⊆ ℝ`. -/
@[expose] def dualRay (S : Set ℝ) : Set ℝ :=
  {lam : ℝ | ∀ y ∈ S, 0 ≤ lam * y}

/-- Definitional unfolding of `dualRay`. -/
theorem dualRay_def (S : Set ℝ) :
    dualRay S = {lam : ℝ | ∀ y ∈ S, 0 ≤ lam * y} := by
  ext lam; rfl

/-- Membership characterization for `dualRay`. -/
@[simp, grind =] theorem mem_dualRay_iff {S : Set ℝ} {lam : ℝ} :
    lam ∈ dualRay S ↔ ∀ y ∈ S, 0 ≤ lam * y := Iff.rfl

/-- Dual ray of `[0, ∞)` is `[0, ∞)`. -/
theorem dualRay_Ici : dualRay (Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := by
  ext lam
  simp only [mem_dualRay_iff, Set.mem_Ici]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ mul_nonneg h hy⟩
  simpa using h 1 zero_le_one

/-- Dual ray of `(-∞, 0]` is `(-∞, 0]`. -/
theorem dualRay_Iic : dualRay (Set.Iic (0 : ℝ)) = Set.Iic (0 : ℝ) := by
  ext lam
  simp only [mem_dualRay_iff, Set.mem_Iic]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ mul_nonneg_of_nonpos_of_nonpos h hy⟩
  have h1 := h (-1) (by norm_num)
  linarith

/-- Dual ray of `{0}` is `ℝ`. -/
theorem dualRay_singleton_zero : dualRay ({0} : Set ℝ) = Set.univ := by
  ext lam; simp

/-- Dual ray of `ℝ` is `{0}`. -/
theorem dualRay_univ : dualRay (Set.univ : Set ℝ) = {0} := by
  ext lam
  simp only [mem_dualRay_iff, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h y ↦ by simp [h]⟩
  have h1 := h 1
  have h2 := h (-1)
  linarith

/-- Classification of nonempty closed convex cones in `ℝ`. -/
theorem isClosedConvexCone_cases {S : Set ℝ} (hS : IsClosedConvexCone S) :
    S = {0} ∨ S = Set.Ici 0 ∨ S = Set.Iic 0 ∨ S = Set.univ := by
  rcases hS with ⟨h0, _, _, hcone⟩
  have hIci_sub : ∀ y ∈ S, 0 < y → Set.Ici (0 : ℝ) ⊆ S := by
    intro y hy hypos z hz
    have hmul := hcone (z / y) (div_nonneg hz hypos.le) y hy
    rwa [div_mul_cancel₀ z hypos.ne'] at hmul
  have hIic_sub : ∀ y ∈ S, y < 0 → Set.Iic (0 : ℝ) ⊆ S := by
    intro y hy hyneg z hz
    have hmul := hcone (z / y) (div_nonneg_of_nonpos hz hyneg.le) y hy
    rwa [div_mul_cancel₀ z hyneg.ne] at hmul
  by_cases hpos : ∃ y ∈ S, 0 < y
  · obtain ⟨y, hy, hypos⟩ := hpos
    by_cases hneg : ∃ z ∈ S, z < 0
    · obtain ⟨z, hz, hzneg⟩ := hneg
      right; right; right
      ext w
      simp only [Set.mem_univ, iff_true]
      rcases le_total 0 w with hw | hw
      · exact hIci_sub y hy hypos hw
      · exact hIic_sub z hz hzneg hw
    · push Not at hneg
      right; left
      exact Set.Subset.antisymm (fun w hw ↦ hneg w hw) (hIci_sub y hy hypos)
  · push Not at hpos
    by_cases hneg : ∃ z ∈ S, z < 0
    · obtain ⟨z, hz, hzneg⟩ := hneg
      right; right; left
      exact Set.Subset.antisymm (fun w hw ↦ hpos w hw) (hIic_sub z hz hzneg)
    · push Not at hneg
      left
      ext w
      simp only [Set.mem_singleton_iff]
      exact ⟨fun hw ↦ le_antisymm (hpos w hw) (hneg w hw), fun hw ↦ hw ▸ h0⟩

/-- `S`-convexity of `f : H → ℝ` with respect to a cone `S ⊆ ℝ`. -/
@[expose] def IsConeConvex {H : Type*} [AddCommMonoid H] [Module ℝ H] (S : Set ℝ)
    (f : H → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    ∀ x y : H, a * f x + b * f y - f (a • x + b • y) ∈ S

/-- `S`-sublinearity of `f : H → ℝ`: `S`-convexity together with positive homogeneity of degree one.
-/
@[expose] def IsConeSublinear {H : Type*} [AddCommMonoid H] [Module ℝ H] (S : Set ℝ)
    (f : H → ℝ) : Prop :=
  IsConeConvex S f ∧ ∀ a ≥ (0 : ℝ), ∀ x : H, f (a • x) = a * f x

private lemma isConeSublinear_Ici_subadd {H : Type*} [AddCommGroup H] [Module ℝ H] {f : H → ℝ}
    (hf : IsConeSublinear (Set.Ici 0) f) (x y : H) : f (x + y) ≤ f x + f y := by
  have hconv := hf.1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    ((2 : ℝ) • x) ((2 : ℝ) • y)
  simp only [Set.mem_Ici, sub_nonneg] at hconv
  have hmid : (1 / 2 : ℝ) • ((2 : ℝ) • x) + (1 / 2 : ℝ) • ((2 : ℝ) • y) = x + y := by
    rw [smul_smul, smul_smul]
    norm_num
  rw [hmid, hf.2 2 (by norm_num) x, hf.2 2 (by norm_num) y] at hconv
  linarith

private lemma isConeSublinear_Ici_convexOn {H : Type*} [AddCommGroup H] [Module ℝ H] {f : H → ℝ}
    (hf : IsConeSublinear (Set.Ici 0) f) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; simp [hab]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp at hab; simp [hab]
    · have hc := hf.1 a b ha' hb' hab x y
      simp only [Set.mem_Ici, sub_nonneg] at hc
      exact hc

private lemma isConeSublinear_Ici_clarkeDirDeriv_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : IsConeSublinear (Set.Ici 0) f)
    (hcont : Continuous f) (v : H) :
    (clarkeDirDeriv f 0 v).toReal = f v := by
  have hconv : ConvexOn ℝ Set.univ f := isConeSublinear_Ici_convexOn hf
  have hlip : IsLocallyLipschitzAt f 0 :=
    isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
  obtain ⟨K, hK⟩ := hlip
  have hf0 : f 0 = 0 := by simpa using hf.2 0 le_rfl 0
  have hle : (clarkeDirDeriv f 0 v).toReal ≤ f v := by
    rw [hK.clarkeDirDeriv_eq_sSup_inner v]
    refine csSup_le ?_ ?_
    · obtain ⟨g, hg⟩ := hK.nonempty_clarkeGradSubdiff
      exact ⟨⟪g, v⟫_ℝ, g, hg, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont.continuousAt] at hg
      have hv := hg v
      simp only [hf0, zero_add, sub_zero] at hv
      exact hv
  have hge : f v ≤ (clarkeDirDeriv f 0 v).toReal := by
    have h1 : ((f v : ℝ) : EReal) ≤ clarkeDirDeriv f 0 v := by
      rw [clarkeDirDeriv_def, Filter.limsup_eq, le_sInf_iff]
      intro a ha
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ha
      obtain ⟨t, htV, ht_pos⟩ := Filter.nonempty_of_mem (Filter.inter_mem hV self_mem_nhdsWithin)
      have h0U : (0 : H) ∈ U := mem_of_mem_nhds hU
      have hmem := hUV (Set.mk_mem_prod h0U htV)
      have hval : (f (0 + t • v) - f 0) / t = f v := by
        simp only [zero_add, hf0, sub_zero, hf.2 t (le_of_lt ht_pos) v]
        rw [mul_div_cancel_left₀ _ (ne_of_gt ht_pos)]
      change (((f (0 + t • v) - f 0) / t : ℝ) : EReal) ≤ a at hmem
      rwa [hval] at hmem
    rw [← hK.coe_toReal_clarkeDirDeriv v] at h1
    exact EReal.coe_le_coe_iff.1 h1
  exact le_antisymm hle hge

private lemma craven_glover_Ici {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {f : H → ℝ} (hf : IsConeSublinear (Set.Ici 0) f)
    (hcont : Continuous f) (z : ℝ) :
    Xor (∃ x : H, -f x + z ∈ Set.Ici (0 : ℝ))
      ((0, -1) ∈ closure (⋃ lam ∈ dualRay (Set.Ici (0 : ℝ)),
        (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z})) := by
  rw [dualRay_Ici, xor_iff_iff_not]
  have hconv : ConvexOn ℝ Set.univ f := isConeSublinear_Ici_convexOn hf
  have hlip : IsLocallyLipschitzAt f 0 :=
    isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
  obtain ⟨K, hK⟩ := hlip
  have hf0 : f 0 = 0 := by simpa using hf.2 0 le_rfl 0
  by_cases hzero : (0 : H) ∈ clarkeGradSubdiff f 0
  · have hnonneg : ∀ x : H, 0 ≤ f x := by
      intro x
      rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont.continuousAt] at hzero
      have hx := hzero x
      simp only [hf0, zero_add, inner_zero_left] at hx
      exact hx
    by_cases hz : 0 ≤ z
    · refine iff_of_true ⟨0, by simp [hf0, hz]⟩ fun hmem ↦ ?_
      have hsub : (⋃ lam ∈ Set.Ici (0 : ℝ), (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z}) ⊆
          {p : H × ℝ | 0 ≤ p.2} := by
        rintro ⟨w, r⟩ hp
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff] at hp
        rcases hp with ⟨lam, hlam, _, rfl⟩
        exact mul_nonneg hlam hz
      have hcl : (0, -1) ∈ {p : H × ℝ | 0 ≤ p.2} :=
        (isClosed_le continuous_const continuous_snd).closure_subset_iff.2 hsub hmem
      norm_num at hcl
    · push Not at hz
      refine iff_of_false (fun ⟨x, hx⟩ ↦ by simp only [Set.mem_Ici] at hx; linarith [hnonneg x])
        (not_not.2 (subset_closure ?_))
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨-1 / z, div_nonneg_of_nonpos (by norm_num) hz.le, ⟨0, hzero, by simp⟩, ?_⟩
      field_simp [hz.ne]
  · have hcomp : IsCompact (clarkeGradSubdiff f 0) := hK.isCompact_clarkeGradSubdiff
    have hne : (clarkeGradSubdiff f 0).Nonempty := hK.nonempty_clarkeGradSubdiff
    have hcvx : Convex ℝ (clarkeGradSubdiff f 0) := convex_clarkeGradSubdiff f 0
    obtain ⟨L, α, hL0, hLset⟩ :=
      geometric_hahn_banach_point_closed hcvx hcomp.isClosed hzero
    let d : H := (InnerProductSpace.toDual ℝ H).symm L
    have hd_spec : ∀ w : H, L w = ⟪d, w⟫_ℝ := fun w ↦ by
      simp [d, InnerProductSpace.toDual_symm_apply]
    rw [hd_spec, inner_zero_right] at hL0
    have hneg_dir : ∀ ξ ∈ clarkeGradSubdiff f 0, ⟪ξ, -d⟫_ℝ ≤ -α := by
      intro ξ hξ
      have h1 := hLset ξ hξ
      rw [hd_spec, real_inner_comm] at h1
      rw [inner_neg_right]
      linarith
    obtain ⟨ξ₀, hξ₀, heq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq (-d)
    rw [← hK.coe_toReal_clarkeDirDeriv (-d), EReal.coe_eq_coe_iff,
      isConeSublinear_Ici_clarkeDirDeriv_zero hf hcont (-d)] at heq
    have hfv_neg : f (-d) < 0 := by linarith [hneg_dir ξ₀ hξ₀]
    let t : ℝ := max 1 ((|z| + 1) / (-f (-d)))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hft : f (t • (-d)) ≤ z := by
      rw [hf.2 t ht_pos.le (-d)]
      have h1 : (|z| + 1) / (-f (-d)) ≤ t := le_max_right _ _
      have h2 : |z| + 1 ≤ t * (-f (-d)) := (div_le_iff₀ (by linarith)).1 h1
      linarith [neg_abs_le z]
    refine iff_of_true ⟨t • (-d), by simp only [Set.mem_Ici]; linarith⟩ fun hmem ↦ ?_
    obtain ⟨ξmin, hξmin, hmin⟩ := hcomp.exists_isMinOn hne continuous_norm.continuousOn
    have hr_pos : 0 < ‖ξmin‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hzero (h0 ▸ hξmin)
    rw [Metric.mem_closure_iff] at hmem
    let ε := min (1 / 2) (‖ξmin‖ / (2 * (|z| + 1)))
    have hε : 0 < ε := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    obtain ⟨p, hp_mem, hp_dist⟩ := hmem ε hε
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_smul_set, Set.mem_singleton_iff] at hp_mem
    rcases hp_mem with ⟨lam, hlam : 0 ≤ lam, ⟨ξ, hξ, hxeq⟩, hreq⟩
    rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hp_dist
    have hd1 : ‖(0 : H) - lam • ξ‖ < ε := by
      rw [hxeq]
      exact lt_of_le_of_lt (le_max_left _ _) hp_dist
    have hd2 : |-1 - lam * z| < ε := by
      rw [← hreq]
      exact lt_of_le_of_lt (le_max_right _ _) hp_dist
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hlam] at hd1
    have hlam_small : lam * ‖ξmin‖ < ‖ξmin‖ / (2 * (|z| + 1)) := by
      calc lam * ‖ξmin‖ ≤ lam * ‖ξ‖ := mul_le_mul_of_nonneg_left (hmin hξ) hlam
        _ < ε := hd1
        _ ≤ ‖ξmin‖ / (2 * (|z| + 1)) := min_le_right _ _
    have hlam_lt : lam < 1 / (2 * (|z| + 1)) := by
      have : lam * ‖ξmin‖ < (1 / (2 * (|z| + 1))) * ‖ξmin‖ := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hlam_small
      exact lt_of_mul_lt_mul_right this hr_pos.le
    have hlamz : |lam * z| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hlam]
      calc lam * |z| ≤ (1 / (2 * (|z| + 1))) * (|z| + 1) :=
            mul_le_mul hlam_lt.le (by linarith) (abs_nonneg z) (by positivity)
        _ = 1 / 2 := by field_simp
    have hge_half : 1 / 2 ≤ |-1 - lam * z| := by
      rw [abs_mul] at hlamz
      have h1 : |-1| ≤ |-1 - lam * z| + |lam * z| := by
        simpa [sub_add_cancel] using abs_add_le (-1 - lam * z) (lam * z)
      norm_num at h1
      linarith
    linarith [lt_of_lt_of_le hd2 (min_le_left (1 / 2) (‖ξmin‖ / (2 * (|z| + 1))))]

/-- Craven and Glover's lemma of alternative: for an `S`-sublinear continuous
function `f : H → ℝ` on a finite-dimensional real Hilbert space (`S ⊆ ℝ` a closed convex cone)
and any `z : ℝ`, exactly one of `(∃ x, -f x + z ∈ S)` or
`(0, -1) ∈ closure (⋃ lam ∈ dualRay S, (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z})` holds. -/
theorem craven_glover_alternative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {S : Set ℝ} (hS : IsClosedConvexCone S) {f : H → ℝ}
    (hf : IsConeSublinear S f) (hcont : Continuous f) (z : ℝ) :
    Xor (∃ x : H, -f x + z ∈ S)
      ((0, -1) ∈ closure (⋃ lam ∈ dualRay S,
        (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z})) := by
  rcases isClosedConvexCone_cases hS with rfl | rfl | rfl | rfl
  · rw [dualRay_singleton_zero, xor_iff_iff_not]
    have hlin_add : ∀ x y : H, f (x + y) = f x + f y := by
      intro x y
      have hc := hf.1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        ((2 : ℝ) • x) ((2 : ℝ) • y)
      simp only [Set.mem_singleton_iff, sub_eq_zero] at hc
      have hmid : (1 / 2 : ℝ) • ((2 : ℝ) • x) + (1 / 2 : ℝ) • ((2 : ℝ) • y) = x + y := by
        rw [smul_smul, smul_smul]; norm_num
      rw [hmid, hf.2 2 (by norm_num) x, hf.2 2 (by norm_num) y] at hc
      linarith
    have hf0 : f 0 = 0 := by simpa using hf.2 0 le_rfl 0
    have hlin_neg : ∀ x : H, f (-x) = -f x := by
      intro x
      have h0 : f (x + -x) = f x + f (-x) := hlin_add x (-x)
      rw [add_neg_cancel, hf0] at h0
      linarith
    have hlin_smul : ∀ (a : ℝ) (x : H), f (a • x) = a * f x := by
      intro a x
      rcases le_total 0 a with ha | ha
      · exact hf.2 a ha x
      · have hneg : 0 ≤ -a := neg_nonneg.2 ha
        calc f (a • x) = f (-((-a) • x)) := by rw [neg_smul, neg_neg]
          _ = -f ((-a) • x) := hlin_neg _
          _ = -((-a) * f x) := by rw [hf.2 (-a) hneg x]
          _ = a * f x := by ring
    let L : H →L[ℝ] ℝ :=
      { toFun := f
        map_add' := hlin_add
        map_smul' := fun a x ↦ by simp [hlin_smul a x]
        cont := hcont }
    let g₀ : H := (InnerProductSpace.toDual ℝ H).symm L
    have hfg : ∀ x : H, f x = ⟪g₀, x⟫_ℝ := fun x ↦ by
      change L x = ⟪g₀, x⟫_ℝ
      simp [g₀, InnerProductSpace.toDual_symm_apply]
    have hsub : clarkeGradSubdiff f 0 = {g₀} := by
      have hdir : ∀ v : H, clarkeDirDeriv f 0 v = (⟪g₀, v⟫_ℝ : EReal) := by
        intro v
        rw [clarkeDirDeriv_def]
        have hev : ∀ᶠ q : H × ℝ in 𝓝 (0 : H) ×ˢ 𝓝[>] (0 : ℝ),
            (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal) = (⟪g₀, v⟫_ℝ : EReal) := by
          refine Filter.mem_prod_iff.2
            ⟨Set.univ, univ_mem, Set.Ioi (0 : ℝ), self_mem_nhdsWithin, ?_⟩
          rintro ⟨y, t⟩ ⟨_, ht : 0 < t⟩
          congr 1
          rw [hfg, hfg, inner_add_right, inner_smul_right]
          have h1 : (⟪g₀, y⟫_ℝ + t * ⟪g₀, v⟫_ℝ - ⟪g₀, y⟫_ℝ) / t = ⟪g₀, v⟫_ℝ := by
            have : ⟪g₀, y⟫_ℝ + t * ⟪g₀, v⟫_ℝ - ⟪g₀, y⟫_ℝ = t * ⟪g₀, v⟫_ℝ := by ring
            rw [this, mul_div_cancel_left₀ _ (ne_of_gt ht)]
          exact h1
        rw [Filter.limsup_congr hev, Filter.limsup_const]
      ext ξ
      rw [mem_clarkeGradSubdiff_iff_forall_inner_le, Set.mem_singleton_iff]
      simp only [hdir, EReal.coe_le_coe_iff]
      refine ⟨fun h ↦ ?_, fun h v ↦ by simp [h]⟩
      have h1 := h (ξ - g₀)
      have hsq : ⟪ξ - g₀, ξ - g₀⟫_ℝ ≤ 0 := by
        rw [inner_sub_left]
        linarith
      exact sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm hsq (real_inner_self_nonneg)))
    simp only [Set.mem_singleton_iff, neg_add_eq_zero, Set.mem_univ, Set.iUnion_true,
      hsub, Set.smul_set_singleton, Set.singleton_prod_singleton]
    by_cases hg0 : g₀ = 0
    · simp only [hg0, smul_zero]
      have hf_zero : ∀ x : H, f x = 0 := fun x ↦ by simp [hfg x, hg0]
      by_cases hz : z = 0
      · refine iff_of_true ⟨0, by simp [hf_zero 0, hz]⟩ fun hmem ↦ ?_
        have hsub0 : (⋃ lam : ℝ, ({((0 : H), lam * z)} : Set (H × ℝ))) ⊆
            {((0 : H), (0 : ℝ))} := by
          rintro p hp
          simp only [Set.mem_iUnion, hz, mul_zero] at hp
          rcases hp with ⟨_, hp⟩
          exact hp
        have hcl : ((0 : H), (-1 : ℝ)) ∈ ({((0 : H), (0 : ℝ))} : Set (H × ℝ)) :=
          (isClosed_singleton (x := ((0 : H), (0 : ℝ)))).closure_subset_iff.2 hsub0 hmem
        simp at hcl
      · refine iff_of_false (fun ⟨x, hx⟩ ↦ hz (by rw [hf_zero x] at hx; exact hx.symm))
          (not_not.2 (subset_closure ?_))
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, true_and]
        exact ⟨-1 / z, by field_simp [hz]⟩
    · refine iff_of_true ⟨(z / ‖g₀‖ ^ 2) • g₀, ?_⟩ fun hmem ↦ ?_
      · rw [hfg, inner_smul_right, real_inner_self_eq_norm_sq]
        have hnorm : ‖g₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg0)
        field_simp [hnorm]
      · rw [Metric.mem_closure_iff] at hmem
        have hr : 0 < ‖g₀‖ := norm_pos_iff.2 hg0
        let ε := min (1 / 2) (‖g₀‖ / (2 * (|z| + 1)))
        have hε : 0 < ε := lt_min (by norm_num) (div_pos hr (by positivity))
        obtain ⟨p, hp_mem, hp_dist⟩ := hmem ε hε
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hp_mem
        obtain ⟨lam, rfl⟩ := hp_mem
        rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hp_dist
        have hd1 : ‖(0 : H) - lam • g₀‖ < ε := lt_of_le_of_lt (le_max_left _ _) hp_dist
        have hd2 : |-1 - lam * z| < ε := lt_of_le_of_lt (le_max_right _ _) hp_dist
        rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hd1
        have hlam_lt : |lam| < 1 / (2 * (|z| + 1)) := by
          have h1 : |lam| * ‖g₀‖ < (1 / (2 * (|z| + 1))) * ‖g₀‖ := by
            calc |lam| * ‖g₀‖ < ε := hd1
              _ ≤ ‖g₀‖ / (2 * (|z| + 1)) := min_le_right _ _
              _ = (1 / (2 * (|z| + 1))) * ‖g₀‖ := by ring
          exact lt_of_mul_lt_mul_right h1 hr.le
        have hlamz : |lam * z| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |lam| * |z| ≤ (1 / (2 * (|z| + 1))) * (|z| + 1) :=
                mul_le_mul hlam_lt.le (by linarith) (abs_nonneg z) (by positivity)
            _ = 1 / 2 := by field_simp
        have hge_half : 1 / 2 ≤ |-1 - lam * z| := by
          rw [abs_mul] at hlamz
          have h1 : |-1| ≤ |-1 - lam * z| + |lam * z| := by
            simpa [sub_add_cancel] using abs_add_le (-1 - lam * z) (lam * z)
          norm_num at h1
          linarith
        linarith [lt_of_lt_of_le hd2 (min_le_left (1 / 2) (‖g₀‖ / (2 * (|z| + 1))))]
  · exact craven_glover_Ici hf hcont z
  · have hf_neg : IsConeSublinear (Set.Ici 0) (-f) := by
      refine ⟨fun a b ha hb hab x y ↦ ?_, fun a ha x ↦ ?_⟩
      · have hc := hf.1 a b ha hb hab x y
        simp only [Set.mem_Iic] at hc
        simp only [Set.mem_Ici, Pi.neg_apply]
        linarith
      · simp [hf.2 a ha x]
    have h1 := craven_glover_Ici hf_neg hcont.neg (-z)
    have heq_ex : (∃ x : H, -(-f) x + -z ∈ Set.Ici (0 : ℝ)) ↔
        (∃ x : H, -f x + z ∈ Set.Iic (0 : ℝ)) := by
      refine exists_congr fun x ↦ ?_
      simp only [Pi.neg_apply, neg_neg, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    have heq_cl : ((0, -1) ∈ closure (⋃ lam ∈ dualRay (Set.Ici (0 : ℝ)),
          (lam • clarkeGradSubdiff (-f) 0) ×ˢ {lam * -z})) ↔
        ((0, -1) ∈ closure (⋃ lam ∈ dualRay (Set.Iic (0 : ℝ)),
          (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z})) := by
      rw [dualRay_Ici, dualRay_Iic, clarkeGradSubdiff_neg]
      have hunion : (⋃ lam ∈ Set.Ici (0 : ℝ), (lam • -clarkeGradSubdiff f 0) ×ˢ {lam * -z}) =
          (⋃ lam ∈ Set.Iic (0 : ℝ), (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z}) := by
        ext ⟨w, r⟩
        simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_Iic, Set.mem_prod, Set.mem_smul_set,
          Set.mem_neg, Set.mem_singleton_iff]
        refine ⟨fun ⟨lam, hlam, ⟨ξ, hξ, hxeq⟩, hreq⟩ ↦
          ⟨-lam, neg_nonpos.2 hlam, ⟨-ξ, by simpa using hξ, by simp [← hxeq]⟩, by linarith⟩,
          fun ⟨lam, hlam, ⟨ξ, hξ, hxeq⟩, hreq⟩ ↦
          ⟨-lam, neg_nonneg.2 hlam, ⟨-ξ, by simpa using hξ, by simp [← hxeq]⟩, by linarith⟩⟩
      rw [hunion]
    rw [xor_iff_iff_not] at h1 ⊢
    rwa [← heq_ex, ← heq_cl]
  · rw [dualRay_univ, xor_iff_iff_not]
    refine iff_of_true ⟨0, trivial⟩ fun hmem ↦ ?_
    have huniv : (⋃ lam ∈ ({0} : Set ℝ), (lam • clarkeGradSubdiff f 0) ×ˢ {lam * z}) ⊆
        ({(0, 0)} : Set (H × ℝ)) := by
      rintro ⟨w, r⟩ hp
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_prod] at hp
      rcases hp with ⟨lam, rfl, ⟨ξ, _, hreq⟩, rfl⟩
      simp [← hreq]
    have h0 : (0, -1) ∈ ({(0, 0)} : Set (H × ℝ)) :=
      isClosed_singleton.closure_subset_iff.2 huniv hmem
    simp at h0

end CravenGlover

/-! ### Gordan's and Gale's Linear Theorems of the Alternative -/

section MatrixAlternatives

private lemma dotProduct_mulVec_zero_of_transpose_mulVec_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {lam : Fin m → ℝ} (hAT : Aᵀ *ᵥ lam = 0) (x : Fin n → ℝ) :
    lam ⬝ᵥ (A *ᵥ x) = 0 := by
  calc lam ⬝ᵥ (A *ᵥ x)
      = ∑ i : Fin m, lam i * ∑ j : Fin n, A i j * x j := rfl
    _ = ∑ j : Fin n, (∑ i : Fin m, A i j * lam i) * x j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj := congr_fun hAT j
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hj
          rw [hj, zero_mul]

/-- Gordan's lemma of alternative A (`\label{theoremGordan}`, strict `<` form): for any
`m × n` real matrix `A`, either `A *ᵥ x < 0` has a solution `x : Fin n → ℝ`, or
`Aᵀ *ᵥ lam = 0, 0 ≤ lam, lam ≠ 0` has a solution `lam : Fin m → ℝ`, and never both. -/
theorem gordan_alternative_a {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Xor (∃ x : Fin n → ℝ, ∀ i : Fin m, (A *ᵥ x) i < 0)
      (∃ lam : Fin m → ℝ, 0 ≤ lam ∧ lam ≠ 0 ∧ Aᵀ *ᵥ lam = 0) := by
  rw [xor_iff_iff_not]
  refine ⟨fun ⟨x, hx⟩ ⟨lam, hlam0, hlam_ne, hAT⟩ ↦ ?_, fun hQ ↦ ?_⟩
  · have hex_pos : ∃ i₀ : Fin m, 0 < lam i₀ := by
      by_contra hall
      push Not at hall
      exact hlam_ne (funext fun i ↦ le_antisymm (hall i) (hlam0 i))
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hle : ∑ i : Fin m, lam i * (A *ᵥ x) i ≤ lam i₀ * (A *ᵥ x) i₀ := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i₀} : Finset (Fin m)))
        (fun i _ _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam0 i) (hx i).le)
      simpa using h1
    have hdot_zero : lam ⬝ᵥ (A *ᵥ x) = 0 := dotProduct_mulVec_zero_of_transpose_mulVec_zero hAT x
    have hneg : lam i₀ * (A *ᵥ x) i₀ < 0 := mul_neg_of_pos_of_neg hi₀ (hx i₀)
    change ∑ i : Fin m, lam i * (A *ᵥ x) i = 0 at hdot_zero
    linarith
  · let M : Matrix (Fin m) (Fin n ⊕ Fin n ⊕ Unit) ℝ :=
      Matrix.of fun i c ↦ match c with
        | Sum.inl j => A i j
        | Sum.inr (Sum.inl j) => -A i j
        | Sum.inr (Sum.inr ()) => 1
    let b : Fin m → ℝ := fun _ ↦ -1
    have hxor := Matrix.xor_exists_nonneg_mulVec_le M b
    rw [xor_iff_iff_not] at hxor
    have hM_sol : ∃ z : Fin n ⊕ Fin n ⊕ Unit → ℝ, 0 ≤ z ∧ M *ᵥ z ≤ b := by
      by_contra hno
      obtain ⟨lam, hlam0, hMT, hb⟩ := hxor.not_left.1 hno
      have hAT : Aᵀ *ᵥ lam = 0 := by
        ext j
        have h1 := hMT (Sum.inl j)
        have h2 := hMT (Sum.inr (Sum.inl j))
        simp only [Matrix.mulVec, Matrix.transpose_apply, M, Matrix.of_apply, dotProduct,
          Pi.zero_apply] at h1 h2 ⊢
        have h2' : ∑ x : Fin m, -A x j * lam x = -(∑ x : Fin m, A x j * lam x) := by
          simp [neg_mul, Finset.sum_neg_distrib]
        linarith
      have hlam_ne : lam ≠ 0 := by
        intro h0
        simp [b, h0] at hb
      exact hQ ⟨lam, hlam0, hlam_ne, hAT⟩
    obtain ⟨z, hz0, hMz⟩ := hM_sol
    refine ⟨fun j ↦ z (Sum.inl j) - z (Sum.inr (Sum.inl j)), fun i ↦ ?_⟩
    have hi := hMz i
    have hexp : (M *ᵥ z) i = (A *ᵥ (fun j ↦ z (Sum.inl j) - z (Sum.inr (Sum.inl j)))) i +
        z (Sum.inr (Sum.inr ())) := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, one_mul]
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ by ring
    have hs : 0 ≤ z (Sum.inr (Sum.inr ())) := hz0 (Sum.inr (Sum.inr ()))
    have hb_i : b i = -1 := rfl
    linarith

/-- Gordan's lemma of alternative A (`>` variant): either `0 < (A *ᵥ x) i` for all `i`, or
`Aᵀ *ᵥ lam = 0, 0 ≤ lam, lam ≠ 0` has a solution. -/
theorem gordan_alternative_a_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Xor (∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (A *ᵥ x) i)
      (∃ lam : Fin m → ℝ, 0 ≤ lam ∧ lam ≠ 0 ∧ Aᵀ *ᵥ lam = 0) := by
  have h := gordan_alternative_a (-A)
  have heq1 : (∃ x : Fin n → ℝ, ∀ i : Fin m, ((-A) *ᵥ x) i < 0) ↔
      (∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < (A *ᵥ x) i) := by
    refine exists_congr fun x ↦ forall_congr' fun i ↦ ?_
    simp [Matrix.neg_mulVec]
  have heq2 : (∃ lam : Fin m → ℝ, 0 ≤ lam ∧ lam ≠ 0 ∧ (-A)ᵀ *ᵥ lam = 0) ↔
      (∃ lam : Fin m → ℝ, 0 ≤ lam ∧ lam ≠ 0 ∧ Aᵀ *ᵥ lam = 0) := by
    refine exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.transpose_neg, Matrix.neg_mulVec]
  rwa [heq1, heq2] at h

/-- Gale's lemma of alternative:
for any `m × n` real matrix `A` and `b : Fin m → ℝ`, either `A *ᵥ x ≤ b` has a solution
`x : Fin n → ℝ`, or `0 ≤ lam`, `Aᵀ *ᵥ lam = 0`, `b ⬝ᵥ lam = -1` has a solution
`lam : Fin m → ℝ`, and never both. -/
theorem gale_alternative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Xor (∃ x : Fin n → ℝ, A *ᵥ x ≤ b)
      (∃ lam : Fin m → ℝ, 0 ≤ lam ∧ Aᵀ *ᵥ lam = 0 ∧ b ⬝ᵥ lam = -1) := by
  rw [xor_iff_iff_not]
  refine ⟨fun ⟨x, hx⟩ ⟨lam, hlam0, hAT, hblam⟩ ↦ ?_, fun hQ ↦ ?_⟩
  · have hle : (A *ᵥ x) ⬝ᵥ lam ≤ b ⬝ᵥ lam :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx i) (hlam0 i)
    have heq0 : (A *ᵥ x) ⬝ᵥ lam = 0 := by
      rw [dotProduct_comm]
      exact dotProduct_mulVec_zero_of_transpose_mulVec_zero hAT x
    linarith
  · let M : Matrix (Fin m) (Fin n ⊕ Fin n) ℝ :=
      Matrix.of fun i c ↦ match c with
        | Sum.inl j => A i j
        | Sum.inr j => -A i j
    have hxor := Matrix.xor_exists_nonneg_mulVec_le M b
    rw [xor_iff_iff_not] at hxor
    have hM_sol : ∃ z : Fin n ⊕ Fin n → ℝ, 0 ≤ z ∧ M *ᵥ z ≤ b := by
      by_contra hno
      obtain ⟨lam, hlam0, hMT, hb⟩ := hxor.not_left.1 hno
      have hAT : Aᵀ *ᵥ lam = 0 := by
        ext j
        have h1 := hMT (Sum.inl j)
        have h2 := hMT (Sum.inr j)
        simp only [Matrix.mulVec, Matrix.transpose_apply, M, Matrix.of_apply, dotProduct,
          Pi.zero_apply] at h1 h2 ⊢
        have h2' : ∑ x : Fin m, -A x j * lam x = -(∑ x : Fin m, A x j * lam x) := by
          simp [neg_mul, Finset.sum_neg_distrib]
        linarith
      have hc_pos : 0 < -(b ⬝ᵥ lam) := by linarith
      let lam' : Fin m → ℝ := (-(b ⬝ᵥ lam))⁻¹ • lam
      have hlam'0 : 0 ≤ lam' := fun i ↦ mul_nonneg (inv_nonneg.2 hc_pos.le) (hlam0 i)
      have hAT' : Aᵀ *ᵥ lam' = 0 := by
        rw [Matrix.mulVec_smul, hAT, smul_zero]
      have hb' : b ⬝ᵥ lam' = -1 := by
        rw [dotProduct_smul, smul_eq_mul]
        field_simp [ne_of_lt hb]
      exact hQ ⟨lam', hlam'0, hAT', hb'⟩
    obtain ⟨z, hz0, hMz⟩ := hM_sol
    refine ⟨fun j ↦ z (Sum.inl j) - z (Sum.inr j), fun i ↦ ?_⟩
    have hi := hMz i
    have hexp : (M *ᵥ z) i = (A *ᵥ (fun j ↦ z (Sum.inl j) - z (Sum.inr j))) i := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Fintype.sum_sum_type]
      rw [← Finset.sum_add_distrib]
      congr 1
      ext j
      ring
    linarith

/-- Gordan's lemma of alternative B (`\label{Gordan's lemma of alternative B}`, Stiemke's
non-trivial nonpositive alternative): for any `m × n` real matrix `A`, either `A *ᵥ x ≤ 0` with
`A *ᵥ x ≠ 0` has a solution `x : Fin n → ℝ`, or `Aᵀ *ᵥ lam = 0` has a strictly positive solution
`lam : Fin m → ℝ` (`∀ i, 0 < lam i`), and never both. -/
theorem gordan_alternative_b {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Xor (∃ x : Fin n → ℝ, A *ᵥ x ≤ 0 ∧ A *ᵥ x ≠ 0)
      (∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 < lam i) ∧ Aᵀ *ᵥ lam = 0) := by
  rw [xor_iff_iff_not]
  refine ⟨fun ⟨x, hx_le, hx_ne⟩ ⟨lam, hlam_pos, hAT⟩ ↦ ?_, fun hQ ↦ ?_⟩
  · have hex_neg : ∃ i₀ : Fin m, (A *ᵥ x) i₀ < 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext fun i ↦ le_antisymm (hx_le i) (hall i))
    obtain ⟨i₀, hi₀⟩ := hex_neg
    have hle : ∑ i : Fin m, lam i * (A *ᵥ x) i ≤ lam i₀ * (A *ᵥ x) i₀ := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i₀} : Finset (Fin m)))
        (fun i _ _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_pos i).le (hx_le i))
      simpa using h1
    have hdot_zero : lam ⬝ᵥ (A *ᵥ x) = 0 := dotProduct_mulVec_zero_of_transpose_mulVec_zero hAT x
    have hneg : lam i₀ * (A *ᵥ x) i₀ < 0 := mul_neg_of_pos_of_neg (hlam_pos i₀) hi₀
    change ∑ i : Fin m, lam i * (A *ᵥ x) i = 0 at hdot_zero
    linarith
  · by_contra hP
    have hex_mu : ∀ i₀ : Fin m, ∃ mu : Fin m → ℝ,
        0 ≤ mu ∧ Aᵀ *ᵥ mu = 0 ∧ -(Pi.single i₀ (1 : ℝ)) ⬝ᵥ mu = -1 := by
      intro i₀
      have hgale := gale_alternative A (-(Pi.single i₀ (1 : ℝ)))
      rw [xor_iff_iff_not] at hgale
      refine hgale.not_left.1 fun ⟨x, hx⟩ ↦ hP ⟨x, fun i ↦ ?_, fun h0 ↦ ?_⟩
      · have hi := hx i
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp only [Pi.zero_apply, Pi.neg_apply, Pi.single_eq_same] at hi ⊢
          linarith
        · simp only [Pi.zero_apply, Pi.neg_apply, Pi.single_eq_of_ne hii₀, neg_zero] at hi ⊢
          exact hi
      · have hi₀ := hx i₀
        rw [h0] at hi₀
        simp only [Pi.zero_apply, Pi.neg_apply, Pi.single_eq_same] at hi₀
        norm_num at hi₀
    choose mu hmu0 hmuAT hmub using hex_mu
    refine hQ ⟨∑ i₀ : Fin m, mu i₀, fun i ↦ ?_, ?_⟩
    · have hge : mu i i ≤ (∑ i₀ : Fin m, mu i₀) i := by
        rw [Finset.sum_apply]
        exact Finset.single_le_sum (fun i₀ _ ↦ hmu0 i₀ i) (Finset.mem_univ i)
      have hmuei : -(Pi.single i (1 : ℝ)) ⬝ᵥ mu i = -mu i i := by
        simp [dotProduct, Pi.single_apply]
      have hmui : mu i i = 1 := by linarith [hmub i]
      linarith
    · rw [Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun i₀ _ ↦ hmuAT i₀

/-- Gordan's lemma of alternative B (`≥` variant): either `0 ≤ A *ᵥ x` with `A *ᵥ x ≠ 0`, or
`Aᵀ *ᵥ lam = 0` has a strictly positive solution `lam : Fin m → ℝ`. -/
theorem gordan_alternative_b_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Xor (∃ x : Fin n → ℝ, 0 ≤ A *ᵥ x ∧ A *ᵥ x ≠ 0)
      (∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 < lam i) ∧ Aᵀ *ᵥ lam = 0) := by
  have h := gordan_alternative_b (-A)
  have heq1 : (∃ x : Fin n → ℝ, (-A) *ᵥ x ≤ 0 ∧ (-A) *ᵥ x ≠ 0) ↔
      (∃ x : Fin n → ℝ, 0 ≤ A *ᵥ x ∧ A *ᵥ x ≠ 0) := by
    refine exists_congr fun x ↦ ?_
    simp [Matrix.neg_mulVec]
  have heq2 : (∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 < lam i) ∧ (-A)ᵀ *ᵥ lam = 0) ↔
      (∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 < lam i) ∧ Aᵀ *ᵥ lam = 0) := by
    refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.transpose_neg, Matrix.neg_mulVec]
  rwa [heq1, heq2] at h

end MatrixAlternatives

end Papers.arxiv_2502_06479

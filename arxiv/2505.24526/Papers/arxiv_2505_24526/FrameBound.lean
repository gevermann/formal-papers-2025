module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Tight-Frame Coherence Upper Bound via the König–Tomczak-Jaegermann Constant

This module proves the general tight-frame coherence upper bound by the König–Tomczak-Jaegermann
constant $\delta_{\mathbb{K}}(n)$ over any `RCLike` scalar field `𝕜` and arbitrary (finite or
infinite) index type `ι`, specializing to finite frames (`Fin N`), sequences (`ℕ`), and uniform
weights, for Tomasz Kobos, *Spaces with the maximal projection constant revisited*
(`arXiv:2505.24526v2`), proved under standard Lean axioms.

The complete characterization of the equality case (`SatisfiesFrameBoundEquality` and
`frame_coherence_tsum_eq_konigTomczakBound_iff`, together with finite, countable, and
uniform-weight attainment characterizations) is established in
`Papers.arxiv_2505_24526.FrameBoundEquality`.

## Main declarations

- `Papers.arxiv_2505_24526.norm_inner_unit_eq_one_iff`: two unit vectors in
  `EuclideanSpace 𝕜 (Fin n)` satisfy `‖⟪v, w⟫_𝕜‖ = 1` if and only if `v = η • w` for some
  unimodular scalar `η : 𝕜` (`‖η‖ = 1`).
- `Papers.arxiv_2505_24526.summable_frame_coherence_prod`: absolute summability of
  `p ↦ t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖` on `ι × ι` for any `1`-tight frame `u` and nonnegative
  `ℓ₂`-summable weight family `t`.
- `Papers.arxiv_2505_24526.coherence_bukhCox_sandwich`: finite-dimensional Frobenius trace and
  Bukh–Cox defect sandwich inequality on the nonzero support of a `1`-tight frame.
- `Papers.arxiv_2505_24526.frame_coherence_tsum_le_konigTomczakBound`: for `2 ≤ n`, any `1`-tight
  frame `u : ι → EuclideanSpace 𝕜 (Fin n)` and nonnegative `ℓ₂`-unit weight family `t : ι → ℝ`
  satisfies `∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ≤ konigTomczakBound 𝕜 n`.
- `Papers.arxiv_2505_24526.frame_coherence_sum_le_konigTomczakBound`,
  `Papers.arxiv_2505_24526.frame_coherence_nat_tsum_le_konigTomczakBound`,
  `Papers.arxiv_2505_24526.frame_coherence_uniform_sum_le_konigTomczakBound`: specializations to
  `ι = Fin N`, `ι = ℕ`, and uniform weights `t i = 1 / √N`.

## Source correspondence

Corresponds to the upper-bound half of Theorem 1.1 (`\label{twrbound}`, lines 115–119), Section 2
(`\label{seceqcond}`, lines 172–243), and Remark 2.1 (`\label{remprojconst}`, lines 296–299) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open Matrix
open scoped InnerProductSpace ComplexConjugate

/-! ### 1. Projective Collinearity of Unit Vectors -/

section UnitCollinearity

/-- If two unit vectors `v, w` in `EuclideanSpace 𝕜 (Fin n)` satisfy `‖⟪v, w⟫_𝕜‖ = 1`, then
`v = ⟪w, v⟫_𝕜 • w`. -/
theorem eq_inner_smul_of_norm_inner_eq_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {v w : EuclideanSpace 𝕜 (Fin n)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ‖⟪v, w⟫_𝕜‖ = 1) :
    v = ⟪w, v⟫_𝕜 • w := by
  have hc_norm : ‖⟪w, v⟫_𝕜‖ = 1 := by rwa [norm_inner_symm]
  have hdiff : ‖v - ⟪w, v⟫_𝕜 • w‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [map_sub, inner_self_eq_norm_sq]
    have h1 : RCLike.re ⟪v, ⟪w, v⟫_𝕜 • w⟫_𝕜 = 1 := by
      rw [inner_smul_right, ← inner_conj_symm w v, RCLike.conj_mul, hvw, RCLike.ofReal_one,
        one_pow, RCLike.one_re]
    have h2 : RCLike.re ⟪⟪w, v⟫_𝕜 • w, v⟫_𝕜 = 1 := by
      rw [← inner_conj_symm (⟪w, v⟫_𝕜 • w) v, RCLike.conj_re, h1]
    have hsw : ‖⟪w, v⟫_𝕜 • w‖ = 1 := by rw [norm_smul, hc_norm, hw, one_mul]
    rw [hv, hsw, h1, h2]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- Two unit vectors `v, w` in `EuclideanSpace 𝕜 (Fin n)` satisfy `‖⟪v, w⟫_𝕜‖ = 1` if and only if
`v = η • w` for some unimodular scalar `η : 𝕜` (`‖η‖ = 1`). -/
theorem norm_inner_unit_eq_one_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {v w : EuclideanSpace 𝕜 (Fin n)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪v, w⟫_𝕜‖ = 1 ↔ ∃ η : 𝕜, ‖η‖ = 1 ∧ v = η • w := by
  refine ⟨fun hvw ↦ ⟨⟪w, v⟫_𝕜, by rwa [norm_inner_symm],
    eq_inner_smul_of_norm_inner_eq_one hv hw hvw⟩, ?_⟩
  rintro ⟨η, hη, rfl⟩
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, hη, one_mul, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, hw, one_pow, RCLike.ofReal_one, norm_one]

/-- Normalizing any nonzero vector `x` in `EuclideanSpace 𝕜 (Fin n)` by `‖x‖⁻¹` produces a unit
vector. -/
theorem norm_inv_norm_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ≠ 0) : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

end UnitCollinearity

/-! ### 2. Summability and Cauchy–Schwarz Estimates for `1`-Tight Frames -/

section SummabilityHelpers

private lemma norm_inner_real_smul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : EuclideanSpace 𝕜 (Fin n)) :
    ‖⟪a • x, b • y⟫_𝕜‖ = a * b * ‖⟪x, y⟫_𝕜‖ := by
  rw [← algebraMap_smul 𝕜 a x, ← algebraMap_smul 𝕜 b y, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul]
  simp only [RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg ha, abs_of_nonneg hb]
  ring

/-- Restricting a summable nonnegative real family `f : α → ℝ` to a subtype `{a : α // P a}`
preserves summability and does not increase the `tsum`. -/
theorem summable_subtype_of_nonneg {α : Type*} {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : Summable f) (P : α → Prop) :
    Summable (fun x : {a : α // P a} ↦ f x.1) ∧
      (∑' x : {a : α // P a}, f x.1) ≤ ∑' a : α, f a := by
  let emb : {a : α // P a} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hfin (s : Finset {a : α // P a}) : (∑ x ∈ s, f x.1) ≤ ∑' a : α, f a := by
    calc ∑ x ∈ s, f x.1 = ∑ a ∈ s.map emb, f a := (Finset.sum_map s emb f).symm
      _ ≤ ∑' a : α, f a := hf.sum_le_tsum (s.map emb) fun a _ ↦ hf0 a
  have hsum : Summable (fun x : {a : α // P a} ↦ f x.1) :=
    summable_of_sum_le (fun x ↦ hf0 x.1) hfin
  exact ⟨hsum, le_of_tendsto' hsum.hasSum hfin⟩

/-- For any `1`-tight frame `u` and nonnegative `ℓ₂`-summable weight family `t`, the weighted norms
`t i * ‖u i‖` are summable. -/
theorem summable_mul_norm_of_hasTightFrameConstant {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_sq : Summable (fun i ↦ (t i) ^ 2)) :
    Summable (fun i : ι ↦ t i * ‖u i‖) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ht_nonneg i) (norm_nonneg _))
    (fun i ↦ show t i * ‖u i‖ ≤ (1 / 2 : ℝ) * ((t i) ^ 2 + ‖u i‖ ^ 2) by
      nlinarith [sq_nonneg (t i - ‖u i‖)]) ?_
  exact (ht_sq.add hu.hasSum_norm_sq.summable).mul_left (1 / 2 : ℝ)

/-- Cauchy–Schwarz bound `(∑' i, t i * ‖u i‖) ^ 2 ≤ (∑' i, (t i) ^ 2) * n` for a `1`-tight frame
`u` and nonnegative `ℓ₂`-summable weight family `t`. -/
theorem sq_tsum_mul_norm_le_of_hasTightFrameConstant {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_sq : Summable (fun i ↦ (t i) ^ 2)) :
    (∑' i : ι, t i * ‖u i‖) ^ 2 ≤ (∑' i : ι, (t i) ^ 2) * (n : ℝ) := by
  have hsum_tu := summable_mul_norm_of_hasTightFrameConstant hu ht_nonneg ht_sq
  have hu_sq := hu.hasSum_norm_sq.summable
  have hfin (s : Finset ι) :
      (∑ i ∈ s, t i * ‖u i‖) ^ 2 ≤ (∑' i : ι, (t i) ^ 2) * (n : ℝ) := by
    calc (∑ i ∈ s, t i * ‖u i‖) ^ 2
        ≤ (∑ i ∈ s, (t i) ^ 2) * (∑ i ∈ s, ‖u i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq s t (fun i ↦ ‖u i‖)
      _ ≤ (∑' i : ι, (t i) ^ 2) * (∑' i : ι, ‖u i‖ ^ 2) :=
          mul_le_mul (ht_sq.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
            (hu_sq.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ = (∑' i : ι, (t i) ^ 2) * (n : ℝ) := by rw [hu.tsum_norm_sq]
  exact le_of_tendsto' ((continuous_pow 2).continuousAt.tendsto.comp hsum_tu.hasSum) hfin

/-- Product summability of `p ↦ t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖` on `ι × ι` for any `1`-tight
frame `u` and nonnegative `ℓ₂`-summable weight family `t`. -/
theorem summable_frame_coherence_prod {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_sq : Summable (fun i ↦ (t i) ^ 2)) :
    Summable (fun p : ι × ι ↦ t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) := by
  have htu := summable_mul_norm_of_hasTightFrameConstant hu ht_nonneg ht_sq
  have hprod := Summable.mul_of_nonneg htu htu
    (fun i ↦ mul_nonneg (ht_nonneg i) (norm_nonneg _))
    (fun i ↦ mul_nonneg (ht_nonneg i) (norm_nonneg _))
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (mul_nonneg (ht_nonneg p.1) (ht_nonneg p.2)) (norm_nonneg _))
    (fun p ↦ ?_) hprod
  have hcs : ‖⟪u p.2, u p.1⟫_𝕜‖ ≤ ‖u p.1‖ * ‖u p.2‖ := by
    rw [norm_inner_symm]; exact norm_inner_le_norm (u p.1) (u p.2)
  calc t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖
      ≤ t p.1 * t p.2 * (‖u p.1‖ * ‖u p.2‖) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (ht_nonneg p.1) (ht_nonneg p.2))
    _ = (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖) := by ring

/-- Discarding zero vectors from a `1`-tight frame preserves `HasTightFrameConstant 𝕜 1`. -/
theorem hasTightFrameConstant_subtype_ne_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    HasTightFrameConstant 𝕜 1 (fun i : {i : ι // u i ≠ 0} ↦ u i.1) := by
  rw [hasTightFrameConstant_iff] at hu ⊢
  intro x
  let s : Set ι := {i : ι | u i ≠ 0}
  change HasSum ((fun i : ι ↦ (1 : 𝕜) • ⟪u i, x⟫_𝕜 • u i) ∘ @Subtype.val ι (· ∈ s)) x
  refine (hasSum_subtype_iff_of_support_subset (s := s) ?_).mpr (hu x)
  intro i hi; change u i ≠ 0; intro huz; exact hi (by simp [huz])

/-- Restricting the pairwise frame-coherence series to the nonzero subtype `{i : ι // u i ≠ 0}`
leaves its `tsum` unchanged. -/
theorem tsum_frame_coherence_eq_subtype {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    (u : ι → EuclideanSpace 𝕜 (Fin n)) (t : ι → ℝ) :
    (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) =
      ∑' p : {i : ι // u i ≠ 0} × {i : ι // u i ≠ 0},
        t p.1.1 * t p.2.1 * ‖⟪u p.2.1, u p.1.1⟫_𝕜‖ := by
  let S : Set (ι × ι) := {p | u p.1 ≠ 0 ∧ u p.2 ≠ 0}
  have hsupp : Function.support (fun p : ι × ι ↦ t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) ⊆ S :=
    fun p hp ↦ ⟨fun h1 ↦ hp (by simp [h1]), fun h2 ↦ hp (by simp [h2])⟩
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let e : {i : ι // u i ≠ 0} × {i : ι // u i ≠ 0} ≃ S :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.tsum_eq fun p : S ↦ t p.1.1 * t p.1.2 * ‖⟪u p.1.2, u p.1.1⟫_𝕜‖).symm

private lemma summable_prod_of_hasSum_fiber {α β : Type*} {f : α × β → ℝ} {g : α → ℝ} {S : ℝ}
    (hf_nonneg : ∀ p, 0 ≤ f p) (hfiber : ∀ a, HasSum (fun b ↦ f (a, b)) (g a))
    (hg : HasSum g S) : HasSum f S := by
  have hg_nonneg (a : α) : 0 ≤ g a :=
    (hfiber a).tsum_eq ▸ tsum_nonneg fun b ↦ hf_nonneg (a, b)
  have hf_sum : Summable f := by
    refine summable_of_sum_le (fun p ↦ hf_nonneg p) (c := S) fun s ↦ ?_
    classical
    let sA : Finset α := s.image Prod.fst
    let sB : Finset β := s.image Prod.snd
    have hsub : s ⊆ sA ×ˢ sB := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ s, f p
        ≤ ∑ p ∈ sA ×ˢ sB, f p := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nonneg _
      _ = ∑ a ∈ sA, ∑ b ∈ sB, f (a, b) := Finset.sum_product sA sB f
      _ ≤ ∑ a ∈ sA, g a := Finset.sum_le_sum fun a _ ↦
            (hfiber a).summable.sum_le_tsum sB (fun b _ ↦ hf_nonneg (a, b)) |>.trans_eq
              (hfiber a).tsum_eq
      _ ≤ S := hg.summable.sum_le_tsum sA (fun a _ ↦ hg_nonneg a) |>.trans_eq hg.tsum_eq
  have htsum : ∑' p, f p = S := by
    rw [hf_sum.tsum_prod' fun a ↦ (hfiber a).summable]
    simp_rw [(hfiber _).tsum_eq]
    exact hg.tsum_eq
  exact htsum ▸ hf_sum.hasSum

private lemma tsum_sq_coherence_le_tsum_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {ι : Type*}
    {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_sq : Summable (fun i ↦ (t i) ^ 2))
    (h_unit : ∀ i : ι, u i ≠ 0) :
    Summable (fun p : ι × ι ↦
        (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖) *
          ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2) ∧
      (∑' p : ι × ι,
          (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖) *
            ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2) ≤
        ∑' i : ι, (t i) ^ 2 := by
  let f1 : ι × ι → ℝ := fun p ↦ (t p.1 / ‖u p.1‖) ^ 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2
  have hf1_fiber (i : ι) : HasSum (fun j ↦ f1 (i, j)) ((t i) ^ 2) := by
    have hparseval := (hu.hasSum_norm_inner_sq (u i)).mul_left ((t i / ‖u i‖) ^ 2)
    have hval : (t i / ‖u i‖) ^ 2 * ‖u i‖ ^ 2 = (t i) ^ 2 := by
      have hn0 : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr (h_unit i)
      field_simp [hn0]
    rwa [hval] at hparseval
  have hf1 : HasSum f1 (∑' i : ι, (t i) ^ 2) :=
    summable_prod_of_hasSum_fiber (fun _ ↦ by positivity) hf1_fiber ht_sq.hasSum
  let f2 : ι × ι → ℝ := fun p ↦ f1 p.swap
  have hf2 : HasSum f2 (∑' i : ι, (t i) ^ 2) := (Equiv.prodComm ι ι).hasSum_iff.mpr hf1
  have hmaj : HasSum (fun p : ι × ι ↦ (1 / 2 : ℝ) * (f1 p + f2 p)) (∑' i : ι, (t i) ^ 2) := by
    have hadd := (hf1.add hf2).mul_left (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * ((∑' i : ι, (t i) ^ 2) + ∑' i : ι, (t i) ^ 2) =
      ∑' i : ι, (t i) ^ 2 by ring] at hadd
  let g : ι × ι → ℝ := fun p ↦
    (t p.1 * ‖u p.1‖) * (t p.2 * ‖u p.2‖) *
      ‖⟪(‖u p.2‖⁻¹ : ℝ) • u p.2, (‖u p.1‖⁻¹ : ℝ) • u p.1⟫_𝕜‖ ^ 2
  have hg_le (p : ι × ι) : g p ≤ (1 / 2 : ℝ) * (f1 p + f2 p) := by
    have h1 : ‖u p.1‖ ≠ 0 := norm_ne_zero_iff.mpr (h_unit p.1)
    have h2 : ‖u p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (h_unit p.2)
    have hgp : g p = (t p.1 / ‖u p.1‖) * (t p.2 / ‖u p.2‖) * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 := by
      dsimp [g]
      rw [norm_inner_real_smul (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))]
      field_simp [h1, h2]
    have hf2p : f2 p = (t p.2 / ‖u p.2‖) ^ 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ^ 2 := by
      dsimp [f2, f1]; rw [norm_inner_symm]
    rw [hgp]; dsimp [f1]; rw [hf2p]
    have hamgm : (t p.1 / ‖u p.1‖) * (t p.2 / ‖u p.2‖) ≤
        (1 / 2 : ℝ) * ((t p.1 / ‖u p.1‖) ^ 2 + (t p.2 / ‖u p.2‖) ^ 2) := by
      nlinarith [sq_nonneg (t p.1 / ‖u p.1‖ - t p.2 / ‖u p.2‖)]
    nlinarith [sq_nonneg ‖⟪u p.2, u p.1⟫_𝕜‖]
  have hg_nonneg (p : ι × ι) : 0 ≤ g p :=
    mul_nonneg (mul_nonneg (mul_nonneg (ht_nonneg p.1) (norm_nonneg _))
      (mul_nonneg (ht_nonneg p.2) (norm_nonneg _))) (sq_nonneg _)
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hmaj.summable
  exact ⟨hg_sum, (Summable.tsum_le_tsum hg_le hg_sum hmaj.summable).trans_eq hmaj.tsum_eq⟩

end SummabilityHelpers

/-! ### 3. Real Frobenius Subspace of Hermitian Matrices and Finite-Rank Trace Bound -/

section FrobeniusTraceBound

/-- The real vector space of `n × n` Hermitian matrices (`Mᴴ = M`) over `𝕜`, of real dimension
`Matrix.gerzonBound 𝕜 n`. -/
def hermitianSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) where
  carrier := {M | Mᴴ = M}
  add_mem' ha hb := by rw [Set.mem_ofPred_eq, Matrix.conjTranspose_add, ha, hb]
  zero_mem' := Matrix.conjTranspose_zero
  smul_mem' c M hM := by
    change (c • M)ᴴ = c • M
    ext r s
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
      star_mul', RCLike.star_def, RCLike.conj_ofReal]
    have hMsr : star (M s r) = M r s := congrFun (congrFun (show Mᴴ = M from hM) r) s
    rw [RCLike.star_def] at hMsr
    rw [hMsr, mul_comm]

private noncomputable def hermitianSubmoduleEquiv (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    hermitianSubmodule 𝕜 n ≃ₗ[ℝ]
      (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) where
  toFun M := (fun i ↦ RCLike.re (M.1 i i), fun p ↦ M.1 p.1.1 p.1.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp [RCLike.real_smul_eq_coe_mul]
  invFun du :=
    ⟨Matrix.of fun r s ↦
        if hlt : r < s then du.2 ⟨(r, s), hlt⟩
        else if hgt : s < r then star (du.2 ⟨(s, r), hgt⟩)
        else (du.1 r : 𝕜),
      by
        change Matrix.conjTranspose _ = _
        ext r s
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
        rcases lt_trichotomy r s with hlt | rfl | hgt
        · simp [hlt, lt_asymm hlt]
        · simp [RCLike.star_def]
        · simp [hgt, lt_asymm hgt]⟩
  left_inv M := by
    have hM : (M.1)ᴴ = M.1 := M.2
    ext r s
    simp only [Matrix.of_apply]
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · simp [hlt]
    · simp only [lt_irrefl, ↓reduceDIte]
      exact RCLike.conj_eq_iff_re.mp
        (by simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hM r) r)
    · simp only [lt_asymm hgt, ↓reduceDIte, hgt]
      exact congrFun (congrFun hM r) s
  right_inv du := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun p ↦ ?_)
    · simp
    · simp [p.2]

private lemma card_strictUpperTriangular (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hLU : L.card = U.card :=
    Finset.card_bij (fun p _ ↦ p.swap) (fun ⟨_, _⟩ hp ↦ by simp_all [U, L])
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun ⟨i, j⟩ hp ↦ ⟨(j, i), by simp_all [U, L], rfl⟩)
  have hdisj : Disjoint U L := Finset.disjoint_left.mpr fun _ hU hL ↦
    lt_asymm (by simpa [U] using hU) (by simpa [L] using hL)
  have huniv : U ∪ L = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_offDiag,
      true_and]
    exact ne_iff_lt_or_gt.symm
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_union_of_disjoint hdisj, hLU, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin] at hcard
  rw [Fintype.card_subtype]
  change U.card = n * (n - 1) / 2
  have hmul : n * (n - 1) = U.card * 2 := by
    rcases n with _ | m
    · simp at hcard ⊢; omega
    · simp [Nat.mul_succ] at hcard ⊢; omega
  rw [hmul, Nat.mul_div_cancel _ zero_lt_two]

private lemma finrank_real_rclike (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = if (RCLike.I : 𝕜) = 0 then 1 else 2 := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · simp only [hI, ↓reduceIte]
    let e : 𝕜 ≃ₗ[ℝ] ℝ :=
      { toFun := RCLike.re
        map_add' := map_add RCLike.re
        map_smul' := fun _ _ ↦ by simp [RCLike.real_smul_eq_coe_mul]
        invFun := fun r ↦ (r : 𝕜)
        left_inv := fun z ↦ by simpa [hI] using RCLike.re_add_im z
        right_inv := RCLike.ofReal_re }
    rw [e.finrank_eq, Module.finrank_self]
  · simp only [hI, ↓reduceIte]
    have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    let e : 𝕜 ≃ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun z ↦ (RCLike.re z, RCLike.im z)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp [RCLike.real_smul_eq_coe_mul]
        invFun := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
        left_inv := RCLike.re_add_im
        right_inv := fun p ↦ by ext <;> simp [RCLike.I_re, himI] }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The real dimension of `hermitianSubmodule 𝕜 n` equals `Matrix.gerzonBound 𝕜 n`. -/
theorem finrank_hermitianSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Module.finrank ℝ (hermitianSubmodule 𝕜 n) = Matrix.gerzonBound 𝕜 n := by
  rw [(hermitianSubmoduleEquiv 𝕜 n).finrank_eq, Module.finrank_prod,
    Module.finrank_pi (R := ℝ), Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, card_strictUpperTriangular n, finrank_real_rclike 𝕜,
    Matrix.gerzonBound_def]
  rcases n with _ | m
  · split_ifs <;> simp
  · obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
    have hk1 : (m + 1) * m = 2 * k := by nlinarith
    have hk2 : (m + 1) * (m + 1 + 1) = 2 * (k + m + 1) := by nlinarith
    split_ifs
    · rw [Nat.add_sub_cancel, hk1, hk2, Nat.mul_div_cancel_left _ two_pos,
        Nat.mul_div_cancel_left _ two_pos]
      omega
    · rw [Nat.add_sub_cancel, hk1, Nat.mul_div_cancel_left _ two_pos]
      nlinarith

/-- Rank-one Hermitian outer-product matrix `v vᴴ` of a vector `v : EuclideanSpace 𝕜 (Fin n)`. -/
def rankOneMatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.vecMulVec (fun r ↦ v r) (fun r ↦ star (v r))

/-- Defining formula for `rankOneMatrix`. -/
theorem rankOneMatrix_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) :
    rankOneMatrix v = Matrix.vecMulVec (fun r ↦ v r) (fun r ↦ star (v r)) := by rfl

@[simp, grind =]
theorem rankOneMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n))
    (r s : Fin n) : rankOneMatrix v r s = v r * star (v s) := by rfl

private lemma rankOneMatrix_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) : (rankOneMatrix v)ᴴ = rankOneMatrix v := by
  simp only [rankOneMatrix, Matrix.conjTranspose_vecMulVec]
  congr 1; ext r; simp

/-- `rankOneMatrix v` packaged as an element of `hermitianSubmodule 𝕜 n`. -/
def rankOneHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) :
    hermitianSubmodule 𝕜 n :=
  ⟨rankOneMatrix v, rankOneMatrix_conjTranspose v⟩

@[simp, grind =]
theorem rankOneHermitian_coe {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) :
    (rankOneHermitian v : Matrix (Fin n) (Fin n) 𝕜) = rankOneMatrix v := by rfl

/-- The `n × n` identity matrix packaged as an element of `hermitianSubmodule 𝕜 n`. -/
def oneHermitian (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : hermitianSubmodule 𝕜 n :=
  ⟨1, Matrix.conjTranspose_one⟩

@[simp, grind =]
theorem oneHermitian_coe (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (oneHermitian 𝕜 n : Matrix (Fin n) (Fin n) 𝕜) = 1 := by rfl

/-- Multiplying a vector by a unimodular scalar leaves its rank-one outer product unchanged. -/
theorem rankOneMatrix_smul_of_norm_eq_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {η : 𝕜} (hη : ‖η‖ = 1) (w : EuclideanSpace 𝕜 (Fin n)) :
    rankOneMatrix (η • w) = rankOneMatrix w := by
  have hη1 : star η * η = 1 := by
    rw [RCLike.star_def, RCLike.conj_mul, hη, RCLike.ofReal_one, one_pow]
  ext r s
  simp only [rankOneMatrix_apply, PiLp.smul_apply, smul_eq_mul, star_mul]
  linear_combination (w r * star (w s)) * hη1

private lemma re_trace_conjTranspose_mul_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v w : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ((rankOneMatrix v)ᴴ * rankOneMatrix w).trace = ‖⟪v, w⟫_𝕜‖ ^ 2 := by
  rw [rankOneMatrix_conjTranspose, rankOneMatrix_def, rankOneMatrix_def,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec]
  have hdot1 : (fun r ↦ star (v r)) ⬝ᵥ (fun r ↦ w r) = ⟪v, w⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdot2 : (fun r ↦ v r) ⬝ᵥ (fun r ↦ star (w r)) = conj ⟪v, w⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [dotProduct_smul, smul_eq_mul, hdot1, hdot2, RCLike.mul_conj, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private lemma re_trace_one_mul_rankOne {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ((1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ * rankOneMatrix v).trace = ‖v‖ ^ 2 := by
  rw [Matrix.conjTranspose_one, Matrix.one_mul, rankOneMatrix_def, Matrix.trace_vecMulVec]
  have hdot : (fun r ↦ v r) ⬝ᵥ (fun r ↦ star (v r)) = ⟪v, v⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
  rw [hdot, inner_self_eq_norm_sq]

/-- Finite-rank symmetric trace Cauchy–Schwarz inequality on `EuclideanSpace ℝ α`: for any symmetric
kernel `A : α → α → ℝ` whose linear operator `L` has `Module.finrank ℝ (LinearMap.range L) ≤ r`,
`(∑ i, A i i) ^ 2 ≤ r * ∑ i, ∑ j, (A i j) ^ 2`. -/
private lemma sq_trace_le_mul_sum_sq_of_symm {α : Type*} [Fintype α] (A : α → α → ℝ)
    (hA : ∀ i j, A i j = A j i) {r : ℕ}
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hfin : Module.finrank ℝ W ≤ r) (S : W →ₗ[ℝ] EuclideanSpace ℝ α)
    (hcol : ∀ j : α, ∃ y : W, ∀ i : α, (S y) i = A i j) :
    (∑ i : α, A i i) ^ 2 ≤ (r : ℝ) * ∑ i : α, ∑ j : α, (A i j) ^ 2 := by
  classical
  let L : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : α, A i j * x j
      map_add' := fun _ _ ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext i; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          mul_left_comm, Finset.mul_sum] }
  have hL_symm (x y : EuclideanSpace ℝ α) : ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, L, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ i : α, y i * ∑ j : α, A i j * x j
        = ∑ i : α, ∑ j : α, y i * (A i j * x j) := by simp_rw [Finset.mul_sum]
      _ = ∑ j : α, ∑ i : α, x j * (A j i * y i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA i j]; ring
      _ = ∑ j : α, (∑ i : α, A j i * y i) * x j :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_comm]
  choose Y hY using hcol
  have hrange_sub : LinearMap.range L ≤ LinearMap.range S := by
    rintro _ ⟨x, rfl⟩
    refine ⟨∑ j : α, x j • Y j, ?_⟩
    ext i
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hY, L, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let U : Submodule ℝ (EuclideanSpace ℝ α) := LinearMap.range L
  let q : ℕ := Module.finrank ℝ U
  have hq_le : q ≤ r :=
    (Submodule.finrank_mono hrange_sub).trans (LinearMap.finrank_range_le S |>.trans hfin)
  let e : OrthonormalBasis (Fin q) ℝ U := stdOrthonormalBasis ℝ U
  let δ : α → EuclideanSpace ℝ α := fun i ↦ EuclideanSpace.single i 1
  have hL_δ (j i : α) : (L (δ j)) i = A i j := by simp [L, δ, PiLp.single_apply]
  have hinner_δ (z : EuclideanSpace ℝ α) (i : α) : ⟪z, δ i⟫_ℝ = z i := by
    rw [PiLp.inner_apply]; simp [δ, PiLp.single_apply]
  have hexpand (x : EuclideanSpace ℝ α) :
      L x = ∑ k : Fin q, ⟪L (e k : EuclideanSpace ℝ α), x⟫_ℝ • (e k : EuclideanSpace ℝ α) := by
    let u : U := ⟨L x, ⟨x, rfl⟩⟩
    have hrepr := congrArg U.subtype (e.sum_repr u)
    simp only [map_sum, map_smul, Submodule.coe_subtype, OrthonormalBasis.repr_apply_apply] at hrepr
    exact hrepr.symm.trans (Finset.sum_congr rfl fun k _ ↦
      congrArg (· • (e k : EuclideanSpace ℝ α)) (hL_symm (e k : EuclideanSpace ℝ α) x).symm)
  have htrace :
      (∑ i : α, A i i) =
        ∑ k : Fin q, ⟪(e k : EuclideanSpace ℝ α), L (e k : EuclideanSpace ℝ α)⟫_ℝ := by
    have hdiag (i : α) :
        A i i = ∑ k : Fin q, (L (e k : EuclideanSpace ℝ α)) i * (e k : EuclideanSpace ℝ α) i := by
      rw [← hL_δ i i, hexpand (δ i)]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hinner_δ]
    simp_rw [hdiag]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [PiLp.inner_apply]; simp
  have hnorm_sq :
      (∑ i : α, ∑ j : α, (A i j) ^ 2) =
        ∑ k : Fin q, ‖L (e k : EuclideanSpace ℝ α)‖ ^ 2 := by
    have hrow (i : α) :
        (∑ j : α, (A i j) ^ 2) = ∑ k : Fin q, ((L (e k : EuclideanSpace ℝ α)) i) ^ 2 := by
      have hsym_row : (∑ j : α, (A i j) ^ 2) = ‖L (δ i)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, hL_δ i j, hA j i]
      let ui : U := ⟨L (δ i), ⟨δ i, rfl⟩⟩
      rw [hsym_row]; change ‖ui‖ ^ 2 = _; rw [← e.sum_sq_norm_inner_right ui]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : ⟪e k, ui⟫_ℝ = (L (e k : EuclideanSpace ℝ α)) i := by
        change ⟪(e k : EuclideanSpace ℝ α), L (δ i)⟫_ℝ = _
        rw [← hL_symm (e k : EuclideanSpace ℝ α) (δ i), hinner_δ]
      rw [hk, Real.norm_eq_abs, sq_abs]
    simp_rw [hrow]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
  have habs_trace : |∑ i : α, A i i| ≤ ∑ k : Fin q, ‖L (e k : EuclideanSpace ℝ α)‖ := by
    rw [htrace]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    calc |⟪(e k : EuclideanSpace ℝ α), L (e k : EuclideanSpace ℝ α)⟫_ℝ|
        = ‖⟪(e k : EuclideanSpace ℝ α), L (e k : EuclideanSpace ℝ α)⟫_ℝ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖(e k : EuclideanSpace ℝ α)‖ * ‖L (e k : EuclideanSpace ℝ α)‖ := norm_inner_le_norm _ _
      _ = ‖L (e k : EuclideanSpace ℝ α)‖ := by
          have hek : ‖(e k : EuclideanSpace ℝ α)‖ = 1 := e.orthonormal.1 k
          rw [hek, one_mul]
  calc (∑ i : α, A i i) ^ 2
      = |∑ i : α, A i i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k : Fin q, ‖L (e k : EuclideanSpace ℝ α)‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_trace 2
    _ ≤ (q : ℝ) * ∑ k : Fin q, ‖L (e k : EuclideanSpace ℝ α)‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
          (f := fun k ↦ ‖L (e k : EuclideanSpace ℝ α)‖)
    _ = (q : ℝ) * ∑ i : α, ∑ j : α, (A i j) ^ 2 := by rw [hnorm_sq]
    _ ≤ (r : ℝ) * ∑ i : α, ∑ j : α, (A i j) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_le)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Series trace inequality on an index type `I` of unit vectors `v : I → EuclideanSpace 𝕜 (Fin n)`
with summable nonnegative weights `w : I → ℝ`: for `W = span_ℝ ({I_n} ∪ {v_i v_i^*})` of real
dimension `r`, `((a - b) * ∑' i, w i)^2 ≤ r * ∑' p, w p.1 * w p.2 * (a * ‖⟪v p.2, v p.1⟫‖^2 - b)^2`.
-/
private lemma sq_tsum_le_finrank_mul_tsum_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {I : Type*}
    (v : I → EuclideanSpace 𝕜 (Fin n)) (hv : ∀ i, ‖v i‖ = 1)
    {w : I → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w) (a b : ℝ) :
    let W : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
      Submodule.span ℝ (insert (oneHermitian 𝕜 n) (Set.range fun i ↦ rankOneHermitian (v i)))
    Summable (fun p : I × I ↦ w p.1 * w p.2 * (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b) ^ 2) ∧
      ((a - b) * ∑' i : I, w i) ^ 2 ≤
        (Module.finrank ℝ W : ℝ) *
          ∑' p : I × I, w p.1 * w p.2 * (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b) ^ 2 := by
  intro W
  let g : I × I → ℝ := fun p ↦ w p.1 * w p.2 * (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b) ^ 2
  have hg_sum : Summable g := by
    have hww := Summable.mul_of_nonneg hw_sum hw_sum hw_nonneg hw_nonneg
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2)) (sq_nonneg _))
      (fun p ↦ ?_) (hww.mul_right ((|a| + |b|) ^ 2))
    have hcs : ‖⟪v p.2, v p.1⟫_𝕜‖ ≤ 1 := by
      calc ‖⟪v p.2, v p.1⟫_𝕜‖ ≤ ‖v p.2‖ * ‖v p.1‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hv p.2, hv p.1, one_mul]
    have hcs2 : ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪v p.2, v p.1⟫_𝕜]
    have hab : |a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b| ≤ |a| + |b| := by
      calc |a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b|
          ≤ |a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2| + |b| := abs_sub _ _
        _ = |a| * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 + |b| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪v p.2, v p.1⟫_𝕜‖)]
        _ ≤ |a| + |b| := by nlinarith [abs_nonneg a]
    have hsq : (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b) ^ 2 ≤ (|a| + |b|) ^ 2 := by
      rw [← sq_abs (a * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2))
  refine ⟨hg_sum, ?_⟩
  let r : ℕ := Module.finrank ℝ W
  have hfin (F : Finset I) : ((a - b) * ∑ i ∈ F, w i) ^ 2 ≤ (r : ℝ) * ∑' p : I × I, g p := by
    classical
    let A : F → F → ℝ := fun i j ↦ √(w i.1 * w j.1) * (a * ‖⟪v j.1, v i.1⟫_𝕜‖ ^ 2 - b)
    have hAsym (i j : F) : A i j = A j i := by
      dsimp [A]; rw [mul_comm (w i.1) (w j.1), norm_inner_symm]
    let S : W →ₗ[ℝ] EuclideanSpace ℝ F :=
      { toFun := fun X ↦ WithLp.toLp 2 fun i : F ↦
          √(w i.1) * RCLike.re ((X.1.1)ᴴ * rankOneMatrix (v i.1)).trace
        map_add' := fun _ _ ↦ by
          ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Submodule.coe_add,
            Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, map_add, mul_add]
        map_smul' := fun c X ↦ by
          ext i
          have hcm : ((c • X).1.1)ᴴ = c • (X.1.1)ᴴ := by
            rw [show ((c • X).1.1)ᴴ = (c • X).1.1 from (c • X).1.2,
              show (X.1.1)ᴴ = X.1.1 from X.1.2]; rfl
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [hcm, Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
            RCLike.re_ofReal_mul]; ring }
    have hone_mem : oneHermitian 𝕜 n ∈ W := Submodule.subset_span (Set.mem_insert _ _)
    have hP_mem (j : I) : rankOneHermitian (v j) ∈ W :=
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    have hcol (j : F) : ∃ y : W, ∀ i : F, (S y) i = A i j := by
      let x₁ : W := ⟨rankOneHermitian (v j.1), hP_mem j.1⟩
      let x₂ : W := ⟨oneHermitian 𝕜 n, hone_mem⟩
      refine ⟨√(w j.1) • (a • x₁ + (-b) • x₂), fun i ↦ ?_⟩
      have hexp : S (√(w j.1) • (a • x₁ + (-b) • x₂)) =
          √(w j.1) • (a • S x₁ + (-b) • S x₂) := by
        rw [S.map_smul, S.map_add, S.map_smul, S.map_smul]
      rw [hexp]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, S,
        LinearMap.coe_mk, AddHom.coe_mk, x₁, x₂]
      change √(w j.1) *
          (a * (√(w i.1) * RCLike.re ((rankOneMatrix (v j.1))ᴴ * rankOneMatrix (v i.1)).trace) +
            (-b) * (√(w i.1) * RCLike.re ((1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
              rankOneMatrix (v i.1)).trace)) = A i j
      rw [re_trace_conjTranspose_mul_rankOne, re_trace_one_mul_rankOne, hv i.1, one_pow]
      dsimp [A]; rw [mul_comm (w i.1) (w j.1), Real.sqrt_mul (hw_nonneg j.1)]; ring
    have htr := sq_trace_le_mul_sum_sq_of_symm (W := W) A hAsym le_rfl S hcol
    have hdiag : (∑ i : F, A i i) = (a - b) * ∑ i ∈ F, w i := by
      rw [Finset.mul_sum, ← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [A]
      rw [← sq, Real.sqrt_sq (hw_nonneg i.1), inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        hv i.1, one_pow, RCLike.ofReal_one, norm_one, one_pow]; ring
    have hsumA : (∑ i : F, ∑ j : F, (A i j) ^ 2) = ∑ p ∈ F ×ˢ F, g p := by
      rw [Finset.sum_product, ← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [A, g]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (hw_nonneg i.1) (hw_nonneg j.1))]
    rw [hdiag, hsumA] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      (hg_sum.sum_le_tsum (F ×ˢ F) fun p _ ↦
        mul_nonneg (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2)) (sq_nonneg _))
      (Nat.cast_nonneg r))
  have htend : Filter.Tendsto (fun F : Finset I ↦ ((a - b) * ∑ i ∈ F, w i) ^ 2) Filter.atTop
      (nhds (((a - b) * ∑' i : I, w i) ^ 2)) :=
    ((continuous_pow 2).comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      hw_sum.hasSum
  exact le_of_tendsto' htend hfin

end FrobeniusTraceBound

/-! ### 4. Bukh–Cox Sandwich Inequality and Coherence Upper Bounds -/

section UpperBounds

/-- Factored algebraic form of the pointwise Bukh–Cox defect
`(c - φ) ^ 2 - ((c ^ 2 - φ ^ 2) / (1 + φ)) ^ 2`. -/
theorem bukhCox_defect_eq (c φ : ℝ) (hφ : 0 < φ) :
    (c - φ) ^ 2 - ((c ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 =
      (c - φ) ^ 2 * (1 - c) * (1 + c + 2 * φ) / (1 + φ) ^ 2 := by
  have h1 : 1 + φ ≠ 0 := by linarith
  field_simp [h1]; ring

/-- Nonnegativity of the pointwise Bukh–Cox defect on `c ∈ [0, 1]` for `0 < φ`. -/
theorem bukhCox_defect_nonneg {c φ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hφ : 0 < φ) :
    0 ≤ (c - φ) ^ 2 - ((c ^ 2 - φ ^ 2) / (1 + φ)) ^ 2 := by
  rw [bukhCox_defect_eq c φ hφ]
  have hpos : 0 < 1 + c + 2 * φ := by linarith
  have hsub : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  positivity

/-- Core Bukh–Cox / Frobenius trace sandwich inequality on the nonzero support
`I = {i : ι // u i ≠ 0}` of a `1`-tight frame `u` (`2 ≤ n`), used both for the upper bound and for
extracting the equality conditions. -/
theorem coherence_bukhCox_sandwich {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_sq : Summable (fun i ↦ (t i) ^ 2)) :
    let I := {i : ι // u i ≠ 0}
    let φ := Matrix.welchMaxCoherence 𝕜 n
    let d := Matrix.gerzonBound 𝕜 n
    let v : I → EuclideanSpace 𝕜 (Fin n) := fun i ↦ (‖u i.1‖⁻¹ : ℝ) • u i.1
    let w_wt : I → ℝ := fun i ↦ t i.1 * ‖u i.1‖
    let W_sub : Submodule ℝ (hermitianSubmodule 𝕜 n) :=
      Submodule.span ℝ (insert (oneHermitian 𝕜 n) (Set.range fun i : I ↦ rankOneHermitian (v i)))
    let r := Module.finrank ℝ W_sub
    let d_term : I × I → ℝ := fun p ↦
      w_wt p.1 * w_wt p.2 *
        ((‖⟪v p.2, v p.1⟫_𝕜‖ - φ) ^ 2 -
          ((‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2) / (1 + φ)) ^ 2)
    (1 ≤ r ∧ r ≤ d) ∧
      (∀ p, 0 ≤ d_term p) ∧
      Summable d_term ∧
      2 * φ * (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) +
          (∑' p : I × I, d_term p) +
          ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * (∑' i : I, w_wt i) ^ 2 ≤
        (∑' i : I, (t i.1) ^ 2) +
          (φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)) * (∑' i : I, w_wt i) ^ 2 := by
  intro I φ d v w_wt W_sub r d_term
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hu_I : HasTightFrameConstant 𝕜 1 (fun i : I ↦ u i.1) :=
    hasTightFrameConstant_subtype_ne_zero hu
  have ht_sq_I : Summable (fun i : I ↦ (t i.1) ^ 2) :=
    (summable_subtype_of_nonneg (fun _ ↦ sq_nonneg _) ht_sq (fun i ↦ u i ≠ 0)).1
  let S_t : ℝ := ∑' i : I, (t i.1) ^ 2
  have hv_unit (i : I) : ‖v i‖ = 1 := norm_inv_norm_smul i.2
  have hw_nonneg (i : I) : 0 ≤ w_wt i := mul_nonneg (ht_nonneg i.1) (norm_nonneg _)
  have hw_sum : Summable w_wt :=
    summable_mul_norm_of_hasTightFrameConstant hu_I (fun i ↦ ht_nonneg i.1) ht_sq_I
  let W_sum : ℝ := ∑' i : I, w_wt i
  let c : I × I → ℝ := fun p ↦ ‖⟪v p.2, v p.1⟫_𝕜‖
  have hc0 (p : I × I) : 0 ≤ c p := norm_nonneg _
  have hc1 (p : I × I) : c p ≤ 1 := by
    calc ‖⟪v p.2, v p.1⟫_𝕜‖ ≤ ‖v p.2‖ * ‖v p.1‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hv_unit p.2, hv_unit p.1, one_mul]
  have hC_rewrite : (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) =
      ∑' p : I × I, w_wt p.1 * w_wt p.2 * c p := by
    rw [tsum_frame_coherence_eq_subtype]
    refine tsum_congr fun p ↦ ?_
    have h1 : ‖u p.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr p.1.2
    have h2 : ‖u p.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr p.2.2
    have hinner : c p = ‖u p.2.1‖⁻¹ * ‖u p.1.1‖⁻¹ * ‖⟪u p.2.1, u p.1.1⟫_𝕜‖ :=
      norm_inner_real_smul (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)) _ _
    dsimp [w_wt]; rw [hinner]; field_simp [h1, h2]
  have hww_sum : Summable (fun p : I × I ↦ w_wt p.1 * w_wt p.2) :=
    Summable.mul_of_nonneg hw_sum hw_sum hw_nonneg hw_nonneg
  have hww_tsum : (∑' p : I × I, w_wt p.1 * w_wt p.2) = W_sum ^ 2 := by
    rw [sq, hw_sum.tsum_mul_tsum hw_sum hww_sum]
  have ⟨hK_sum, hK_le⟩ :=
    tsum_sq_coherence_le_tsum_sq hu_I (fun i ↦ ht_nonneg i.1) ht_sq_I (fun i ↦ i.2)
  have hC_sum : Summable (fun p : I × I ↦ w_wt p.1 * w_wt p.2 * c p) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2)) (hc0 p))
      (fun p ↦ mul_le_of_le_one_right (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2)) (hc1 p))
      hww_sum
  let K_sum : ℝ := ∑' p : I × I, w_wt p.1 * w_wt p.2 * (c p) ^ 2
  change K_sum ≤ S_t at hK_le
  let C_sum : ℝ := ∑' p : I × I, w_wt p.1 * w_wt p.2 * c p
  have hQ_hasSum : HasSum (fun p : I × I ↦ w_wt p.1 * w_wt p.2 * (c p - φ) ^ 2)
      (K_sum - 2 * φ * C_sum + φ ^ 2 * W_sum ^ 2) := by
    have h1 := hK_sum.hasSum.sub (hC_sum.hasSum.mul_left (2 * φ))
    have h2 : HasSum (fun p : I × I ↦ φ ^ 2 * (w_wt p.1 * w_wt p.2)) (φ ^ 2 * W_sum ^ 2) :=
      hww_tsum ▸ hww_sum.hasSum.mul_left (φ ^ 2)
    exact (h1.add h2).congr_fun fun p ↦ by ring
  have hr_le : r ≤ d := (Submodule.finrank_le W_sub).trans_eq (finrank_hermitianSubmodule 𝕜 n)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : Module.finrank ℝ W_sub = 0 := by change r = 0; omega
    have _ : Subsingleton W_sub := (Module.finrank_zero_iff (R := ℝ) (M := W_sub)).mp hr0'
    have hone_mem : oneHermitian 𝕜 n ∈ W_sub := Submodule.subset_span (Set.mem_insert _ _)
    have heq0 : (⟨oneHermitian 𝕜 n, hone_mem⟩ : W_sub) = 0 := Subsingleton.elim _ _
    have h10 := congrFun (congrFun (congrArg (fun X : W_sub ↦ X.1.1) heq0) ⟨0, by omega⟩)
      ⟨0, by omega⟩
    simp at h10
  have hr_real_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have ⟨hT_sum_raw, hT_bound_raw⟩ :=
    sq_tsum_le_finrank_mul_tsum_sq v hv_unit hw_nonneg hw_sum (1 / (1 + φ)) (φ ^ 2 / (1 + φ))
  have hab_diff : 1 / (1 + φ) - φ ^ 2 / (1 + φ) = 1 - φ := by
    have h1 : 1 + φ ≠ 0 := by linarith
    field_simp [h1]; ring
  have hterm_T (p : I × I) :
      (1 / (1 + φ)) * ‖⟪v p.2, v p.1⟫_𝕜‖ ^ 2 - φ ^ 2 / (1 + φ) = (c p ^ 2 - φ ^ 2) / (1 + φ) := by
    dsimp [c]; ring
  rw [hab_diff] at hT_bound_raw
  simp_rw [hterm_T] at hT_sum_raw hT_bound_raw
  let T_sum : ℝ := ∑' p : I × I, w_wt p.1 * w_wt p.2 * ((c p ^ 2 - φ ^ 2) / (1 + φ)) ^ 2
  change ((1 - φ) * W_sum) ^ 2 ≤ (r : ℝ) * T_sum at hT_bound_raw
  have hT_ge_r : (1 - φ) ^ 2 * W_sum ^ 2 / (r : ℝ) ≤ T_sum := by
    rw [div_le_iff₀ hr_real_pos, mul_comm T_sum]
    exact (show (1 - φ) ^ 2 * W_sum ^ 2 = ((1 - φ) * W_sum) ^ 2 by ring).trans_le hT_bound_raw
  have hd_nonneg (p : I × I) : 0 ≤ d_term p :=
    mul_nonneg (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2))
      (bukhCox_defect_nonneg (hc0 p) (hc1 p) hφ_pos)
  have hd_hasSum : HasSum d_term (K_sum - 2 * φ * C_sum + φ ^ 2 * W_sum ^ 2 - T_sum) :=
    (hQ_hasSum.sub hT_sum_raw.hasSum).congr_fun fun p ↦ by dsimp [d_term, c]; ring
  let D_sum : ℝ := ∑' p : I × I, d_term p
  have hQT_eq : K_sum - 2 * φ * C_sum + φ ^ 2 * W_sum ^ 2 = D_sum + T_sum := by
    have hdt : D_sum = K_sum - 2 * φ * C_sum + φ ^ 2 * W_sum ^ 2 - T_sum := hd_hasSum.tsum_eq
    linarith
  refine ⟨⟨hr_pos, hr_le⟩, hd_nonneg, hd_hasSum.summable, ?_⟩
  rw [hC_rewrite]
  have h1 : (1 - φ) ^ 2 * W_sum ^ 2 / (r : ℝ) = ((1 - φ) ^ 2 / (r : ℝ)) * W_sum ^ 2 := by ring
  linarith [hQT_eq, hT_ge_r, h1, hK_le]

/-- **Tight-frame coherence upper bound**: for `2 ≤ n`, any `1`-tight frame
`u : ι → EuclideanSpace 𝕜 (Fin n)` and nonnegative weight family `t : ι → ℝ` with
`HasSum (fun i ↦ (t i) ^ 2) 1` satisfies
`∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖ ≤ konigTomczakBound 𝕜 n`. -/
theorem frame_coherence_tsum_le_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {ι : Type*} {u : ι → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ι → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : HasSum (fun i ↦ (t i) ^ 2) 1) :
    (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) ≤ konigTomczakBound 𝕜 n := by
  obtain ⟨⟨hr_pos, hr_le⟩, hd_nonneg, _, hsand⟩ :=
    coherence_bukhCox_sandwich hn hu ht_nonneg ht_norm.summable
  let φ := Matrix.welchMaxCoherence 𝕜 n
  let d := Matrix.gerzonBound 𝕜 n
  let β := φ ^ 2 - (1 - φ) ^ 2 / (d : ℝ)
  have hφ_pos : 0 < φ := Matrix.welchMaxCoherence_pos 𝕜 n
  have hβ_pos : 0 < β := bukhCox_coeff_pos 𝕜 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let I := {i : ι // u i ≠ 0}
  have ⟨ht_sq_I, hSt_le⟩ :=
    summable_subtype_of_nonneg (fun _ ↦ sq_nonneg _) ht_norm.summable (fun i ↦ u i ≠ 0)
  rw [ht_norm.tsum_eq] at hSt_le
  set S_t : ℝ := ∑' i : I, (t i.1) ^ 2
  set W_sum : ℝ := ∑' i : I, t i.1 * ‖u i.1‖
  have hW_sq_le : W_sum ^ 2 ≤ S_t * (n : ℝ) :=
    sq_tsum_mul_norm_le_of_hasTightFrameConstant (hasTightFrameConstant_subtype_ne_zero hu)
      (fun i ↦ ht_nonneg i.1) ht_sq_I
  have hD_nonneg : 0 ≤ ∑' p : I × I, (t p.1.1 * ‖u p.1.1‖) * (t p.2.1 * ‖u p.2.1‖) *
      ((‖⟪(‖u p.2.1‖⁻¹ : ℝ) • u p.2.1, (‖u p.1.1‖⁻¹ : ℝ) • u p.1.1⟫_𝕜‖ - φ) ^ 2 -
        ((‖⟪(‖u p.2.1‖⁻¹ : ℝ) • u p.2.1, (‖u p.1.1‖⁻¹ : ℝ) • u p.1.1⟫_𝕜‖ ^ 2 - φ ^ 2) /
          (1 + φ)) ^ 2) := tsum_nonneg hd_nonneg
  set r : ℕ := Module.finrank ℝ (Submodule.span ℝ (insert (oneHermitian 𝕜 n)
    (Set.range fun i : I ↦ rankOneHermitian ((‖u i.1‖⁻¹ : ℝ) • u i.1))))
  have hr_gap : 0 ≤ ((1 - φ) ^ 2 / (r : ℝ) - (1 - φ) ^ 2 / (d : ℝ)) * W_sum ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _)
      (Nat.cast_pos.mpr hr_pos) (Nat.cast_le.mpr hr_le))) (sq_nonneg _)
  have hW_β : β * W_sum ^ 2 ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_left
      (hW_sq_le.trans (by simpa using mul_le_mul_of_nonneg_right hSt_le hn_pos.le)) hβ_pos.le
  have hKT : 2 * φ * konigTomczakBound 𝕜 n = 1 + β * (n : ℝ) := by
    have hkt : konigTomczakBound 𝕜 n = 1 / (2 * φ) + ((n : ℝ) / (2 * φ)) * β :=
      konigTomczakBound_eq_bukhCox_formula 𝕜 hn
    rw [hkt]; field_simp [hφ_pos.ne']
  have h2φ : 2 * φ * (∑' p : ι × ι, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) ≤
      2 * φ * konigTomczakBound 𝕜 n := by
    linarith [hsand, hD_nonneg, hr_gap, hSt_le, hW_β, hKT]
  exact le_of_mul_le_mul_left h2φ (by positivity)

/-- Finite-frame specialization (`ι = Fin N`) of `frame_coherence_tsum_le_konigTomczakBound`. -/
theorem frame_coherence_sum_le_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : 2 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : Fin N → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : ∑ i : Fin N, (t i) ^ 2 = 1) :
    (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) ≤ konigTomczakBound 𝕜 n := by
  have hts : HasSum (fun i : Fin N ↦ (t i) ^ 2) 1 := ht_norm ▸ hasSum_fintype _
  have hle := frame_coherence_tsum_le_konigTomczakBound hn hu ht_nonneg hts
  rwa [tsum_fintype, Fintype.sum_prod_type] at hle

/-- Sequence specialization (`ι = ℕ`) of `frame_coherence_tsum_le_konigTomczakBound`. -/
theorem frame_coherence_nat_tsum_le_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {u : ℕ → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u)
    {t : ℕ → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht_norm : HasSum (fun i : ℕ ↦ (t i) ^ 2) 1) :
    (∑' p : ℕ × ℕ, t p.1 * t p.2 * ‖⟪u p.2, u p.1⟫_𝕜‖) ≤ konigTomczakBound 𝕜 n :=
  frame_coherence_tsum_le_konigTomczakBound hn hu ht_nonneg ht_norm

/-- Uniform-weight (`t i = 1 / √N`) coherence bound for any `1`-tight frame of length `N`. -/
theorem frame_coherence_uniform_sum_le_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : 2 ≤ n) {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    (1 / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖) ≤ konigTomczakBound 𝕜 n := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.sum_const_zero, mul_zero]
    exact (konigTomczakBound_pos 𝕜 (by omega)).le
  · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let t : Fin N → ℝ := fun _ ↦ 1 / √(N : ℝ)
    have ht_nonneg (i : Fin N) : 0 ≤ t i := by positivity
    have ht_norm : ∑ i : Fin N, (t i) ^ 2 = 1 := by
      simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        one_pow, Real.sq_sqrt hN_real.le]
      exact mul_one_div_cancel hN_real.ne'
    have hle := frame_coherence_sum_le_konigTomczakBound hn hu ht_nonneg ht_norm
    have hlhs : (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [t]
      calc 1 / √(N : ℝ) * (1 / √(N : ℝ)) * ‖⟪u j, u i⟫_𝕜‖
          = (1 / (√(N : ℝ) * √(N : ℝ))) * ‖⟪u j, u i⟫_𝕜‖ := by ring
        _ = (1 / (N : ℝ)) * ‖⟪u j, u i⟫_𝕜‖ := by rw [Real.mul_self_sqrt hN_real.le]
    rwa [hlhs] at hle

end UpperBounds

end Papers.arxiv_2505_24526

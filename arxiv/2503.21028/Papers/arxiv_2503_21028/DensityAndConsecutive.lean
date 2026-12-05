module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Bertin, T. Zaïmi, "A
   characterization of the distances between Pisot numbers generating the same number field",
   arXiv:2503.21028, https://arxiv.org/abs/2503.21028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2503_21028.Basic
public import Papers.arxiv_2503_21028.MinkowskiApprox
public import Papers.arxiv_2503_21028.PisotEnumeration

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Basic

/-!
# Conjugate Density of Pisot Generators and Lower Bounds on Consecutive Differences

Formalization of Corollaries 2 and 3 from Bertin and Zaïmi, *A characterization of the distances
between Pisot numbers generating the same number field* (`arXiv:2503.21028v1`, Sections 1 and 2),
proved under standard Lean axioms.

Given a real number field `K` of degree `d ≥ 2` with distinguished real embedding `σ₁ : K →+* ℝ`,
simultaneous Minkowski approximation (`theorem_one`) implies that the non-identity conjugate tuples
`(σ₂(θ), …, σ_{s+t}(θ))` for Pisot generators `θ ∈ \wp_K` are dense in the closed unit polydisc
`[-1, 1]^{s-1} × {z ∈ ℂ | ‖z‖ ≤ 1}^t` (`corollary_two`). Applying this density to the `2^{s+t-1}`
sign corners `ε ∈ {-1, 1}^{s+t-1}` and passing to an infinite constant-gap fiber in the finite set
`C_K` of consecutive Pisot differences yields Equation (5) and an injective map from sign
assignments into `C_K` (`exists_consecutivePisotDiff_opposite_sign`), establishing the lower bound
`2^{s+t-1} ≤ card(C_K)` (`corollary_three`) and its totally real specialization
`2^{d-1} ≤ card(C_K)` (`corollary_three_totallyReal`).

## Main declarations

* `Papers.arxiv_2503_21028.exists_strictMono_tendsto_nonIdMixedEmbedding`: every point of the
  closed unit polydisc `nonIdUnitPolydisc K σ₁` is the limit of non-identity conjugates along a
  strictly increasing subsequence of `pisotSeq K σ₁`.
* `Papers.arxiv_2503_21028.nonIdUnitPolydisc_subset_closure_pisotSet`,
  `Papers.arxiv_2503_21028.corollary_two`: Corollary 2 of `arXiv:2503.21028v1`, identifying the
  closure of the non-identity conjugates of `\wp_K` with `nonIdUnitPolydisc K σ₁`.
* `Papers.arxiv_2503_21028.exists_consecutivePisotDiff_opposite_sign`: for every sign choice on
  the non-identity infinite places, existence of `γ ∈ 𝓞 K` with `σ₁ γ ∈ C_K` satisfying Equation (5)
  and having real parts strictly opposite in sign to the chosen corner.
* `Papers.arxiv_2503_21028.corollary_three`,
  `Papers.arxiv_2503_21028.corollary_three_totallyReal`: Corollary 3 of `arXiv:2503.21028v1`,
  giving `2 ^ (s + t - 1) ≤ (consecutivePisotDiffs K σ₁).ncard` for every real number field `K` and
  `2 ^ (d - 1) ≤ (consecutivePisotDiffs K σ₁).ncard` when `K` is totally real.

## Source correspondence

* `main.tex` (`arXiv:2503.21028v1`), Section 1 (Corollaries 2 and 3)
  and Section 2 (Proof of Corollary 2, Proof of Corollary 3, Equation (5)).

## Formalization Notes

None in this module.
-/

public section

open NumberField NumberField.InfinitePlace Filter
open scoped Topology

namespace Papers.arxiv_2503_21028

section CorollaryTwo

variable {K : Type*} [Field K] [NumberField K]

private lemma exists_pisot_near_open_polydisc (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {p : NonIdMixedSpace K σ₁}
    (hp_real : ∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁}, |p.1 w| < 1)
    (hp_cplx : ∀ w : {w : InfinitePlace K // IsComplex w}, ‖p.2 w‖ < 1)
    {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ θ : 𝓞 K,
      σ₁ (θ : K) ∈ pisotSet K σ₁ ∧
      M < σ₁ (θ : K) ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |p.1 w - embedding_of_isReal w.prop.1 (θ : K)| ≤ δ) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖p.2 w - w.val.embedding (θ : K)‖ ≤ δ) := by
  classical
  let margin : InfinitePlace K → ℝ := fun w ↦
    if h : IsReal w then
      if hne : w ≠ realPlace σ₁ then (1 - |p.1 ⟨w, h, hne⟩|) / 2 else δ
    else
      (1 - ‖p.2 ⟨w, not_isReal_iff_isComplex.mp h⟩‖) / 2
  have hmargin_pos : ∀ w : InfinitePlace K, 0 < margin w := by
    intro w
    dsimp only [margin]
    split_ifs with h hne
    · linarith [hp_real ⟨w, h, hne⟩]
    · exact hδ
    · linarith [hp_cplx ⟨w, not_isReal_iff_isComplex.mp h⟩]
  let S : Finset ℝ := Finset.univ.image margin ∪ {δ}
  have hS_ne : S.Nonempty := ⟨δ, Finset.mem_union_right _ (Finset.mem_singleton_self δ)⟩
  let ε : ℝ := S.min' hS_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      exact hmargin_pos w
    · rw [Finset.mem_singleton.mp hy]
      exact hδ
  have hε_le_δ : ε ≤ δ :=
    Finset.min'_le S δ (Finset.mem_union_right _ (Finset.mem_singleton_self δ))
  have hε_le_margin : ∀ w : InfinitePlace K, ε ≤ margin w := fun w ↦
    Finset.min'_le S (margin w) (Finset.mem_union_left _ (Finset.mem_image_of_mem margin
      (Finset.mem_univ w)))
  have hε_real : ∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
      Set.Icc (p.1 w - ε) (p.1 w + ε) ⊆ Set.Ioo (-1) 1 := by
    intro w y hy
    have hle : ε ≤ (1 - |p.1 w|) / 2 := by
      have h1 := hε_le_margin w.val
      simpa [margin, w.prop.1, w.prop.2] using h1
    have hab : -|p.1 w| ≤ p.1 w ∧ p.1 w ≤ |p.1 w| := ⟨neg_abs_le _, le_abs_self _⟩
    have hlt : |p.1 w| < 1 := hp_real w
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hε_cplx : ∀ w : {w : InfinitePlace K // IsComplex w},
      Metric.closedBall (p.2 w) ε ⊆ Metric.ball 0 1 := by
    intro w z hz
    have hnr : ¬ IsReal w.val := not_isReal_iff_isComplex.mpr w.prop
    have hle : ε ≤ (1 - ‖p.2 w‖) / 2 := by
      have h1 := hε_le_margin w.val
      simpa [margin, hnr] using h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - p.2 w‖ + ‖p.2 w‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.2 w) (p.2 w)
    linarith [hp_cplx w]
  obtain ⟨c, _, _, happrox⟩ := theorem_one σ₁ hd hε_pos
  let x₁ : ℝ := max 1 M + c + 1
  obtain ⟨θ, hx₁, hreal, hcplx, hlt⟩ := happrox p.1 p.2 hε_real hε_cplx x₁
  have hgt_max : max 1 M < σ₁ (θ : K) := by
    have h1 : x₁ - c ≤ σ₁ (θ : K) := hx₁.1
    dsimp only [x₁] at h1
    linarith
  have h1_lt : 1 < σ₁ (θ : K) := lt_of_le_of_lt (le_max_left 1 M) hgt_max
  have hM_lt : M < σ₁ (θ : K) := lt_of_le_of_lt (le_max_right 1 M) hgt_max
  refine ⟨θ, (mem_pisotSet_of_ringOfIntegers_iff θ).mpr ⟨h1_lt, hlt⟩, hM_lt,
    fun w ↦ (hreal w).trans hε_le_δ, fun w ↦ (hcplx w).trans hε_le_δ⟩

private lemma exists_pisotSeq_approx_polydisc (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    {p : NonIdMixedSpace K σ₁} (hp : p ∈ nonIdUnitPolydisc K σ₁) (n : ℕ) (M : ℝ) :
    ∃ (k : ℕ) (θ : 𝓞 K),
      σ₁ (θ : K) = pisotSeq K σ₁ k ∧
      M < pisotSeq K σ₁ k ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |embedding_of_isReal w.prop.1 (θ : K) - p.1 w| ≤ 2 / ((n : ℝ) + 2)) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖w.val.embedding (θ : K) - p.2 w‖ ≤ 2 / ((n : ℝ) + 2)) := by
  have hmem := (mem_nonIdUnitPolydisc_iff K σ₁).mp hp
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let δ : ℝ := 1 / ((n : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one hn_pos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let t : ℝ := 1 - δ
  have ht_pos : 0 < t := by linarith
  have ht_lt_one : t < 1 := by linarith
  let q : NonIdMixedSpace K σ₁ := (fun w ↦ t * p.1 w, fun w ↦ (t : ℂ) * p.2 w)
  have hq_real : ∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁}, |q.1 w| < 1 := by
    intro w
    have hp_abs : |p.1 w| ≤ 1 := abs_le.mpr (hmem.1 w)
    dsimp only [q]
    rw [abs_mul, abs_of_pos ht_pos]
    nlinarith
  have hq_cplx : ∀ w : {w : InfinitePlace K // IsComplex w}, ‖q.2 w‖ < 1 := by
    intro w
    have hp_norm : ‖p.2 w‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2 w
    dsimp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    nlinarith
  obtain ⟨θ, hθ_pis, hM_lt, hreal, hcplx⟩ :=
    exists_pisot_near_open_polydisc σ₁ hd hq_real hq_cplx hδ_pos M
  have hrange : σ₁ (θ : K) ∈ Set.range (pisotSeq K σ₁) := by
    rw [range_pisotSeq σ₁]
    exact hθ_pis
  obtain ⟨k, hk⟩ := hrange
  refine ⟨k, θ, hk.symm, hk.symm ▸ hM_lt, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hp_abs : |p.1 w| ≤ 1 := abs_le.mpr (hmem.1 w)
    have hpq : |q.1 w - p.1 w| ≤ δ := by
      have hdiff : q.1 w - p.1 w = -(δ * p.1 w) := by
        dsimp only [q, t]
        ring
      rw [hdiff, abs_neg, abs_mul, abs_of_pos hδ_pos]
      nlinarith
    have htri : |embedding_of_isReal w.prop.1 (θ : K) - p.1 w| ≤
        |embedding_of_isReal w.prop.1 (θ : K) - q.1 w| + |q.1 w - p.1 w| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (embedding_of_isReal w.prop.1 (θ : K) - q.1 w) (q.1 w - p.1 w)
    have h1 : |embedding_of_isReal w.prop.1 (θ : K) - q.1 w| ≤ δ := by
      rw [abs_sub_comm]
      exact hreal w
    have h2δ : δ + δ = 2 / ((n : ℝ) + 2) := by
      dsimp only [δ]
      ring
    linarith
  · have hp_norm : ‖p.2 w‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2 w
    have hpq : ‖q.2 w - p.2 w‖ ≤ δ := by
      have hdiff : q.2 w - p.2 w = -((δ : ℂ) * p.2 w) := by
        dsimp only [q, t]
        push_cast
        ring
      rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      nlinarith
    have htri : ‖w.val.embedding (θ : K) - p.2 w‖ ≤
        ‖w.val.embedding (θ : K) - q.2 w‖ + ‖q.2 w - p.2 w‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (w.val.embedding (θ : K) - q.2 w) (q.2 w - p.2 w)
    have h1 : ‖w.val.embedding (θ : K) - q.2 w‖ ≤ δ := by
      rw [norm_sub_rev]
      exact hcplx w
    have h2δ : δ + δ = 2 / ((n : ℝ) + 2) := by
      dsimp only [δ]
      ring
    linarith

private lemma tendsto_two_div_add_two :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.div_atTop h1

/-- Every point `p` in the closed unit polydisc `nonIdUnitPolydisc K σ₁` is the limit of the
non-identity conjugates of a strictly increasing subsequence of `pisotSeq K σ₁`. -/
theorem exists_strictMono_tendsto_nonIdMixedEmbedding
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) {p : NonIdMixedSpace K σ₁}
    (hp : p ∈ nonIdUnitPolydisc K σ₁) :
    ∃ (f : ℕ → ℕ) (θ : ℕ → 𝓞 K),
      StrictMono f ∧
      (∀ n, σ₁ (θ n : K) = pisotSeq K σ₁ (f n)) ∧
      Tendsto (fun n ↦ nonIdMixedEmbedding K σ₁ (θ n : K)) atTop (nhds p) := by
  have hstep : ∀ (n : ℕ) (M : ℝ), ∃ pair : ℕ × 𝓞 K,
      σ₁ (pair.2 : K) = pisotSeq K σ₁ pair.1 ∧
      M < pisotSeq K σ₁ pair.1 ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |embedding_of_isReal w.prop.1 (pair.2 : K) - p.1 w| ≤ 2 / ((n : ℝ) + 2)) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖w.val.embedding (pair.2 : K) - p.2 w‖ ≤ 2 / ((n : ℝ) + 2)) := by
    intro n M
    obtain ⟨k, θ, h1, h2, h3, h4⟩ := exists_pisotSeq_approx_polydisc σ₁ hd hp n M
    exact ⟨(k, θ), h1, h2, h3, h4⟩
  let pick : ℕ → ℝ → ℕ × 𝓞 K := fun n M ↦ Classical.choose (hstep n M)
  have hpick : ∀ n M,
      σ₁ ((pick n M).2 : K) = pisotSeq K σ₁ (pick n M).1 ∧
      M < pisotSeq K σ₁ (pick n M).1 ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |embedding_of_isReal w.prop.1 ((pick n M).2 : K) - p.1 w| ≤ 2 / ((n : ℝ) + 2)) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖w.val.embedding ((pick n M).2 : K) - p.2 w‖ ≤ 2 / ((n : ℝ) + 2)) :=
    fun n M ↦ Classical.choose_spec (hstep n M)
  let seq : ℕ → ℕ × 𝓞 K := Nat.rec (pick 0 0) (fun n prev ↦ pick (n + 1) (pisotSeq K σ₁ prev.1))
  let f : ℕ → ℕ := fun n ↦ (seq n).1
  let θ : ℕ → 𝓞 K := fun n ↦ (seq n).2
  have hseq_spec : ∀ n,
      σ₁ (θ n : K) = pisotSeq K σ₁ (f n) ∧
      (∀ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        |embedding_of_isReal w.prop.1 (θ n : K) - p.1 w| ≤ 2 / ((n : ℝ) + 2)) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        ‖w.val.embedding (θ n : K) - p.2 w‖ ≤ 2 / ((n : ℝ) + 2)) := by
    intro n
    cases n with
    | zero =>
        have h0 := hpick 0 0
        exact ⟨h0.1, h0.2.2.1, h0.2.2.2⟩
    | succ m =>
        have hm := hpick (m + 1) (pisotSeq K σ₁ (seq m).1)
        exact ⟨hm.1, hm.2.2.1, hm.2.2.2⟩
  have hf_strict : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hlt_seq : pisotSeq K σ₁ (f n) < pisotSeq K σ₁ (f (n + 1)) :=
      (hpick (n + 1) (pisotSeq K σ₁ (seq n).1)).2.1
    exact (pisotSeq_strictMono σ₁).lt_iff_lt.mp hlt_seq
  refine ⟨f, θ, hf_strict, fun n ↦ (hseq_spec n).1, ?_⟩
  rw [nhds_prod_eq, tendsto_prod_iff']
  refine ⟨tendsto_pi_nhds.mpr fun w ↦ ?_, tendsto_pi_nhds.mpr fun w ↦ ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_two_div_add_two
    rw [nonIdMixedEmbedding_fst_apply, Real.dist_eq]
    exact (hseq_spec n).2.1 w
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_two_div_add_two
    rw [nonIdMixedEmbedding_snd_apply, dist_eq_norm]
    exact (hseq_spec n).2.2 w

/-- For a real number field `K` of degree `2 ≤ Module.finrank ℚ K`, the closed unit polydisc
`nonIdUnitPolydisc K σ₁` is contained in the closure of the non-identity conjugates of Pisot
generators of `K`. -/
theorem nonIdUnitPolydisc_subset_closure_pisotSet
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) :
    nonIdUnitPolydisc K σ₁ ⊆
      closure (nonIdMixedEmbedding K σ₁ '' {θ : K | σ₁ θ ∈ pisotSet K σ₁}) := by
  intro p hp
  obtain ⟨f, θ, _, hθ, htend⟩ := exists_strictMono_tendsto_nonIdMixedEmbedding σ₁ hd hp
  refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  refine ⟨(θ n : K), ?_, rfl⟩
  change σ₁ (θ n : K) ∈ pisotSet K σ₁
  rw [hθ n]
  exact pisotSeq_mem σ₁ (f n)

omit [NumberField K] in
private lemma isClosed_nonIdUnitPolydisc (σ₁ : K →+* ℝ) :
    IsClosed (nonIdUnitPolydisc K σ₁) := by
  have heq : nonIdUnitPolydisc K σ₁ =
      (⋂ w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        (fun f : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ ↦ f w) ⁻¹'
          Set.Icc (-1 : ℝ) 1) ×ˢ
      (⋂ w : {w : InfinitePlace K // IsComplex w},
        (fun f : {w : InfinitePlace K // IsComplex w} → ℂ ↦ f w) ⁻¹'
          Metric.closedBall (0 : ℂ) 1) := by
    ext p
    rw [mem_nonIdUnitPolydisc_iff]
    simp only [Set.mem_prod, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact IsClosed.prod
    (isClosed_iInter fun w ↦ isClosed_Icc.preimage (continuous_apply w))
    (isClosed_iInter fun w ↦ Metric.isClosed_closedBall.preimage (continuous_apply w))

/-- Corollary 2 of `arXiv:2503.21028v1`: for a real number field `K` of degree
`2 ≤ Module.finrank ℚ K`, the closure of the set of non-identity conjugate tuples
`(σ₂(θ), …, σ_{s+t}(θ))` for Pisot generators `θ ∈ \wp_K` equals the closed unit polydisc
`[-1, 1]^{s-1} × {z ∈ ℂ | ‖z‖ ≤ 1}^t`. -/
theorem corollary_two (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) :
    closure (nonIdMixedEmbedding K σ₁ '' {θ : K | σ₁ θ ∈ pisotSet K σ₁}) =
      nonIdUnitPolydisc K σ₁ := by
  refine Set.Subset.antisymm ?_ (nonIdUnitPolydisc_subset_closure_pisotSet σ₁ hd)
  refine closure_minimal ?_ (isClosed_nonIdUnitPolydisc σ₁)
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨θ', hθ'_eq, _, hwθ', _⟩ := exists_ringOfIntegers_of_mem_pisotSet hθ
  have hval : (θ' : K) = θ := σ₁.injective hθ'_eq
  rw [mem_nonIdUnitPolydisc_iff]
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · have hlt : w.val θ < 1 := by
      rw [← hval]
      exact hwθ' w.val w.prop.2
    have habs : |embedding_of_isReal w.prop.1 θ| < 1 := by
      rwa [← Real.norm_eq_abs, ← Complex.norm_real, embedding_of_isReal_apply w.prop.1,
        norm_embedding_eq]
    rw [nonIdMixedEmbedding_fst_apply]
    exact abs_le.mp habs.le
  · have hne : w.val ≠ realPlace σ₁ := by
      intro heq
      exact not_isReal_iff_isComplex.mpr w.prop (heq ▸ realPlace_isReal σ₁)
    have hlt : w.val θ < 1 := by
      rw [← hval]
      exact hwθ' w.val hne
    rw [nonIdMixedEmbedding_snd_apply, Metric.mem_closedBall, dist_zero_right, norm_embedding_eq]
    exact hlt.le

end CorollaryTwo

section CorollaryThree

variable {K : Type*} [Field K] [NumberField K]

private lemma consecutivePisotDiffs_finite_of_two_le (σ₁ : K →+* ℝ)
    (hd : 2 ≤ Module.finrank ℚ K) :
    (consecutivePisotDiffs K σ₁).Finite := by
  obtain ⟨c, hc_pos, _, happrox⟩ := theorem_one σ₁ hd (ε := (1 / 2 : ℝ)) (by norm_num)
  have hsub : consecutivePisotDiffs K σ₁ ⊆
      pisotDiffCandidates K σ₁ ∩ Set.Icc 0 (2 * c + 1) := by
    intro x hx
    refine ⟨consecutivePisotDiffs_subset_candidates σ₁ hx,
      (pos_of_mem_consecutivePisotDiffs hx).le, ?_⟩
    rw [mem_consecutivePisotDiffs_iff] at hx
    obtain ⟨n, rfl⟩ := hx
    have hε_real : ∀ _w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁},
        Set.Icc ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2) ⊆ Set.Ioo (-1) 1 := by
      intro _ y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hε_cplx : ∀ _w : {w : InfinitePlace K // IsComplex w},
        Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 := by
      intro _ z hz
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball]
      linarith
    let x₁ : ℝ := pisotSeq K σ₁ n + c + 1 / 2
    obtain ⟨θ, hx₁, _, _, hlt⟩ := happrox (fun _ ↦ 0) (fun _ ↦ 0) hε_real hε_cplx x₁
    have hgt : pisotSeq K σ₁ n < σ₁ (θ : K) := by
      have h1 : x₁ - c ≤ σ₁ (θ : K) := hx₁.1
      dsimp only [x₁] at h1
      linarith
    have h1_lt : 1 < σ₁ (θ : K) := (one_lt_pisotSeq σ₁ n).trans hgt
    have hθ_pis : σ₁ (θ : K) ∈ pisotSet K σ₁ :=
      (mem_pisotSet_of_ringOfIntegers_iff θ).mpr ⟨h1_lt, hlt⟩
    have hsucc_le : pisotSeq K σ₁ (n + 1) ≤ σ₁ (θ : K) :=
      pisotSeq_succ_le_of_lt hθ_pis hgt
    have h2 : σ₁ (θ : K) ≤ x₁ + c := hx₁.2
    dsimp only [x₁] at h2
    linarith
  exact (pisotDiffCandidates_inter_Icc_finite 0 (2 * c + 1)).subset hsub

omit [NumberField K] in
private lemma ne_realPlace_of_isComplex (σ₁ : K →+* ℝ) {w : InfinitePlace K} (hw : IsComplex w) :
    w ≠ realPlace σ₁ := fun heq ↦
  not_isReal_iff_isComplex.mpr hw (heq ▸ realPlace_isReal σ₁)

/-- For a real number field `K` of degree `2 ≤ Module.finrank ℚ K` and any sign assignment
`ε : {w : InfinitePlace K // w ≠ realPlace σ₁} → Bool` (interpreting `true` as `1` and `false` as
`-1`), there exists an algebraic integer `γ : 𝓞 K` with `σ₁ γ ∈ consecutivePisotDiffs K σ₁`
satisfying Equation (5) of `arXiv:2503.21028v1` and having real part strictly opposite in sign to
`ε w` at every non-identity infinite place `w ≠ realPlace σ₁`. -/
theorem exists_consecutivePisotDiff_opposite_sign
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K)
    (ε : {w : InfinitePlace K // w ≠ realPlace σ₁} → Bool) :
    ∃ γ : 𝓞 K,
      σ₁ (γ : K) ∈ consecutivePisotDiffs K σ₁ ∧
      ∀ w : {w : InfinitePlace K // w ≠ realPlace σ₁},
        ((if ε w then (1 : ℝ) else -1) + (w.val.embedding (γ : K)).re) ^ 2 +
          ((w.val.embedding (γ : K)).im) ^ 2 ≤ 1 ∧
        (if ε w then (1 : ℝ) else -1) * (w.val.embedding (γ : K)).re < 0 := by
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsgn_sq : ∀ b, sgn b ^ 2 = 1 := by
    intro b
    cases b <;> norm_num [sgn]
  have hsgn_abs : ∀ b, |sgn b| = 1 := by
    intro b
    cases b <;> norm_num [sgn]
  let p : NonIdMixedSpace K σ₁ :=
    (fun w ↦ sgn (ε ⟨w.val, w.prop.2⟩),
     fun w ↦ (sgn (ε ⟨w.val, ne_realPlace_of_isComplex σ₁ w.prop⟩) : ℂ))
  have hp : p ∈ nonIdUnitPolydisc K σ₁ := by
    rw [mem_nonIdUnitPolydisc_iff]
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · dsimp only [p]
      exact abs_le.mp (hsgn_abs _).le
    · dsimp only [p]
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hsgn_abs]
  obtain ⟨f, θ, _, hθ, htend⟩ := exists_strictMono_tendsto_nonIdMixedEmbedding σ₁ hd hp
  have hfin : (consecutivePisotDiffs K σ₁).Finite :=
    consecutivePisotDiffs_finite_of_two_le σ₁ hd
  have hfin_sub : Finite (consecutivePisotDiffs K σ₁) := hfin.to_subtype
  let gap : ℕ → consecutivePisotDiffs K σ₁ := fun n ↦
    ⟨pisotSeq K σ₁ (f n + 1) - pisotSeq K σ₁ (f n),
      pisotSeq_succ_sub_mem_consecutivePisotDiffs σ₁ (f n)⟩
  obtain ⟨⟨c, hc⟩, hinf_fiber⟩ := @Finite.exists_infinite_fiber _ _ inferInstance hfin_sub gap
  let N : Set ℕ := {n : ℕ | pisotSeq K σ₁ (f n + 1) - pisotSeq K σ₁ (f n) = c}
  have hN_inf : N.Infinite := by
    have hEq : N = gap ⁻¹' {⟨c, hc⟩} := by
      ext n
      simp [N, gap, Subtype.ext_iff]
    rw [hEq]
    exact Set.infinite_coe_iff.mp hinf_fiber
  let g : ℕ → ℕ := Nat.nth (· ∈ N)
  have hg_tendsto : Tendsto g atTop atTop := (Nat.nth_strictMono hN_inf).tendsto_atTop
  have hg_mem : ∀ k : ℕ, pisotSeq K σ₁ (f (g k) + 1) - pisotSeq K σ₁ (f (g k)) = c :=
    fun k ↦ Nat.nth_mem_of_infinite hN_inf k
  have hc_cand : c ∈ pisotDiffCandidates K σ₁ := consecutivePisotDiffs_subset_candidates σ₁ hc
  rw [mem_pisotDiffCandidates_iff] at hc_cand
  obtain ⟨γ, hγ_eq, hγ_pos, _⟩ := hc_cand
  have hγ_ne : (γ : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hγ_eq
    linarith
  refine ⟨γ, hγ_eq.symm ▸ hc, fun w ↦ ?_⟩
  have hnorm_le : ∀ k : ℕ, ‖w.val.embedding (θ (g k) : K) + w.val.embedding (γ : K)‖ ≤ 1 := by
    intro k
    obtain ⟨η, hη_eq, _, hwη, _⟩ :=
      exists_ringOfIntegers_of_mem_pisotSet (pisotSeq_mem σ₁ (f (g k) + 1))
    have hsum_eq : (θ (g k) : K) + (γ : K) = (η : K) := by
      apply σ₁.injective
      rw [map_add, hθ (g k), hγ_eq, hη_eq]
      linarith [hg_mem k]
    rw [← map_add, hsum_eq, norm_embedding_eq]
    exact (hwη w.val w.prop).le
  have htend_w : Tendsto (fun k ↦ w.val.embedding (θ (g k) : K)) atTop
      (nhds ((sgn (ε w) : ℂ))) := by
    rw [nhds_prod_eq, tendsto_prod_iff'] at htend
    obtain hw_real | hw_cplx := isReal_or_isComplex w.val
    · have ht1 : Tendsto (fun k ↦ embedding_of_isReal hw_real (θ (g k) : K)) atTop
          (nhds (sgn (ε w))) := by
        have ht0 := (tendsto_pi_nhds.mp htend.1 ⟨w.val, hw_real, w.prop⟩).comp hg_tendsto
        simpa only [Function.comp_def, nonIdMixedEmbedding_fst_apply] using ht0
      have ht2 : Tendsto (fun k ↦ ((embedding_of_isReal hw_real (θ (g k) : K) : ℝ) : ℂ)) atTop
          (nhds ((sgn (ε w) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto (sgn (ε w))).comp ht1
      refine ht2.congr fun k ↦ ?_
      exact embedding_of_isReal_apply hw_real (θ (g k) : K)
    · have hsub : (⟨w.val, ne_realPlace_of_isComplex σ₁ hw_cplx⟩ :
          {u : InfinitePlace K // u ≠ realPlace σ₁}) = w := Subtype.ext rfl
      have ht1 : Tendsto (fun k ↦ w.val.embedding (θ (g k) : K)) atTop
          (nhds ((sgn (ε ⟨w.val, ne_realPlace_of_isComplex σ₁ hw_cplx⟩) : ℂ))) := by
        have ht0 := (tendsto_pi_nhds.mp htend.2 ⟨w.val, hw_cplx⟩).comp hg_tendsto
        simpa only [Function.comp_def, nonIdMixedEmbedding_snd_apply] using ht0
      rwa [hsub] at ht1
  have htend_norm : Tendsto (fun k ↦ ‖w.val.embedding (θ (g k) : K) + w.val.embedding (γ : K)‖)
      atTop (nhds ‖(sgn (ε w) : ℂ) + w.val.embedding (γ : K)‖) :=
    (htend_w.add tendsto_const_nhds).norm
  have hlim_le : ‖(sgn (ε w) : ℂ) + w.val.embedding (γ : K)‖ ≤ 1 :=
    le_of_tendsto htend_norm (Filter.Eventually.of_forall hnorm_le)
  have hsq_le : ‖(sgn (ε w) : ℂ) + w.val.embedding (γ : K)‖ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ‖(sgn (ε w) : ℂ) + w.val.embedding (γ : K)‖ := norm_nonneg _
    nlinarith
  have heq5 : (sgn (ε w) + (w.val.embedding (γ : K)).re) ^ 2 +
      ((w.val.embedding (γ : K)).im) ^ 2 ≤ 1 := by
    have hns : Complex.normSq ((sgn (ε w) : ℂ) + w.val.embedding (γ : K)) =
        (sgn (ε w) + (w.val.embedding (γ : K)).re) ^ 2 + ((w.val.embedding (γ : K)).im) ^ 2 := by
      rw [Complex.normSq_apply]
      simp [sq]
    rw [Complex.sq_norm, hns] at hsq_le
    exact hsq_le
  have hz_ne : w.val.embedding (γ : K) ≠ 0 :=
    (map_ne_zero_iff w.val.embedding w.val.embedding.injective).mpr hγ_ne
  have hns_pos : 0 < (w.val.embedding (γ : K)).re ^ 2 + ((w.val.embedding (γ : K)).im) ^ 2 := by
    have hpos := Complex.normSq_pos.mpr hz_ne
    rw [Complex.normSq_apply] at hpos
    simpa [sq] using hpos
  have hopp : sgn (ε w) * (w.val.embedding (γ : K)).re < 0 := by
    have hs1 : sgn (ε w) ^ 2 = 1 := hsgn_sq (ε w)
    nlinarith
  exact ⟨heq5, hopp⟩

/-- Corollary 3 of `arXiv:2503.21028v1`: for any real number field `(K, σ₁)`, the number of
distinct consecutive differences of Pisot generators satisfies
`2 ^ (s + t - 1) ≤ (consecutivePisotDiffs K σ₁).ncard`. -/
theorem corollary_three (σ₁ : K →+* ℝ) :
    2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) ≤ (consecutivePisotDiffs K σ₁).ncard := by
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hs_ge : 1 ≤ nrRealPlaces K := one_le_nrRealPlaces σ₁
    have hexp : nrRealPlaces K + nrComplexPlaces K - 1 = 0 := by omega
    rw [hexp, pow_zero, consecutivePisotDiffs_eq_rat_of_finrank_eq_one σ₁ hd1.symm,
      consecutivePisotDiffs_rat, Set.ncard_singleton]
  · let I := {w : InfinitePlace K // w ≠ realPlace σ₁}
    let witness : (I → Bool) → 𝓞 K := fun ε ↦
      Classical.choose (exists_consecutivePisotDiff_opposite_sign σ₁ hd2 ε)
    have hwitness : ∀ ε : I → Bool,
        σ₁ ((witness ε : 𝓞 K) : K) ∈ consecutivePisotDiffs K σ₁ ∧
        ∀ w : I,
          ((if ε w then (1 : ℝ) else -1) + (w.val.embedding (witness ε : K)).re) ^ 2 +
            ((w.val.embedding (witness ε : K)).im) ^ 2 ≤ 1 ∧
          (if ε w then (1 : ℝ) else -1) * (w.val.embedding (witness ε : K)).re < 0 :=
      fun ε ↦ Classical.choose_spec (exists_consecutivePisotDiff_opposite_sign σ₁ hd2 ε)
    let F : (I → Bool) → ℝ := fun ε ↦ σ₁ ((witness ε : 𝓞 K) : K)
    have hF_inj : Function.Injective F := by
      intro ε₁ ε₂ hEq
      have hval : ((witness ε₁ : 𝓞 K) : K) = ((witness ε₂ : 𝓞 K) : K) := σ₁.injective hEq
      funext w
      have h1 := ((hwitness ε₁).2 w).2
      have h2 := ((hwitness ε₂).2 w).2
      rw [← hval] at h2
      cases hε1 : ε₁ w <;> cases hε2 : ε₂ w <;>
        simp only [hε1, hε2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · rfl
      · linarith
      · linarith
      · rfl
    have hF_sub : Set.range F ⊆ consecutivePisotDiffs K σ₁ := by
      rintro _ ⟨ε, rfl⟩
      exact (hwitness ε).1
    have hfin : (consecutivePisotDiffs K σ₁).Finite :=
      consecutivePisotDiffs_finite_of_two_le σ₁ hd2
    have hcard_range : (Set.range F).ncard = 2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) := by
      rw [Set.ncard_range_of_injective hF_inj, Nat.card_fun, Nat.card_eq_fintype_card,
        Fintype.card_bool, natCard_ne_realPlace_eq σ₁]
    rw [← hcard_range]
    exact Set.ncard_le_ncard hF_sub hfin

/-- Specialization of Corollary 3 (`arXiv:2503.21028v1`, Section 1) to totally real number fields:
when `nrComplexPlaces K = 0`, we have `2 ^ (d - 1) ≤ (consecutivePisotDiffs K σ₁).ncard`. -/
theorem corollary_three_totallyReal (σ₁ : K →+* ℝ) (hreal : nrComplexPlaces K = 0) :
    2 ^ (Module.finrank ℚ K - 1) ≤ (consecutivePisotDiffs K σ₁).ncard := by
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have heq : Module.finrank ℚ K = nrRealPlaces K + nrComplexPlaces K := by omega
  rw [heq]
  exact corollary_three σ₁

end CorollaryThree

end Papers.arxiv_2503_21028

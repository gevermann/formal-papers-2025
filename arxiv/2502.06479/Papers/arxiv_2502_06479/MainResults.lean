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

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import Papers.arxiv_2502_06479.Counterexample

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.TFAE

/-!
# Characterization of Families of Smooth and Nonsmooth Invex Functions with Common Kernel

Formalization of Section 4 of Rinne, Nikulin, and Mäkelä (`arXiv:2502.06479`):
Martínez-Legaz's 4-way characterization of smooth invex functions with a common kernel, the
Clarke subdifferential weighted sum rule under Clarke regularity and under
`C^1` smoothness of `p - 1` components (`\label{subdiffeqlabgen}`, lines 395–397), the
Clarke-regular common-kernel characterization, the main theorem
(`\label{2.2.6}` / `\label{MTh}`) characterizing V-invex families with a common kernel `η` via
scalarized global optimality, a non-degenerate intended-domain witness, and compiling
counterexamples for the statement discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2502_06479.IsSmoothInvexWith`,
  `Papers.arxiv_2502_06479.IsSmoothInvex`,
  `Papers.arxiv_2502_06479.smooth_common_invex_tfae`.
- `Papers.arxiv_2502_06479.clarkeGradSubdiff_weighted_sum_subset`,
  `Papers.arxiv_2502_06479.clarkeGradSubdiff_weighted_sum_eq_of_isClarkeRegularAt`,
  `Papers.arxiv_2502_06479.clarkeGradSubdiff_weighted_sum_eq_of_c1_except_one`,
  `Papers.arxiv_2502_06479.clarke_regular_common_invex_tfae`,
  `Papers.arxiv_2502_06479.nonsmooth_common_invex_without_regularity`.
- `Papers.arxiv_2502_06479.weightedConicTangentCone`,
  `Papers.arxiv_2502_06479.vInvex_common_eta_tfae`,
  `Papers.arxiv_2502_06479.vInvex_common_eta_implies_isVInvexWith`,
  `Papers.arxiv_2502_06479.exists_nontrivial_vInvex_common_eta_witness`.
- `Papers.arxiv_2502_06479.errata_gale_nonzero_counterexample`,
  `Papers.arxiv_2502_06479.errata_gordan_b_nonzero_counterexample`,
  `Papers.arxiv_2502_06479.errata_thmVinv_forall_subgrad_counterexample`,
  `Papers.arxiv_2502_06479.errata_thmVinvpar_pos_multiplier_counterexample`.

## Source correspondence

- `main.tex` (`\label{4.2}`, lines 350–366):
  `IsSmoothInvexWith`, `IsSmoothInvex`, `smooth_common_invex_tfae`.
- `main.tex` (`\label{regul}`, lines 373–442):
  `clarkeGradSubdiff_weighted_sum_subset`,
  `clarkeGradSubdiff_weighted_sum_eq_of_isClarkeRegularAt`,
  `clarkeGradSubdiff_weighted_sum_eq_of_c1_except_one`,
  `clarke_regular_common_invex_tfae`,
  `nonsmooth_common_invex_without_regularity`.
- `main.tex` (`\label{2.2.6}`, lines 446–475):
  `weightedConicTangentCone`, `vInvex_common_eta_tfae`,
  `vInvex_common_eta_implies_isVInvexWith`.

## Formalization Notes

- In Theorem `\ref{MTh}` (lines 448, 460, 474), the weight functions `β_i(x; u) > 0` multiply
  `f_i(x) - f_i(u)` on the left (`β_i(x; u)(f_i(x) - f_i(u)) ≥ (ξ^i)^T η(x; u)`), which is the
  reciprocal weight convention `1 / β_i(x; u)` relative to Definition `\ref{vinvex}` (line 258);
  `vInvex_common_eta_implies_isVInvexWith` records this exact equivalence.
- Counterexamples `errata_gale_nonzero_counterexample`, `errata_gordan_b_nonzero_counterexample`,
  `errata_thmVinv_forall_subgrad_counterexample`, and
  `errata_thmVinvpar_pos_multiplier_counterexample` verify the discrepancies documented in
  `README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2502_06479

/-! ### Martínez-Legaz's Theorem for Differentiable Functions -/

section SmoothCommonInvex

/-- Differentiable invexity of `f : H → ℝ` with respect to kernel `η : H → H → H`:
`⟪gradient f u, η x u⟫_ℝ ≤ f x - f u` for all `x, u : H`. -/
@[expose] def IsSmoothInvexWith {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (η : H → H → H) : Prop :=
  ∀ x u : H, ⟪gradient f u, η x u⟫_ℝ ≤ f x - f u

/-- Definitional unfolding of `IsSmoothInvexWith`. -/
theorem isSmoothInvexWith_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (η : H → H → H) :
    IsSmoothInvexWith f η ↔ ∀ x u : H, ⟪gradient f u, η x u⟫_ℝ ≤ f x - f u := Iff.rfl

/-- Existence of a differentiable invexity kernel `η : H → H → H` for `f : H → ℝ`. -/
@[expose] def IsSmoothInvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) : Prop :=
  ∃ η : H → H → H, IsSmoothInvexWith f η

private lemma gradient_weighted_sum {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ i : Fin p, Differentiable ℝ (f i)) (lam : Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x ↦ ∑ i : Fin p, lam i * f i x) u = ∑ i : Fin p, lam i • gradient (f i) u := by
  have hhas : HasFDerivAt (fun x ↦ ∑ i : Fin p, lam i * f i x)
      (∑ i : Fin p, lam i • fderiv ℝ (f i) u) u := by
    have hsum : HasFDerivAt (∑ i : Fin p, lam i • f i)
        (∑ i : Fin p, lam i • fderiv ℝ (f i) u) u :=
      HasFDerivAt.sum fun i _ ↦ ((hdiff i u).hasFDerivAt).const_smul (lam i)
    convert hsum using 1
    ext x; simp
  simp only [gradient, hhas.fderiv, map_sum, map_smul]

/-- Martínez-Legaz's 4-way characterization: for differentiable functions
`f_1, ..., f_p : EuclideanSpace ℝ (Fin n) → ℝ`, the following are equivalent:
1. `f_1, ..., f_p` are invex with respect to a common kernel `η`.
2. Every nonnegative linear combination `∑ i, lam i * f i` is invex with respect to the same `η`.
3. Every nonnegative linear combination `∑ i, lam i * f i` is invex.
4. For every `lam ≥ 0`, every stationary point of `∑ i, lam i * f i` is a global minimum. -/
theorem smooth_common_invex_tfae {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ i : Fin p, Differentiable ℝ (f i)) :
    List.TFAE [
      ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ∀ i : Fin p, IsSmoothInvexWith (f i) η,
      ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ∀ lam : Fin p → ℝ, 0 ≤ lam → IsSmoothInvexWith (fun x ↦ ∑ i : Fin p, lam i * f i x) η,
      ∀ lam : Fin p → ℝ, 0 ≤ lam → IsSmoothInvex (fun x ↦ ∑ i : Fin p, lam i * f i x),
      ∀ lam : Fin p → ℝ, 0 ≤ lam → ∀ u : EuclideanSpace ℝ (Fin n),
        gradient (fun x ↦ ∑ i : Fin p, lam i * f i x) u = 0 →
          IsMinOn (fun x ↦ ∑ i : Fin p, lam i * f i x) Set.univ u
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨η, hη⟩
    refine ⟨η, fun lam hlam x u ↦ ?_⟩
    rw [gradient_weighted_sum hdiff lam u, sum_inner]
    calc ∑ i : Fin p, ⟪lam i • gradient (f i) u, η x u⟫_ℝ
        = ∑ i : Fin p, lam i * ⟪gradient (f i) u, η x u⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_left]
      _ ≤ ∑ i : Fin p, lam i * (f i x - f i u) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hη i x u) (hlam i)
      _ = (∑ i : Fin p, lam i * f i x) - ∑ i : Fin p, lam i * f i u := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  tfae_have 2 → 3 := by
    rintro ⟨η, hη⟩ lam hlam
    exact ⟨η, hη lam hlam⟩
  tfae_have 3 → 4 := by
    intro h3 lam hlam u hgrad x _
    obtain ⟨η, hη⟩ := h3 lam hlam
    have h1 := hη x u
    rw [hgrad, inner_zero_left] at h1
    exact sub_nonneg.1 h1
  tfae_have 4 → 1 := by
    intro h4
    have hex : ∀ pair : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ∃ d : EuclideanSpace ℝ (Fin n),
          ∀ i : Fin p, ⟪gradient (f i) pair.2, d⟫_ℝ ≤ f i pair.1 - f i pair.2 := by
      rintro ⟨x, u⟩
      let A : Matrix (Fin p) (Fin n) ℝ := Matrix.of fun i j ↦ (gradient (f i) u).ofLp j
      let b : Fin p → ℝ := fun i ↦ f i x - f i u
      rcases gale_alternative A b with ⟨⟨d, hd⟩, _⟩ | ⟨⟨lam, hlam0, hAT, hblam⟩, _⟩
      · refine ⟨WithLp.toLp 2 d, fun i ↦ ?_⟩
        have hi : ∑ j : Fin n, (gradient (f i) u).ofLp j * d j ≤ f i x - f i u := hd i
        rw [PiLp.inner_apply]
        simpa [A, b, Matrix.mulVec, dotProduct, RCLike.inner_apply, mul_comm] using hi
      · exfalso
        have hgrad0 : gradient (fun z ↦ ∑ i : Fin p, lam i * f i z) u = 0 := by
          rw [gradient_weighted_sum hdiff lam u]
          ext j
          have hj := congr_fun hAT j
          simpa [A, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm] using hj
        have hmin : ∑ i : Fin p, lam i * f i u ≤ ∑ i : Fin p, lam i * f i x :=
          h4 lam hlam0 u hgrad0 (Set.mem_univ x)
        have hsum_neg : (∑ i : Fin p, lam i * f i x) - ∑ i : Fin p, lam i * f i u = -1 := by
          have hb_eq : b ⬝ᵥ lam = -1 := hblam
          simp only [b, dotProduct] at hb_eq
          calc (∑ i : Fin p, lam i * f i x) - ∑ i : Fin p, lam i * f i u
              = ∑ i : Fin p, (f i x - f i u) * lam i := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = -1 := hb_eq
        linarith
    choose η hη using hex
    exact ⟨fun x u ↦ η (x, u), fun i x u ↦ hη (x, u) i⟩
  tfae_finish

end SmoothCommonInvex

/-! ### Clarke Subdifferential Weighted Sum Rules -/

section ClarkeWeightedSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma isLocallyLipschitzAt_weighted_sum {p : ℕ} {f : Fin p → H → ℝ} {u : H}
    (hllc : ∀ i : Fin p, IsLocallyLipschitzAt (f i) u) (lam : Fin p → ℝ) :
    IsLocallyLipschitzAt (fun x : H ↦ ∑ i : Fin p, lam i * f i x) u := by
  induction p with
  | zero =>
    exact ⟨0, le_rfl, Set.univ, univ_mem, fun y _ z _ ↦ by simp⟩
  | succ q ih =>
    have hsplit : (fun x : H ↦ ∑ i : Fin (q + 1), lam i * f i x) =
        (fun x : H ↦ ∑ i : Fin q, lam i.castSucc * f i.castSucc x) +
          (fun x : H ↦ lam (Fin.last q) * f (Fin.last q) x) := by
      ext x
      rw [Pi.add_apply, Fin.sum_univ_castSucc]
    rw [hsplit]
    obtain ⟨K₁, hK₁, U₁, hU₁, hlip₁⟩ := ih (fun i ↦ hllc i.castSucc) (fun i ↦ lam i.castSucc)
    obtain ⟨K₂, hK₂, U₂, hU₂, hlip₂⟩ := hllc (Fin.last q)
    refine ⟨K₁ + |lam (Fin.last q)| * K₂, by positivity, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      fun y hy z hz ↦ ?_⟩
    simp only [Pi.add_apply]
    calc |(∑ i : Fin q, lam i.castSucc * f i.castSucc y) + lam (Fin.last q) * f (Fin.last q) y -
          ((∑ i : Fin q, lam i.castSucc * f i.castSucc z) + lam (Fin.last q) * f (Fin.last q) z)|
        ≤ |(∑ i : Fin q, lam i.castSucc * f i.castSucc y) -
            (∑ i : Fin q, lam i.castSucc * f i.castSucc z)| +
            |lam (Fin.last q) * (f (Fin.last q) y - f (Fin.last q) z)| := by
          have heq : (∑ i : Fin q, lam i.castSucc * f i.castSucc y) +
              lam (Fin.last q) * f (Fin.last q) y -
              ((∑ i : Fin q, lam i.castSucc * f i.castSucc z) +
                lam (Fin.last q) * f (Fin.last q) z) =
              ((∑ i : Fin q, lam i.castSucc * f i.castSucc y) -
                (∑ i : Fin q, lam i.castSucc * f i.castSucc z)) +
              lam (Fin.last q) * (f (Fin.last q) y - f (Fin.last q) z) := by ring
          rw [heq]
          exact abs_add_le _ _
      _ ≤ K₁ * ‖y - z‖ + |lam (Fin.last q)| * (K₂ * ‖y - z‖) := by
          rw [abs_mul]
          exact add_le_add (hlip₁ y hy.1 z hz.1)
            (mul_le_mul_of_nonneg_left (hlip₂ y hy.2 z hz.2) (abs_nonneg _))
      _ = (K₁ + |lam (Fin.last q)| * K₂) * ‖y - z‖ := by ring

/-- Subdifferential inclusion rule (`\label{subdiffeqlabgen}`, Eq. `\ref{subdiffeqlabgen}`):
for locally Lipschitz functions `f_1, ..., f_p : H → ℝ` at `u` and real weights `lam_1, ..., lam_p`,
`clarkeGradSubdiff (fun x ↦ ∑ i, lam i * f i x) u ⊆ ∑ i, lam i • clarkeGradSubdiff (f i) u`. -/
theorem clarkeGradSubdiff_weighted_sum_subset [CompleteSpace H] {p : ℕ} {f : Fin p → H → ℝ} {u : H}
    (hllc : ∀ i : Fin p, IsLocallyLipschitzAt (f i) u) (lam : Fin p → ℝ) :
    clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) u ⊆
      ∑ i : Fin p, lam i • clarkeGradSubdiff (f i) u := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    have hfun_eq : (fun x : H ↦ ∑ i : Fin (p + 1), lam i * f i x) =
        (fun x : H ↦ ∑ i : Fin p, lam i.castSucc * f i.castSucc x) +
          (lam (Fin.last p) • f (Fin.last p)) := by
      ext x
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc]
    have hllc_init : IsLocallyLipschitzAt
        (fun x : H ↦ ∑ i : Fin p, lam i.castSucc * f i.castSucc x) u :=
      isLocallyLipschitzAt_weighted_sum (fun i ↦ hllc i.castSucc) (fun i ↦ lam i.castSucc)
    have hllc_last : IsLocallyLipschitzAt (lam (Fin.last p) • f (Fin.last p)) u := by
      obtain ⟨K, hK0, U, hU, hlip⟩ := hllc (Fin.last p)
      refine ⟨|lam (Fin.last p)| * K, mul_nonneg (abs_nonneg _) hK0, U, hU, fun y hy z hz ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg _)
    rw [hfun_eq, Fin.sum_univ_castSucc]
    refine (clarkeGradSubdiff_add_subset hllc_init hllc_last).trans ?_
    rw [clarkeGradSubdiff_smul (hllc (Fin.last p)) (lam (Fin.last p))]
    exact Set.add_subset_add_right (ih (fun i ↦ hllc i.castSucc) (fun i ↦ lam i.castSucc))

private lemma mem_finset_sum_smul_iff {m : ℕ} (S : Fin m → Set H) (c : Fin m → ℝ) (w : H) :
    w ∈ ∑ i : Fin m, c i • S i ↔
      ∃ ξ : Fin m → H, (∀ i : Fin m, ξ i ∈ S i) ∧ ∑ i : Fin m, c i • ξ i = w := by
  induction m generalizing w with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_zero]
    exact ⟨fun hw ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hw.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
  | succ r ihr =>
    rw [Fin.sum_univ_castSucc, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨z₁, hz₁, z₂, ⟨ξ_last, hξ_last, rfl⟩, rfl⟩
      obtain ⟨ξ₀, hξ₀, rfl⟩ := (ihr (fun i ↦ S i.castSucc) (fun i ↦ c i.castSucc) z₁).1 hz₁
      refine ⟨Fin.snoc ξ₀ ξ_last,
        fun i ↦ Fin.lastCases (by simpa using hξ_last) (fun j ↦ by simpa using hξ₀ j) i, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨∑ i : Fin r, c i.castSucc • ξ i.castSucc, ?_,
        c (Fin.last r) • ξ (Fin.last r), ⟨ξ (Fin.last r), hξ (Fin.last r), rfl⟩, ?_⟩
      · exact (ihr (fun i ↦ S i.castSucc) (fun i ↦ c i.castSucc) _).2
          ⟨fun i ↦ ξ i.castSucc, fun i ↦ hξ i.castSucc, rfl⟩
      · rw [Fin.sum_univ_castSucc]

/-- Subdifferential weighted sum equality (`\label{subdiffeqlabgen}`, Eq. `\ref{subdiffeqlab}`):
when each `f_i` is Clarke subdifferentially regular at `u` and `lam_i ≥ 0`,
`clarkeGradSubdiff (fun x ↦ ∑ i, lam i * f i x) u = ∑ i, lam i • clarkeGradSubdiff (f i) u`. -/
theorem clarkeGradSubdiff_weighted_sum_eq_of_isClarkeRegularAt [CompleteSpace H] {p : ℕ}
    {f : Fin p → H → ℝ} {u : H}
    (hllc : ∀ i : Fin p, IsLocallyLipschitzAt (f i) u)
    (hreg : ∀ i : Fin p, IsClarkeRegularAt (f i) u)
    {lam : Fin p → ℝ} (hlam : 0 ≤ lam) :
    clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) u =
      ∑ i : Fin p, lam i • clarkeGradSubdiff (f i) u := by
  refine Set.Subset.antisymm (clarkeGradSubdiff_weighted_sum_subset hllc lam) ?_
  rintro g hg
  obtain ⟨ξ, hξ_mem, rfl⟩ := (mem_finset_sum_smul_iff _ _ _).1 hg
  let G : H → ℝ := fun x ↦ ∑ i : Fin p, lam i * f i x
  have hG_llc : IsLocallyLipschitzAt G u := isLocallyLipschitzAt_weighted_sum hllc lam
  rw [mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv hG_llc]
  intro v
  have hinner : ⟪∑ i : Fin p, lam i • ξ i, v⟫_ℝ ≤
      ∑ i : Fin p, lam i * (clarkeDirDeriv (f i) u v).toReal := by
    rw [sum_inner]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (hlam i)
    exact (mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv (hllc i)).1 (hξ_mem i) v
  have htend_G : Tendsto (fun t : ℝ ↦ (G (u + t • v) - G u) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin p, lam i * (clarkeDirDeriv (f i) u v).toReal)) := by
    have htend_i : ∀ i : Fin p, Tendsto (fun t : ℝ ↦ (f i (u + t • v) - f i u) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv (f i) u v).toReal) := by
      intro i
      exact (isClarkeRegularAt_iff_hasRightDirDerivAt (hllc i)).1 (hreg i) v
    have hsum_tend : ∀ (s : Finset (Fin p)),
        Tendsto (fun t : ℝ ↦ ∑ i ∈ s, lam i * ((f i (u + t • v) - f i u) / t))
          (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, lam i * (clarkeDirDeriv (f i) u v).toReal)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ihs =>
        simp only [Finset.sum_insert hi]
        exact ((htend_i i).const_mul (lam i)).add ihs
    refine (hsum_tend Finset.univ).congr fun t ↦ ?_
    simp only [G, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hray_le : ∑ i : Fin p, lam i * (clarkeDirDeriv (f i) u v).toReal ≤
      (clarkeDirDeriv G u v).toReal := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨KG, hKG⟩ := hG_llc
    have hcoe_le : ((∑ i : Fin p, lam i * (clarkeDirDeriv (f i) u v).toReal) - ε : ℝ) ≤
        (clarkeDirDeriv G u v).toReal := by
      rw [← EReal.coe_le_coe_iff, hKG.coe_toReal_clarkeDirDeriv v, clarkeDirDeriv_def,
        Filter.limsup_eq, le_sInf_iff]
      intro a ha
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ha
      have huU : u ∈ U := mem_of_mem_nhds hU
      have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (∑ i : Fin p, lam i * (clarkeDirDeriv (f i) u v).toReal) - ε ≤
            (G (u + t • v) - G u) / t :=
        Filter.Eventually.mono (htend_G.eventually (Ioi_mem_nhds (sub_lt_self _ hε)))
          fun _ ht ↦ le_of_lt ht
      obtain ⟨t, htV, ht_ge⟩ := Filter.Eventually.exists (Filter.inter_mem hV hev_t)
      have hmem := hUV (Set.mk_mem_prod huU htV)
      exact (EReal.coe_le_coe_iff.2 ht_ge).trans hmem
    linarith
  exact hinner.trans hray_le

/-- Exact subdifferential sum rule when at least `p - 1` of the functions `f_i` are `C^1` at `u`
(Remark at lines 395–397 of `main.tex`). -/
theorem clarkeGradSubdiff_weighted_sum_eq_of_c1_except_one [CompleteSpace H] {p : ℕ}
    {f : Fin p → H → ℝ} {u : H} {i₀ : Fin p}
    (hllc₀ : IsLocallyLipschitzAt (f i₀) u)
    (hc1 : ∀ i : Fin p, i ≠ i₀ → ContDiffAt ℝ 1 (f i) u)
    (lam : Fin p → ℝ) :
    clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) u =
      ∑ i : Fin p, lam i • clarkeGradSubdiff (f i) u := by
  let gSmooth : H → ℝ := fun x ↦ ∑ i ∈ Finset.univ.erase i₀, lam i * f i x
  have hgSmooth_c1 : ContDiffAt ℝ 1 gSmooth u := by
    refine ContDiffAt.sum fun i hi ↦ ?_
    exact contDiffAt_const.mul (hc1 i (Finset.ne_of_mem_erase hi))
  have hgSmooth_strict : HasStrictFDerivAt gSmooth (innerSL ℝ (gradient gSmooth u)) u := by
    have h1 := hgSmooth_c1.hasStrictFDerivAt
      (hgSmooth_c1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
    have hgrad :
        gradient gSmooth u = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ gSmooth u) := rfl
    convert h1 using 1
    ext v
    simp [hgrad, InnerProductSpace.toDual_symm_apply]
  have hfun_eq : (fun x ↦ ∑ i : Fin p, lam i * f i x) =
      (fun x ↦ lam i₀ * f i₀ x) + gSmooth := by
    ext x
    simp only [Pi.add_apply, gSmooth]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  rw [hfun_eq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hgSmooth_strict]
  have hgSmooth_sub : clarkeGradSubdiff gSmooth u = {gradient gSmooth u} :=
    hgSmooth_strict.clarkeGradSubdiff_eq_singleton
  have hsingleton_sum : ∀ (s : Finset (Fin p)) (a : Fin p → H),
      ∑ i ∈ s, ({a i} : Set H) = {∑ i ∈ s, a i} := by
    intro s a
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ihs =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ihs, Set.singleton_add_singleton]
  have h_erase_sum : ∑ i ∈ Finset.univ.erase i₀, lam i • clarkeGradSubdiff (f i) u =
      {gradient gSmooth u} := by
    have heach : ∀ i ∈ Finset.univ.erase i₀,
        lam i • clarkeGradSubdiff (f i) u = {lam i • gradient (f i) u} := by
      intro i hi
      rw [contDiffAt_clarkeGradSubdiff_eq_singleton (hc1 i (Finset.ne_of_mem_erase hi)),
        Set.smul_set_singleton]
    rw [Finset.sum_congr rfl heach, hsingleton_sum]
    congr 1
    have hgSmooth_eq : gSmooth = ∑ i ∈ Finset.univ.erase i₀, lam i • f i := by
      ext x; simp [gSmooth]
    have hfderiv_sum :
        HasFDerivAt gSmooth (∑ i ∈ Finset.univ.erase i₀, lam i • fderiv ℝ (f i) u) u := by
      rw [hgSmooth_eq]
      exact HasFDerivAt.sum fun i hi ↦
        ((hc1 i (Finset.ne_of_mem_erase hi)).differentiableAt one_ne_zero).hasFDerivAt.const_smul
          (lam i)
    have hgrad_eq :
        gradient gSmooth u = ∑ i ∈ Finset.univ.erase i₀, lam i • gradient (f i) u := by
      simp only [gradient, hfderiv_sum.fderiv, map_sum, map_smul]
    exact hgrad_eq.symm
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ lam i • clarkeGradSubdiff (f i) u)
    (Finset.mem_univ i₀), h_erase_sum]
  have hsmul_i₀ :
      clarkeGradSubdiff (fun x ↦ lam i₀ * f i₀ x) u = lam i₀ • clarkeGradSubdiff (f i₀) u := by
    have h1 : (fun x ↦ lam i₀ * f i₀ x) = lam i₀ • f i₀ := by ext x; simp
    rw [h1]
    exact clarkeGradSubdiff_smul hllc₀ (lam i₀)
  rw [hsmul_i₀]

end ClarkeWeightedSum

/-! ### Main Theorem: Characterization of V-Invex Families with Common Kernel -/

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weighted conic tangent cone
`K_x(u) = ⋃_{λ ≥ 0} (J(F(u))^T λ × {λ^T b(x; u)})` in `H × ℝ` from Theorem `\ref{MTh}` (line 451),
where `b_i(x; u) = β_i(x; u) * (f_i(x) - f_i(u))`. -/
@[expose] def weightedConicTangentCone {p : ℕ} (f : Fin p → H → ℝ) (β : Fin p → H → H → ℝ)
    (x u : H) : Set (H × ℝ) :=
  {q : H × ℝ | ∃ (lam : Fin p → ℝ) (ξ : Fin p → H),
    (∀ i : Fin p, 0 ≤ lam i) ∧
      (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (f i) u) ∧
      q = (∑ i : Fin p, lam i • ξ i, ∑ i : Fin p, lam i * (β i x u * (f i x - f i u)))}

/-- Definitional unfolding of `weightedConicTangentCone`. -/
theorem weightedConicTangentCone_def {p : ℕ} (f : Fin p → H → ℝ) (β : Fin p → H → H → ℝ)
    (x u : H) :
    weightedConicTangentCone f β x u =
      {q : H × ℝ | ∃ (lam : Fin p → ℝ) (ξ : Fin p → H),
        (∀ i : Fin p, 0 ≤ lam i) ∧
          (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (f i) u) ∧
          q = (∑ i : Fin p, lam i • ξ i, ∑ i : Fin p, lam i * (β i x u * (f i x - f i u)))} := rfl

private lemma zero_mem_weightedConicTangentCone [CompleteSpace H] {p : ℕ} {f : Fin p → H → ℝ}
    {β : Fin p → H → H → ℝ} (hllc : ∀ i : Fin p, LocallyLipschitz (f i)) (x u : H) :
    ((0 : H), (0 : ℝ)) ∈ weightedConicTangentCone f β x u := by
  have hex_sub : ∀ i : Fin p, ∃ g : H, g ∈ clarkeGradSubdiff (f i) u := fun i ↦
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u).nonempty_clarkeGradSubdiff
  choose ξ hξ using hex_sub
  exact ⟨0, ξ, fun _ ↦ le_rfl, hξ, by simp⟩

private lemma convex_weightedConicTangentCone [CompleteSpace H] {p : ℕ} {f : Fin p → H → ℝ}
    {β : Fin p → H → H → ℝ} (hllc : ∀ i : Fin p, LocallyLipschitz (f i)) (x u : H) :
    Convex ℝ (weightedConicTangentCone f β x u) := by
  rintro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases hq₁ with ⟨lam₁, ξ₁, hlam₁, hξ₁, rfl⟩
  rcases hq₂ with ⟨lam₂, ξ₂, hlam₂, hξ₂, rfl⟩
  have hex_sub : ∀ i : Fin p, ∃ g : H, g ∈ clarkeGradSubdiff (f i) u := fun i ↦
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u).nonempty_clarkeGradSubdiff
  choose ξ₀ hξ₀ using hex_sub
  let lam : Fin p → ℝ := fun i ↦ a * lam₁ i + b * lam₂ i
  let ξ : Fin p → H := fun i ↦
    if hli : lam i = 0 then ξ₀ i
    else ((a * lam₁ i) / lam i) • ξ₁ i + ((b * lam₂ i) / lam i) • ξ₂ i
  refine ⟨lam, ξ, fun i ↦ add_nonneg (mul_nonneg ha (hlam₁ i)) (mul_nonneg hb (hlam₂ i)),
    fun i ↦ ?_, ?_⟩
  · dsimp only [ξ]
    split_ifs with hli
    · exact hξ₀ i
    · have hli_pos : 0 < lam i :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg ha (hlam₁ i)) (mul_nonneg hb (hlam₂ i)))
          (Ne.symm hli)
      refine convex_clarkeGradSubdiff (f i) u (hξ₁ i) (hξ₂ i)
        (div_nonneg (mul_nonneg ha (hlam₁ i)) hli_pos.le)
        (div_nonneg (mul_nonneg hb (hlam₂ i)) hli_pos.le) ?_
      rw [← add_div]
      exact div_self hli
  · ext
    · simp only [Prod.smul_fst, Prod.fst_add, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ξ]
      split_ifs with hli
      · have h1 : a * lam₁ i = 0 := by
          linarith [mul_nonneg ha (hlam₁ i), mul_nonneg hb (hlam₂ i)]
        have h2 : b * lam₂ i = 0 := by
          linarith [mul_nonneg ha (hlam₁ i), mul_nonneg hb (hlam₂ i)]
        rw [← mul_smul, ← mul_smul, h1, h2, zero_smul, zero_smul, add_zero, hli,
          zero_smul]
      · rw [← mul_smul, ← mul_smul, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hli, mul_div_cancel₀ _ hli]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [lam]
      ring

private lemma smul_mem_weightedConicTangentCone {p : ℕ} {f : Fin p → H → ℝ}
    {β : Fin p → H → H → ℝ} {x u : H} {q : H × ℝ}
    (hq : q ∈ weightedConicTangentCone f β x u) {t : ℝ} (ht : 0 ≤ t) :
    t • q ∈ weightedConicTangentCone f β x u := by
  rcases hq with ⟨lam, ξ, hlam, hξ, rfl⟩
  refine ⟨fun i ↦ t * lam i, ξ, fun i ↦ mul_nonneg ht (hlam i), hξ, ?_⟩
  ext
  · simp [Finset.smul_sum, mul_smul]
  · simp [smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Equivalence between condition `(i)` of Theorem `\ref{MTh}` and V-invexity
with reciprocal weights `(β i x u)⁻¹`. -/
theorem vInvex_common_eta_implies_isVInvexWith {p : ℕ} {f : Fin p → H → ℝ}
    {β : Fin p → H → H → ℝ} (hβ : ∀ i x u, 0 < β i x u) (η : H → H → H) :
    (∀ i : Fin p, ∀ x u : H, ∀ ξ ∈ clarkeGradSubdiff (f i) u,
      ⟪ξ, η x u⟫_ℝ ≤ β i x u * (f i x - f i u)) ↔
      IsVInvexWith (fun x i ↦ f i x) (fun i x u ↦ (β i x u)⁻¹) η := by
  refine ⟨fun h ↦ ⟨fun i x u ↦ inv_pos.2 (hβ i x u), fun x u i ξ hξ ↦ ?_⟩,
    fun ⟨_, h⟩ i x u ξ hξ ↦ ?_⟩
  · have h1 := h i x u ξ hξ
    rw [inv_mul_le_iff₀ (hβ i x u)]
    exact h1
  · have h1 := h x u i ξ hξ
    rwa [inv_mul_le_iff₀ (hβ i x u)] at h1

/-- Main Theorem (`\label{2.2.6}` / `\label{MTh}`): let `f_1, ..., f_p : H → ℝ` be locally
Lipschitz functions on a finite-dimensional real Hilbert space, let `β_i : H → H → ℝ` be positive
coefficient functions, and assume the weighted conic tangent cone `weightedConicTangentCone f β x u`
is closed for all `x, u : H`. Then the following four conditions are equivalent:
1. `(i)` `f_1, ..., f_p` satisfy `⟪ξ, η(x, u)⟫ ≤ β_i(x, u)(f_i(x) - f_i(u))` with a common `η`.
2. `(ii)` Every nonnegative scalarization `∑ i, lam_i β_i f_i` satisfies the invexity inequality
   with respect to the same `η`.
3. `(iii)` Every nonnegative scalarization `∑ i, lam_i β_i f_i` satisfies the invexity inequality
   with respect to some kernel `η_lam`.
4. `(iv)` For every `lam ≥ 0`, whenever `∑ i, lam_i ξ^i = 0` for some `ξ^i ∈ ∂ f_i(u)`, the point
   `u` minimizes `x ↦ ∑ i, lam_i β_i(x, u) f_i(x)` globally over `H`. -/
theorem vInvex_common_eta_tfae [FiniteDimensional ℝ H] {p : ℕ} {f : Fin p → H → ℝ}
    {β : Fin p → H → H → ℝ} (hllc : ∀ i : Fin p, LocallyLipschitz (f i))
    (_hβ : ∀ i x u, 0 < β i x u)
    (hclosed : ∀ x u : H, IsClosed (weightedConicTangentCone f β x u)) :
    List.TFAE [
      ∃ η : H → H → H, ∀ i : Fin p, ∀ x u : H, ∀ ξ ∈ clarkeGradSubdiff (f i) u,
        ⟪ξ, η x u⟫_ℝ ≤ β i x u * (f i x - f i u),
      ∃ η : H → H → H, ∀ lam : Fin p → ℝ, (∀ i : Fin p, 0 ≤ lam i) → ∀ x u : H,
        ∀ ξ : Fin p → H, (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (f i) u) →
          ∑ i : Fin p, lam i * ⟪ξ i, η x u⟫_ℝ ≤ ∑ i : Fin p, lam i * (β i x u * (f i x - f i u)),
      ∀ lam : Fin p → ℝ, (∀ i : Fin p, 0 ≤ lam i) →
        ∃ η : H → H → H, ∀ x u : H, ∀ ξ : Fin p → H,
          (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (f i) u) →
            ∑ i : Fin p, lam i * ⟪ξ i, η x u⟫_ℝ ≤ ∑ i : Fin p, lam i * (β i x u * (f i x - f i u)),
      ∀ lam : Fin p → ℝ, (∀ i : Fin p, 0 ≤ lam i) → ∀ u : H,
        (∃ ξ : Fin p → H, (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (f i) u) ∧
          ∑ i : Fin p, lam i • ξ i = 0) →
        ∀ x : H, ∑ i : Fin p, lam i * (β i x u * f i u) ≤ ∑ i : Fin p, lam i * (β i x u * f i x)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨η, hη⟩
    refine ⟨η, fun lam hlam x u ξ hξ ↦ ?_⟩
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hη i x u (ξ i) (hξ i)) (hlam i)
  tfae_have 2 → 3 := by
    rintro ⟨η, hη⟩ lam hlam
    exact ⟨η, hη lam hlam⟩
  tfae_have 3 → 4 := by
    intro h3 lam hlam u ⟨ξ, hξ, hsum⟩ x
    obtain ⟨η, hη⟩ := h3 lam hlam
    have h1 := hη x u ξ hξ
    have h0 : ∑ i : Fin p, lam i * ⟪ξ i, η x u⟫_ℝ = 0 := by
      have hinner : ⟪∑ i : Fin p, lam i • ξ i, η x u⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
      simpa [sum_inner, real_inner_smul_left] using hinner
    rw [h0] at h1
    have hdiff : ∑ i : Fin p, lam i * (β i x u * (f i x - f i u)) =
        (∑ i : Fin p, lam i * (β i x u * f i x)) - ∑ i : Fin p, lam i * (β i x u * f i u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  tfae_have 4 → 1 := by
    intro h4
    have hex : ∀ pair : H × H, ∃ d : H,
        ∀ i : Fin p, ∀ ξ ∈ clarkeGradSubdiff (f i) pair.2,
          ⟪ξ, d⟫_ℝ ≤ β i pair.1 pair.2 * (f i pair.1 - f i pair.2) := by
      rintro ⟨x, u⟩
      have hnot_mem : ((0 : H), (-1 : ℝ)) ∉ weightedConicTangentCone f β x u := by
        rintro ⟨lam, ξ, hlam, hξ, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨hsum0, hsum1⟩
        have hmin := h4 lam hlam u ⟨ξ, hξ, hsum0.symm⟩ x
        have hdiff : ∑ i : Fin p, lam i * (β i x u * (f i x - f i u)) =
            (∑ i : Fin p, lam i * (β i x u * f i x)) - ∑ i : Fin p, lam i * (β i x u * f i u) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      obtain ⟨L, α, hL0, hLK⟩ := geometric_hahn_banach_point_closed
        (convex_weightedConicTangentCone hllc x u) (hclosed x u) hnot_mem
      let w : H := (InnerProductSpace.toDual ℝ H).symm (L.comp (ContinuousLinearMap.inl ℝ H ℝ))
      let r : ℝ := L (0, 1)
      have hL_decomp : ∀ q : H × ℝ, L q = ⟪w, q.1⟫_ℝ + r * q.2 := by
        intro q
        have hq : q = ContinuousLinearMap.inl ℝ H ℝ q.1 + q.2 • ((0 : H), (1 : ℝ)) := by
          ext <;> simp
        calc L q = L (ContinuousLinearMap.inl ℝ H ℝ q.1) + q.2 * L (0, 1) := by
              nth_rw 1 [hq]
              rw [map_add, map_smul, smul_eq_mul]
          _ = ⟪w, q.1⟫_ℝ + r * q.2 := by
              simp [w, r, InnerProductSpace.toDual_symm_apply, mul_comm]
      have h0_cone := hLK ((0 : H), (0 : ℝ)) (zero_mem_weightedConicTangentCone hllc x u)
      rw [hL_decomp, inner_zero_right, mul_zero, add_zero] at h0_cone
      rw [hL_decomp, inner_zero_right, mul_neg_one, zero_add] at hL0
      have hr_pos : 0 < r := by linarith
      have hcone_nonneg : ∀ q ∈ weightedConicTangentCone f β x u, 0 ≤ ⟪w, q.1⟫_ℝ + r * q.2 := by
        intro q hq
        by_contra hneg
        push Not at hneg
        let t : ℝ := (|α| + 1) / (-(⟪w, q.1⟫_ℝ + r * q.2))
        have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
        have hmem_t := smul_mem_weightedConicTangentCone hq ht_pos.le
        have hlt_t := hLK (t • q) hmem_t
        rw [hL_decomp] at hlt_t
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right] at hlt_t
        have hfac : t * (⟪w, q.1⟫_ℝ + r * q.2) = -(|α| + 1) := by
          have hne : -(⟪w, q.1⟫_ℝ + r * q.2) ≠ 0 := by linarith
          have hne' : ⟪w, q.1⟫_ℝ + r * q.2 ≠ 0 := by linarith
          dsimp only [t]
          field_simp [hne, hne']
        linarith [neg_abs_le α]
      refine ⟨-r⁻¹ • w, fun i ξ₀ hξ₀ ↦ ?_⟩
      have hex_sub : ∀ j : Fin p, ∃ g : H, g ∈ clarkeGradSubdiff (f j) u := fun j ↦
        (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc j) u).nonempty_clarkeGradSubdiff
      choose ξ_base hξ_base using hex_sub
      let ξ : Fin p → H := Function.update ξ_base i ξ₀
      have hξ_all : ∀ j : Fin p, ξ j ∈ clarkeGradSubdiff (f j) u := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [ξ, hξ₀]
        · simp [ξ, hji, hξ_base j]
      have hq_mem : (ξ₀, β i x u * (f i x - f i u)) ∈ weightedConicTangentCone f β x u := by
        refine ⟨Pi.single i 1, ξ, fun j ↦ ?_, hξ_all, ?_⟩
        · by_cases hji : j = i <;> simp [hji]
        · ext
          · simp [ξ, Pi.single_apply]
          · simp [Pi.single_apply]
      have hnonneg_i := hcone_nonneg _ hq_mem
      rw [inner_smul_right]
      have h1 : 0 ≤ r * (r⁻¹ * ⟪ξ₀, w⟫_ℝ + β i x u * (f i x - f i u)) := by
        calc 0 ≤ ⟪w, ξ₀⟫_ℝ + r * (β i x u * (f i x - f i u)) := hnonneg_i
          _ = ⟪ξ₀, w⟫_ℝ + r * (β i x u * (f i x - f i u)) := by rw [real_inner_comm]
          _ = r * (r⁻¹ * ⟪ξ₀, w⟫_ℝ + β i x u * (f i x - f i u)) := by
              field_simp [hr_pos.ne']
      have h2 : 0 ≤ r⁻¹ * ⟪ξ₀, w⟫_ℝ + β i x u * (f i x - f i u) :=
        nonneg_of_mul_nonneg_right h1 hr_pos
      linarith
    choose η hη using hex
    exact ⟨fun x u ↦ η (x, u), fun i x u ξ hξ ↦ hη (x, u) i ξ hξ⟩
  tfae_finish

/-- Nonsmooth Clarke-regular common-kernel characterization (Remark `\label{subdifeq}`,
lines 373–377): when `f_1, ..., f_p` are Clarke subdifferentially regular and the cones
`weightedConicTangentCone f (fun _ _ _ ↦ 1) x u` are closed, `f_1, ..., f_p` are Clarke invex
with a common kernel `η` iff every nonnegative combination `∑ i, lam_i f_i` has the property that
every stationary point is a global minimum. -/
theorem clarke_regular_common_invex_tfae [FiniteDimensional ℝ H] [CompleteSpace H] {p : ℕ}
    {f : Fin p → H → ℝ} (hllc : ∀ i : Fin p, LocallyLipschitz (f i))
    (hreg : ∀ i : Fin p, ∀ u : H, IsClarkeRegularAt (f i) u)
    (hclosed : ∀ x u : H, IsClosed (weightedConicTangentCone f (fun _ _ _ ↦ 1) x u)) :
    (∃ η : H → H → H, ∀ i : Fin p, IsClarkeInvexWith (f i) η) ↔
      ∀ lam : Fin p → ℝ, (∀ i : Fin p, 0 ≤ lam i) → ∀ u : H,
        (0 : H) ∈ clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) u →
          IsMinOn (fun x ↦ ∑ i : Fin p, lam i * f i x) Set.univ u := by
  have hmth := vInvex_common_eta_tfae (β := fun _ _ _ ↦ 1) hllc
    (fun _ _ _ ↦ zero_lt_one) hclosed
  have h14 := hmth.out 1 4
  simp only [one_mul] at h14
  rw [exists_congr fun η ↦ forall_congr' fun i ↦ isClarkeInvexWith_def (f i) η, h14]
  refine forall_congr' fun lam ↦ forall_congr' fun hlam ↦ forall_congr' fun u ↦ ?_
  have hsum_rule := clarkeGradSubdiff_weighted_sum_eq_of_isClarkeRegularAt
    (fun i ↦ locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u)
    (fun i ↦ hreg i u) hlam
  have hstat_iff : (0 : H) ∈ clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) u ↔
      ∃ ξ : Fin p → H, (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (f i) u) ∧
        ∑ i : Fin p, lam i • ξ i = 0 := by
    rw [hsum_rule]
    exact mem_finset_sum_smul_iff (fun i ↦ clarkeGradSubdiff (f i) u) lam 0
  rw [hstat_iff]
  refine forall_congr' fun _ ↦ ?_
  simp [IsMinOn, IsMinFilter]

/-- Nonsmooth common-kernel invexity without Clarke regularity (Remark `\label{l1}`, lines
431–442): when the unweighted conic tangent cones
`weightedConicTangentCone f (fun _ _ _ ↦ 1) x u` are closed, `f_1, ..., f_p` share a common
invexity kernel `η` iff for every `lam ≥ 0` and every `u` with
`0 ∈ ∑ i, lam i • clarkeGradSubdiff (f i) u`, `u` is a global minimum of `∑ i, lam i * f i`
(which in turn implies `0 ∈ clarkeGradSubdiff (fun x ↦ ∑ i, lam i * f i x) u`). -/
theorem nonsmooth_common_invex_without_regularity [FiniteDimensional ℝ H] {p : ℕ}
    {f : Fin p → H → ℝ} (hllc : ∀ i : Fin p, LocallyLipschitz (f i))
    (hclosed : ∀ x u : H, IsClosed (weightedConicTangentCone f (fun _ _ _ ↦ 1) x u)) :
    ((∃ η : H → H → H, ∀ i : Fin p, IsClarkeInvexWith (f i) η) ↔
      ∀ lam : Fin p → ℝ, (∀ i : Fin p, 0 ≤ lam i) → ∀ u : H,
        (0 : H) ∈ ∑ i : Fin p, lam i • clarkeGradSubdiff (f i) u →
          IsMinOn (fun x ↦ ∑ i : Fin p, lam i * f i x) Set.univ u) ∧
    (∀ lam : Fin p → ℝ, (∀ i : Fin p, 0 ≤ lam i) → ∀ u : H,
      (∀ v : H, IsMinOn (fun x ↦ ∑ i : Fin p, lam i * f i x) Set.univ v →
        (0 : H) ∈ clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) v) →
      IsMinOn (fun x ↦ ∑ i : Fin p, lam i * f i x) Set.univ u →
        (0 : H) ∈ clarkeGradSubdiff (fun x ↦ ∑ i : Fin p, lam i * f i x) u) := by
  refine ⟨?_, fun lam _ u hfermat hmin ↦ hfermat u hmin⟩
  have hmth := vInvex_common_eta_tfae (β := fun _ _ _ ↦ 1) hllc
    (fun _ _ _ ↦ zero_lt_one) hclosed
  have h14 := hmth.out 1 4
  simp only [one_mul] at h14
  rw [exists_congr fun η ↦ forall_congr' fun i ↦ isClarkeInvexWith_def (f i) η, h14]
  refine forall_congr' fun lam ↦ forall_congr' fun _ ↦ forall_congr' fun u ↦ ?_
  rw [mem_finset_sum_smul_iff (fun i ↦ clarkeGradSubdiff (f i) u) lam 0]
  refine forall_congr' fun _ ↦ ?_
  simp [IsMinOn, IsMinFilter]

end MainTheorem

/-! ### Intended-Domain Witness and Errata Counterexamples -/

section Witnesses

/-- Non-degenerate intended-domain witness for Theorem `\ref{MTh}` on `EuclideanSpace ℝ (Fin 2)`
with `p = 2` nonsmooth functions `f_i(x) = (i + 1) * (|x_0| + exp(x_1))` and
non-constant positive weights `β_i(x, u) = ((i + 1) * (1 + ‖x - u‖^2))⁻¹`:
the weighted conic tangent cones are closed, the functions are V-invex with a common kernel,
and all four equivalent conditions hold. -/
theorem exists_nontrivial_vInvex_common_eta_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (β : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i, LocallyLipschitz (f i)) ∧
      (∀ i x u, 0 < β i x u) ∧
      (∀ x u, IsClosed (weightedConicTangentCone f β x u)) ∧
      (∃ η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2),
        ∀ i x u, ∀ ξ ∈ clarkeGradSubdiff (f i) u,
          ⟪ξ, η x u⟫_ℝ ≤ β i x u * (f i x - f i u)) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    ((i : ℝ) + 1) * (|x.ofLp 0| + Real.exp (x.ofLp 1))
  let β : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x u ↦
    (((i : ℝ) + 1) * (1 + ‖x - u‖ ^ 2))⁻¹
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := by
    intro i
    have habs : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x.ofLp 0|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x.ofLp 0 + b * y.ofLp 0| ≤ |a * x.ofLp 0| + |b * y.ofLp 0| := abs_add_le _ _
        _ = a * |x.ofLp 0| + b * |y.ofLp 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hexp : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x.ofLp 1)) :=
      (convexOn_exp).comp_linearMap (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    have hc : 0 ≤ ((i : ℝ) + 1) := by positivity
    convert (habs.add hexp).smul hc using 1
  have hcont : ∀ i : Fin 2, Continuous (f i) := by
    intro i
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact continuous_const.mul
      ((continuous_abs.comp hc0).add (Real.continuous_exp.comp hc1))
  have hllc : ∀ i : Fin 2, LocallyLipschitz (f i) := fun i ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 fun x ↦
      isLocallyLipschitzAt_of_convexOn_of_continuousAt (hconv i) (hcont i).continuousAt
  have hβ : ∀ i x u, 0 < β i x u := fun i x u ↦ by
    dsimp only [β]
    positivity
  have hβ_le : ∀ i x u, β i x u ≤ 1 := fun i x u ↦ by
    dsimp only [β]
    rw [inv_le_one_iff₀]
    right
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hn : 0 ≤ ‖x - u‖ ^ 2 := sq_nonneg _
    nlinarith
  let η : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ if f 0 x - f 0 u < 0 then x - u else 0
  have hη : ∀ i x u, ∀ ξ ∈ clarkeGradSubdiff (f i) u,
      ⟪ξ, η x u⟫_ℝ ≤ β i x u * (f i x - f i u) := by
    intro i x u ξ hξ
    have hdiff_sign : (f 0 x - f 0 u < 0) ↔ (f i x - f i u < 0) := by
      dsimp only [f]
      fin_cases i
      · simp
      · simp only [Fin.val_zero, CharP.cast_eq_zero, Nat.cast_one, zero_add, one_mul]
        constructor <;> intro h <;> linarith
    dsimp only [η]
    split_ifs with hneg0
    · have hnegi : f i x - f i u < 0 := hdiff_sign.1 hneg0
      have hsub := ConvexOn.isClarkeInvexWith_sub (hconv i) (hcont i) x u ξ hξ
      have hmul : 1 * (f i x - f i u) ≤ β i x u * (f i x - f i u) :=
        mul_le_mul_of_nonpos_right (hβ_le i x u) hnegi.le
      linarith
    · push Not at hneg0
      have hnonnegi : 0 ≤ f i x - f i u := by
        by_contra hlt
        push Not at hlt
        exact absurd (hdiff_sign.2 hlt) (not_lt.2 hneg0)
      rw [inner_zero_right]
      exact mul_nonneg (hβ i x u).le hnonnegi
  have hsub_snd : ∀ (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2))
      (ξ : EuclideanSpace ℝ (Fin 2)),
      ξ ∈ clarkeGradSubdiff (f i) u →
        ξ.ofLp 1 = ((i : ℝ) + 1) * Real.exp (u.ofLp 1) := by
    intro i u ξ hξ
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ((i : ℝ) + 1) * |z.ofLp 0|
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ((i : ℝ) + 1) * Real.exp (z.ofLp 1)
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (1 : Fin 2) (((i : ℝ) + 1) * Real.exp (u.ofLp 1))
    have hstrict : HasStrictFDerivAt h (innerSL ℝ e₁) u := by
      have hp1 : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap u := by
        simpa using
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.hasStrictFDerivAt
      have hexp1 : HasStrictFDerivAt (fun s : ℝ ↦ ((i : ℝ) + 1) * Real.exp s)
          (ContinuousLinearMap.toSpanSingleton ℝ (((i : ℝ) + 1) * Real.exp (u.ofLp 1)))
          (u.ofLp 1) :=
        ((Real.hasStrictDerivAt_exp (u.ofLp 1)).const_mul ((i : ℝ) + 1)).hasStrictFDerivAt
      convert hexp1.comp u hp1 using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [e₁, innerSL_apply_apply, EuclideanSpace.inner_single_left, mul_comm]
    have hfeq : f i = g + h := by
      ext z
      simp [f, g, h, mul_add]
    rw [hfeq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict, Set.mem_add] at hξ
    rcases hξ with ⟨ζ, hζ, _, rfl, rfl⟩
    have hζ1 : ζ.ofLp 1 = 0 := by
      have hdir0 : ∀ s : ℝ, clarkeDirDeriv g u (EuclideanSpace.single (1 : Fin 2) s) = 0 := by
        intro s
        have heq0 : ∀ (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
            g (y + t • EuclideanSpace.single (1 : Fin 2) s) = g y := by
          intro y t
          simp [g, EuclideanSpace.single]
        simp [clarkeDirDeriv_def, heq0]
      have hpos := (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hζ)
        (EuclideanSpace.single (1 : Fin 2) 1)
      have hneg := (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hζ)
        (EuclideanSpace.single (1 : Fin 2) (-1))
      rw [hdir0 1, EuclideanSpace.inner_single_right] at hpos
      rw [hdir0 (-1), EuclideanSpace.inner_single_right] at hneg
      simp only [conj_trivial, one_mul, neg_mul] at hpos hneg
      have hpos' : ζ.ofLp 1 ≤ 0 := EReal.coe_le_coe_iff.1 hpos
      have hneg' : -ζ.ofLp 1 ≤ 0 := EReal.coe_le_coe_iff.1 hneg
      linarith
    simp [e₁, EuclideanSpace.single, hζ1]
  have hclosed : ∀ x u : EuclideanSpace ℝ (Fin 2),
      IsClosed (weightedConicTangentCone f β x u) := by
    intro x u
    rw [← isSeqClosed_iff_isClosed]
    intro qSeq qStar hqSeq hlim
    choose lam ξ hlam hξ hq_eq using hqSeq
    have hexp_pos : 0 < Real.exp (u.ofLp 1) := Real.exp_pos _
    have hsnd_eq : ∀ k : ℕ,
        (qSeq k).1.ofLp 1 = (lam k 0 + 2 * lam k 1) * Real.exp (u.ofLp 1) := by
      intro k
      have hk := congr_arg (fun p : (EuclideanSpace ℝ (Fin 2)) × ℝ ↦ p.1.ofLp 1) (hq_eq k)
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hsub_snd 0 u (ξ k 0) (hξ k 0), hsub_snd 1 u (ξ k 1) (hξ k 1),
        Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one] at hk
      linarith
    have hcoord_tend : Tendsto (fun k : ℕ ↦ (qSeq k).1.ofLp 1) atTop (𝓝 (qStar.1.ofLp 1)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        continuous_fst).continuousAt.tendsto.comp hlim
    have hsum_tend : Tendsto (fun k : ℕ ↦ lam k 0 + 2 * lam k 1) atTop
        (𝓝 (qStar.1.ofLp 1 / Real.exp (u.ofLp 1))) := by
      have h1 := hcoord_tend.div_const (Real.exp (u.ofLp 1))
      refine h1.congr fun k ↦ ?_
      rw [hsnd_eq k, mul_div_cancel_right₀ _ hexp_pos.ne']
    obtain ⟨M₀, hM₀⟩ := hsum_tend.bddAbove_range
    let M : ℝ := max M₀ 0
    have hlam_bdd : ∀ k : ℕ, ∀ i : Fin 2, lam k i ∈ Set.Icc (0 : ℝ) M := by
      intro k i
      refine ⟨hlam k i, ?_⟩
      have hle_sum : lam k i ≤ lam k 0 + 2 * lam k 1 := by
        fin_cases i
        · simp; linarith [hlam k 1]
        · simp; linarith [hlam k 0, hlam k 1]
      exact hle_sum.trans ((hM₀ ⟨k, rfl⟩).trans (le_max_left M₀ 0))
    let K_param : Set ((Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) M) ×ˢ
        Set.pi Set.univ (fun i : Fin 2 ↦ clarkeGradSubdiff (f i) u)
    have hK_comp : IsCompact K_param := by
      refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun i ↦ ?_)
      obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u
      exact hK.isCompact_clarkeGradSubdiff
    obtain ⟨⟨lamStar, ξStar⟩, hmemStar, φ, hφ_mono, hφ_tend⟩ :=
      hK_comp.tendsto_subseq (x := fun k ↦ (lam k, ξ k)) fun k ↦
        ⟨fun i _ ↦ hlam_bdd k i, fun i _ ↦ hξ k i⟩
    let Φ : (Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        (EuclideanSpace ℝ (Fin 2)) × ℝ := fun p ↦
      (∑ i : Fin 2, p.1 i • p.2 i, ∑ i : Fin 2, p.1 i * (β i x u * (f i x - f i u)))
    have hΦ_cont : Continuous Φ := by fun_prop
    have hlim_sub : Tendsto (fun m ↦ Φ (lam (φ m), ξ (φ m))) atTop (𝓝 (Φ (lamStar, ξStar))) :=
      hΦ_cont.continuousAt.tendsto.comp hφ_tend
    have hlim_sub' : Tendsto (fun m ↦ qSeq (φ m)) atTop (𝓝 qStar) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hqStar_eq : qStar = Φ (lamStar, ξStar) :=
      tendsto_nhds_unique hlim_sub' (hlim_sub.congr fun m ↦ (hq_eq (φ m)).symm)
    exact ⟨lamStar, ξStar, fun i ↦ (hmemStar.1 i (Set.mem_univ i)).1,
      fun i ↦ hmemStar.2 i (Set.mem_univ i), hqStar_eq⟩
  exact ⟨f, β, hllc, hβ, hclosed, ⟨η, hη⟩⟩

/-- Erratum 1 counterexample (`Lemma \ref{Gale's lemma of alternative for linear inequalities}`,
lines 336–346): for `A = !![1; -1]` (`2 × 1`) and `b = 0`, neither `A *ᵥ x ≤ b` has a nonzero
solution `x ≠ 0` nor `Aᵀ *ᵥ lam = 0, b ⬝ᵥ lam = -1` has a solution `lam ≥ 0`. -/
theorem errata_gale_nonzero_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ),
      ¬ (∃ x : Fin 1 → ℝ, x ≠ 0 ∧ ∀ i, (A *ᵥ x) i ≤ b i) ∧
      ¬ (∃ lam : Fin 2 → ℝ, (∀ i, 0 ≤ lam i) ∧ Aᵀ *ᵥ lam = 0 ∧ b ⬝ᵥ lam = -1) := by
  refine ⟨!![1; -1], 0, ?_, ?_⟩
  · rintro ⟨x, hx0, hle⟩
    have h0 := hle 0
    have h1 := hle 1
    simp [Matrix.mulVec, dotProduct] at h0 h1
    apply hx0
    ext i
    fin_cases i
    simp
    linarith
  · rintro ⟨lam, _, _, hb⟩
    simp [dotProduct] at hb

/-- Erratum 2 counterexample (`Lemma \ref{Gordan's lemma of alternative B}`, lines 311–319):
for `A = !![1, 0; -1, 0]` (`2 × 2`), BOTH `A *ᵥ x ≤ 0` with `x ≠ 0` (via `x = ![0, 1]`) and
`Aᵀ *ᵥ lam = 0` with `lam > 0` (via `lam = ![1, 1]`) hold simultaneously. -/
theorem errata_gordan_b_nonzero_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ ∀ i, (A *ᵥ x) i ≤ 0) ∧
      (∃ lam : Fin 2 → ℝ, (∀ i, 0 < lam i) ∧ Aᵀ *ᵥ lam = 0) := by
  refine ⟨!![1, 0; -1, 0], ?_, ?_⟩
  · refine ⟨![0, 1], ?_, fun i ↦ ?_⟩
    · intro h
      have h1 := congr_fun h 1
      simp at h1
    · fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · refine ⟨![1, 1], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- Erratum 3 counterexample (`Theorem \ref{thmVinv}`, lines 286–291, necessity direction `⇒`):
for the convex V-invex pair `f_0(x) = x`, `f_1(x) = |x|` on `ℝ` at `u = 0`, `u = 0` is weakly
Pareto optimal, yet choosing `ξ^0 = 1 ∈ ∂ f_0(0)` and `ξ^1 = 1 ∈ ∂ f_1(0)` leaves no
`lam ≥ 0, lam ≠ 0` with `lam_0 ξ^0 + lam_1 ξ^1 = 0`. -/
theorem errata_thmVinv_forall_subgrad_counterexample :
    let F : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then x else |x|
    IsVInvex F ∧ IsWeaklyEfficient Set.univ F 0 ∧
      ∃ ξ : Fin 2 → ℝ, (∀ i : Fin 2, ξ i ∈ clarkeGradSubdiff (fun x ↦ F x i) 0) ∧
        ¬ ∃ lam : Fin 2 → ℝ, 0 ≤ lam ∧ lam ≠ 0 ∧ ∑ i : Fin 2, lam i • ξ i = 0 := by
  intro F
  have hconv0 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ F x 0) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [F]
  have hconv1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ F x 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [F, Fin.one_eq_zero_iff, smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hvinv : IsVInvex F := by
    refine ⟨fun _ _ _ ↦ 1, fun x u ↦ x - u,
      isVInvexWith_ones_of_common_invex fun i ↦ ?_⟩
    fin_cases i
    · exact ConvexOn.isClarkeInvexWith_sub hconv0 continuous_id
    · exact ConvexOn.isClarkeInvexWith_sub hconv1 continuous_abs
  have hwpar : IsWeaklyEfficient Set.univ F 0 := by
    rw [← isWeaklyParetoOptimal_iff_isWeaklyEfficient]
    rintro ⟨x, hx⟩
    have h0 := hx 0
    have h1 := hx 1
    simp [F] at h0 h1
    linarith [abs_nonneg x]
  have hmem0 : (1 : ℝ) ∈ clarkeGradSubdiff (fun x : ℝ ↦ F x 0) 0 := by
    rw [clarkeGradSubdiff_eq_convexGradSubdiff hconv0 continuous_id.continuousAt]
    intro y
    simp [F]
  have hmem1 : (1 : ℝ) ∈ clarkeGradSubdiff (fun x : ℝ ↦ F x 1) 0 := by
    rw [clarkeGradSubdiff_eq_convexGradSubdiff hconv1 continuous_abs.continuousAt]
    intro y
    simp only [F, abs_zero, RCLike.inner_apply, conj_trivial]
    norm_num
    exact le_abs_self y
  refine ⟨hvinv, hwpar, fun _ ↦ 1, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hmem0
    · exact hmem1
  · rintro ⟨lam, hlam0, hlam_ne, hsum⟩
    simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hsum
    apply hlam_ne
    ext i
    fin_cases i
    · simp only [Pi.zero_apply]
      have h0 : 0 ≤ lam 0 := hlam0 0
      have h1 : 0 ≤ lam 1 := hlam0 1
      simp; linarith
    · simp only [Pi.zero_apply]
      have h0 : 0 ≤ lam 0 := hlam0 0
      have h1 : 0 ≤ lam 1 := hlam0 1
      simp; linarith

/-- Erratum 4 counterexample (`Theorem \ref{thmVinvpar}`, lines 324–328, necessity direction `⇒`):
for the smooth convex V-invex pair `f_0(x) = x^2`, `f_1(x) = (x - 1)^2` on `ℝ` at `u = 0`,
`u = 0` is Pareto optimal, yet there is no strictly positive `lam > 0` with
`lam_0 f_0'(0) + lam_1 f_1'(0) = 0`. -/
theorem errata_thmVinvpar_pos_multiplier_counterexample :
    let F : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then x ^ 2 else (x - 1) ^ 2
    IsVInvex F ∧ IsEfficient Set.univ F 0 ∧
      ∃ ξ : Fin 2 → ℝ, (∀ i : Fin 2, ξ i ∈ clarkeGradSubdiff (fun x ↦ F x i) 0) ∧
        ¬ ∃ lam : Fin 2 → ℝ, (∀ i : Fin 2, 0 < lam i) ∧ ∑ i : Fin 2, lam i • ξ i = 0 := by
  intro F
  have hsq_conv : ∀ c : ℝ, ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x - c) ^ 2) := by
    intro c
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hquad : a * (x - c) ^ 2 + b * (y - c) ^ 2 - (a * x + b * y - c) ^ 2 =
        a * b * (x - y) ^ 2 := by
      linear_combination
        -(a * (x - c) ^ 2 + b * (y - c) ^ 2 +
          (2 * a * (x - c) + 2 * b * (y - c) + (a + b - 1) * c) * c) * hab
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  have hconv0 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ F x 0) := by
    convert hsq_conv 0 using 2 with x
    simp [F]
  have hconv1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ F x 1) := by
    convert hsq_conv 1 using 2 with x
    simp [F]
  have hcont0 : Continuous (fun x : ℝ ↦ F x 0) := by
    have : (fun x : ℝ ↦ F x 0) = fun x : ℝ ↦ x ^ 2 := by ext x; simp [F]
    rw [this]; fun_prop
  have hcont1 : Continuous (fun x : ℝ ↦ F x 1) := by
    have : (fun x : ℝ ↦ F x 1) = fun x : ℝ ↦ (x - 1) ^ 2 := by ext x; simp [F]
    rw [this]; fun_prop
  have hvinv : IsVInvex F := by
    refine ⟨fun _ _ _ ↦ 1, fun x u ↦ x - u,
      isVInvexWith_ones_of_common_invex fun i ↦ ?_⟩
    fin_cases i
    · exact ConvexOn.isClarkeInvexWith_sub hconv0 hcont0
    · exact ConvexOn.isClarkeInvexWith_sub hconv1 hcont1
  have hpar : IsEfficient Set.univ F 0 := by
    rw [← isParetoOptimal_iff_isEfficient]
    rintro ⟨x, hle, _, hlt⟩
    have h0 := hle 0
    simp only [F, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    have hx0 : x = 0 := by nlinarith [sq_nonneg x]
    subst hx0
    exact lt_irrefl _ hlt
  have hmem0 : (0 : ℝ) ∈ clarkeGradSubdiff (fun x : ℝ ↦ F x 0) 0 := by
    rw [clarkeGradSubdiff_eq_convexGradSubdiff hconv0 hcont0.continuousAt]
    intro y
    simp [F, sq_nonneg y]
  have hmem1 : (-2 : ℝ) ∈ clarkeGradSubdiff (fun x : ℝ ↦ F x 1) 0 := by
    rw [clarkeGradSubdiff_eq_convexGradSubdiff hconv1 hcont1.continuousAt]
    intro y
    simp only [F, RCLike.inner_apply, conj_trivial]
    norm_num
    nlinarith [sq_nonneg y]
  refine ⟨hvinv, hpar, ![0, -2], fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hmem0
    · exact hmem1
  · rintro ⟨lam, hlam_pos, hsum⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, zero_add] at hsum
    linarith [hlam_pos 1]

end Witnesses

end Papers.arxiv_2502_06479

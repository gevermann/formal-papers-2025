/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, Marcel Scherer, Jan
   Stochel, "Hyperrigidity III", arXiv:2501.04709, https://arxiv.org/abs/2501.04709. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04709.ArvesonTheorem
public import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Kleski's WOT-to-SOT Characterization of Hyperrigidity

Formalization of Theorem 1.2 (i)–(iv) (`\label{murzeqiv}\label{arahc}`,
`main.tex`) for separable unital $C^*$-algebras:
- `IsHyperrigid.forall_ucp_tendsto_sot_of_tendsto_wot`: when `A` is separable and `G ⊆ A` is
  hyperrigid, weak-operator convergence `Φ_n(g) → π(g)` for all `g ∈ G` implies strong-operator
  convergence `Φ_n(a) → π(a)` for all `a : A` and all sequences of UCP maps
  `Φ_n : A →CP (H →L[ℂ] H)` on any complex Hilbert space `H` (separable or not).
- `isHyperrigid_tfae_of_separable`: full equivalence of conditions (i)–(iv) of Theorem 1.2 when `A`
  is separable.
- `isHyperrigid_tfae_of_separable_hilbert`: equivalence of conditions (i)–(iv) when `A` is
  separable even when the Hilbert spaces `H` in (ii)–(iv) are restricted to separable Hilbert
  spaces.

## Main declarations

- `Papers.arxiv_2501_04709.IsHyperrigid.forall_ucp_tendsto_sot_of_tendsto_wot`
- `Papers.arxiv_2501_04709.isHyperrigid_tfae_of_separable`
- `Papers.arxiv_2501_04709.isHyperrigid_tfae_of_separable_hilbert`

## Source correspondence

- `main.tex`:
  - Theorem 1.2 (i)–(iv) (`\label{murzeqiv}\label{arahc}`):
    `IsHyperrigid.forall_ucp_tendsto_sot_of_tendsto_wot`, `isHyperrigid_tfae_of_separable`,
    `isHyperrigid_tfae_of_separable_hilbert`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace

namespace Papers.arxiv_2501_04709

section KleskiHelpers

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Kadison–Schwarz vector norm estimate for unital completely positive maps into `H →L[ℂ] H`. -/
private lemma norm_ucp_sub_rep_apply_sq_le {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ψ : A →CP (H →L[ℂ] H)) (hΨ1 : Ψ 1 = 1)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) (ξ : H) :
    ‖Ψ a ξ - π a ξ‖ ^ 2 ≤
      (⟪ξ, Ψ (star a * a) ξ⟫_ℂ).re - 2 * (⟪Ψ a ξ, π a ξ⟫_ℂ).re + ‖π a ξ‖ ^ 2 := by
  let D := Ψ.stinespringDilation
  have hD_iso : Isometry D.op := D.isometry_op_iff.mpr hΨ1
  have hD_op_norm : ‖D.op‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hD_iso.norm_map_of_map_zero (map_zero D.op)]
  have hD_adj_norm : ‖D.op.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hD_op_norm
  have hΨ_sq : ‖Ψ a ξ‖ ^ 2 ≤ (⟪ξ, Ψ (star a * a) ξ⟫_ℂ).re := by
    have hnorm_le : ‖Ψ a ξ‖ ≤ ‖D.rep a (D.op ξ)‖ := by
      have hcomp : Ψ a ξ = D.op.adjoint (D.rep a (D.op ξ)) :=
        (D.op_adjoint_apply_rep_op a ξ).symm
      rw [hcomp]
      exact (D.op.adjoint.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hD_adj_norm)
    have hrep_sq : ‖D.rep a (D.op ξ)‖ ^ 2 = (⟪ξ, Ψ (star a * a) ξ⟫_ℂ).re := by
      have h1 : ⟪D.rep a (D.op ξ), D.rep a (D.op ξ)⟫_ℂ = ⟪ξ, Ψ (star a * a) ξ⟫_ℂ := by
        change ⟪D.rep a (D.op ξ), D.rep a (D.op ξ)⟫_ℂ = ⟪ξ, Ψ.toLinearMap (star a * a) ξ⟫_ℂ
        rw [← D.op_adjoint_apply_rep_op (star a * a) ξ, map_mul, map_star,
          ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
          ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (D.rep a (D.op ξ))
      rw [h1] at h2
      have h3 := congrArg Complex.re h2
      norm_cast at h3
      exact h3.symm
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le).trans_eq hrep_sq
  have hexp : ‖Ψ a ξ - π a ξ‖ ^ 2 =
      ‖Ψ a ξ‖ ^ 2 - 2 * (⟪Ψ a ξ, π a ξ⟫_ℂ).re + ‖π a ξ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
  linarith

/-- The topological closure of the `ℂ`-span of a countable set is separable. -/
private theorem separableSpace_topologicalClosure_span_of_countable {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S₀ : Set H} (hS₀ : S₀.Countable) :
    TopologicalSpace.SeparableSpace (Submodule.span ℂ S₀).topologicalClosure := by
  classical
  have hcnt : Countable S₀ := hS₀.to_subtype
  let qCoeff (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  let linComb (k : ℕ) (f : Fin k → (ℚ × ℚ) × S₀) : H :=
    ∑ i : Fin k, qCoeff (f i).1 • ((f i).2 : H)
  let QSet : Set H := Set.range fun p : Σ k : ℕ, (Fin k → (ℚ × ℚ) × S₀) ↦ linComb p.1 p.2
  have hQ_sub : QSet ⊆ (Submodule.span ℂ S₀ : Set H) := by
    rintro _ ⟨⟨k, f⟩, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (f i).2.2)
  have hQ_dense_span : ∀ x ∈ Submodule.span ℂ S₀, x ∈ closure QSet := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine subset_closure ⟨⟨1, fun _ ↦ ((1, 0), ⟨y, hy⟩)⟩, ?_⟩
      simp [linComb, qCoeff]
    | zero =>
      refine subset_closure ⟨⟨0, Fin.elim0⟩, ?_⟩
      simp [linComb]
    | add u v _ _ hu hv =>
      rw [Metric.mem_closure_iff] at hu hv ⊢
      intro ε hε
      obtain ⟨u', ⟨⟨k₁, f₁⟩, rfl⟩, hu'⟩ := hu (ε / 2) (half_pos hε)
      obtain ⟨v', ⟨⟨k₂, f₂⟩, rfl⟩, hv'⟩ := hv (ε / 2) (half_pos hε)
      let f : Fin (k₁ + k₂) → (ℚ × ℚ) × S₀ := Fin.append f₁ f₂
      refine ⟨linComb (k₁ + k₂) f, ⟨⟨k₁ + k₂, f⟩, rfl⟩, ?_⟩
      have heq : linComb (k₁ + k₂) f = linComb k₁ f₁ + linComb k₂ f₂ := by
        simp only [linComb, f, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      rw [heq]
      exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
    | smul c u _ hu =>
      rw [Metric.mem_closure_iff] at hu ⊢
      intro ε hε
      have hq1 : ∃ q1 : ℚ, |(q1 : ℝ) - c.re| < ε / (4 * (‖u‖ + 1)) := by
        obtain ⟨r, ⟨q1, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp
          ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ c.re)
          (ε / (4 * (‖u‖ + 1))) (by positivity)
        rw [Real.dist_eq, abs_sub_comm] at hr
        exact ⟨q1, hr⟩
      have hq2 : ∃ q2 : ℚ, |(q2 : ℝ) - c.im| < ε / (4 * (‖u‖ + 1)) := by
        obtain ⟨r, ⟨q2, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp
          ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ c.im)
          (ε / (4 * (‖u‖ + 1))) (by positivity)
        rw [Real.dist_eq, abs_sub_comm] at hr
        exact ⟨q2, hr⟩
      obtain ⟨q1, hq1⟩ := hq1
      obtain ⟨q2, hq2⟩ := hq2
      let q : ℂ := qCoeff (q1, q2)
      have hqc_norm : ‖q - c‖ ≤ ε / (2 * (‖u‖ + 1)) := by
        have hre : (q - c).re = (q1 : ℝ) - c.re := by simp [q, qCoeff]
        have him : (q - c).im = (q2 : ℝ) - c.im := by simp [q, qCoeff]
        have hpos : (0 : ℝ) < ‖u‖ + 1 := by positivity
        calc ‖q - c‖ ≤ |(q - c).re| + |(q - c).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(q1 : ℝ) - c.re| + |(q2 : ℝ) - c.im| := by rw [hre, him]
          _ ≤ ε / (4 * (‖u‖ + 1)) + ε / (4 * (‖u‖ + 1)) := add_le_add hq1.le hq2.le
          _ = ε / (2 * (‖u‖ + 1)) := by field_simp; ring
      obtain ⟨u', ⟨⟨k, f⟩, rfl⟩, hu'⟩ := hu (ε / (2 * (‖q‖ + 1))) (by positivity)
      let f' : Fin k → (ℚ × ℚ) × S₀ := fun i ↦
        ((q1 * (f i).1.1 - q2 * (f i).1.2, q1 * (f i).1.2 + q2 * (f i).1.1), (f i).2)
      refine ⟨linComb k f', ⟨⟨k, f'⟩, rfl⟩, ?_⟩
      have heq : linComb k f' = q • linComb k f := by
        simp only [linComb, f', Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        dsimp only [q, qCoeff]
        simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
        calc ((q1 : ℂ) * ((f i).1.1 : ℂ) - (q2 : ℂ) * ((f i).1.2 : ℂ)) +
              ((q1 : ℂ) * ((f i).1.2 : ℂ) + (q2 : ℂ) * ((f i).1.1 : ℂ)) * Complex.I
            = ((q1 : ℂ) + (q2 : ℂ) * Complex.I) *
                (((f i).1.1 : ℂ) + ((f i).1.2 : ℂ) * Complex.I) -
                (q2 : ℂ) * ((f i).1.2 : ℂ) * (Complex.I ^ 2 + 1) := by ring
          _ = ((q1 : ℂ) + (q2 : ℂ) * Complex.I) *
                (((f i).1.1 : ℂ) + ((f i).1.2 : ℂ) * Complex.I) := by
              rw [Complex.I_sq]; ring
      rw [heq, dist_eq_norm]
      have hsplit : c • u - q • linComb k f = (c - q) • u + q • (u - linComb k f) := by
        rw [sub_smul, smul_sub]; abel
      rw [hsplit]
      calc ‖(c - q) • u + q • (u - linComb k f)‖
          ≤ ‖(c - q) • u‖ + ‖q • (u - linComb k f)‖ := norm_add_le _ _
        _ = ‖q - c‖ * ‖u‖ + ‖q‖ * ‖u - linComb k f‖ := by
            rw [norm_smul, norm_smul, norm_sub_rev]
        _ ≤ (ε / (2 * (‖u‖ + 1))) * ‖u‖ + ‖q‖ * (ε / (2 * (‖q‖ + 1))) := by
            gcongr
            simpa [dist_eq_norm] using hu'.le
        _ < ε / 2 + ε / 2 := by
            have h1 : (ε / (2 * (‖u‖ + 1))) * ‖u‖ < ε / 2 := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith [norm_nonneg u]
            have h2 : ‖q‖ * (ε / (2 * (‖q‖ + 1))) < ε / 2 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
              nlinarith [norm_nonneg q]
            linarith
        _ = ε := add_halves ε
  let SubQ : Set (Submodule.span ℂ S₀).topologicalClosure :=
    Subtype.val ⁻¹' QSet
  have hSubQ_cnt : SubQ.Countable :=
    (Set.countable_range _).preimage Subtype.val_injective
  refine ⟨SubQ, hSubQ_cnt, ?_⟩
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_univ_subset fun ⟨x, hx⟩ _ ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx_cl : x ∈ closure (Submodule.span ℂ S₀ : Set H) := hx
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  obtain ⟨z, hzQ, hz_dist⟩ :=
    Metric.mem_closure_iff.mp (hQ_dense_span y hy_span) (ε / 2) (half_pos hε)
  refine ⟨⟨z, Submodule.le_topologicalClosure _ (hQ_sub hzQ)⟩, hzQ, ?_⟩
  change dist x z < ε
  exact (dist_triangle x y z).trans_lt (by linarith)

/-- Sequential WOT convergence on a separable Hilbert space under unique extension property. -/
private lemma wot_tendsto_of_separable_hilbert
    [TopologicalSpace.SeparableSpace A]
    {G : Set A} (hG : IsHyperrigid G)
    {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [TopologicalSpace.SeparableSpace H₁]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (Φ₁ : ℕ → (A →CP (H₁ →L[ℂ] H₁)))
    (hΦ₁1 : ∀ n, Φ₁ n 1 = 1)
    (hΦ₁G : ∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ₁ n g)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π₁ g))))
    (b : A) (u w : H₁) :
    Tendsto (fun n ↦ ⟪u, Φ₁ n b w⟫_ℂ) atTop (𝓝 ⟪u, π₁ b w⟫_ℂ) := by
  classical
  obtain ⟨DA, hDA_cnt, hDA_dense⟩ := TopologicalSpace.exists_countable_dense A
  have hDA_sub : Countable DA := hDA_cnt.to_subtype
  obtain ⟨E₁, hE₁_cnt, hE₁_dense⟩ := TopologicalSpace.exists_countable_dense H₁
  have hE₁_sub : Countable E₁ := hE₁_cnt.to_subtype
  have hE₁_dr : DenseRange (Subtype.val : E₁ → H₁) :=
    denseRange_iff_closure_range.mpr (by simpa using hE₁_dense.closure_eq)
  let KBall (d : DA) : Set (H₁ →WOT[ℂ] H₁) :=
    ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H₁ →L[ℂ] H₁) ‖(d : A)‖
  have hKBall_cpct (d : DA) : IsCompact (KBall d) :=
    ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 ‖(d : A)‖
  have (d : DA) : CompactSpace (KBall d) := isCompact_iff_compactSpace.mp (hKBall_cpct d)
  let ev (d : DA) : KBall d → (E₁ × E₁ → ℂ) := fun T p ↦
    ⟪(p.1 : H₁), ContinuousLinearMapWOT.toCLM T.1 (p.2 : H₁)⟫_ℂ
  have hev_cont (d : DA) : Continuous (ev d) :=
    continuous_pi fun p ↦
      (ContinuousLinearMapWOT.continuous_inner_apply (𝕜 := ℂ) continuous_id (p.2 : H₁)
        (p.1 : H₁)).comp continuous_subtype_val
  have hev_inj (d : DA) : Function.Injective (ev d) := by
    rintro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq
    have hxy (x y : H₁) : ⟪x, ContinuousLinearMapWOT.toCLM T₁ y⟫_ℂ =
        ⟪x, ContinuousLinearMapWOT.toCLM T₂ y⟫_ℂ := by
      have hy (e₁ : E₁) : ⟪(e₁ : H₁), ContinuousLinearMapWOT.toCLM T₁ y⟫_ℂ =
          ⟪(e₁ : H₁), ContinuousLinearMapWOT.toCLM T₂ y⟫_ℂ := by
        refine hE₁_dr.induction_on y
          (isClosed_eq (continuous_const.inner (ContinuousLinearMapWOT.toCLM T₁).continuous)
            (continuous_const.inner (ContinuousLinearMapWOT.toCLM T₂).continuous)) fun e₂ ↦ ?_
        exact congrFun heq (e₁, e₂)
      refine hE₁_dr.induction_on x
        (isClosed_eq (continuous_id.inner continuous_const)
          (continuous_id.inner continuous_const)) fun e₁ ↦ ?_
      exact hy e₁
    have hclm : ContinuousLinearMapWOT.toCLM T₁ = ContinuousLinearMapWOT.toCLM T₂ := by
      ext v; apply ext_inner_left ℂ; intro u; exact hxy u v
    exact Subtype.ext (ContinuousLinearMapWOT.toCLM_injective hclm)
  have (d : DA) : SecondCountableTopology (KBall d) :=
    ((hev_cont d).isClosedEmbedding (hev_inj d)).isEmbedding.secondCountableTopology
  have hΦ₁_contr (n : ℕ) (x : A) : ‖Φ₁ n x‖ ≤ ‖x‖ := by
    have h1n : ‖Φ₁ n 1‖ ≤ 1 := by
      rw [hΦ₁1 n]
      exact ContinuousLinearMap.norm_id_le
    have h1 := ((Φ₁ n).norm_apply_le x).trans
      (mul_le_mul_of_nonneg_right h1n (norm_nonneg x))
    rwa [one_mul] at h1
  let xSeq (n : ℕ) : ∀ d : DA, KBall d := fun d ↦
    ⟨ContinuousLinearMapWOT.ofCLM (Φ₁ n (d : A)), ⟨Φ₁ n (d : A), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hΦ₁_contr n (d : A), rfl⟩⟩
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨xLim, θ, hθ, hlim_θ⟩ :=
    SeqCompactSpace.tendsto_subseq (fun k ↦ xSeq (ψ k))
  let φ : ℕ → ℕ := ψ ∘ θ
  have hφ_tend : Tendsto φ atTop atTop :=
    hψ.comp (StrictMono.tendsto_atTop hθ)
  have h_conv_dense (d : DA) (x y : H₁) :
      Tendsto (fun k ↦ ⟪x, Φ₁ (φ k) (d : A) y⟫_ℂ) atTop
        (𝓝 ⟪x, ContinuousLinearMapWOT.toCLM (xLim d).1 y⟫_ℂ) := by
    have hd_lim : Tendsto (fun k ↦ (xSeq (φ k) d).1) atTop (𝓝 (xLim d).1) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        ((continuous_apply d).tendsto xLim |>.comp hlim_θ)
    have hinner :=
      (ContinuousLinearMapWOT.continuous_inner_apply (𝕜 := ℂ) continuous_id y x).tendsto
        (xLim d).1 |>.comp hd_lim
    simpa [xSeq, Function.comp_def] using hinner
  have h_cauchy_all (c : A) (x y : H₁) :
      CauchySeq (fun k ↦ ⟪x, Φ₁ (φ k) c y⟫_ℂ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨d₀, hd₀_mem, hd₀_dist⟩ := Metric.mem_closure_iff.mp
      (hDA_dense.closure_eq ▸ Set.mem_univ c) (ε / (3 * (‖x‖ + 1) * (‖y‖ + 1))) (by positivity)
    let d : DA := ⟨d₀, hd₀_mem⟩
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp (h_conv_dense d x y).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_bound (k : ℕ) :
        dist ⟪x, Φ₁ (φ k) c y⟫_ℂ ⟪x, Φ₁ (φ k) (d : A) y⟫_ℂ < ε / 3 := by
      rw [dist_eq_norm, ← inner_sub_right, ← sub_apply, ← map_sub]
      calc ‖⟪x, Φ₁ (φ k) (c - (d : A)) y⟫_ℂ‖
          ≤ ‖x‖ * ‖Φ₁ (φ k) (c - (d : A)) y‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖Φ₁ (φ k) (c - (d : A))‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((Φ₁ (φ k) _).le_opNorm y) (norm_nonneg x)
        _ ≤ ‖x‖ * (‖c - (d : A)‖ * ‖y‖) := by
            gcongr; exact hΦ₁_contr (φ k) (c - (d : A))
        _ ≤ ‖x‖ * ((ε / (3 * (‖x‖ + 1) * (‖y‖ + 1))) * ‖y‖) := by
            have hd_lt : ‖c - (d : A)‖ < ε / (3 * (‖x‖ + 1) * (‖y‖ + 1)) := by
              simpa [d, dist_eq_norm] using hd₀_dist
            gcongr
        _ < ε / 3 := by
            have h1 : ‖x‖ * ‖y‖ < (‖x‖ + 1) * (‖y‖ + 1) := by
              nlinarith [norm_nonneg x, norm_nonneg y]
            have hpos1 : (0 : ℝ) < ‖x‖ + 1 := by positivity
            have hpos2 : (0 : ℝ) < ‖y‖ + 1 := by positivity
            calc ‖x‖ * ((ε / (3 * (‖x‖ + 1) * (‖y‖ + 1))) * ‖y‖)
                = (ε / (3 * (‖x‖ + 1) * (‖y‖ + 1))) * (‖x‖ * ‖y‖) := by ring
              _ < (ε / (3 * (‖x‖ + 1) * (‖y‖ + 1))) * ((‖x‖ + 1) * (‖y‖ + 1)) := by gcongr
              _ = ε / 3 := by field_simp
    have h1 := hdiff_bound m
    have h2 := hN m hm n hn
    have h3 : dist ⟪x, Φ₁ (φ n) (d : A) y⟫_ℂ ⟪x, Φ₁ (φ n) c y⟫_ℂ < ε / 3 := by
      rw [dist_comm]; exact hdiff_bound n
    exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)
  let limInner (c : A) (x y : H₁) : ℂ := limUnder atTop (fun k ↦ ⟪x, Φ₁ (φ k) c y⟫_ℂ)
  have hlimInner_tendsto (c : A) (x y : H₁) :
      Tendsto (fun k ↦ ⟪x, Φ₁ (φ k) c y⟫_ℂ) atTop (𝓝 (limInner c x y)) :=
    (h_cauchy_all c x y).tendsto_limUnder
  have hlimInner_bound (c : A) (x y : H₁) : ‖limInner c x y‖ ≤ ‖c‖ * ‖x‖ * ‖y‖ := by
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlimInner_tendsto c x y))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    calc ‖⟪x, Φ₁ (φ k) c y⟫_ℂ‖
        ≤ ‖x‖ * ‖Φ₁ (φ k) c y‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Φ₁ (φ k) c‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((Φ₁ (φ k) c).le_opNorm y) (norm_nonneg x)
      _ ≤ ‖x‖ * (‖c‖ * ‖y‖) := by
          gcongr; exact hΦ₁_contr (φ k) c
      _ = ‖c‖ * ‖x‖ * ‖y‖ := by ring
  let Ψ₁Dual (c : A) (y : H₁) : StrongDual ℂ H₁ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ starRingEnd ℂ (limInner c x y)
        map_add' := fun x₁ x₂ ↦ by
          have h12 := (hlimInner_tendsto c x₁ y).add (hlimInner_tendsto c x₂ y)
          have hsum := hlimInner_tendsto c (x₁ + x₂) y
          have heq : (fun k ↦ ⟪x₁ + x₂, Φ₁ (φ k) c y⟫_ℂ) =
              (fun k ↦ ⟪x₁, Φ₁ (φ k) c y⟫_ℂ + ⟪x₂, Φ₁ (φ k) c y⟫_ℂ) := by
            ext k; exact inner_add_left _ _ _
          rw [heq] at hsum
          rw [tendsto_nhds_unique hsum h12, map_add]
        map_smul' := fun r x ↦ by
          have hr := (tendsto_const_nhds (x := starRingEnd ℂ r)).mul (hlimInner_tendsto c x y)
          have hsmul := hlimInner_tendsto c (r • x) y
          have heq : (fun k ↦ ⟪r • x, Φ₁ (φ k) c y⟫_ℂ) =
              (fun k ↦ starRingEnd ℂ r * ⟪x, Φ₁ (φ k) c y⟫_ℂ) := by
            ext k; exact inner_smul_left _ _ _
          rw [heq] at hsmul
          rw [tendsto_nhds_unique hsmul hr, map_mul, starRingEnd_self_apply]
          rfl }
      (‖c‖ * ‖y‖)
      (fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
        calc ‖limInner c x y‖ ≤ ‖c‖ * ‖x‖ * ‖y‖ := hlimInner_bound c x y
          _ = ‖c‖ * ‖y‖ * ‖x‖ := by ring)
  let Ψ₁Op (c : A) : H₁ →L[ℂ] H₁ :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ (InnerProductSpace.toDual ℂ H₁).symm (Ψ₁Dual c y)
        map_add' := fun y₁ y₂ ↦ by
          apply ext_inner_left ℂ; intro x
          rw [← inner_conj_symm x, InnerProductSpace.toDual_symm_apply,
            inner_add_right, ← inner_conj_symm x, ← inner_conj_symm x,
            InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
          change starRingEnd ℂ (starRingEnd ℂ (limInner c x (y₁ + y₂))) =
            starRingEnd ℂ (starRingEnd ℂ (limInner c x y₁)) +
              starRingEnd ℂ (starRingEnd ℂ (limInner c x y₂))
          simp only [starRingEnd_self_apply]
          have h12 := (hlimInner_tendsto c x y₁).add (hlimInner_tendsto c x y₂)
          have hsum := hlimInner_tendsto c x (y₁ + y₂)
          have heq : (fun k ↦ ⟪x, Φ₁ (φ k) c (y₁ + y₂)⟫_ℂ) =
              (fun k ↦ ⟪x, Φ₁ (φ k) c y₁⟫_ℂ + ⟪x, Φ₁ (φ k) c y₂⟫_ℂ) := by
            ext k; rw [map_add]; exact inner_add_right (𝕜 := ℂ) x _ _
          rw [heq] at hsum
          exact tendsto_nhds_unique hsum h12
        map_smul' := fun r y ↦ by
          apply ext_inner_left ℂ; intro x
          rw [RingHom.id_apply, ← inner_conj_symm x, InnerProductSpace.toDual_symm_apply,
            inner_smul_right, ← inner_conj_symm x, InnerProductSpace.toDual_symm_apply]
          change starRingEnd ℂ (starRingEnd ℂ (limInner c x (r • y))) =
            r * starRingEnd ℂ (starRingEnd ℂ (limInner c x y))
          simp only [starRingEnd_self_apply]
          have hr := (tendsto_const_nhds (x := r)).mul (hlimInner_tendsto c x y)
          have hsmul := hlimInner_tendsto c x (r • y)
          have heq : (fun k ↦ ⟪x, Φ₁ (φ k) c (r • y)⟫_ℂ) =
              (fun k ↦ r * ⟪x, Φ₁ (φ k) c y⟫_ℂ) := by
            ext k; rw [map_smul]; exact inner_smul_right (𝕜 := ℂ) x _ _
          rw [heq] at hsmul
          exact tendsto_nhds_unique hsmul hr }
      ‖c‖
      (fun y ↦ by
        change ‖(InnerProductSpace.toDual ℂ H₁).symm (Ψ₁Dual c y)‖ ≤ ‖c‖ * ‖y‖
        rw [LinearIsometryEquiv.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        change ‖starRingEnd ℂ (limInner c x y)‖ ≤ ‖c‖ * ‖y‖ * ‖x‖
        simp only [RCLike.norm_conj]
        calc ‖limInner c x y‖ ≤ ‖c‖ * ‖x‖ * ‖y‖ := hlimInner_bound c x y
          _ = ‖c‖ * ‖y‖ * ‖x‖ := by ring)
  have hΨ₁Op_inner (c : A) (x y : H₁) : ⟪x, Ψ₁Op c y⟫_ℂ = limInner c x y := by
    change ⟪x, (InnerProductSpace.toDual ℂ H₁).symm (Ψ₁Dual c y)⟫_ℂ = limInner c x y
    rw [← inner_conj_symm x, InnerProductSpace.toDual_symm_apply]
    change starRingEnd ℂ (starRingEnd ℂ (limInner c x y)) = limInner c x y
    exact starRingEnd_self_apply _
  have tendsto_finset_sum' {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (l : ι → ℂ)
      (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
      Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  let Ψ₁ : A →CP (H₁ →L[ℂ] H₁) :=
    { toLinearMap :=
        { toFun := Ψ₁Op
          map_add' := fun c₁ c₂ ↦ by
            ext y; apply ext_inner_left ℂ; intro x
            rw [add_apply, inner_add_right, hΨ₁Op_inner, hΨ₁Op_inner, hΨ₁Op_inner]
            have h12 := (hlimInner_tendsto c₁ x y).add (hlimInner_tendsto c₂ x y)
            have hsum := hlimInner_tendsto (c₁ + c₂) x y
            have heq : (fun k ↦ ⟪x, Φ₁ (φ k) (c₁ + c₂) y⟫_ℂ) =
                (fun k ↦ ⟪x, Φ₁ (φ k) c₁ y⟫_ℂ + ⟪x, Φ₁ (φ k) c₂ y⟫_ℂ) := by
              ext k; simp [map_add]
            rw [heq] at hsum
            exact tendsto_nhds_unique hsum h12
          map_smul' := fun r c ↦ by
            ext y; apply ext_inner_left ℂ; intro x
            rw [RingHom.id_apply, smul_apply, inner_smul_right, hΨ₁Op_inner, hΨ₁Op_inner]
            have hr := (tendsto_const_nhds (x := r)).mul (hlimInner_tendsto c x y)
            have hsmul := hlimInner_tendsto (r • c) x y
            have heq : (fun k ↦ ⟪x, Φ₁ (φ k) (r • c) y⟫_ℂ) =
                (fun k ↦ r * ⟪x, Φ₁ (φ k) c y⟫_ℂ) := by
              ext k; simp [map_smul]
            rw [heq] at hsmul
            exact tendsto_nhds_unique hsmul hr }
      map_cstarMatrix_nonneg' := fun m M hM ↦ by
        rw [PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]; intro ξ
        let qForm (k : ℕ) : ℂ := ∑ p : Fin m, ∑ q : Fin m, ⟪ξ p, Φ₁ (φ k) (M p q) (ξ q)⟫_ℂ
        have hq_nonneg (k : ℕ) : 0 ≤ qForm k :=
          (PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM (M.map (Φ₁ (φ k)))).mp
            ((Φ₁ (φ k)).map_cstarMatrix_nonneg M hM) ξ
        have hq_tend : Tendsto qForm atTop
            (𝓝 (∑ p : Fin m, ∑ q : Fin m, ⟪ξ p, Ψ₁Op (M p q) (ξ q)⟫_ℂ)) := by
          refine tendsto_finset_sum' (Finset.univ : Finset (Fin m))
            (fun p k ↦ ∑ q : Fin m, ⟪ξ p, Φ₁ (φ k) (M p q) (ξ q)⟫_ℂ)
            (fun p ↦ ∑ q : Fin m, ⟪ξ p, Ψ₁Op (M p q) (ξ q)⟫_ℂ) fun p _ ↦
            tendsto_finset_sum' (Finset.univ : Finset (Fin m))
              (fun q k ↦ ⟪ξ p, Φ₁ (φ k) (M p q) (ξ q)⟫_ℂ)
              (fun q ↦ ⟪ξ p, Ψ₁Op (M p q) (ξ q)⟫_ℂ) fun q _ ↦ ?_
          rw [hΨ₁Op_inner]
          exact hlimInner_tendsto (M p q) (ξ p) (ξ q)
        refine Complex.le_def.mpr ⟨isClosed_Ici.mem_of_tendsto
          (Complex.continuous_re.continuousAt.tendsto.comp hq_tend)
          (Filter.Eventually.of_forall fun k ↦ (Complex.le_def.mp (hq_nonneg k)).1), ?_⟩
        have him0 : Tendsto (fun k ↦ (qForm k).im) atTop (𝓝 0) := by
          have hzero : (fun k ↦ (qForm k).im) = fun _ ↦ (0 : ℝ) := by
            ext k; exact ((Complex.le_def.mp (hq_nonneg k)).2).symm
          rw [hzero]
          exact tendsto_const_nhds
        exact (tendsto_nhds_unique
          (Complex.continuous_im.continuousAt.tendsto.comp hq_tend) him0).symm }
  have hΨ₁1 : Ψ₁ 1 = 1 := by
    ext y; apply ext_inner_left ℂ; intro x
    change ⟪x, Ψ₁Op 1 y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hΨ₁Op_inner]
    have hconst : Tendsto (fun k : ℕ ↦ ⟪x, Φ₁ (φ k) 1 y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ) := by
      simp [hΦ₁1]
    exact tendsto_nhds_unique (hlimInner_tendsto 1 x y) hconst
  have hΨ₁G : ∀ g ∈ G, Ψ₁ g = π₁ g := by
    intro g hg
    ext y; apply ext_inner_left ℂ; intro x
    change ⟪x, Ψ₁Op g y⟫_ℂ = ⟪x, π₁ g y⟫_ℂ
    rw [hΨ₁Op_inner]
    have hg_wot : Tendsto (fun k ↦ ⟪x, Φ₁ (φ k) g y⟫_ℂ) atTop (𝓝 ⟪x, π₁ g y⟫_ℂ) :=
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (hΦ₁G g hg)) y x).comp hφ_tend
    exact tendsto_nhds_unique (hlimInner_tendsto g x y) hg_wot
  have hΨ₁b : Ψ₁ b = π₁ b := hG.hasUniqueExtensionProperty π₁ Ψ₁ hΨ₁1 hΨ₁G b
  have hlim_b : Tendsto (fun k ↦ ⟪u, Φ₁ (φ k) b w⟫_ℂ) atTop (𝓝 ⟪u, Ψ₁Op b w⟫_ℂ) := by
    rw [hΨ₁Op_inner]; exact hlimInner_tendsto b u w
  have heq_b : Ψ₁Op b = π₁ b := hΨ₁b
  rw [heq_b] at hlim_b
  exact ⟨θ, hlim_b⟩

end KleskiHelpers

section KleskiSeparableTheorem

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Kleski's WOT-to-SOT Convergence Theorem** (Theorem 1.2 (iii) → (iv)):
when `A` is separable, if `G ⊆ A` is hyperrigid (`IsHyperrigid G`), then for **any** complex
Hilbert space `H : Type v` (separable or not), any representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`, and
any sequence `Φ : ℕ → (A →CP (H →L[ℂ] H))` of UCP maps, weak-operator convergence `Φ n g → π g`
for all `g ∈ G` implies strong-operator convergence `Φ n a → π a` for all `a : A`. -/
theorem IsHyperrigid.forall_ucp_tendsto_sot_of_tendsto_wot [TopologicalSpace.SeparableSpace A]
    {G : Set A} (hG : IsHyperrigid G)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H)))
    (hΦ1 : ∀ n, Φ n 1 = 1)
    (hΦG : ∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n g)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (π g))))
    (a : A) (ξ : H) :
    Tendsto (fun n ↦ Φ n a ξ) atTop (𝓝 (π a ξ)) := by
  classical
  have hwot_all : ∀ (b : A) (u w : H),
      Tendsto (fun n ↦ ⟪u, Φ n b w⟫_ℂ) atTop (𝓝 ⟪u, π b w⟫_ℂ) := by
    intro b u w
    obtain ⟨DA, hDA_cnt, hDA_dense⟩ := TopologicalSpace.exists_countable_dense A
    have hDA_sub_cnt : Countable DA := hDA_cnt.to_subtype
    let S₀ : Set H :=
      Set.range (fun d : DA ↦ π d u) ∪ Set.range (fun d : DA ↦ π d w) ∪
      Set.range (fun p : DA × ℕ × DA ↦ π p.1 (Φ p.2.1 p.2.2 u)) ∪
      Set.range (fun p : DA × ℕ × DA ↦ π p.1 (Φ p.2.1 p.2.2 w))
    have hS₀_cnt : S₀.Countable :=
      (((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)
    let H₁ : Submodule ℂ H := (Submodule.span ℂ S₀).topologicalClosure
    have hH₁_closed : IsClosed (H₁ : Set H) := Submodule.isClosed_topologicalClosure _
    have hH₁_complete : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
    have hH₁_sep : TopologicalSpace.SeparableSpace H₁ :=
      separableSpace_topologicalClosure_span_of_countable hS₀_cnt
    have h_pi_approx (c : A) (z : H) (hz : ∀ d : DA, π (d : A) z ∈ H₁) : π c z ∈ H₁ := by
      change π c z ∈ (H₁ : Set H)
      rw [← hH₁_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨d₀, hd₀_mem, hd₀_dist⟩ := Metric.mem_closure_iff.mp
        (hDA_dense.closure_eq ▸ Set.mem_univ c) (ε / (‖z‖ + 1)) (by positivity)
      let d : DA := ⟨d₀, hd₀_mem⟩
      refine ⟨π (d : A) z, hz d, ?_⟩
      rw [dist_eq_norm, ← sub_apply, ← map_sub]
      calc ‖π (c - (d : A)) z‖ ≤ ‖π (c - (d : A))‖ * ‖z‖ := (π _).le_opNorm z
        _ ≤ ‖c - (d : A)‖ * ‖z‖ :=
            mul_le_mul_of_nonneg_right
              (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _) (norm_nonneg z)
        _ ≤ (ε / (‖z‖ + 1)) * ‖z‖ := by
            gcongr; simpa [d, dist_eq_norm] using hd₀_dist.le
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg z]
    have hu_mem : u ∈ H₁ := by
      simpa using h_pi_approx 1 u fun d ↦
        Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inl (Or.inl (Or.inl ⟨d, rfl⟩))))
    have hw_mem : w ∈ H₁ := by
      simpa using h_pi_approx 1 w fun d ↦
        Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inl (Or.inl (Or.inr ⟨d, rfl⟩))))
    have hH₁_inv (c : A) {z : H} (hz : z ∈ H₁) : π c z ∈ H₁ := by
      have hd_inv (d : DA) : H₁ ≤ H₁.comap (π (d : A)).toLinearMap := by
        refine Submodule.topologicalClosure_minimal (Submodule.span ℂ S₀) ?_
          (hH₁_closed.preimage (π (d : A)).continuous)
        rw [Submodule.span_le]
        rintro _ (((⟨d', rfl⟩ | ⟨d', rfl⟩) | ⟨⟨d₁, n, d₂⟩, rfl⟩) | ⟨⟨d₁, n, d₂⟩, rfl⟩)
        · change π (d : A) (π (d' : A) u) ∈ H₁
          rw [← mul_apply_eq_comp, ← map_mul]
          exact h_pi_approx ((d : A) * (d' : A)) u fun d'' ↦
            Submodule.le_topologicalClosure _ (Submodule.subset_span
              (Or.inl (Or.inl (Or.inl ⟨d'', rfl⟩))))
        · change π (d : A) (π (d' : A) w) ∈ H₁
          rw [← mul_apply_eq_comp, ← map_mul]
          exact h_pi_approx ((d : A) * (d' : A)) w fun d'' ↦
            Submodule.le_topologicalClosure _ (Submodule.subset_span
              (Or.inl (Or.inl (Or.inr ⟨d'', rfl⟩))))
        · change π (d : A) (π (d₁ : A) (Φ n (d₂ : A) u)) ∈ H₁
          rw [← mul_apply_eq_comp, ← map_mul]
          exact h_pi_approx ((d : A) * (d₁ : A)) (Φ n (d₂ : A) u) fun d'' ↦
            Submodule.le_topologicalClosure _ (Submodule.subset_span
              (Or.inl (Or.inr ⟨⟨d'', n, d₂⟩, rfl⟩)))
        · change π (d : A) (π (d₁ : A) (Φ n (d₂ : A) w)) ∈ H₁
          rw [← mul_apply_eq_comp, ← map_mul]
          exact h_pi_approx ((d : A) * (d₁ : A)) (Φ n (d₂ : A) w) fun d'' ↦
            Submodule.le_topologicalClosure _ (Submodule.subset_span
              (Or.inr ⟨⟨d'', n, d₂⟩, rfl⟩))
      exact h_pi_approx c z fun d ↦ hd_inv d hz
    let π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) :=
      { toFun := fun c ↦
          LinearMap.mkContinuous
            { toFun := fun x ↦ ⟨π c (x : H), hH₁_inv c x.2⟩
              map_add' := fun x y ↦ Subtype.ext (map_add (π c) _ _)
              map_smul' := fun r x ↦ Subtype.ext (map_smul (π c) r _) }
            ‖π c‖
            (fun x ↦ (π c).le_opNorm (x : H))
        map_one' := by ext ⟨x, hx⟩; simp
        map_mul' := fun c₁ c₂ ↦ by
          ext ⟨x, hx⟩
          simp only [mul_apply_eq_comp, map_mul]
          rfl
        map_zero' := by ext ⟨x, hx⟩; simp
        map_add' := fun c₁ c₂ ↦ by
          ext ⟨x, hx⟩
          simp only [add_apply, map_add]
          rfl
        commutes' := fun r ↦ by
          ext ⟨x, hx⟩
          change (π (algebraMap ℂ A r)) x = ((algebraMap ℂ (H₁ →L[ℂ] H₁) r) ⟨x, hx⟩ : H)
          rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
          rfl
        map_star' := fun c ↦ by
          rw [ContinuousLinearMap.star_eq_adjoint]
          refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
          change ⟪π (star c) (x : H), (y : H)⟫_ℂ = ⟪(x : H), π c (y : H)⟫_ℂ
          rw [map_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left] }
    let Φ₁ (n : ℕ) : A →CP (H₁ →L[ℂ] H₁) :=
      { toLinearMap :=
          (CStarAlgebra.compressionLinearMap
            (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) H₁.subtypeL).comp (Φ n).toLinearMap
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          have heq : M.map ((CStarAlgebra.compressionLinearMap
              (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) H₁.subtypeL).comp (Φ n).toLinearMap) =
              (M.map (Φ n)).map (CStarAlgebra.compressionLinearMap
                (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) H₁.subtypeL) := by
            ext i j z; rfl
          rw [heq]
          exact (CStarAlgebra.compressionCP
            (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) H₁.subtypeL).map_cstarMatrix_nonneg'
            k (M.map (Φ n)) ((Φ n).map_cstarMatrix_nonneg' k M hM) }
    have hΦ₁_inner (n : ℕ) (c : A) (u v : H₁) :
        ⟪(u : H), (Φ₁ n c v : H)⟫_ℂ = ⟪(u : H), Φ n c (v : H)⟫_ℂ := by
      change ⟪u, H₁.subtypeL.adjoint (Φ n c (H₁.subtypeL v))⟫_ℂ =
        ⟪(u : H), Φ n c (v : H)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    have hπ₁_coe (c : A) (v : H₁) : (π₁ c v : H) = π c (v : H) := rfl
    have hΦ₁1 (n : ℕ) : Φ₁ n 1 = 1 := by
      apply ContinuousLinearMap.ext; rintro ⟨x, hx⟩; apply ext_inner_left ℂ; rintro ⟨y, hy⟩
      change ⟪y, (Φ₁ n 1 ⟨x, hx⟩ : H)⟫_ℂ = ⟪y, ((1 : H₁ →L[ℂ] H₁) ⟨x, hx⟩ : H)⟫_ℂ
      rw [hΦ₁_inner n 1 ⟨y, hy⟩ ⟨x, hx⟩, hΦ1 n]
      rfl
    have hΦ₁G : ∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ₁ n g)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM (π₁ g))) := by
      intro g hg
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro x y
      have hinner := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
        (hΦG g hg)) (x : H) (y : H)
      change Tendsto (fun n ↦ ⟪(y : H), (Φ₁ n g x : H)⟫_ℂ) atTop (𝓝 ⟪(y : H), (π₁ g x : H)⟫_ℂ)
      simp_rw [hΦ₁_inner, hπ₁_coe]
      exact hinner
    have hsub := wot_tendsto_of_separable_hilbert hG π₁ Φ₁ hΦ₁1 hΦ₁G b ⟨u, hu_mem⟩ ⟨w, hw_mem⟩
    change Tendsto (fun n ↦ ⟪u, (Φ₁ n b ⟨w, hw_mem⟩ : H)⟫_ℂ) atTop
      (𝓝 ⟪u, (π₁ b ⟨w, hw_mem⟩ : H)⟫_ℂ) at hsub
    simp_rw [hΦ₁_inner _ b ⟨u, hu_mem⟩, hπ₁_coe] at hsub
    exact hsub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun n ↦ ‖Φ n a ξ - π a ξ‖ ^ 2) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun n ↦
        (⟪ξ, Φ n (star a * a) ξ⟫_ℂ).re - 2 * (⟪Φ n a ξ, π a ξ⟫_ℂ).re + ‖π a ξ‖ ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (⟪ξ, Φ n (star a * a) ξ⟫_ℂ).re) atTop
          (𝓝 (⟪ξ, π (star a * a) ξ⟫_ℂ).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp (hwot_all (star a * a) ξ ξ)
      have h2_conj : Tendsto (fun n ↦ starRingEnd ℂ (⟪π a ξ, Φ n a ξ⟫_ℂ)) atTop
          (𝓝 (starRingEnd ℂ (⟪π a ξ, π a ξ⟫_ℂ))) :=
        Complex.continuous_conj.continuousAt.tendsto.comp (hwot_all a (π a ξ) ξ)
      have h2 : Tendsto (fun n ↦ (⟪Φ n a ξ, π a ξ⟫_ℂ).re) atTop
          (𝓝 (⟪π a ξ, π a ξ⟫_ℂ).re) := by
        have heq : ∀ n, ⟪Φ n a ξ, π a ξ⟫_ℂ = starRingEnd ℂ (⟪π a ξ, Φ n a ξ⟫_ℂ) := fun n ↦
          (inner_conj_symm _ _).symm
        simp_rw [heq]
        have h2_re := Complex.continuous_re.continuousAt.tendsto.comp h2_conj
        simpa only [Function.comp_def, Complex.conj_re] using h2_re
      have hval : (⟪ξ, π (star a * a) ξ⟫_ℂ).re - 2 * (⟪π a ξ, π a ξ⟫_ℂ).re + ‖π a ξ‖ ^ 2 = 0 := by
        have h1' : ⟪ξ, π (star a * a) ξ⟫_ℂ = ⟪π a ξ, π a ξ⟫_ℂ := by
          rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
            ContinuousLinearMap.adjoint_inner_right]
        rw [h1']
        have hnorm : ⟪(π a) ξ, (π a) ξ⟫_ℂ = ((‖(π a) ξ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        have hre := congrArg Complex.re hnorm
        rw [Complex.ofReal_re] at hre
        linarith
      rw [← hval]
      exact (h1.sub (tendsto_const_nhds.mul h2)).add tendsto_const_nhds
    exact squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ norm_ucp_sub_rep_apply_sq_le (Φ n) (hΦ1 n) π a ξ) hrhs_lim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Arveson–Kleski Equivalence for Separable $C^*$-Algebras**
(Theorem 1.2 (i)–(iv), `\label{murzeqiv}\label{arahc}`):
when `A` is separable, for any nonempty subset `G` of `A`, conditions (i)–(iv) are equivalent. -/
theorem isHyperrigid_tfae_of_separable [TopologicalSpace.SeparableSpace A]
    {G : Set A} (hG : G.Nonempty) : List.TFAE
    [ IsHyperrigid G,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n g - π g‖) atTop (𝓝 0)) →
        ∀ a : A, Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n g)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (π g)))) →
        ∀ (a : A) (ξ : H), Tendsto (fun n ↦ Φ n a ξ) atTop (𝓝 (π a ξ)) ] := by
  have h123 := isHyperrigid_tfae hG
  have h12 := h123.out 1 2
  have h23 := h123.out 2 3
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 1 → 4 := fun h1 H _ _ _ π Φ hΦ1 hΦG a ξ ↦
    h1.forall_ucp_tendsto_sot_of_tendsto_wot π Φ hΦ1 hΦG a ξ
  tfae_have 4 → 3 := by
    intro h4 H _ _ _ π Φ hΦ1 hΦG a
    ext ξ
    have hlim := h4 H π (fun _ ↦ Φ) (fun _ ↦ hΦ1)
      (fun g hg ↦ by simp [hΦG g hg]) a ξ
    exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  tfae_finish

/-- **Separable vs. Non-Separable Hilbert Space Independence**
(Theorem 1.2, `\label{murzeqiv}\label{arahc}`):
when `A` is separable, conditions (i)–(iv) are also equivalent when the Hilbert spaces `H` in
(ii)–(iv) are restricted to separable Hilbert spaces. -/
theorem isHyperrigid_tfae_of_separable_hilbert [TopologicalSpace.SeparableSpace A]
    {G : Set A} (hG : G.Nonempty) : List.TFAE
    [ IsHyperrigid G,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n g - π g‖) atTop (𝓝 0)) →
        ∀ a : A, Tendsto (fun n ↦ ‖Φ n a - π a‖) atTop (𝓝 0),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Φ : ℕ → (A →CP (H →L[ℂ] H))),
        (∀ n, Φ n 1 = 1) →
        (∀ g ∈ G, Tendsto (fun n ↦ ContinuousLinearMapWOT.ofCLM (Φ n g)) atTop
          (𝓝 (ContinuousLinearMapWOT.ofCLM (π g)))) →
        ∀ (a : A) (ξ : H), Tendsto (fun n ↦ Φ n a ξ) atTop (𝓝 (π a ξ)) ] := by
  have hall := isHyperrigid_tfae_of_separable hG
  have h12all := hall.out 1 2
  have h14all := hall.out 1 4
  tfae_have 1 → 2 := fun h1 H _ _ _ _ π Φ hΦ1 hΦG a ↦
    (h12all.mp h1) H π Φ hΦ1 hΦG a
  tfae_have 2 → 3 := by
    intro h2 H _ _ _ _ π Φ hΦ1 hΦG a
    have hlim := h2 H π (fun _ ↦ Φ) (fun _ ↦ hΦ1)
      (fun g hg ↦ by simp [hΦG g hg]) a
    have h0 : ‖Φ a - π a‖ = 0 := (tendsto_nhds_unique hlim tendsto_const_nhds).symm
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  tfae_have 3 → 1 := fun h3 ↦
    (isHyperrigid_iff_uniqueExtensionProperty hG).mpr
      (fun _ _ _ _ π ↦
        hasUniqueExtensionProperty_of_forall_separable_type_u (fun H' _ _ _ _ π' ↦ h3 H' π') π)
  tfae_have 1 → 4 := fun h1 H _ _ _ _ π Φ hΦ1 hΦG a ξ ↦
    (h14all.mp h1) H π Φ hΦ1 hΦG a ξ
  tfae_have 4 → 3 := by
    intro h4 H _ _ _ _ π Φ hΦ1 hΦG a
    ext ξ
    have hlim := h4 H π (fun _ ↦ Φ) (fun _ ↦ hΦ1)
      (fun g hg ↦ by simp [hΦG g hg]) a ξ
    exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm
  tfae_finish

end KleskiSeparableTheorem

end Papers.arxiv_2501_04709

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2510_27216.RescaledDefs
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Dynamics.Flow.CompactManifoldFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_2510_27216.BoundedVariation
import Papers.arxiv_2510_27216.FixedPointFreeBV
import Papers.arxiv_2510_27216.RescaledMetricPressure

/-!
# Rescaled Topological Pressure and Partial Variational Principle (Section 5, Theorems 1.3–1.4)

This module formalizes Section 5 of Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for
Singular Flows* (`arXiv:2510.27216`), establishing:

1. Uniform finite cardinality bounds for rescaled separating sets on compact regular subsets
   `K ⊆ M \ Sing(X)`, maximal extension of separating sets, and equality of `Z_{i, t}^*` with the
   supremum over maximal separating sets.
2. **Lemma 5.1** (`lemma_5_1_top_pressure_2_eq_3`): `P_2^*(X, f) = P_3^*(X, f)` and
   `Q_2^*(X, f) = Q_3^*(X, f)`.
3. **Lemma 5.2** (`lemma_5_2_maximal_sep1_is_span1`): maximal `1-(t, ε/2, K)`-separating sets are
   `1-(t, ε, K)`-spanning for `ε ∈ (0, c)`.
4. **Lemma 5.3** (`lemma_5_3_maximal_sep2_is_span2`): maximal `2-(t, ε/2, K)`-separating sets are
   `2-((1 - λ) t, ε, K)`-spanning for small `ε > 0` and `t > b`.
5. **Lemma 5.4** (`lemma_5_4_top_pressure_inequalities`):
   `P_2^* ≤ P_1^* ≤ Q_1^*` and `P_2^* ≤ Q_2^* ≤ Q_1^*`.
6. **Section 5 Claim** (`section_5_claim_sep1_at_most_one`) and **Lemma 5.5**
   (`lemma_5_5_Q1_le_P2`): `Q_1^*(X, f) ≤ P_2^*(X, f)`.
7. **Theorem 1.3** (`theorem_1_3_rescaled_top_pressure_eq`): coincidence of all six rescaled
   topological pressure definitions `P_1^* = P_2^* = P_3^* = Q_1^* = Q_2^* = Q_3^*`.
8. **Lemma 5.6** (`lemma_5_6_metric_pressure_le_top_pressure`) and **Theorem 1.4**
   (`theorem_1_4_partial_variational_principle`): `P_μ^*(X, f) ≤ P^*(X, f)` for every Borel
   probability measure `μ` with `μ(Sing(X)) = 0`, and the partial variational principle.

## Main declarations

- `Papers.arxiv_2510_27216.exists_card_le_of_isRescaledSeparating`
- `Papers.arxiv_2510_27216.exists_maximal_rescaledSeparating_superset`
- `Papers.arxiv_2510_27216.rescaledSepSup_eq_sSup_maximal`
- `Papers.arxiv_2510_27216.lemma_5_1_top_pressure_2_eq_3`
- `Papers.arxiv_2510_27216.lemma_5_2_maximal_sep1_is_span1`
- `Papers.arxiv_2510_27216.lemma_5_3_maximal_sep2_is_span2`
- `Papers.arxiv_2510_27216.lemma_5_4_top_pressure_inequalities`
- `Papers.arxiv_2510_27216.section_5_claim_sep1_at_most_one`
- `Papers.arxiv_2510_27216.lemma_5_5_Q1_le_P2`
- `Papers.arxiv_2510_27216.theorem_1_3_rescaled_top_pressure_eq`
- `Papers.arxiv_2510_27216.lemma_5_6_metric_pressure_le_top_pressure`
- `Papers.arxiv_2510_27216.theorem_1_4_partial_variational_principle`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`):
- Section 1 (lines 188–237): definitions of `P_i^*`, `Q_i^*`, `P^*`, Theorem 1.3 (`theorem 1.3`),
  and Theorem 1.4 (`theorem1.4:vp`).
- Section 5 (lines 1272–1514): Lemmas 5.1–5.5, Section 5 Claim, proof of Theorem 1.3, unnumbered
  lemma comparing `P_μ^*` and `P_1^*`, and proof of Theorem 1.4.

## Formalization Notes

None in Section 5 statements. Minor typos in intermediate displays of `main.tex` (writing
`\liminf` in lines 1305/1312 for `Q_i^*` defined via `\limsup` at line 210, and writing
`Z_{i, t}^*(X, f, ε, K)` in place of `Z_{i, t}^*(X, f, ε/2, K)` in lines 1363/1371) do not affect
any lemma or theorem statement and are resolved cleanly in the proofs.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2510_27216

/-! ### `EReal` and Partition-Sum Utilities -/

section TopPressureHelpers

/-- Positive scalar multiplication plus a real constant distributes over `iSup` in `EReal`. -/
private lemma ereal_add_mul_le_of_forall_iSup {ι : Type*} {p : ι → Prop} {g : ι → EReal}
    {c : ℝ} (hc : 0 < c) {d : ℝ} {B : EReal}
    (h : ∀ i, p i → (d : EReal) + (c : EReal) * g i ≤ B) :
    (d : EReal) + (c : EReal) * (⨆ i, ⨆ (_ : p i), g i) ≤ B := by
  have hinv_pos : 0 < c⁻¹ := inv_pos.2 hc
  have hmul_mono : ∀ {u v : EReal} {k : ℝ},
      0 < k → u ≤ v → (k : EReal) * u ≤ (k : EReal) * v := by
    intro u v k hk huv
    have hk' : (0 : EReal) < (k : EReal) := by exact_mod_cast hk
    induction u using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hk']; exact bot_le
    | top => rw [top_le_iff.1 huv]
    | coe a =>
      induction v using EReal.rec with
      | bot => exact absurd huv (not_le_of_gt (EReal.bot_lt_coe a))
      | top => rw [EReal.mul_top_of_pos hk']; exact le_top
      | coe b =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 huv) hk.le
  have hmul_cancel : ∀ {k : ℝ} (hk : 0 < k) (z : EReal),
      ((k⁻¹ : ℝ) : EReal) * ((k : EReal) * z) = z := by
    intro k hk z
    have hk1 : (0 : EReal) < (k : EReal) := by exact_mod_cast hk
    have hk2 : (0 : EReal) < ((k⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hk
    induction z using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hk1, EReal.mul_bot_of_pos hk2]
    | top => rw [EReal.mul_top_of_pos hk1, EReal.mul_top_of_pos hk2]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hadd_cancel : ∀ (x : ℝ) (z : EReal), (x : EReal) + z + ((-x : ℝ) : EReal) = z := by
    intro x z
    induction z using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hsup : (⨆ i, ⨆ (_ : p i), g i) ≤ ((c⁻¹ : ℝ) : EReal) * (B + ((-d : ℝ) : EReal)) := by
    refine iSup₂_le fun i hi ↦ ?_
    have h1 := add_le_add (h i hi) (le_refl ((-d : ℝ) : EReal))
    rw [hadd_cancel] at h1
    simpa only [hmul_cancel hc] using hmul_mono hinv_pos h1
  have hmul : (c : EReal) * (⨆ i, ⨆ (_ : p i), g i) ≤ B + ((-d : ℝ) : EReal) := by
    have h1 := hmul_mono hc hsup
    have hc_eq : (c : EReal) = ((c⁻¹⁻¹ : ℝ) : EReal) := by rw [inv_inv]
    rw [hc_eq] at h1
    rw [hmul_cancel hinv_pos] at h1
    rwa [← hc_eq] at h1
  have hadd := add_le_add (le_refl (d : EReal)) hmul
  have hB : (d : EReal) + (B + ((-d : ℝ) : EReal)) = B := by
    rw [← add_assoc, add_comm (d : EReal) B, add_assoc]
    simpa only [add_comm B (d : EReal), ← add_assoc] using hadd_cancel d B
  rwa [hB] at hadd

/-- Abstract time-shrinking pressure comparison: if `exp (-λ C t) * F₂ ((1 - λ) t) ε ≤ F₁ t (κ ε)`
for small `ε > 0` and large `t`, then `upperPressureLim F₂ ≤ upperPressureLim F₁`. -/
private lemma upperPressureLim_le_of_exp_shrunk_le {F₁ F₂ : ℝ → ℝ → ℝ}
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hpos₂ : ∀ t : ℝ, 0 ≤ t → ∀ ε > 0, 0 < F₂ t ε)
    (hanti₂ : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → upperPressureAt F₂ b ≤ upperPressureAt F₂ a)
    (hbound : ∀ lam ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > (1 : ℝ),
      Real.exp (-lam * C * t) * F₂ ((1 - lam) * t) ε ≤ F₁ t (κ * ε)) :
    upperPressureLim F₂ ≤ upperPressureLim F₁ := by
  refine ereal_le_of_forall_Ioo_linear hC fun lam hlam ↦ ?_
  have hc_pos : 0 < 1 - lam := sub_pos.2 hlam.2
  obtain ⟨ε₀, hε₀_pos, hle⟩ := hbound lam hlam
  rw [upperPressureLim_def, iSup_Ioi_eq_iSup_Ioc_of_antitone hε₀_pos hanti₂]
  refine ereal_add_mul_le_of_forall_iSup hc_pos fun ε hε ↦ ?_
  have hlog_ev : ∀ᶠ t : ℝ in atTop,
      ((-lam * C : ℝ) : EReal) +
        ((1 - lam : ℝ) : EReal) *
          (((1 / ((1 - lam) * t)) * Real.log (F₂ ((1 - lam) * t) ε) : ℝ) : EReal) ≤
        (((1 / t) * Real.log (F₁ t (κ * ε)) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hF₂pos : 0 < F₂ ((1 - lam) * t) ε := hpos₂ _ (mul_nonneg hc_pos.le ht0.le) ε hε.1
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hF₂pos) (hle ε hε t ht)
    rw [Real.log_mul (Real.exp_pos _).ne' hF₂pos.ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 ht0.le)
    have halg : (1 / t) * (-lam * C * t + Real.log (F₂ ((1 - lam) * t) ε)) =
        -lam * C + (1 - lam) * ((1 / ((1 - lam) * t)) *
          Real.log (F₂ ((1 - lam) * t) ε)) := by
      field_simp [ht0.ne', hc_pos.ne']
    rw [halg] at h2
    rw [← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 h2
  have hls := Filter.limsup_le_limsup hlog_ev
  have hcomm : (fun t : ℝ ↦
        ((-lam * C : ℝ) : EReal) +
          ((1 - lam : ℝ) : EReal) *
            (((1 / ((1 - lam) * t)) * Real.log (F₂ ((1 - lam) * t) ε) : ℝ) : EReal)) =
      (fun t : ℝ ↦
        ((1 - lam : ℝ) : EReal) *
          (((1 / ((1 - lam) * t)) * Real.log (F₂ ((1 - lam) * t) ε) : ℝ) : EReal) +
          ((-lam * C : ℝ) : EReal)) := funext fun _ ↦ add_comm _ _
  rw [hcomm, ereal_limsup_add_const, ereal_limsup_pos_mul _ hc_pos,
    limsup_mul_comp_atTop (u := fun s ↦ (((1 / s) * Real.log (F₂ s ε) : ℝ) : EReal)) hc_pos,
    add_comm] at hls
  rw [← upperPressureAt_def F₂ ε, ← upperPressureAt_def F₁ (κ * ε)] at hls
  refine hls.trans ?_
  rw [upperPressureLim_def]
  exact le_biSup (fun ε' ↦ upperPressureAt F₁ ε') (show κ * ε ∈ Ioi (0 : ℝ) from mul_pos hκ hε.1)

/-- Shrinking the orbital integration window from `[0, t]` to `[0, (1 - lam) * t]` changes the
partition sum by at most `exp (-lam * ‖f‖ * t)`. -/
private lemma sum_exp_shrunk_le_sum_exp {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (ϕ : Flow ℝ M) (f : C(M, ℝ)) {lam t : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t)
    (F : Finset M) :
    Real.exp (-lam * ‖f‖ * t) *
        ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((1 - lam) * t), f (ϕ s x)) ≤
      ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hdiff := abs_integral_comp_flow_sub_le ϕ f x ((1 - lam) * t) t
  have habs : |t - (1 - lam) * t| = lam * t := by
    rw [show t - (1 - lam) * t = lam * t by ring, abs_of_nonneg (mul_nonneg hlam.1.le ht)]
  rw [habs] at hdiff
  linarith [(abs_le.1 hdiff).1]

/-- For a maximal `B`-$(t, ε, K)$-separating set `E` and `y ∈ K \ E`, there exists `x ∈ E` such
that either `y ∈ B x t ε` or `x ∈ B y t ε`. -/
private lemma exists_mem_ball_or_symm_of_maximal {M : Type*} {B : M → ℝ → ℝ → Set M}
    {t ε : ℝ} {K : Set M} {E : Finset M}
    (hmax : IsMaximalRescaledSeparating B t ε K E)
    (hself : ∀ z ∈ K, z ∈ B z t ε) {y : M} (hy : y ∈ K) (hyE : y ∉ E) :
    ∃ x ∈ E, y ∈ B x t ε ∨ x ∈ B y t ε := by
  rw [isMaximalRescaledSeparating_iff, isRescaledSeparating_iff] at hmax
  rcases hmax with ⟨⟨hEK, hEsep⟩, hmax_not⟩
  have hnot := hmax_not y hy hyE
  rw [isRescaledSeparatingSet_iff] at hnot
  have hsub : insert y (E : Set M) ⊆ K := Set.insert_subset hy hEK
  have hnotall : ¬ ∀ z ∈ insert y (E : Set M), B z t ε ∩ insert y (E : Set M) = {z} :=
    fun hall ↦ hnot ⟨hsub, hall⟩
  push Not at hnotall
  obtain ⟨z, hz_mem, hz_ne⟩ := hnotall
  have hex_w : ∃ w ∈ B z t ε ∩ insert y (E : Set M), w ≠ z := by
    by_contra hno
    push Not at hno
    apply hz_ne
    ext w
    constructor
    · intro hw
      exact Set.mem_singleton_iff.2 (hno w hw)
    · rintro rfl
      exact ⟨hself w (hsub hz_mem), hz_mem⟩
  obtain ⟨w, ⟨hwB, hw_mem⟩, hwz⟩ := hex_w
  rcases Set.mem_insert_iff.1 hz_mem with rfl | hzE
  · rcases Set.mem_insert_iff.1 hw_mem with rfl | hwE
    · exact False.elim (hwz rfl)
    · exact ⟨w, Finset.mem_coe.1 hwE, Or.inr hwB⟩
  · rcases Set.mem_insert_iff.1 hw_mem with rfl | hwE
    · exact ⟨z, Finset.mem_coe.1 hzE, Or.inl hwB⟩
    · have hsep := hEsep z (Finset.mem_coe.1 hzE)
      have hwin : w ∈ B z t ε ∩ (E : Set M) := ⟨hwB, hwE⟩
      rw [hsep] at hwin
      exact False.elim (hwz (Set.mem_singleton_iff.1 hwin))

/-- Lower bound `exp (-‖f‖ * t) ≤ rescaledSpanInf` on a nonempty set `K` whenever a spanning finset
exists and `0 ≤ t`. -/
private lemma exp_neg_norm_le_rescaledSpanInf {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (ϕ : Flow ℝ M) (B : M → ℝ → ℝ → Set M) (f : C(M, ℝ)) {t ε : ℝ} {K : Set M}
    (hKne : K.Nonempty) (ht : 0 ≤ t)
    (hne : {F : Finset M | IsRescaledSpanning B t ε K F}.Nonempty) :
    Real.exp (-‖f‖ * t) ≤ rescaledSpanInf ϕ B f t ε K := by
  rw [rescaledSpanInf_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨F, hF, rfl⟩
  rw [Set.mem_ofPred_eq, isRescaledSpanning_iff] at hF
  have hFne : F.Nonempty := by
    obtain ⟨y, hyK⟩ := hKne
    rcases mem_iUnion₂.1 (hF.2 hyK) with ⟨x, hxF, _⟩
    exact ⟨x, hxF⟩
  obtain ⟨x, hxF⟩ := hFne
  have hterm : Real.exp (-‖f‖ * t) ≤ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_le ϕ f x 0 t
    have habs : |t - 0| = t := by rw [sub_zero, abs_of_nonneg ht]
    rw [habs] at hb
    linarith [(abs_le.1 hb).1]
  have hsum : Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
      ∑ y ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) :=
    Finset.single_le_sum (f := fun y ↦ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)))
      (fun _ _ ↦ (Real.exp_pos _).le) hxF
  exact hterm.trans hsum

/-- Antitonicity of `rescaledSpanInf` under ball enlargement on `K`. -/
private lemma rescaledSpanInf_le_of_ball_subset {M : Type*} [TopologicalSpace M]
    (ϕ : Flow ℝ M) {B₁ B₂ : M → ℝ → ℝ → Set M} (f : C(M, ℝ)) {t ε₁ ε₂ : ℝ} {K : Set M}
    (hne₁ : {F : Finset M | IsRescaledSpanning B₁ t ε₁ K F}.Nonempty)
    (hsub : ∀ x ∈ K, B₁ x t ε₁ ⊆ B₂ x t ε₂) :
    rescaledSpanInf ϕ B₂ f t ε₂ K ≤ rescaledSpanInf ϕ B₁ f t ε₁ K := by
  rw [rescaledSpanInf_def, rescaledSpanInf_def]
  refine csInf_le_csInf ⟨0, ?_⟩ (hne₁.image _) (Set.image_mono fun F hF ↦ ?_)
  · rintro _ ⟨H, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  · rw [Set.mem_ofPred_eq, isRescaledSpanning_iff] at hF ⊢
    exact ⟨hF.1, hF.2.trans (iUnion₂_mono fun x hx ↦ hsub x (hF.1 hx))⟩

end TopPressureHelpers

/-! ### Section 5: Finite Separating Bounds, Maximal Extension, and Lemmas 5.1–5.6 -/

section RescaledTopPressure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- Uniform finite cardinality bound for all `B`-$(t, ε, K)$-separating finsets on a compact
regular subset `K ⊆ M \ Sing(X)` whenever `B_1^* ⊆ B` on `K` and `ε > 0`. -/
theorem exists_card_le_of_isRescaledSeparating
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (singSet X)ᶜ)
    {t ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x ∈ K, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε) :
    ∃ N : ℕ, ∀ F : Finset M, IsRescaledSeparating B t ε K F → F.card ≤ N := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  by_cases ht : 0 ≤ t
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · refine ⟨0, fun F hF ↦ ?_⟩
      rw [isRescaledSeparating_iff] at hF
      have hFemp : F = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hF.1)
      rw [hFemp]
      exact le_rfl
    · have hcont_norm : Continuous (fun p : ℝ × M ↦ ‖X (ϕ p.1 p.2)‖) :=
        (continuous_norm_vectorField hX).comp (ϕ.continuous continuous_fst continuous_snd)
      obtain ⟨x₀, hx₀⟩ := hKne
      have hprod_ne : (Icc (0 : ℝ) t ×ˢ K).Nonempty := ⟨(0, x₀), ⟨⟨le_rfl, ht⟩, hx₀⟩⟩
      obtain ⟨⟨s₀, z₀⟩, ⟨hs₀, hz₀⟩, hmin⟩ :=
        (isCompact_Icc.prod hK).exists_isMinOn hprod_ne hcont_norm.continuousOn
      set m : ℝ := ‖X (ϕ s₀ z₀)‖
      have hm_pos : 0 < m := norm_pos_iff.2
        (mem_compl_singSet_iff.1 (vectorFieldFlow_mem_compl_singSet hX (hKsub hz₀) s₀))
      have huc : UniformContinuousOn (fun p : ℝ × M ↦ ϕ p.1 p.2) (Icc 0 t ×ˢ Set.univ) :=
        (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
          (ϕ.continuous continuous_fst continuous_snd).continuousOn
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.1 huc) (ε * m) (mul_pos hε hm_pos)
      have hcov : K ⊆ ⋃ z ∈ K, Metric.ball z (δ / 2) := fun z hz ↦
        mem_biUnion hz (Metric.mem_ball_self (half_pos hδ_pos))
      obtain ⟨S, -, hSfin, hScov⟩ := hK.elim_finite_subcover_image
        (fun _ _ ↦ Metric.isOpen_ball) hcov
      refine ⟨hSfin.toFinset.card, fun F hF ↦ ?_⟩
      rw [isRescaledSeparating_iff] at hF
      have hpick : ∀ p : M, ∃ z : M, p ∈ K → z ∈ hSfin.toFinset ∧ dist p z < δ / 2 := fun p ↦ by
        by_cases hp : p ∈ K
        · rcases mem_iUnion₂.1 (hScov hp) with ⟨z, hzS, hpz⟩
          exact ⟨z, fun _ ↦ ⟨hSfin.mem_toFinset.2 hzS, Metric.mem_ball.1 hpz⟩⟩
        · exact ⟨x₀, fun h ↦ False.elim (hp h)⟩
      choose g hg using hpick
      refine Finset.card_le_card_of_injOn g (fun p hp ↦ (hg p (hF.1 hp)).1) ?_
      intro p hp q hq hg_eq
      have hpK : p ∈ K := hF.1 hp
      have hqK : q ∈ K := hF.1 hq
      have hdpq : dist p q < δ := by
        have htri := dist_triangle p (g p) q
        have h1 := (hg p hpK).2
        have h2 := (hg q hqK).2
        rw [← hg_eq, dist_comm] at h2
        linarith
      have hq_ball1 : q ∈ rescaledBall1 X ϕ p t ε := by
        rw [mem_rescaledBall1_iff]
        intro s hs
        have hpair : dist ((s, p) : ℝ × M) (s, q) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdpq
        have hflow := hδ (s, p) ⟨hs, trivial⟩ (s, q) ⟨hs, trivial⟩ hpair
        have hm_le : m ≤ ‖X (ϕ s p)‖ := hmin (show (s, p) ∈ Icc (0 : ℝ) t ×ˢ K from ⟨hs, hpK⟩)
        exact hflow.trans_le (mul_le_mul_of_nonneg_left hm_le hε.le)
      have hqin : q ∈ B p t ε ∩ (F : Set M) := ⟨hB p hpK hq_ball1, hq⟩
      rw [hF.2 p (Finset.mem_coe.1 hp)] at hqin
      exact (Set.mem_singleton_iff.1 hqin).symm
  · push Not at ht
    refine ⟨1, fun F hF ↦ ?_⟩
    rw [isRescaledSeparating_iff] at hF
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hgt
    have hq_ball1 : q ∈ rescaledBall1 X ϕ p t ε := by
      rw [mem_rescaledBall1_iff]
      intro s hs
      exact False.elim (not_lt_of_ge (hs.1.trans hs.2) ht)
    have hqin : q ∈ B p t ε ∩ (F : Set M) := ⟨hB p (hF.1 hp) hq_ball1, Finset.mem_coe.2 hq⟩
    rw [hF.2 p hp] at hqin
    exact hpq (Set.mem_singleton_iff.1 hqin).symm

omit [IsRiemannianManifold I M] in
/-- Every finite `B`-$(t, ε, K)$-separating set on a compact regular subset `K ⊆ M \ Sing(X)`
extends to a finite maximal `B`-$(t, ε, K)$-separating set. -/
theorem exists_maximal_rescaledSeparating_superset
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (singSet X)ᶜ)
    {t ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x ∈ K, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε)
    {F : Finset M} (hF : IsRescaledSeparating B t ε K F) :
    ∃ F' : Finset M, F ⊆ F' ∧ IsMaximalRescaledSeparating B t ε K F' := by
  classical
  obtain ⟨N, hN⟩ := exists_card_le_of_isRescaledSeparating X hX hK hKsub hε hB
  suffices hstep : ∀ k : ℕ, ∀ G : Finset M, IsRescaledSeparating B t ε K G → N - G.card ≤ k →
      ∃ F' : Finset M, G ⊆ F' ∧ IsMaximalRescaledSeparating B t ε K F' from
    hstep (N - F.card) F hF le_rfl
  intro k
  induction k with
  | zero =>
    intro G hG hk
    refine ⟨G, Finset.Subset.rfl, isMaximalRescaledSeparating_iff.2 ⟨hG, fun y hyK hyG hsep ↦ ?_⟩⟩
    have hG1 : IsRescaledSeparating B t ε K (insert y G) := by
      rw [isRescaledSeparating_def, Finset.coe_insert]
      exact hsep
    have hcard := hN (insert y G) hG1
    rw [Finset.card_insert_of_notMem hyG] at hcard
    omega
  | succ k ih =>
    intro G hG hk
    by_cases hmax : IsMaximalRescaledSeparating B t ε K G
    · exact ⟨G, Finset.Subset.rfl, hmax⟩
    · rw [isMaximalRescaledSeparating_iff] at hmax
      have hnotall : ¬ ∀ y ∈ K, y ∉ G → ¬ IsRescaledSeparatingSet B t ε K (insert y (G : Set M)) :=
        fun hall ↦ hmax ⟨hG, hall⟩
      push Not at hnotall
      obtain ⟨y, hyK, hyG, hsep⟩ := hnotall
      have hG1 : IsRescaledSeparating B t ε K (insert y G) := by
        rw [isRescaledSeparating_def, Finset.coe_insert]
        exact hsep
      have hcard_le : (insert y G).card ≤ N := hN (insert y G) hG1
      rw [Finset.card_insert_of_notMem hyG] at hcard_le
      have hk1 : N - (insert y G).card ≤ k := by
        rw [Finset.card_insert_of_notMem hyG]
        omega
      obtain ⟨F', hsub', hmax'⟩ := ih (insert y G) hG1 hk1
      exact ⟨F', (Finset.subset_insert y G).trans hsub', hmax'⟩

omit [IsRiemannianManifold I M] in
/-- The separating partition sum image for `rescaledSepSup` is bounded above. -/
private lemma bddAbove_rescaledSepSup_image
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (singSet X)ᶜ)
    {t ε : ℝ} (hε : 0 < ε) (f : C(M, ℝ))
    (hB : ∀ x ∈ K, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε) :
    BddAbove ((fun F : Finset M ↦
        ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (vectorFieldFlow I X hX s x))) ''
      {F : Finset M | IsRescaledSeparating B t ε K F}) := by
  obtain ⟨N, hN⟩ := exists_card_le_of_isRescaledSeparating X hX hK hKsub hε hB
  refine ⟨(N : ℝ) * Real.exp (‖f‖ * |t|), ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  have hterm : ∀ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (vectorFieldFlow I X hX s x)) ≤
      Real.exp (‖f‖ * |t|) := fun x _ ↦ by
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_le (vectorFieldFlow I X hX) f x 0 t
    rw [sub_zero] at hb
    exact (abs_le.1 hb).2
  calc ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (vectorFieldFlow I X hX s x))
      ≤ ∑ _x ∈ F, Real.exp (‖f‖ * |t|) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * Real.exp (‖f‖ * |t|) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * Real.exp (‖f‖ * |t|) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN F hF)) (Real.exp_pos _).le

omit [MetricSpace M] [CompactSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The empty finset is always `B`-$(t, ε, K)$-separating. -/
private lemma isRescaledSeparating_empty (B : M → ℝ → ℝ → Set M) (t ε : ℝ) (K : Set M) :
    IsRescaledSeparating B t ε K ∅ := by
  rw [isRescaledSeparating_iff]
  exact ⟨by simp, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩

omit [IsRiemannianManifold I M] in
/-- **`Z_{i, t}^*` via maximal separating sets** (`main.tex` line 1318): `rescaledSepSup` equals
the supremum over maximal `B`-$(t, ε, K)$-separating finsets. -/
theorem rescaledSepSup_eq_sSup_maximal
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (singSet X)ᶜ)
    {t ε : ℝ} (hε : 0 < ε) (f : C(M, ℝ))
    (hB : ∀ x ∈ K, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε) :
    rescaledSepSup (vectorFieldFlow I X hX) B f t ε K =
      sSup ((fun F : Finset M ↦
          ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (vectorFieldFlow I X hX s x))) ''
        {F : Finset M | IsMaximalRescaledSeparating B t ε K F}) := by
  set ϕ := vectorFieldFlow I X hX
  have hbdd := bddAbove_rescaledSepSup_image X hX hK hKsub hε f hB
  have hsub : {F : Finset M | IsMaximalRescaledSeparating B t ε K F} ⊆
      {F : Finset M | IsRescaledSeparating B t ε K F} := fun _ h ↦
    (isMaximalRescaledSeparating_iff.1 h).1
  have hbdd_max : BddAbove ((fun F : Finset M ↦
        ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) ''
      {F : Finset M | IsMaximalRescaledSeparating B t ε K F}) := hbdd.mono (Set.image_mono hsub)
  obtain ⟨F₀, -, hF₀max⟩ := exists_maximal_rescaledSeparating_superset X hX hK hKsub hε hB
    (isRescaledSeparating_empty B t ε K)
  have hne_sep : {F : Finset M | IsRescaledSeparating B t ε K F}.Nonempty :=
    ⟨∅, isRescaledSeparating_empty B t ε K⟩
  have hne_max : {F : Finset M | IsMaximalRescaledSeparating B t ε K F}.Nonempty := ⟨F₀, hF₀max⟩
  rw [rescaledSepSup_def]
  refine le_antisymm ?_ (csSup_le_csSup hbdd (hne_max.image _) (Set.image_mono hsub))
  refine csSup_le (hne_sep.image _) ?_
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨F', hFF', hF'max⟩ := exists_maximal_rescaledSeparating_superset X hX hK hKsub hε hB hF
  have hsum_le : ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
      ∑ x ∈ F', Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hFF' fun _ _ _ ↦ (Real.exp_pos _).le
  exact hsum_le.trans (le_csSup hbdd_max ⟨F', hF'max, rfl⟩)

omit [IsRiemannianManifold I M] in
/-- Positivity lower bound `exp (-‖f‖ * t) ≤ rescaledSepSup` on a nonempty compact regular subset
`K ⊆ M \ Sing(X)` when `0 ≤ t`, `0 < ε`, and `B_1^* ⊆ B` on `K`. -/
private lemma exp_neg_norm_le_rescaledSepSup
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKsub : K ⊆ (singSet X)ᶜ) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (f : C(M, ℝ))
    (hB : ∀ x ∈ K, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε) :
    Real.exp (-‖f‖ * t) ≤ rescaledSepSup (vectorFieldFlow I X hX) B f t ε K := by
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨x₀, hx₀⟩ := hKne
  have hsing : IsRescaledSeparating B t ε K {x₀} := by
    rw [isRescaledSeparating_iff]
    refine ⟨by simpa using hx₀, fun x hx ↦ ?_⟩
    rw [Finset.mem_singleton.1 hx]
    have hxB : x₀ ∈ B x₀ t ε := hB x₀ hx₀ (self_mem_rescaledBall1 hX (hKsub hx₀) t hε)
    ext y
    simp only [Set.mem_inter_iff, Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ hy.2, fun hy ↦ by rw [hy]; exact ⟨hxB, rfl⟩⟩
  have hterm : Real.exp (-‖f‖ * t) ≤ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x₀)) := by
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_le ϕ f x₀ 0 t
    rw [sub_zero, abs_of_nonneg ht] at hb
    linarith [(abs_le.1 hb).1]
  rw [rescaledSepSup_def]
  refine hterm.trans ?_
  have hmem : Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x₀)) ∈
      (fun F : Finset M ↦ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) ''
        {F : Finset M | IsRescaledSeparating B t ε K F} :=
    ⟨{x₀}, hsing, by simp⟩
  exact le_csSup (bddAbove_rescaledSepSup_image X hX hK hKsub hε f hB) hmem

omit [IsRiemannianManifold I M] in
/-- Ball enlargement decreases `rescaledSepSup`: if `B_1^* ⊆ B₁ ⊆ B₂` on `K`, then
`rescaledSepSup B₂ ≤ rescaledSepSup B₁`. -/
private lemma rescaledSepSup_le_of_ball_subset
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B₁ B₂ : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (singSet X)ᶜ)
    {t ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (f : C(M, ℝ))
    (hB₁ : ∀ x ∈ K, rescaledBall1 X (vectorFieldFlow I X hX) x t ε₁ ⊆ B₁ x t ε₁)
    (hsub : ∀ x ∈ K, B₁ x t ε₁ ⊆ B₂ x t ε₂) :
    rescaledSepSup (vectorFieldFlow I X hX) B₂ f t ε₂ K ≤
      rescaledSepSup (vectorFieldFlow I X hX) B₁ f t ε₁ K := by
  have hbdd₁ := bddAbove_rescaledSepSup_image X hX hK hKsub hε₁ f hB₁
  have hne₂ : {F : Finset M | IsRescaledSeparating B₂ t ε₂ K F}.Nonempty :=
    ⟨∅, isRescaledSeparating_empty B₂ t ε₂ K⟩
  rw [rescaledSepSup_def, rescaledSepSup_def]
  refine csSup_le_csSup hbdd₁ (hne₂.image _) (Set.image_mono fun F hF ↦ ?_)
  rw [Set.mem_ofPred_eq, isRescaledSeparating_iff] at hF ⊢
  refine ⟨hF.1, fun x hx ↦ ?_⟩
  have hxK : x ∈ K := hF.1 hx
  have hxB₁ : x ∈ B₁ x t ε₁ := hB₁ x hxK (self_mem_rescaledBall1 hX (hKsub hxK) t hε₁)
  ext y
  constructor
  · intro hy
    have hy₂ : y ∈ B₂ x t ε₂ ∩ (F : Set M) := ⟨hsub x hxK hy.1, hy.2⟩
    rwa [hF.2 x hx] at hy₂
  · rintro rfl
    exact ⟨hxB₁, Finset.mem_coe.2 hx⟩

omit [IsRiemannianManifold I M] in
/-- Antitonicity of `rescaledSpanPressureOn` and `rescaledSepPressureOn` in `ε > 0` for any
monotone ball family `B` containing `B_1^*`. -/
private lemma topPressureAt_anti_eps_of_mono
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKsub : K ⊆ (singSet X)ᶜ) (f : C(M, ℝ))
    (hB : ∀ x ∈ K, ∀ t : ℝ, ∀ ε > 0, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε)
    (hmono : ∀ x ∈ K, ∀ t : ℝ, ∀ ⦃a b : ℝ⦄, a ≤ b → B x t a ⊆ B x t b) :
    ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      upperPressureAt (fun t ε ↦ rescaledSpanInf (vectorFieldFlow I X hX) B f t ε K) b ≤
        upperPressureAt (fun t ε ↦ rescaledSpanInf (vectorFieldFlow I X hX) B f t ε K) a ∧
      upperPressureAt (fun t ε ↦ rescaledSepSup (vectorFieldFlow I X hX) B f t ε K) b ≤
        upperPressureAt (fun t ε ↦ rescaledSepSup (vectorFieldFlow I X hX) B f t ε K) a := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  intro a b ha hab
  have hb : 0 < b := ha.trans_le hab
  have hne_span : ∀ t : ℝ, ∀ ε > 0,
      {F : Finset M | IsRescaledSpanning B t ε K F}.Nonempty := fun t ε hε ↦ by
    obtain ⟨F, hF⟩ := exists_isRescaledSpanning_ball1 hX hK hKsub t hε
    rw [isRescaledSpanning_iff] at hF
    exact ⟨F, isRescaledSpanning_iff.2
      ⟨hF.1, hF.2.trans (iUnion₂_mono fun x hx ↦ hB x (hF.1 hx) t ε hε)⟩⟩
  rw [upperPressureAt_def, upperPressureAt_def, upperPressureAt_def, upperPressureAt_def]
  constructor
  · refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < rescaledSpanInf ϕ B f t b K :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSpanInf ϕ B f hKne ht.le (hne_span t b hb))
    have hle := rescaledSpanInf_le_of_ball_subset ϕ f (hne_span t a ha) fun x hx ↦ hmono x hx t hab
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by positivity)
  · refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < rescaledSepSup ϕ B f t b K :=
      (Real.exp_pos _).trans_le
        (exp_neg_norm_le_rescaledSepSup X hX hK hKne hKsub ht.le hb f fun x hx ↦ hB x hx t b hb)
    have hle := rescaledSepSup_le_of_ball_subset X hX hK hKsub ha f
      (fun x hx ↦ hB x hx t a ha) (fun x hx ↦ hmono x hx t hab)
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by positivity)

/-! ### Lemma 5.1: Equality of `P_2^* = P_3^*` and `Q_2^* = Q_3^*` -/

omit [IsRiemannianManifold I M] in
/-- One-sided comparison of spanning and separating pressure limits on a nonempty compact regular
set `K ⊆ M \ Sing(X)` under a time-shrinking ball inclusion `B₁(t) ⊆ B₂((1 - λ) t)`. -/
private lemma topPressureOn_le_of_shrunk_ball_inclusion
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B₁ B₂ : M → ℝ → ℝ → Set M} {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKsub : K ⊆ (singSet X)ᶜ) (f : C(M, ℝ))
    (hB₁ : ∀ x ∈ K, ∀ t : ℝ, ∀ ε > 0, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B₁ x t ε)
    (hB₂ : ∀ x ∈ K, ∀ t : ℝ, ∀ ε > 0, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B₂ x t ε)
    (hmono₂ : ∀ x ∈ K, ∀ t : ℝ, ∀ ⦃a b : ℝ⦄, a ≤ b → B₂ x t a ⊆ B₂ x t b)
    (hinc : ∀ lam ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > (1 : ℝ),
      ∀ x ∈ (singSet X)ᶜ, B₁ x t ε ⊆ B₂ x ((1 - lam) * t) ε) :
    upperPressureLim (fun t ε ↦ rescaledSpanInf (vectorFieldFlow I X hX) B₂ f t ε K) ≤
      upperPressureLim (fun t ε ↦ rescaledSpanInf (vectorFieldFlow I X hX) B₁ f t ε K) ∧
    upperPressureLim (fun t ε ↦ rescaledSepSup (vectorFieldFlow I X hX) B₂ f t ε K) ≤
      upperPressureLim (fun t ε ↦ rescaledSepSup (vectorFieldFlow I X hX) B₁ f t ε K) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  have hanti₂ := topPressureAt_anti_eps_of_mono X hX hK hKne hKsub f hB₂ hmono₂
  have hne₁ : ∀ t : ℝ, ∀ ε > 0,
      {F : Finset M | IsRescaledSpanning B₁ t ε K F}.Nonempty := fun t ε hε ↦ by
    obtain ⟨F, hF⟩ := exists_isRescaledSpanning_ball1 hX hK hKsub t hε
    rw [isRescaledSpanning_iff] at hF
    exact ⟨F, isRescaledSpanning_iff.2
      ⟨hF.1, hF.2.trans (iUnion₂_mono fun x hx ↦ hB₁ x (hF.1 hx) t ε hε)⟩⟩
  have hne₂ : ∀ t : ℝ, ∀ ε > 0,
      {F : Finset M | IsRescaledSpanning B₂ t ε K F}.Nonempty := fun t ε hε ↦ by
    obtain ⟨F, hF⟩ := exists_isRescaledSpanning_ball1 hX hK hKsub t hε
    rw [isRescaledSpanning_iff] at hF
    exact ⟨F, isRescaledSpanning_iff.2
      ⟨hF.1, hF.2.trans (iUnion₂_mono fun x hx ↦ hB₂ x (hF.1 hx) t ε hε)⟩⟩
  constructor
  · refine upperPressureLim_le_of_exp_shrunk_le (norm_nonneg f) one_pos
      (fun t ht ε hε ↦ (Real.exp_pos _).trans_le
        (exp_neg_norm_le_rescaledSpanInf ϕ B₂ f hKne ht (hne₂ t ε hε)))
      (fun a b ha hab ↦ (hanti₂ ha hab).1) fun lam hlam ↦ ?_
    obtain ⟨ε₀, hε₀_pos, hsub⟩ := hinc lam hlam
    refine ⟨ε₀, hε₀_pos, fun ε hε t ht ↦ ?_⟩
    rw [one_mul, rescaledSpanInf_def (B := B₁)]
    refine le_csInf ((hne₁ t ε hε.1).image _) ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [Set.mem_ofPred_eq, isRescaledSpanning_iff] at hF
    have hF₂ : IsRescaledSpanning B₂ ((1 - lam) * t) ε K F :=
      isRescaledSpanning_iff.2
        ⟨hF.1, hF.2.trans (iUnion₂_mono fun x hx ↦ hsub ε hε t ht x (hKsub (hF.1 hx)))⟩
    have hinf_le : rescaledSpanInf ϕ B₂ f ((1 - lam) * t) ε K ≤
        ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((1 - lam) * t), f (ϕ s x)) := by
      rw [rescaledSpanInf_def]
      refine csInf_le ⟨0, ?_⟩ ⟨F, hF₂, rfl⟩
      rintro _ ⟨H, _, rfl⟩
      exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hinf_le (Real.exp_pos _).le).trans
      (sum_exp_shrunk_le_sum_exp ϕ f hlam (zero_lt_one.trans ht).le F)
  · refine upperPressureLim_le_of_exp_shrunk_le (norm_nonneg f) one_pos
      (fun t ht ε hε ↦ (Real.exp_pos _).trans_le
        (exp_neg_norm_le_rescaledSepSup X hX hK hKne hKsub ht hε f fun x hx ↦ hB₂ x hx t ε hε))
      (fun a b ha hab ↦ (hanti₂ ha hab).2) fun lam hlam ↦ ?_
    obtain ⟨ε₀, hε₀_pos, hsub⟩ := hinc lam hlam
    refine ⟨ε₀, hε₀_pos, fun ε hε t ht ↦ ?_⟩
    rw [one_mul]
    have hexp_pos : 0 < Real.exp (-lam * ‖f‖ * t) := Real.exp_pos _
    rw [← le_div_iff₀' hexp_pos, rescaledSepSup_def (B := B₂)]
    have hne_sep : {F : Finset M | IsRescaledSeparating B₂ ((1 - lam) * t) ε K F}.Nonempty :=
      ⟨∅, isRescaledSeparating_empty B₂ ((1 - lam) * t) ε K⟩
    refine csSup_le (hne_sep.image _) ?_
    rintro _ ⟨F, hF, rfl⟩
    rw [le_div_iff₀' hexp_pos]
    rw [Set.mem_ofPred_eq, isRescaledSeparating_iff] at hF
    have hF₁ : IsRescaledSeparating B₁ t ε K F := by
      rw [isRescaledSeparating_iff]
      refine ⟨hF.1, fun x hx ↦ ?_⟩
      have hxK : x ∈ K := hF.1 hx
      have hxB₁ : x ∈ B₁ x t ε := hB₁ x hxK t ε hε.1 (self_mem_rescaledBall1 hX (hKsub hxK) t hε.1)
      ext y
      constructor
      · intro hy
        have hy₂ : y ∈ B₂ x ((1 - lam) * t) ε ∩ (F : Set M) :=
          ⟨hsub ε hε t ht x (hKsub hxK) hy.1, hy.2⟩
        rwa [hF.2 x hx] at hy₂
      · rintro rfl
        exact ⟨hxB₁, Finset.mem_coe.2 hx⟩
    have hsup_ge : ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
        rescaledSepSup ϕ B₁ f t ε K := by
      rw [rescaledSepSup_def]
      exact le_csSup (bddAbove_rescaledSepSup_image X hX hK hKsub hε.1 f fun x hx ↦
        hB₁ x hx t ε hε.1) ⟨F, hF₁, rfl⟩
    exact (sum_exp_shrunk_le_sum_exp ϕ f hlam (zero_lt_one.trans ht).le F).trans hsup_ge

/-- **Lemma 5.1** (`main.tex` lines 1275–1315): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M` and `f : C(M, ℝ)`, the Type-2 and Type-3 rescaled
topological pressures coincide for both spanning and separating definitions:
`P_2^*(X, f) = P_3^*(X, f)` and `Q_2^*(X, f) = Q_3^*(X, f)`. -/
theorem lemma_5_1_top_pressure_2_eq_3
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) :
    let ϕ := vectorFieldFlow I X hX
    rescaledSpanPressure X ϕ (rescaledBall2 X ϕ) f =
      rescaledSpanPressure X ϕ (rescaledBall3 X ϕ) f ∧
    rescaledSepPressure X ϕ (rescaledBall2 X ϕ) f =
      rescaledSepPressure X ϕ (rescaledBall3 X ϕ) f := by
  dsimp only
  set ϕ := vectorFieldFlow I X hX
  have hK_eq : ∀ K : Set M, IsCompact K ∧ K.Nonempty ∧ K ⊆ (singSet X)ᶜ →
      upperPressureLim (fun t ε ↦ rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K) =
        upperPressureLim (fun t ε ↦ rescaledSpanInf ϕ (rescaledBall3 X ϕ) f t ε K) ∧
      upperPressureLim (fun t ε ↦ rescaledSepSup ϕ (rescaledBall2 X ϕ) f t ε K) =
        upperPressureLim (fun t ε ↦ rescaledSepSup ϕ (rescaledBall3 X ϕ) f t ε K) := by
    rintro K ⟨hK, hKne, hKsub⟩
    have h23 := topPressureOn_le_of_shrunk_ball_inclusion X hX hK hKne hKsub f
      (fun x _ t ε _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε)
      (fun x _ t ε _ ↦ rescaledBall1_subset_rescaledBall3 X ϕ x t ε)
      (fun x _ t _ _ h ↦ rescaledBall3_mono_eps X ϕ x t h) fun lam hlam ↦ by
        obtain ⟨ε₀, hε₀, hinc⟩ := lemma_3_1_ball_inclusion X hX hlam.1 one_pos
        exact ⟨ε₀, hε₀, fun ε hε t ht x hx ↦ (hinc x hx ε hε t ht).2⟩
    have h32 := topPressureOn_le_of_shrunk_ball_inclusion X hX hK hKne hKsub f
      (fun x _ t ε _ ↦ rescaledBall1_subset_rescaledBall3 X ϕ x t ε)
      (fun x _ t ε _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε)
      (fun x _ t _ _ h ↦ rescaledBall2_mono_eps X ϕ x t h) fun lam hlam ↦ by
        obtain ⟨ε₀, hε₀, hinc⟩ := lemma_3_1_ball_inclusion X hX hlam.1 one_pos
        exact ⟨ε₀, hε₀, fun ε hε t ht x hx ↦ (hinc x hx ε hε t ht).1⟩
    exact ⟨le_antisymm h32.1 h23.1, le_antisymm h32.2 h23.2⟩
  rw [rescaledSpanPressure_def, rescaledSpanPressure_def,
    rescaledSepPressure_def, rescaledSepPressure_def]
  constructor
  · exact le_antisymm (iSup₂_mono fun K hK ↦ (hK_eq K hK).1.le)
      (iSup₂_mono fun K hK ↦ (hK_eq K hK).1.ge)
  · exact le_antisymm (iSup₂_mono fun K hK ↦ (hK_eq K hK).2.le)
      (iSup₂_mono fun K hK ↦ (hK_eq K hK).2.ge)

/-! ### Lemmas 5.2 and 5.3: Maximal Separating Sets Are Spanning -/

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- **Lemma 5.2** (`main.tex` lines 1321–1329): With `c > 0` the uniform speed-comparison radius,
for `ε ∈ (0, c)` and `K ⊆ M \ Sing(X)`, every maximal rescaled `1-(t, ε/2, K)`-separating finset
is a rescaled `1-(t, ε, K)`-spanning finset. -/
theorem lemma_5_2_maximal_sep1_is_span1
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {c : ℝ}
    (hc : ∀ p q : M, X p ≠ 0 → dist p q < c * ‖X p‖ →
      ‖X p‖ / 2 ≤ ‖X q‖ ∧ ‖X q‖ ≤ 2 * ‖X p‖)
    {ε t : ℝ} (hε : ε ∈ Ioo (0 : ℝ) c)
    {K : Set M} (hKsub : K ⊆ (singSet X)ᶜ) {F : Finset M}
    (hmax : IsMaximalRescaledSeparating (rescaledBall1 X (vectorFieldFlow I X hX))
      t (ε / 2) K F) :
    IsRescaledSpanning (rescaledBall1 X (vectorFieldFlow I X hX)) t ε K F := by
  set ϕ := vectorFieldFlow I X hX
  have hFK : (F : Set M) ⊆ K :=
    (isRescaledSeparating_iff.1 (isMaximalRescaledSeparating_iff.1 hmax).1).1
  rw [isRescaledSpanning_iff]
  refine ⟨hFK, fun y hyK ↦ ?_⟩
  by_cases hyF : y ∈ F
  · exact mem_biUnion hyF (self_mem_rescaledBall1 hX (hKsub hyK) t hε.1)
  · obtain ⟨x, hxF, hyx | hxy⟩ := exists_mem_ball_or_symm_of_maximal hmax
      (fun z hz ↦ self_mem_rescaledBall1 hX (hKsub hz) t (half_pos hε.1)) hyK hyF
    · exact mem_biUnion hxF (rescaledBall1_mono_eps X ϕ x t (by linarith [hε.1]) hyx)
    · refine mem_biUnion hxF (mem_rescaledBall1_iff.2 fun s hs ↦ ?_)
      have hd := (mem_rescaledBall1_iff.1 hxy) s hs
      have hy_reg := vectorFieldFlow_mem_compl_singSet hX (hKsub hyK) s
      have hXy_pos : 0 < ‖X (ϕ s y)‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hy_reg)
      have hltc : dist (ϕ s y) (ϕ s x) < c * ‖X (ϕ s y)‖ :=
        hd.trans (mul_lt_mul_of_pos_right (by linarith [hε.1, hε.2]) hXy_pos)
      have hratio := (hc (ϕ s y) (ϕ s x) (mem_compl_singSet_iff.1 hy_reg) hltc).1
      rw [dist_comm]
      calc dist (ϕ s y) (ϕ s x) < (ε / 2) * ‖X (ϕ s y)‖ := hd
        _ ≤ (ε / 2) * (2 * ‖X (ϕ s x)‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (half_pos hε.1).le
        _ = ε * ‖X (ϕ s x)‖ := by ring

/-- **Lemma 5.3** (`main.tex` lines 1331–1349): For any `lam ∈ (0, 1)` and `b > 0`, there exists
`ε₀ > 0` such that for any `ε ∈ (0, ε₀)`, `t > b`, `K ⊆ M \ Sing(X)`, and finite maximal
`2-(t, ε/2, K)`-separating set `F`, `F` is a `2-((1 - lam) * t, ε, K)`-spanning set. -/
theorem lemma_5_3_maximal_sep2_is_span2
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {lam b : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hb : 0 < b) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t > b, ∀ K ⊆ (singSet X)ᶜ, ∀ F : Finset M,
      IsMaximalRescaledSeparating (rescaledBall2 X (vectorFieldFlow I X hX)) t (ε / 2) K F →
      IsRescaledSpanning (rescaledBall2 X (vectorFieldFlow I X hX)) ((1 - lam) * t) ε K F := by
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨c, hc_pos, hc⟩ := Dynamics.exists_vectorField_norm_ratio_radius X hX
  obtain ⟨ε₁, hε₁_pos, hctrl⟩ := lemma_2_3_control_of_reparametrization_left X hX hlam.1 hb
  refine ⟨min ε₁ c, lt_min hε₁_pos hc_pos, fun ε hε t ht K hKsub F hmax ↦ ?_⟩
  have hε_le1 : ε / 2 ≤ ε₁ := by linarith [hε.1, hε.2.trans_le (min_le_left _ _)]
  have hε_ltc : ε / 2 < c := by linarith [hε.1, hε.2.trans_le (min_le_right _ _)]
  have ht0 : 0 ≤ t := hb.le.trans ht.le
  have hFK : (F : Set M) ⊆ K :=
    (isRescaledSeparating_iff.1 (isMaximalRescaledSeparating_iff.1 hmax).1).1
  rw [isRescaledSpanning_iff]
  refine ⟨hFK, fun y hyK ↦ ?_⟩
  by_cases hyF : y ∈ F
  · exact mem_biUnion hyF (self_mem_rescaledBall2 hX (hKsub hyK) _ hε.1)
  · obtain ⟨x, hxF, hyx | hxy⟩ := exists_mem_ball_or_symm_of_maximal hmax
      (fun z hz ↦ self_mem_rescaledBall2 hX (hKsub hz) t (half_pos hε.1)) hyK hyF
    · have hle_time : (1 - lam) * t ≤ t := by nlinarith [hlam.1, ht0]
      exact mem_biUnion hxF (rescaledBall2_anti_time X ϕ x hle_time ε
        (rescaledBall2_mono_eps X ϕ x t (by linarith [hε.1]) hyx))
    · obtain ⟨α, hα, hαd⟩ := mem_rescaledBall2_iff.1 hxy
      have hαd_ε₁ : ∀ s ∈ Icc 0 t, dist (ϕ (α s) y) (ϕ s x) ≤ ε₁ * ‖X (ϕ (α s) y)‖ := fun s hs ↦
        (hαd s hs).le.trans (mul_le_mul_of_nonneg_right hε_le1 (norm_nonneg _))
      have hαt := (hctrl y (hKsub hyK) x t ht.le α hα hαd_ε₁).1 t ⟨ht.le, le_rfl⟩
      have hle_αt : (1 - lam) * t ≤ α t := by linarith [(abs_le.1 hαt).1]
      obtain ⟨β, hβ, hβ_mem, -⟩ := hα.exists_inv ht0
      have hsub : Icc 0 ((1 - lam) * t) ⊆ Icc 0 (α t) := Icc_subset_Icc_right hle_αt
      refine mem_biUnion hxF (mem_rescaledBall2_iff.2 ⟨β, hβ.mono hsub, fun u hu ↦ ?_⟩)
      obtain ⟨hβu_mem, hαβu⟩ := hβ_mem u (hsub hu)
      have hd := hαd (β u) hβu_mem
      rw [hαβu] at hd
      have hy_reg := vectorFieldFlow_mem_compl_singSet hX (hKsub hyK) u
      have hXy_pos : 0 < ‖X (ϕ u y)‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hy_reg)
      have hltc : dist (ϕ u y) (ϕ (β u) x) < c * ‖X (ϕ u y)‖ :=
        hd.trans (mul_lt_mul_of_pos_right hε_ltc hXy_pos)
      have hratio := (hc (ϕ u y) (ϕ (β u) x) (mem_compl_singSet_iff.1 hy_reg) hltc).1
      rw [dist_comm]
      calc dist (ϕ u y) (ϕ (β u) x) < (ε / 2) * ‖X (ϕ u y)‖ := hd
        _ ≤ (ε / 2) * (2 * ‖X (ϕ (β u) x)‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (half_pos hε.1).le
        _ = ε * ‖X (ϕ (β u) x)‖ := by ring

/-! ### Lemma 5.4: Ordering Inequalities Among `P_1^*, P_2^*, Q_1^*, Q_2^*` -/

/-- **Lemma 5.4** (`main.tex` lines 1351–1383): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M` and `f : C(M, ℝ)`, we have
`P_2^*(X, f) ≤ P_1^*(X, f) ≤ Q_1^*(X, f)` and `P_2^*(X, f) ≤ Q_2^*(X, f) ≤ Q_1^*(X, f)`. -/
theorem lemma_5_4_top_pressure_inequalities
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) :
    let ϕ := vectorFieldFlow I X hX
    rescaledSpanPressure X ϕ (rescaledBall2 X ϕ) f ≤
      rescaledSpanPressure X ϕ (rescaledBall1 X ϕ) f ∧
    rescaledSpanPressure X ϕ (rescaledBall1 X ϕ) f ≤
      rescaledSepPressure X ϕ (rescaledBall1 X ϕ) f ∧
    rescaledSpanPressure X ϕ (rescaledBall2 X ϕ) f ≤
      rescaledSepPressure X ϕ (rescaledBall2 X ϕ) f ∧
    rescaledSepPressure X ϕ (rescaledBall2 X ϕ) f ≤
      rescaledSepPressure X ϕ (rescaledBall1 X ϕ) f := by
  dsimp only
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨c, hc_pos, hc⟩ := Dynamics.exists_vectorField_norm_ratio_radius X hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rescaledSpanPressure_def, rescaledSpanPressure_def]
    refine iSup₂_mono fun K hK ↦ ?_
    rcases hK with ⟨hKcomp, hKne, hKsub⟩
    rw [upperPressureLim_def, upperPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [upperPressureAt_def, upperPressureAt_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hne1 : {F : Finset M | IsRescaledSpanning (rescaledBall1 X ϕ) t ε K F}.Nonempty :=
      exists_isRescaledSpanning_ball1 hX hKcomp hKsub t hε
    have hne2 : {F : Finset M | IsRescaledSpanning (rescaledBall2 X ϕ) t ε K F}.Nonempty := by
      obtain ⟨F, hF⟩ := hne1
      rw [Set.mem_ofPred_eq, isRescaledSpanning_iff] at hF
      exact ⟨F, isRescaledSpanning_iff.2 ⟨hF.1, hF.2.trans (iUnion₂_mono fun x _ ↦
        rescaledBall1_subset_rescaledBall2 X ϕ x t ε)⟩⟩
    have hpos2 : 0 < rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSpanInf ϕ _ f hKne ht.le hne2)
    have hle := rescaledSpanInf_le_of_ball_subset ϕ f hne1
      fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos2 hle) (by positivity)
  · rw [rescaledSpanPressure_def, rescaledSepPressure_def]
    refine iSup₂_mono fun K hK ↦ ?_
    rcases hK with ⟨hKcomp, hKne, hKsub⟩
    have hanti1 := (topPressureAt_anti_eps_of_mono X hX hKcomp hKne hKsub f
      (fun _ _ _ _ _ ↦ Set.Subset.rfl) (fun x _ t _ _ h ↦ rescaledBall1_mono_eps X ϕ x t h))
    rw [upperPressureLim_def,
      iSup_Ioi_eq_iSup_Ioc_of_antitone (half_pos hc_pos) fun a b ha hab ↦ (hanti1 ha hab).1]
    refine iSup₂_le fun ε hε ↦ ?_
    have hε_ltc : ε < c := hε.2.trans_lt (half_lt_self hc_pos)
    have hle_at : upperPressureAt (fun t ε' ↦ rescaledSpanInf ϕ (rescaledBall1 X ϕ) f t ε' K) ε ≤
        upperPressureAt (fun t ε' ↦ rescaledSepSup ϕ (rescaledBall1 X ϕ) f t ε' K) (ε / 2) := by
      rw [upperPressureAt_def, upperPressureAt_def]
      refine Filter.limsup_le_limsup ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      obtain ⟨F, -, hFmax⟩ := exists_maximal_rescaledSeparating_superset X hX hKcomp hKsub
        (half_pos hε.1) (fun _ _ ↦ Set.Subset.rfl)
        (isRescaledSeparating_empty (rescaledBall1 X ϕ) t (ε / 2) K)
      have hFspan := lemma_5_2_maximal_sep1_is_span1 X hX hc ⟨hε.1, hε_ltc⟩ hKsub hFmax
      have hne_span : {G : Finset M | IsRescaledSpanning (rescaledBall1 X ϕ) t ε K G}.Nonempty :=
        ⟨F, hFspan⟩
      have hpos : 0 < rescaledSpanInf ϕ (rescaledBall1 X ϕ) f t ε K :=
        (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSpanInf ϕ _ f hKne ht.le hne_span)
      have hinf_le : rescaledSpanInf ϕ (rescaledBall1 X ϕ) f t ε K ≤
          ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
        rw [rescaledSpanInf_def]
        refine csInf_le ⟨0, ?_⟩ ⟨F, hFspan, rfl⟩
        rintro _ ⟨H, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hsup_ge : ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
          rescaledSepSup ϕ (rescaledBall1 X ϕ) f t (ε / 2) K := by
        rw [rescaledSepSup_def]
        exact le_csSup (bddAbove_rescaledSepSup_image X hX hKcomp hKsub (half_pos hε.1) f
          fun _ _ ↦ Set.Subset.rfl) ⟨F, (isMaximalRescaledSeparating_iff.1 hFmax).1, rfl⟩
      exact_mod_cast mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos (hinf_le.trans hsup_ge)) (by positivity)
    rw [upperPressureLim_def]
    exact hle_at.trans (le_biSup
      (fun ε' ↦ upperPressureAt (fun t ε'' ↦ rescaledSepSup ϕ (rescaledBall1 X ϕ) f t ε'' K) ε')
      (show ε / 2 ∈ Ioi (0 : ℝ) from half_pos hε.1))
  · rw [rescaledSpanPressure_def, rescaledSepPressure_def]
    refine iSup₂_mono fun K hK ↦ ?_
    rcases hK with ⟨hKcomp, hKne, hKsub⟩
    have hanti2 := topPressureAt_anti_eps_of_mono X hX hKcomp hKne hKsub f
      (fun x _ t ε _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε)
      (fun x _ t _ _ h ↦ rescaledBall2_mono_eps X ϕ x t h)
    refine upperPressureLim_le_of_exp_shrunk_le (norm_nonneg f) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun t ht ε hε ↦ ?_) (fun a b ha hab ↦ (hanti2 ha hab).1) fun lam hlam ↦ ?_
    · obtain ⟨F, hF⟩ := exists_isRescaledSpanning_ball1 hX hKcomp hKsub t hε
      rw [isRescaledSpanning_iff] at hF
      have hF₂ : {G : Finset M | IsRescaledSpanning (rescaledBall2 X ϕ) t ε K G}.Nonempty :=
        ⟨F, isRescaledSpanning_iff.2
          ⟨hF.1, hF.2.trans (iUnion₂_mono fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε)⟩⟩
      exact (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSpanInf ϕ _ f hKne ht hF₂)
    · obtain ⟨ε₀, hε₀_pos, hlem⟩ := lemma_5_3_maximal_sep2_is_span2 X hX hlam one_pos
      refine ⟨ε₀ / 2, half_pos hε₀_pos, fun ε hε t ht ↦ ?_⟩
      have hε_mem : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans_lt (half_lt_self hε₀_pos)⟩
      obtain ⟨F, -, hFmax⟩ := exists_maximal_rescaledSeparating_superset X hX hKcomp hKsub
        (half_pos hε.1) (fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t (ε / 2))
        (isRescaledSeparating_empty (rescaledBall2 X ϕ) t (ε / 2) K)
      have hFspan := hlem ε hε_mem t ht K hKsub F hFmax
      have hinf_le : rescaledSpanInf ϕ (rescaledBall2 X ϕ) f ((1 - lam) * t) ε K ≤
          ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((1 - lam) * t), f (ϕ s x)) := by
        rw [rescaledSpanInf_def]
        refine csInf_le ⟨0, ?_⟩ ⟨F, hFspan, rfl⟩
        rintro _ ⟨H, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      have hsup_ge : ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
          rescaledSepSup ϕ (rescaledBall2 X ϕ) f t ((1 / 2) * ε) K := by
        rw [show (1 / 2 : ℝ) * ε = ε / 2 by ring, rescaledSepSup_def]
        exact le_csSup (bddAbove_rescaledSepSup_image X hX hKcomp hKsub (half_pos hε.1) f
          fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t (ε / 2))
          ⟨F, (isMaximalRescaledSeparating_iff.1 hFmax).1, rfl⟩
      exact ((mul_le_mul_of_nonneg_left hinf_le (Real.exp_pos _).le).trans
        (sum_exp_shrunk_le_sum_exp ϕ f hlam (zero_lt_one.trans ht).le F)).trans hsup_ge
  · rw [rescaledSepPressure_def, rescaledSepPressure_def]
    refine iSup₂_mono fun K hK ↦ ?_
    rcases hK with ⟨hKcomp, hKne, hKsub⟩
    rw [upperPressureLim_def, upperPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [upperPressureAt_def, upperPressureAt_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos2 : 0 < rescaledSepSup ϕ (rescaledBall2 X ϕ) f t ε K :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSepSup X hX hKcomp hKne hKsub ht.le hε f
        fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε)
    have hle := rescaledSepSup_le_of_ball_subset X hX hKcomp hKsub hε f
      (fun _ _ ↦ Set.Subset.rfl) (fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε)
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos2 hle) (by positivity)

/-! ### Section 5 Claim and Lemma 5.5 (`Q_1^* ≤ P_2^*`) -/

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- **Section 5 Claim** (`main.tex` lines 1408–1434): If `0 < 16 * a < c`, `F` is a rescaled
`1-(t, 64 * a, K)`-separating finset, and `y ∈ M \ Sing(X)`, then `B_1^*(y, t, 16 * a, X)`
contains at most one point of `F`. -/
theorem section_5_claim_sep1_at_most_one
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {c : ℝ}
    (hc : ∀ p q : M, X p ≠ 0 → dist p q < c * ‖X p‖ →
      ‖X p‖ / 2 ≤ ‖X q‖ ∧ ‖X q‖ ≤ 2 * ‖X p‖)
    {a t : ℝ} (ha : 0 < a) (hac : 16 * a < c)
    {K : Set M} {F : Finset M}
    (hF : IsRescaledSeparating (rescaledBall1 X (vectorFieldFlow I X hX)) t (64 * a) K F)
    {y : M} (hy : y ∈ (singSet X)ᶜ) :
    ∀ p ∈ F, ∀ q ∈ F,
      p ∈ rescaledBall1 X (vectorFieldFlow I X hX) y t (16 * a) →
      q ∈ rescaledBall1 X (vectorFieldFlow I X hX) y t (16 * a) →
      p = q := by
  set ϕ := vectorFieldFlow I X hX
  rw [isRescaledSeparating_iff] at hF
  intro p hpF q hqF hpB hqB
  have hqp : q ∈ rescaledBall1 X ϕ p t (64 * a) := by
    rw [mem_rescaledBall1_iff] at hpB hqB ⊢
    intro s hs
    have hdp := hpB s hs
    have hdq := hqB s hs
    have hy_reg := vectorFieldFlow_mem_compl_singSet hX hy s
    have hXy_pos : 0 < ‖X (ϕ s y)‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hy_reg)
    have hltc : dist (ϕ s y) (ϕ s p) < c * ‖X (ϕ s y)‖ :=
      hdp.trans (mul_lt_mul_of_pos_right hac hXy_pos)
    have hratio := (hc (ϕ s y) (ϕ s p) (mem_compl_singSet_iff.1 hy_reg) hltc).1
    have htri : dist (ϕ s p) (ϕ s q) ≤ dist (ϕ s y) (ϕ s p) + dist (ϕ s y) (ϕ s q) := by
      rw [dist_comm (ϕ s y) (ϕ s p)]
      exact dist_triangle _ _ _
    have hle_p : 32 * a * ‖X (ϕ s y)‖ ≤ 64 * a * ‖X (ϕ s p)‖ := by nlinarith
    linarith
  have hqin : q ∈ rescaledBall1 X ϕ p t (64 * a) ∩ (F : Set M) := ⟨hqp, Finset.mem_coe.2 hqF⟩
  rw [hF.2 p hpF] at hqin
  exact (Set.mem_singleton_iff.1 hqin).symm

/-- **Lemma 5.5** (`main.tex` lines 1385–1490): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M` and `f : C(M, ℝ)`, we have
`Q_1^*(X, f) ≤ P_2^*(X, f)`. -/
theorem lemma_5_5_Q1_le_P2
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) :
    let ϕ := vectorFieldFlow I X hX
    rescaledSepPressure X ϕ (rescaledBall1 X ϕ) f ≤
      rescaledSpanPressure X ϕ (rescaledBall2 X ϕ) f := by
  classical
  dsimp only
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨c, hc_pos, hc⟩ := Dynamics.exists_vectorField_norm_ratio_radius X hX
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_norm_vectorField hX).continuousOn
  set M_X : ℝ := max M₀ 0
  have hMX_nonneg : 0 ≤ M_X := le_max_right _ _
  have hMX : ∀ z : M, ‖X z‖ ≤ M_X := fun z ↦ by
    have h := hM₀ z (mem_univ z)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  rw [rescaledSepPressure_def, rescaledSpanPressure_def]
  refine iSup₂_mono fun K hK ↦ ?_
  rcases hK with ⟨hKcomp, hKne, hKsub⟩
  have hanti1 := topPressureAt_anti_eps_of_mono X hX hKcomp hKne hKsub f
    (fun _ _ _ _ _ ↦ Set.Subset.rfl) (fun x _ t _ _ h ↦ rescaledBall1_mono_eps X ϕ x t h)
  have hstep : ∀ σ > 0, ∀ τ > 0,
      upperPressureLim (fun t ε ↦ rescaledSepSup ϕ (rescaledBall1 X ϕ) f t ε K) ≤
        upperPressureLim (fun t ε ↦ rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K) +
          ((2 * σ + Real.log 3 / τ : ℝ) : EReal) := by
    intro σ hσ τ hτ
    obtain ⟨δ_f, hδf_pos, hδf⟩ :=
      Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous f.continuous)
        σ hσ
    obtain ⟨ε₂, hε₂_pos, Tbv, -, hbv⟩ := prop_2_1_uniform_bound_ball2 X hX f hσ
    set a_f : ℝ := δ_f / (16 * (M_X + 1))
    have haf_pos : 0 < a_f := div_pos hδf_pos (by positivity)
    set a_max : ℝ := min (c / 32) a_f
    have hamax_pos : 0 < a_max := lt_min (by positivity) haf_pos
    have h_for_r : ∀ r ∈ Ioc (0 : ℝ) (64 * a_max),
        upperPressureAt (fun t ε ↦ rescaledSepSup ϕ (rescaledBall1 X ϕ) f t ε K) r ≤
          upperPressureLim (fun t ε ↦ rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K) +
            ((2 * σ + Real.log 3 / τ : ℝ) : EReal) := by
      intro r hr
      set a : ℝ := r / 64 with ha_def
      have h64a : 64 * a = r := by rw [ha_def]; ring
      have ha_pos : 0 < a := by rw [ha_def]; linarith [hr.1]
      have ha_le : a ≤ a_max := by rw [ha_def]; linarith [hr.2]
      have h16a_ltc : 16 * a < c := by
        have h1 : a ≤ c / 32 := ha_le.trans (min_le_left _ _)
        linarith
      have ha_mem : a ∈ Ioo (0 : ℝ) c := ⟨ha_pos, by linarith⟩
      have h16a_dist : ∀ z : M, 16 * a * ‖X z‖ < δ_f := fun z ↦ by
        have h1 : a ≤ a_f := ha_le.trans (min_le_right _ _)
        have h2 : 16 * a * ‖X z‖ ≤ 16 * a_f * M_X :=
          mul_le_mul (by linarith) (hMX z) (norm_nonneg _) (by positivity)
        have h3 : 16 * a_f * M_X < δ_f := by
          simp only [a_f]
          have hden : 0 < M_X + 1 := by linarith
          rw [show 16 * (δ_f / (16 * (M_X + 1))) * M_X = δ_f * M_X / (M_X + 1) by
            field_simp [hden.ne'], div_lt_iff₀ hden]
          nlinarith
        linarith
      obtain ⟨ε₁, hε₁_pos, hcov⟩ := lemma_3_3_rescaled_covering X hX hc ha_mem hτ
      set ε : ℝ := min ε₁ ε₂
      have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
      have hZN_ineq : ∀ t > max Tbv τ,
          rescaledSepSup ϕ (rescaledBall1 X ϕ) f t r K ≤
            Real.exp (2 * σ * t) * (3 : ℝ) ^ (t / τ) *
              rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K := by
        intro t ht
        have htT : Tbv < t := (le_max_left _ _).trans_lt ht
        have htτ : τ < t := (le_max_right _ _).trans_lt ht
        have ht0 : 0 < t := hτ.trans htτ
        have hcoeff_pos : 0 < Real.exp (2 * σ * t) * (3 : ℝ) ^ (t / τ) :=
          mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
        obtain ⟨F₀, hF₀⟩ := exists_isRescaledSpanning_ball1 hX hKcomp hKsub t hε_pos
        rw [isRescaledSpanning_iff] at hF₀
        have hne_span : {F : Finset M | IsRescaledSpanning (rescaledBall2 X ϕ) t ε K F}.Nonempty :=
          ⟨F₀, isRescaledSpanning_iff.2 ⟨hF₀.1, hF₀.2.trans (iUnion₂_mono fun x _ ↦
            rescaledBall1_subset_rescaledBall2 X ϕ x t ε)⟩⟩
        rw [← div_le_iff₀' hcoeff_pos, rescaledSpanInf_def (B := rescaledBall2 X ϕ)]
        refine le_csInf (hne_span.image _) ?_
        rintro _ ⟨F, hF, rfl⟩
        rw [Set.mem_ofPred_eq, isRescaledSpanning_iff] at hF
        rw [div_le_iff₀' hcoeff_pos, rescaledSepSup_def (B := rescaledBall1 X ϕ)]
        have hne_sep :
            {E' : Finset M | IsRescaledSeparating (rescaledBall1 X ϕ) t r K E'}.Nonempty :=
          ⟨∅, isRescaledSeparating_empty (rescaledBall1 X ϕ) t r K⟩
        refine csSup_le (hne_sep.image _) ?_
        rintro _ ⟨Esep, hEsep, rfl⟩
        have hEsep64 : IsRescaledSeparating (rescaledBall1 X ϕ) t (64 * a) K Esep := by
          rwa [h64a]
        have hEsep_set := isRescaledSeparating_iff.1 hEsep
        have hFx : ∀ x : M, ∃ Fx : Finset M, x ∈ (singSet X)ᶜ →
            (∀ y ∈ Fx, y ∈ rescaledBall2 X ϕ x t ε ∧ y ∈ (singSet X)ᶜ) ∧
            Fx.card ≤ 3 ^ Nat.floor (t / τ) ∧
            rescaledBall2 X ϕ x t ε ⊆ ⋃ y ∈ Fx, rescaledBall1 X ϕ y t (16 * a) := fun x ↦ by
          by_cases hx : x ∈ (singSet X)ᶜ
          · obtain ⟨Fx, h1, h2, h3⟩ := hcov ε ⟨hε_pos, min_le_left _ _⟩ t htτ x hx
            exact ⟨Fx, fun _ ↦ ⟨h1, h2, h3⟩⟩
          · exact ⟨∅, fun h ↦ False.elim (hx h)⟩
        choose Fx hFx_spec using hFx
        let Ex : M → Finset M := fun x ↦
          Esep.filter (fun q ↦ ∃ y ∈ Fx x, q ∈ rescaledBall1 X ϕ y t (16 * a))
        have hE_sub : Esep ⊆ F.biUnion Ex := by
          intro q hqE
          rcases mem_iUnion₂.1 (hF.2 (hEsep_set.1 hqE)) with ⟨x, hxF, hqx⟩
          have hxreg : x ∈ (singSet X)ᶜ := hKsub (hF.1 hxF)
          rcases mem_iUnion₂.1 ((hFx_spec x hxreg).2.2 hqx) with ⟨y, hyFx, hqy⟩
          exact Finset.mem_biUnion.2 ⟨x, hxF, Finset.mem_filter.2 ⟨hqE, ⟨y, hyFx, hqy⟩⟩⟩
        have hEx_card : ∀ x ∈ F, (Ex x).card ≤ 3 ^ Nat.floor (t / τ) := by
          intro x hxF
          have hxreg : x ∈ (singSet X)ᶜ := hKsub (hF.1 hxF)
          have hpick : ∀ q : M, ∃ y : M, q ∈ Ex x →
              y ∈ Fx x ∧ q ∈ rescaledBall1 X ϕ y t (16 * a) := fun q ↦ by
            by_cases hq : q ∈ Ex x
            · rcases (Finset.mem_filter.1 hq).2 with ⟨y, hyFx, hqy⟩
              exact ⟨y, fun _ ↦ ⟨hyFx, hqy⟩⟩
            · exact ⟨x, fun h ↦ False.elim (hq h)⟩
          choose pickY hpickY using hpick
          have hinj : Set.InjOn pickY (Ex x : Set M) := by
            intro p hp q hq hpq_eq
            have hp_spec := hpickY p (Finset.mem_coe.1 hp)
            have hq_spec := hpickY q (Finset.mem_coe.1 hq)
            rw [← hpq_eq] at hq_spec
            have hy_reg := ((hFx_spec x hxreg).1 (pickY p) hp_spec.1).2
            exact section_5_claim_sep1_at_most_one X hX hc ha_pos h16a_ltc hEsep64 hy_reg
              p (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
              q (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1 hp_spec.2 hq_spec.2
          exact (Finset.card_le_card_of_injOn pickY
            (fun q hq ↦ (hpickY q (Finset.mem_coe.1 hq)).1) hinj).trans (hFx_spec x hxreg).2.1
        have h3_le : ((3 ^ Nat.floor (t / τ) : ℕ) : ℝ) ≤ (3 : ℝ) ^ (t / τ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (Nat.floor_le (div_nonneg ht0.le hτ.le))
        calc ∑ q ∈ Esep, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s q))
            ≤ ∑ q ∈ F.biUnion Ex, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s q)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ ↦ (Real.exp_pos _).le
          _ ≤ ∑ x ∈ F, ∑ q ∈ Ex x, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s q)) :=
              sum_biUnion_le_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
          _ ≤ ∑ x ∈ F, ∑ _q ∈ Ex x,
                Real.exp (2 * σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
              refine Finset.sum_le_sum fun x hxF ↦ Finset.sum_le_sum fun q hqEx ↦ ?_
              have hxreg : x ∈ (singSet X)ᶜ := hKsub (hF.1 hxF)
              rcases (Finset.mem_filter.1 hqEx).2 with ⟨y, hyFx, hqy⟩
              rw [mem_rescaledBall1_iff] at hqy
              have hqy_int : |∫ s in (0 : ℝ)..t, (f (ϕ s q) - f (ϕ s y))| ≤ σ * t := by
                have hpt : ∀ s ∈ uIoc (0 : ℝ) t, ‖f (ϕ s q) - f (ϕ s y)‖ ≤ σ := fun s hs ↦ by
                  rw [uIoc_of_le ht0.le] at hs
                  have hd : dist (ϕ s q) (ϕ s y) < δ_f := by
                    rw [dist_comm]
                    exact (hqy s ⟨hs.1.le, hs.2⟩).trans (h16a_dist (ϕ s y))
                  simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδf hd).le
                simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos ht0] using
                  intervalIntegral.norm_integral_le_of_norm_le_const hpt
              rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f q 0 t)
                (intervalIntegrable_comp_flow ϕ f y 0 t)] at hqy_int
              have hyx_div := hbv ε ⟨hε_pos, min_le_right _ _⟩ t htT x hxreg
                y ((hFx_spec x hxreg).1 y hyFx).1 x (self_mem_rescaledBall2 hX hxreg t hε_pos)
              have hyx_int : |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s x))| < σ * t :=
                (div_lt_iff₀ ht0).1 hyx_div
              rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
                (intervalIntegrable_comp_flow ϕ f x 0 t)] at hyx_int
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2
                (by linarith [(abs_le.1 hqy_int).2, (abs_lt.1 hyx_int).2])
          _ = ∑ x ∈ F, ((Ex x).card : ℝ) *
                (Real.exp (2 * σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ F, (3 : ℝ) ^ (t / τ) *
                (Real.exp (2 * σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) :=
              Finset.sum_le_sum fun x hxF ↦ mul_le_mul_of_nonneg_right
                ((Nat.cast_le.2 (hEx_card x hxF)).trans h3_le) (by positivity)
          _ = Real.exp (2 * σ * t) * (3 : ℝ) ^ (t / τ) *
                ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlog_ev : ∀ᶠ t : ℝ in atTop,
          (((1 / t) * Real.log (rescaledSepSup ϕ (rescaledBall1 X ϕ) f t r K) : ℝ) : EReal) ≤
            (((1 / t) * Real.log (rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K) : ℝ) : EReal) +
              ((2 * σ + Real.log 3 / τ : ℝ) : EReal) := by
        filter_upwards [eventually_gt_atTop (max Tbv τ)] with t ht
        have ht0 : 0 < t := hτ.trans ((le_max_right _ _).trans_lt ht)
        have hpos1 : 0 < rescaledSepSup ϕ (rescaledBall1 X ϕ) f t r K :=
          (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSepSup X hX hKcomp hKne hKsub ht0.le
            hr.1 f fun _ _ ↦ Set.Subset.rfl)
        obtain ⟨F₀, hF₀⟩ := exists_isRescaledSpanning_ball1 hX hKcomp hKsub t hε_pos
        rw [isRescaledSpanning_iff] at hF₀
        have hne₂ : {F : Finset M | IsRescaledSpanning (rescaledBall2 X ϕ) t ε K F}.Nonempty :=
          ⟨F₀, isRescaledSpanning_iff.2 ⟨hF₀.1, hF₀.2.trans (iUnion₂_mono fun x _ ↦
            rescaledBall1_subset_rescaledBall2 X ϕ x t ε)⟩⟩
        have hpos2 : 0 < rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K :=
          (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledSpanInf ϕ _ f hKne ht0.le hne₂)
        have h1 := Real.log_le_log hpos1 (hZN_ineq t ht)
        rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)).ne'
              hpos2.ne',
            Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
            Real.log_exp, Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 ht0.le)
        have halg : (1 / t) * (2 * σ * t + (t / τ) * Real.log 3 +
              Real.log (rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K)) =
            (1 / t) * Real.log (rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε K) +
              (2 * σ + Real.log 3 / τ) := by
          field_simp [ht0.ne', hτ.ne']
          ring
        rw [halg] at h2
        rw [← EReal.coe_add]
        exact EReal.coe_le_coe_iff.2 h2
      have hls := Filter.limsup_le_limsup hlog_ev
      rw [ereal_limsup_add_const] at hls
      rw [upperPressureAt_def, upperPressureLim_def]
      refine hls.trans (add_le_add ?_ le_rfl)
      let N2 : ℝ → ℝ → ℝ := fun t ε' ↦ rescaledSpanInf ϕ (rescaledBall2 X ϕ) f t ε' K
      rw [← upperPressureAt_def N2 ε]
      exact le_biSup (fun ε' ↦ upperPressureAt N2 ε') (show ε ∈ Ioi (0 : ℝ) from hε_pos)
    rw [upperPressureLim_def, iSup_Ioi_eq_iSup_Ioc_of_antitone (by positivity : 0 < 64 * a_max)
      fun a b ha hab ↦ (hanti1 ha hab).2]
    exact iSup₂_le fun r hr ↦ h_for_r r hr
  refine ereal_le_of_forall_pos_add fun e he ↦ ?_
  set τ : ℝ := max 1 (2 * Real.log 3 / e)
  have hτ : 0 < τ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsum : 2 * (e / 4) + Real.log 3 / τ ≤ e := by
    have h1 : Real.log 3 / τ ≤ e / 2 := by
      rw [div_le_iff₀ hτ]
      have h2 : 2 * Real.log 3 ≤ τ * e := (div_le_iff₀ he).1 (le_max_right _ _)
      linarith
    linarith
  exact (hstep (e / 4) (by linarith) τ hτ).trans (by gcongr)

/-! ### Theorem 1.3: Coincidence of All Six Rescaled Topological Pressures -/

/-- **Theorem 1.3** (`main.tex` lines 220–225, 1492): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M` and `f : C(M, ℝ)`, all six rescaled topological
pressures coincide: `P_1^*(X, f) = P_2^*(X, f) = P_3^*(X, f) = Q_1^*(X, f) = Q_2^*(X, f) =
Q_3^*(X, f)`. -/
theorem theorem_1_3_rescaled_top_pressure_eq
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) :
    let ϕ := vectorFieldFlow I X hX
    rescaledSpanPressure X ϕ (rescaledBall1 X ϕ) f =
      rescaledSpanPressure X ϕ (rescaledBall2 X ϕ) f ∧
    rescaledSpanPressure X ϕ (rescaledBall2 X ϕ) f =
      rescaledSpanPressure X ϕ (rescaledBall3 X ϕ) f ∧
    rescaledSpanPressure X ϕ (rescaledBall3 X ϕ) f =
      rescaledSepPressure X ϕ (rescaledBall1 X ϕ) f ∧
    rescaledSepPressure X ϕ (rescaledBall1 X ϕ) f =
      rescaledSepPressure X ϕ (rescaledBall2 X ϕ) f ∧
    rescaledSepPressure X ϕ (rescaledBall2 X ϕ) f =
      rescaledSepPressure X ϕ (rescaledBall3 X ϕ) f := by
  obtain ⟨hP23, hQ23⟩ := lemma_5_1_top_pressure_2_eq_3 X hX f
  obtain ⟨hP2P1, hP1Q1, hP2Q2, hQ2Q1⟩ := lemma_5_4_top_pressure_inequalities X hX f
  have hQ1P2 := lemma_5_5_Q1_le_P2 X hX f
  exact ⟨le_antisymm (hP1Q1.trans hQ1P2) hP2P1, hP23,
    hP23.symm.trans (le_antisymm (hP2P1.trans hP1Q1) hQ1P2),
    le_antisymm (hQ1P2.trans hP2Q2) hQ2Q1, hQ23⟩

/-! ### Lemma 5.6 and Theorem 1.4: Partial Variational Principle -/

omit [IsRiemannianManifold I M] in
/-- **Unnumbered Lemma after Theorem 1.3** (`main.tex` lines 1494–1513): For every Borel
probability measure `μ` with `μ (singSet X) = 0` and every `f : C(M, ℝ)`,
`P_μ^*(X, f) ≤ P^*(X, f)`. -/
theorem lemma_5_6_metric_pressure_le_top_pressure [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    (f : C(M, ℝ)) :
    rescaledMetricPressure X (vectorFieldFlow I X hX) μ f ≤
      rescaledTopPressure X (vectorFieldFlow I X hX) f := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  rw [rescaledMetricPressure_def, rescaledTopPressure_def, rescaledSpanPressure_def]
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨K, hKcomp, hKsub, hKgt⟩ := exists_compact_compl_singSet_measure_gt hX hμsing hδ.1
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.2 fun hemp ↦ by
    rw [hemp, measure_empty] at hKgt
    exact not_lt_of_ge bot_le hKgt
  have hle_K :
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) ≤
        upperPressureLim (fun t ε ↦ rescaledSpanInf ϕ (rescaledBall1 X ϕ) f t ε K) := by
    rw [upperPressureLim_def, upperPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [upperPressureAt_def, upperPressureAt_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledMetricSumInf ht.le
        (rescaledCoverFamily_ball1_nonempty hX hμsing hδ.1 t hε) f)
    have hsum_le : rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f ≤
        rescaledSpanInf ϕ (rescaledBall1 X ϕ) f t ε K := by
      rw [rescaledMetricSumInf_def, rescaledSpanInf_def]
      obtain ⟨F₀, hF₀⟩ := exists_isRescaledSpanning_ball1 hX hKcomp hKsub t hε
      have hne_span : {F : Finset M | IsRescaledSpanning (rescaledBall1 X ϕ) t ε K F}.Nonempty :=
        ⟨F₀, hF₀⟩
      refine csInf_le_csInf ⟨0, ?_⟩ (hne_span.image _) (Set.image_mono fun F hF ↦ ?_)
      · rintro _ ⟨H, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      · rw [Set.mem_ofPred_eq, isRescaledSpanning_iff] at hF
        rw [mem_rescaledCoverFamily_iff]
        exact ⟨hF.1.trans hKsub, hKgt.trans_le (measure_mono hF.2)⟩
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hsum_le) (by positivity)
  refine hle_K.trans ?_
  have hcond : IsCompact K ∧ K.Nonempty ∧ K ⊆ (singSet X)ᶜ := ⟨hKcomp, hKne, hKsub⟩
  exact le_iSup_of_le K (le_iSup_of_le hcond le_rfl)

omit [IsRiemannianManifold I M] in
/-- **Theorem 1.4** (`main.tex` lines 232–237): Partial variational principle for rescaled
topological pressure: the supremum of `P_μ^*(X, f)` over all Borel probability measures `μ` with
`μ (singSet X) = 0` is at most `P^*(X, f)`. -/
theorem theorem_1_4_partial_variational_principle [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) :
    ⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ) (_ : μ (singSet X) = 0),
      rescaledMetricPressure X (vectorFieldFlow I X hX) μ f ≤
      rescaledTopPressure X (vectorFieldFlow I X hX) f :=
  iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hμsing ↦
    lemma_5_6_metric_pressure_le_top_pressure X hX μ hμsing f

end RescaledTopPressure

end Papers.arxiv_2510_27216

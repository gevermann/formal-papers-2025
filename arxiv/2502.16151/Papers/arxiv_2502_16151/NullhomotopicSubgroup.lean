module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.LocalizableSymmetries
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.SmoothApprox

/-!
# Nullhomotopy Characterization of `𝒢^∞_0`

Formalization of the smooth-approximation and collar-homotopy equivalence characterizing the
exponentially generated subgroup `𝒢^∞_0` (`SciPostversion2__1_.tex:538`) of Borsboom and Posthuma
(`arXiv:2502.16151v4`):

* `IsNullhomotopicRelBoundary`: continuous nullhomotopy of a gauge transformation on `D³`
  relative to `∂D³ = S²`.
* `mem_expGeneratedSubgroup_iff_isNullhomotopicRelBoundary` and
  `expGeneratedSubgroup_eq_nullhomotopicRelBoundary`: `g ∈ expGeneratedSubgroup IG G` iff `g` is
  continuously nullhomotopic relative to `∂D³`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

section HomotopyCharacterization

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- Topological nullhomotopy of a gauge transformation relative to `∂D³ = S²`. -/
def IsNullhomotopicRelBoundary (g : CompactGaugeGroup IG G) : Prop :=
  (⟨g, g.contMDiff.continuous⟩ : C(CompactSpace3, G)).HomotopicRel
    (ContinuousMap.const CompactSpace3 (1 : G)) {x : CompactSpace3 | ‖(x : Space3)‖ = 1}

theorem isNullhomotopicRelBoundary_def (g : CompactGaugeGroup IG G) :
    IsNullhomotopicRelBoundary IG G g ↔
      (⟨g, g.contMDiff.continuous⟩ : C(CompactSpace3, G)).HomotopicRel
        (ContinuousMap.const CompactSpace3 (1 : G)) {x : CompactSpace3 | ‖(x : Space3)‖ = 1} :=
  Iff.rfl

lemma isNullhomotopicRelBoundary_of_mem_expGeneratedSubgroup
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    {g : boundaryConstantGaugeSubgroup IG G} (hg : g ∈ expGeneratedSubgroup IG G) :
    IsNullhomotopicRelBoundary IG G g.1 := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  rw [expGeneratedSubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨ξ, hξ⟩, rfl⟩ := hy
    let Hfun : unitInterval × CompactSpace3 → G := fun p ↦
      mulInvariantExp (I := IG) (G := G) ((1 - (p.1 : ℝ)) • ξ p.2).val
    have hvalCont : Continuous (fun p : unitInterval × CompactSpace3 ↦ (ξ p.2).asModel) :=
      ((AdjointLieFiber.toModelEquiv IG G).continuous.comp
        (ξ.continuous.comp continuous_snd)).congr fun p ↦ AdjointLieFiber.toModelEquiv_apply _
    have hHcont : Continuous Hfun :=
      (contMDiff_mulInvariantExp (I := IG) (G := G)).continuous.comp
        (((continuous_const.sub continuous_subtype_val).comp continuous_fst).smul hvalCont)
    refine ⟨⟨⟨⟨Hfun, hHcont⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩⟩
    · simp [Hfun]
    · simp [Hfun, mulInvariantExp_zero]
    · simp [Hfun, (mem_boundaryZeroLieIdeal_iff IG G ξ).mp hξ x hx]
  | one => exact ContinuousMap.HomotopicRel.refl _
  | mul a b _ _ ha hb =>
    obtain ⟨Ha⟩ := ha; obtain ⟨Hb⟩ := hb
    refine ⟨⟨⟨⟨fun p ↦ Ha p * Hb p, Ha.continuous.mul Hb.continuous⟩,
      fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩⟩
    · simp only [ContinuousMap.coe_mk, Ha.apply_zero, Hb.apply_zero]; rfl
    · simp only [Ha.apply_one, Hb.apply_one, ContinuousMap.const_apply, mul_one]
    · exact congrArg₂ HMul.hMul (Ha.eq_fst t hx) (Hb.eq_fst t hx)
  | inv a _ ha =>
    obtain ⟨Ha⟩ := ha
    refine ⟨⟨⟨⟨fun p ↦ (Ha p)⁻¹, Ha.continuous.inv⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
      fun t x hx ↦ ?_⟩⟩
    · simp only [ContinuousMap.coe_mk, Ha.apply_zero]; rfl
    · simp only [Ha.apply_one, ContinuousMap.const_apply, inv_one]
    · exact congrArg Inv.inv (Ha.eq_fst t hx)

section CollarAndSmoothing

private def ballCollarDenom (x : Space3) : ℝ :=
  let u := Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  1 - u + u * ‖x‖ ^ 2

private lemma ballCollarDenom_pos (x : Space3) : 0 < ballCollarDenom x := by
  let u := Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  rcases eq_or_lt_of_le (Real.smoothTransition.le_one (4 * ‖x‖ ^ 2 - 1)) with h1 | hlt
  · have hge := Real.smoothTransition.eq_one_iff_one_le.mp h1
    dsimp [ballCollarDenom]
    rw [show Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) = 1 from h1]; linarith
  · have hnn : 0 ≤ u * ‖x‖ ^ 2 := mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
    dsimp [ballCollarDenom]; linarith

private def ballCollarFactor (x : Space3) : ℝ := (Real.sqrt (ballCollarDenom x))⁻¹

private lemma contDiff_ballCollarFactor : ContDiff ℝ ∞ ballCollarFactor := by
  have hcut : ContDiff ℝ ∞ (fun x : Space3 ↦ Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hd : ContDiff ℝ ∞ ballCollarDenom :=
    (contDiff_const.sub hcut).add (hcut.mul (contDiff_norm_sq ℝ))
  exact (hd.sqrt fun x ↦ (ballCollarDenom_pos x).ne').inv fun x ↦
    (Real.sqrt_pos.mpr (ballCollarDenom_pos x)).ne'

private lemma ballCollarFactor_eq_inv_norm {x : Space3} (hx : 1 / 2 ≤ ‖x‖ ^ 2) :
    ballCollarFactor x = ‖x‖⁻¹ := by
  have hd : ballCollarDenom x = ‖x‖ ^ 2 := by
    dsimp [ballCollarDenom]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
  rw [ballCollarFactor, hd, Real.sqrt_sq (norm_nonneg x)]

private def ballCollarDefMap (p : ℝ × CompactSpace3) : CompactSpace3 :=
  let s := Real.smoothTransition p.1
  let c := (1 - s) + s * ballCollarFactor (p.2 : Space3)
  ⟨c • (p.2 : Space3), by
    have hs0 := Real.smoothTransition.nonneg p.1; have hs1 := Real.smoothTransition.le_one p.1
    have hbf0 : 0 ≤ ballCollarFactor (p.2 : Space3) := by dsimp [ballCollarFactor]; positivity
    have hnn : 0 ≤ c := by nlinarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hnn]
    have hx : ‖(p.2 : Space3)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hnx : ‖(p.2 : Space3)‖ ^ 2 ≤ ballCollarDenom (p.2 : Space3) := by
      have h1 : ‖(p.2 : Space3)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.2 : Space3)]
      have h2 := Real.smoothTransition.nonneg (4 * ‖(p.2 : Space3)‖ ^ 2 - 1)
      have h3 := Real.smoothTransition.le_one (4 * ‖(p.2 : Space3)‖ ^ 2 - 1)
      dsimp [ballCollarDenom]; nlinarith
    have hbf : ballCollarFactor (p.2 : Space3) * ‖(p.2 : Space3)‖ ≤ 1 := by
      have hp := ballCollarDenom_pos (p.2 : Space3)
      have hsq : (ballCollarFactor (p.2 : Space3) * ‖(p.2 : Space3)‖) ^ 2 ≤ 1 := by
        rw [mul_pow, ballCollarFactor, inv_pow, Real.sq_sqrt hp.le, inv_mul_le_one₀ hp]; exact hnx
      nlinarith [norm_nonneg (p.2 : Space3)]
    nlinarith [show c * ‖(p.2 : Space3)‖ = (1 - s) * ‖(p.2 : Space3)‖ +
      s * (ballCollarFactor (p.2 : Space3) * ‖(p.2 : Space3)‖) by dsimp [c]; ring]⟩

private lemma contMDiff_ballCollarDefMap :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ ballCollarDefMap := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × CompactSpace3 ↦ Real.smoothTransition p.1) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.comp contMDiff_fst
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, Space3) ∞
      (fun p : ℝ × CompactSpace3 ↦ (p.2 : Space3)) :=
    TauCeti.contMDiff_subtypeVal_closedBall.comp contMDiff_snd
  exact ((contMDiff_const.sub hs).add (hs.mul (contDiff_ballCollarFactor.contMDiff.comp hx))).smul
    hx

private lemma ballCollarDefMap_eq_self_of_norm_eq_one (t : ℝ) {x : CompactSpace3}
    (hx : ‖(x : Space3)‖ = 1) : ballCollarDefMap (t, x) = x := by
  ext1
  have hbf := ballCollarFactor_eq_inv_norm (by rw [hx]; norm_num)
  rw [hx, inv_one] at hbf
  change ((1 - Real.smoothTransition t) +
    Real.smoothTransition t * ballCollarFactor (x : Space3)) • (x : Space3) = x
  rw [hbf]; simp

private lemma ballCollarDefMap_zero (x : CompactSpace3) : ballCollarDefMap (0, x) = x := by
  ext1
  change ((1 - Real.smoothTransition 0) +
    Real.smoothTransition 0 * ballCollarFactor (x : Space3)) • (x : Space3) = x
  simp

private lemma norm_ballCollarDefMap_one {x : CompactSpace3} (hx : 1 / 2 ≤ ‖(x : Space3)‖ ^ 2) :
    ‖(ballCollarDefMap (1, x) : Space3)‖ = 1 := by
  have hx0 : (x : Space3) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
  change ‖((1 - Real.smoothTransition 1) + Real.smoothTransition 1 *
    ballCollarFactor (x : Space3)) • (x : Space3)‖ = 1
  rw [Real.smoothTransition.one, sub_self, zero_add, one_mul, ballCollarFactor_eq_inv_norm hx,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]

private lemma smooth_step_mem_expGeneratedSubgroup
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    {f : CompactSpace3 → G} (hf_smooth : ContMDiff (𝓡∂ 3) IG ∞ f)
    (hf_bdy : ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → f x = 1)
    (hf_src : ∀ x : CompactSpace3,
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
      let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
      f x ∈ (isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero
        (I := IG) (G := G)).localInverse.source) :
    (⟨⟨f, hf_smooth⟩, (mem_boundaryConstantGaugeSubgroup_iff IG G ⟨f, hf_smooth⟩).mpr
      fun x hx ↦ by
        change f x = f northPole3
        rw [hf_bdy x hx, hf_bdy northPole3 northPole3_norm]⟩ :
      boundaryConstantGaugeSubgroup IG G) ∈ expGeneratedSubgroup IG G := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hd := isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := IG) (G := G)
  have hlog_one : hd.localInverse 1 = 0 := by
    convert hd.localInverse_left_inv hd.localInverse_mem_target; exact mulInvariantExp_zero.symm
  have hcomp : ContMDiff (𝓡∂ 3) 𝓘(ℝ, EG) ∞ (fun x ↦ hd.localInverse (f x)) := fun x ↦
    (hd.contMDiffOn_localInverse.contMDiffAt
      (hd.localInverse_open_source.mem_nhds (hf_src x))).comp x (hf_smooth x)
  let ξ : CompactLieGaugeAlg IG G :=
    ⟨⟨fun x ↦ (AdjointLieFiber.toModelEquiv IG G).symm (hd.localInverse (f x)),
      (AdjointLieFiber.toModelEquiv IG G).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        hcomp⟩⟩
  have hξ_bdy : ξ ∈ boundaryZeroLieIdeal IG G := (mem_boundaryZeroLieIdeal_iff IG G ξ).mpr
    fun x hx ↦ by
      change (AdjointLieFiber.toModelEquiv IG G).symm (hd.localInverse (f x)) = 0
      rw [hf_bdy x hx, hlog_one, map_zero]
  rw [expGeneratedSubgroup_def]
  refine Subgroup.subset_closure ⟨⟨ξ, hξ_bdy⟩, ?_⟩
  ext x; rw [expGaugeToConstant_apply]
  change mulInvariantExp (I := IG) (G := G)
    (((AdjointLieFiber.toModelEquiv IG G).symm (hd.localInverse (f x))).val) = f x
  rw [AdjointLieFiber.toModelEquiv_symm_apply]; exact hd.localInverse_right_inv (hf_src x)

private lemma exists_mesh_of_smooth_homotopy
    [LieGroup IG ∞ G] [FiniteDimensional ℝ EG] (K : ℝ × CompactSpace3 → G)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) IG ∞ K) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, k < N → ∀ x : CompactSpace3,
      let _ : T2Space G := IG.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
      let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
      K (((k + 1 : ℕ) : ℝ) / N, x) * (K ((k : ℝ) / N, x))⁻¹ ∈
        (isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero
          (I := IG) (G := G)).localInverse.source := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have hd := isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := IG) (G := G)
  have h1_mem : (1 : G) ∈ hd.localInverse.source := by
    convert hd.localInverse_mem_source; exact mulInvariantExp_zero.symm
  let Q : (unitInterval × unitInterval) × CompactSpace3 → G :=
    fun p ↦ K (p.1.2, p.2) * (K (p.1.1, p.2))⁻¹
  have hQ_cont : Continuous Q :=
    (hK.continuous.comp
      (((continuous_subtype_val.comp continuous_snd).comp continuous_fst).prodMk
        continuous_snd)).mul
      ((hK.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk
          continuous_snd)).inv)
  let W : Set (unitInterval × unitInterval) :=
    {p | ∀ x : CompactSpace3, Q (p, x) ∈ hd.localInverse.source}
  have _ : CompactSpace CompactSpace3 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hW_open : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]; intro p hp
    obtain ⟨u, _, hu, _, hpu, hv_univ, huv_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (hd.localInverse_open_source.preimage hQ_cont)
        (show {p} ×ˢ (univ : Set CompactSpace3) ⊆ Q ⁻¹' hd.localInverse.source by
          rintro ⟨q, x⟩ ⟨hq, _⟩; obtain rfl := mem_singleton_iff.mp hq; exact hp x)
    exact ⟨u, fun q hq x ↦ huv_sub (mk_mem_prod hq (hv_univ (mem_univ x))), hu,
      singleton_subset_iff.mp hpu⟩
  have hnb : ∀ t : unitInterval, ∃ δ : ℝ, 0 < δ ∧
      ∀ t₁ t₂ : unitInterval, dist t₁ t < δ → dist t₂ t < δ → (t₁, t₂) ∈ W := fun t ↦ by
    obtain ⟨U₁, U₂, hU₁, hU₂, ht₁, ht₂, hprod⟩ := isOpen_prod_iff.mp hW_open t t
      (fun x ↦ by simpa only [Q, mul_inv_cancel] using h1_mem)
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU₁ t ht₁
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hU₂ t ht₂
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t₁ t₂ h₁ h₂ ↦
      hprod (mk_mem_prod (hB₁ (h₁.trans_le (min_le_left _ _)))
        (hB₂ (h₂.trans_le (min_le_right _ _))))⟩
  choose δ hδpos hδprop using hnb
  obtain ⟨ρ, hρpos, hρ⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (univ : Set unitInterval))
    (fun t : unitInterval ↦ isOpen_ball (x := t) (ε := δ t)) fun t _ ↦
      Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hδpos t)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ρ⁻¹
  have hNpos : 0 < N := by exact_mod_cast (inv_pos.mpr hρpos).trans hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  refine ⟨N, hNpos, fun k hk x ↦ ?_⟩
  let t₀ : unitInterval := ⟨(k : ℝ) / N, div_nonneg (Nat.cast_nonneg k) hN0.le,
    div_le_one_of_le₀ (by exact_mod_cast hk.le) hN0.le⟩
  let t₁ : unitInterval := ⟨((k + 1 : ℕ) : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN0.le,
    div_le_one_of_le₀ (by exact_mod_cast hk) hN0.le⟩
  obtain ⟨c, hc⟩ := hρ t₀ (mem_univ _)
  have hdist : dist t₁ t₀ < ρ := by
    change |((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N| < ρ
    rw [show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = (N : ℝ)⁻¹ by push_cast; field_simp; ring,
      abs_of_pos (inv_pos.mpr hN0)]
    exact inv_lt_of_inv_lt₀ hρpos hN
  exact hδprop c t₀ t₁ (Metric.mem_ball.mp (hc (Metric.mem_ball_self hρpos)))
    (Metric.mem_ball.mp (hc hdist)) x

private def smoothHomotopyTail [LieGroup IG ∞ G]
    (step : ℕ → boundaryConstantGaugeSubgroup IG G) (N : ℕ) :
    ℕ → boundaryConstantGaugeSubgroup IG G
  | 0 => 1
  | m + 1 => smoothHomotopyTail step N m * step (N - 1 - m)

private lemma expGeneratedSubgroup_of_smooth_homotopy
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG] (K : ℝ × CompactSpace3 → G)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) IG ∞ K)
    (hKbdy : ∀ (t : ℝ) (x : CompactSpace3), ‖(x : Space3)‖ = 1 → K (t, x) = 1)
    {g₀ g₁ : boundaryConstantGaugeSubgroup IG G}
    (h0 : ∀ x : CompactSpace3, K (0, x) = g₀.1 x)
    (h1 : ∀ x : CompactSpace3, K (1, x) = g₁.1 x) :
    g₁ * g₀⁻¹ ∈ expGeneratedSubgroup IG G := by
  obtain ⟨N, hNpos, hsrc⟩ := exists_mesh_of_smooth_homotopy IG G K hK
  let step (k : ℕ) : boundaryConstantGaugeSubgroup IG G :=
    let f : CompactSpace3 → G := fun x ↦ K (((k + 1 : ℕ) : ℝ) / N, x) * (K ((k : ℝ) / N, x))⁻¹
    have hf : ContMDiff (𝓡∂ 3) IG ∞ f :=
      (hK.comp (contMDiff_const.prodMk contMDiff_id)).mul
        (hK.comp (contMDiff_const.prodMk contMDiff_id)).inv
    ⟨⟨f, hf⟩, (mem_boundaryConstantGaugeSubgroup_iff IG G ⟨f, hf⟩).mpr fun x hx ↦ by
      change K (((k + 1 : ℕ) : ℝ) / N, x) * (K ((k : ℝ) / N, x))⁻¹ =
        K (((k + 1 : ℕ) : ℝ) / N, northPole3) * (K ((k : ℝ) / N, northPole3))⁻¹
      rw [hKbdy _ x hx, hKbdy _ x hx, hKbdy _ northPole3 northPole3_norm,
        hKbdy _ northPole3 northPole3_norm]⟩
  have hstep_mem (k : ℕ) (hk : k < N) : step k ∈ expGeneratedSubgroup IG G :=
    smooth_step_mem_expGeneratedSubgroup IG G _ (fun x hx ↦ by
      rw [hKbdy _ x hx, hKbdy ((k : ℝ) / N) x hx, inv_one, mul_one]) (hsrc k hk)
  have htail_mem : ∀ m : ℕ, m ≤ N →
      smoothHomotopyTail IG G step N m ∈ expGeneratedSubgroup IG G := by
    intro m; induction m with
    | zero => intro _; exact (expGeneratedSubgroup IG G).one_mem
    | succ m ih =>
      intro hm; exact (expGeneratedSubgroup IG G).mul_mem (ih (Nat.le_of_succ_le hm))
        (hstep_mem (N - 1 - m) (by omega))
  have htail_eq : ∀ m : ℕ, m ≤ N → ∀ x : CompactSpace3,
      (smoothHomotopyTail IG G step N m).1 x = K (1, x) * (K (((N - m : ℕ) : ℝ) / N, x))⁻¹ := by
    intro m; induction m with
    | zero =>
      intro _ x
      change (1 : G) = K (1, x) * (K (((N - 0 : ℕ) : ℝ) / N, x))⁻¹
      rw [Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr hNpos.ne'), mul_inv_cancel]
    | succ m ih =>
      intro hm x
      change (smoothHomotopyTail IG G step N m).1 x * (step (N - 1 - m)).1 x =
        K (1, x) * (K (((N - (m + 1) : ℕ) : ℝ) / N, x))⁻¹
      rw [ih (Nat.le_of_succ_le hm)]
      change (K (1, x) * (K (((N - m : ℕ) : ℝ) / N, x))⁻¹) *
          (K (((N - 1 - m + 1 : ℕ) : ℝ) / N, x) * (K ((N - 1 - m : ℕ) / N, x))⁻¹) =
        K (1, x) * (K (((N - (m + 1) : ℕ) : ℝ) / N, x))⁻¹
      rw [show N - 1 - m + 1 = N - m by omega, show N - 1 - m = N - (m + 1) by omega,
        mul_assoc, ← mul_assoc (K (((N - m : ℕ) : ℝ) / N, x))⁻¹, inv_mul_cancel, one_mul]
  have hprod_eq : smoothHomotopyTail IG G step N N = g₁ * g₀⁻¹ := by
    ext x; simpa [Nat.sub_self, h1 x, h0 x] using htail_eq N le_rfl x
  exact hprod_eq ▸ htail_mem N le_rfl

private lemma exists_smooth_nullhomotopy_of_collar
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (gTilde : boundaryConstantGaugeSubgroup IG G)
    (_hgTilde_bdy : ∀ x : CompactSpace3, 1 / 2 ≤ ‖(x : Space3)‖ ^ 2 → gTilde.1 x = 1)
    (H : (⟨gTilde.1, gTilde.1.contMDiff.continuous⟩ : C(CompactSpace3, G)).Homotopy
      (ContinuousMap.const CompactSpace3 (1 : G)))
    (Hbdy : ∀ (t : unitInterval) {x : CompactSpace3}, 1 / 2 ≤ ‖(x : Space3)‖ ^ 2 → H (t, x) = 1) :
    gTilde ∈ expGeneratedSubgroup IG G := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  have _ : CompactSpace CompactSpace3 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have _ : IsManifold (𝓡∂ 3) ∞ CompactSpace3 := IsManifold.of_le (n := (⊤ : ℕ∞ω)) (by simp)
  let Hmap : C(ℝ × CompactSpace3, G) :=
    ⟨fun p ↦ H (unitInterval.symm (projIcc 0 1 zero_le_one (3 * p.1 - 1)), p.2),
      H.continuous.comp ((unitInterval.continuous_symm.comp (continuous_projIcc.comp
        ((continuous_const.mul continuous_fst).sub continuous_const))).prodMk continuous_snd)⟩
  have hHmap_compact : IsCompact (closure (range Hmap)) :=
    (isCompact_range H.continuous).of_isClosed_subset isClosed_closure
      ((isCompact_range H.continuous).isClosed.closure_subset_iff.mpr <| by
        rintro _ ⟨⟨t, x⟩, rfl⟩; exact mem_range_self _)
  let S : Set (ℝ × CompactSpace3) :=
    ({(0 : ℝ), 1} ×ˢ (univ : Set CompactSpace3)) ∪
      ((univ : Set ℝ) ×ˢ {x : CompactSpace3 | ‖(x : Space3)‖ = 1})
  let U : Set (ℝ × CompactSpace3) :=
    ((Iio (1 / 3) ∪ Ioi (2 / 3)) ×ˢ (univ : Set CompactSpace3)) ∪
      ((univ : Set ℝ) ×ˢ {x : CompactSpace3 | 1 / 2 < ‖(x : Space3)‖ ^ 2})
  have hS_closed : IsClosed S := ((Finite.isClosed (by simp)).prod isClosed_univ).union
    (isClosed_univ.prod (isClosed_eq (continuous_norm.comp continuous_subtype_val)
      continuous_const))
  have hU_open : IsOpen U := ((isOpen_Iio.union isOpen_Ioi).prod isOpen_univ).union
    (isOpen_univ.prod (isOpen_lt continuous_const
      ((continuous_norm.comp continuous_subtype_val).pow 2)))
  have hSU : S ⊆ U := by
    rintro ⟨t, x⟩ (⟨ht | ht, _⟩ | ⟨_, hx⟩)
    · exact Or.inl ⟨Or.inl (by rw [ht]; norm_num), mem_univ x⟩
    · exact Or.inl ⟨Or.inr (by rw [ht]; norm_num), mem_univ x⟩
    · exact Or.inr ⟨mem_univ t, by dsimp; rw [hx]; norm_num⟩
  have hHmap_U : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) IG ∞ Hmap U := by
    rintro ⟨t, x⟩ (⟨ht | ht, _⟩ | ⟨_, hx⟩)
    · have hev : Hmap =ᶠ[𝓝 (t, x)] fun _ ↦ (1 : G) := by
        filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with p hp
        have hp0 : projIcc 0 1 zero_le_one (3 * p.1 - 1) = 0 := by
          rw [projIcc_of_le_left zero_le_one (by have : p.1 < 1 / 3 := hp.1; linarith),
            Set.Icc.mk_zero]
        change H (unitInterval.symm (projIcc 0 1 zero_le_one (3 * p.1 - 1)), p.2) = 1
        rw [hp0, unitInterval.symm_zero, H.apply_one]; rfl
      exact (contMDiff_const.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : Hmap =ᶠ[𝓝 (t, x)] fun p ↦ gTilde.1 p.2 := by
        filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with p hp
        have hp1 : projIcc 0 1 zero_le_one (3 * p.1 - 1) = 1 := by
          rw [projIcc_of_right_le zero_le_one (by have : 2 / 3 < p.1 := hp.1; linarith),
            Set.Icc.mk_one]
        change H (unitInterval.symm (projIcc 0 1 zero_le_one (3 * p.1 - 1)), p.2) = gTilde.1 p.2
        rw [hp1, unitInterval.symm_one, H.apply_zero]; rfl
      exact ((gTilde.1.contMDiff.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
        hev).contMDiffWithinAt
    · have hev : Hmap =ᶠ[𝓝 (t, x)] fun _ ↦ (1 : G) := by
        filter_upwards [(isOpen_univ.prod (isOpen_lt continuous_const
          ((continuous_norm.comp continuous_subtype_val).pow 2))).mem_nhds
          ⟨mem_univ t, hx⟩] with p hp
        exact Hbdy _ (le_of_lt hp.2)
      exact (contMDiff_const.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨K₂, hK₂, ⟨hHK₂⟩⟩ :=
    Hmap.exists_contMDiff_homotopicRel_of_isCompact_closure_range (⊤ : ℕ∞) hHmap_compact hS_closed
      (hU_open.mem_nhdsSet.mpr hSU) hHmap_U
  have hK₂_bdy (t : ℝ) (x : CompactSpace3) (hx : ‖(x : Space3)‖ = 1) : K₂ (t, x) = 1 := by
    have heq : Hmap (t, x) = K₂ (t, x) := hHK₂.fst_eq_snd (Or.inr ⟨mem_univ t, hx⟩)
    rw [← heq]
    exact Hbdy _ (by rw [hx]; norm_num)
  have hK₂_zero (x : CompactSpace3) :
      K₂ (0, x) = (1 : boundaryConstantGaugeSubgroup IG G).1 x := by
    have heq : Hmap (0, x) = K₂ (0, x) := hHK₂.fst_eq_snd (Or.inl ⟨Or.inl rfl, mem_univ x⟩)
    rw [← heq]
    have h0 : projIcc 0 1 zero_le_one (3 * (0 : ℝ) - 1) = 0 := by
      rw [projIcc_of_le_left zero_le_one (by norm_num), Set.Icc.mk_zero]
    change H (unitInterval.symm (projIcc 0 1 zero_le_one (3 * (0 : ℝ) - 1)), x) = 1
    rw [h0, unitInterval.symm_zero, H.apply_one]; rfl
  have hK₂_one (x : CompactSpace3) : K₂ (1, x) = gTilde.1 x := by
    have heq : Hmap (1, x) = K₂ (1, x) := hHK₂.fst_eq_snd (Or.inl ⟨Or.inr rfl, mem_univ x⟩)
    rw [← heq]
    have h1 : projIcc 0 1 zero_le_one (3 * (1 : ℝ) - 1) = 1 := by
      rw [projIcc_of_right_le zero_le_one (by norm_num), Set.Icc.mk_one]
    change H (unitInterval.symm (projIcc 0 1 zero_le_one (3 * (1 : ℝ) - 1)), x) = gTilde.1 x
    rw [h1, unitInterval.symm_one, H.apply_zero]; rfl
  simpa only [inv_one, mul_one] using
    expGeneratedSubgroup_of_smooth_homotopy IG G K₂ hK₂ hK₂_bdy
      (g₀ := 1) (g₁ := gTilde) hK₂_zero hK₂_one

/-- Characterization of `𝒢^∞_0 = expGeneratedSubgroup IG G` (`SciPostversion2__1_.tex:538`): a gauge
transformation in `𝒢^I` belongs to `𝒢^∞_0` if and only if it is continuously nullhomotopic
relative to `∂D³ = S²`. -/
theorem mem_expGeneratedSubgroup_iff_isNullhomotopicRelBoundary
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless]
    (g : boundaryConstantGaugeSubgroup IG G) :
    g ∈ expGeneratedSubgroup IG G ↔ IsNullhomotopicRelBoundary IG G g.1 := by
  refine ⟨isNullhomotopicRelBoundary_of_mem_expGeneratedSubgroup IG G, fun hnull ↦ ?_⟩
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have hbdy : ∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → g.1 x = 1 := fun x hx ↦ hnull.fst_eq_snd hx
  let gTildeFun : CompactSpace3 → G := fun x ↦ g.1 (ballCollarDefMap (1, x))
  have hgTilde_smooth : ContMDiff (𝓡∂ 3) IG ∞ gTildeFun :=
    g.1.contMDiff.comp (contMDiff_ballCollarDefMap.comp (contMDiff_const.prodMk contMDiff_id))
  let gTilde : boundaryConstantGaugeSubgroup IG G :=
    ⟨⟨gTildeFun, hgTilde_smooth⟩,
      (mem_boundaryConstantGaugeSubgroup_iff IG G ⟨gTildeFun, hgTilde_smooth⟩).mpr fun x hx ↦ by
        change g.1 (ballCollarDefMap (1, x)) = g.1 (ballCollarDefMap (1, northPole3))
        rw [ballCollarDefMap_eq_self_of_norm_eq_one 1 hx,
          ballCollarDefMap_eq_self_of_norm_eq_one 1 northPole3_norm]
        exact (mem_boundaryConstantGaugeSubgroup_iff IG G g.1).mp g.2 x hx⟩
  have hgTilde_bdy : ∀ x : CompactSpace3, 1 / 2 ≤ ‖(x : Space3)‖ ^ 2 → gTilde.1 x = 1 :=
    fun x hx ↦ hbdy _ (norm_ballCollarDefMap_one hx)
  have hg_div_gTilde : g * gTilde⁻¹ ∈ expGeneratedSubgroup IG G := by
    let K₁ : ℝ × CompactSpace3 → G := fun p ↦ g.1 (ballCollarDefMap (1 - p.1, p.2))
    have hK₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) IG ∞ K₁ :=
      g.1.contMDiff.comp (contMDiff_ballCollarDefMap.comp
        ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd))
    refine expGeneratedSubgroup_of_smooth_homotopy IG G K₁ hK₁
      (fun t x hx ↦ by simp [K₁, ballCollarDefMap_eq_self_of_norm_eq_one _ hx, hbdy x hx])
      (fun x ↦ by simp [K₁, gTilde, gTildeFun])
      (fun x ↦ by
        change g.1 (ballCollarDefMap (1 - 1, x)) = g.1 x
        rw [sub_self, ballCollarDefMap_zero])
  obtain ⟨H⟩ := hnull
  let H' : (⟨gTilde.1, gTilde.1.contMDiff.continuous⟩ : C(CompactSpace3, G)).Homotopy
      (ContinuousMap.const CompactSpace3 (1 : G)) :=
    ⟨⟨fun p ↦ H (p.1, ballCollarDefMap (1, p.2)), H.continuous.comp
        (continuous_fst.prodMk (contMDiff_ballCollarDefMap.continuous.comp
          (continuous_const.prodMk continuous_snd)))⟩,
      fun x ↦ by simp [gTilde, gTildeFun, H.apply_zero],
      fun x ↦ by simp [H.apply_one]⟩
  have hHbdy : ∀ (t : unitInterval) {x : CompactSpace3},
      1 / 2 ≤ ‖(x : Space3)‖ ^ 2 → H' (t, x) = 1 := fun t x hx ↦ by
    have hnorm1 := norm_ballCollarDefMap_one hx
    change H (t, ballCollarDefMap (1, x)) = 1
    rw [H.eq_fst _ hnorm1]; exact hbdy _ hnorm1
  have hgTilde_mem := exists_smooth_nullhomotopy_of_collar IG G gTilde hgTilde_bdy H' hHbdy
  rw [show g = (g * gTilde⁻¹) * gTilde by group]
  exact (expGeneratedSubgroup IG G).mul_mem hg_div_gTilde hgTilde_mem

theorem expGeneratedSubgroup_eq_nullhomotopicRelBoundary
    [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless] :
    (expGeneratedSubgroup IG G : Set (boundaryConstantGaugeSubgroup IG G)) =
      {g | IsNullhomotopicRelBoundary IG G g.1} := by
  ext g; exact mem_expGeneratedSubgroup_iff_isNullhomotopicRelBoundary IG G g

end CollarAndSmoothing

end HomotopyCharacterization

end Papers.arxiv_2502_16151

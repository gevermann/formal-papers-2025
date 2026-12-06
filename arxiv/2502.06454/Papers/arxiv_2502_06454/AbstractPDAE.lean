module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyid Ali Benabdallah and Messaoud
   Souilah, "Existence and Uniqueness of Local Solutions for a Class of Partial
   Differential-Algebraic Equations", arXiv:2502.06454, https://arxiv.org/abs/2502.06454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06454.SemilinearMild
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Semigroups.Generator.Basic

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Existence and Uniqueness of Local Mild Solutions for Abstract PDAEs

This module formalizes Section 1 and Section 3 (`Theorem 3.1`) of Benabdallah and Souilah
(`arXiv:2502.06454`)
unconditionally under standard Lean axioms on real Banach spaces `E`, `S`, and `H`.

## Main Declarations

* `PDAEProductSpace`: product Banach space `X = E × S` endowed with the sum norm
  `‖(V, w)‖_X = ‖V‖_E + ‖w‖_S` (`WithLp 1 (E × S)`).
* `IsPDAEMildSolOn` and `IsPDAEMildSolIco`: mild solutions `(V, w)` on `[0, T]` and `[0, tmax)`
  to the abstract partial differential-algebraic system `V_t = A V + F(t, V, w)`,
  `0 = L w - G(t, V)`, `V(0) = V₀`.
* `reducedPDAEOperator`: the reduced nonlinearity `K(t, V) = F(t, V, L⁻¹ G(t, V))` on `E`.
* `isTimeContinuous_reducedPDAEOperator` and `isLocallyLipUniformOnBounded_reducedPDAEOperator`:
  regularity and local Lipschitz estimates for `K`.
* `existsUnique_maximal_pdaeMildSol`: existence, uniqueness, maximality, and finite-time blow-up
  alternative for local mild solutions of abstract PDAEs (`Theorem 3.1`).
* `existsUnique_maximal_pdaeMildSol_of_generator`: formulation directly in terms of an
  infinitesimal generator `A : E →ₗ.[ℝ] E` and a bijective continuous linear operator
  `L : S →L[ℝ] H`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2502_06454

/-! ## Product Banach Space `X = E × S` with Sum Norm -/

/-- Product Banach space `X = E × S` endowed with the sum norm `‖(V, w)‖_X = ‖V‖_E + ‖w‖_S`
([Benabdallah--Souilah, Section 1]). -/
@[nolint defsWithUnderscore]
abbrev PDAEProductSpace (E S : Type*) := WithLp 1 (E × S)

section ProductNorm

variable {E S : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup S]

/-- On `PDAEProductSpace E S = WithLp 1 (E × S)`, the norm is the sum `‖U.fst‖ + ‖U.snd‖`. -/
@[simp]
theorem pdaeProductSpace_norm_eq (U : PDAEProductSpace E S) :
    ‖U‖ = ‖U.fst‖ + ‖U.snd‖ := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  simpa using WithLp.prod_norm_eq_add hp U

/-- Norm of a pair `WithLp.toLp 1 (V, w)` in `PDAEProductSpace E S`. -/
theorem pdaeProductSpace_norm_toLp (V : E) (w : S) :
    ‖(WithLp.toLp 1 (V, w) : PDAEProductSpace E S)‖ = ‖V‖ + ‖w‖ := by
  simp

/-- The first component norm is bounded by the `PDAEProductSpace` norm. -/
theorem pdaeProductSpace_fst_norm_le (U : PDAEProductSpace E S) :
    ‖U.fst‖ ≤ ‖U‖ := by
  rw [pdaeProductSpace_norm_eq]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The second component norm is bounded by the `PDAEProductSpace` norm. -/
theorem pdaeProductSpace_snd_norm_le (U : PDAEProductSpace E S) :
    ‖U.snd‖ ≤ ‖U‖ := by
  rw [pdaeProductSpace_norm_eq]
  exact le_add_of_nonneg_left (norm_nonneg _)

end ProductNorm

/-! ## Mild Solutions to the Abstract PDAE -/

section Definitions

variable {E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A curve `U : ℝ → PDAEProductSpace E S` with components `U(t) = (V(t), w(t))` is a mild
solution on `[0, T]` to the abstract PDAE
`V_t(t) = A V(t) + F(t, V(t), w(t))`, `0 = L w(t) - G(t, V(t))`, `V(0) = V₀`
([Benabdallah--Souilah, Section 1 & Section 3]). -/
@[nolint defsWithUnderscore, expose]
def IsPDAEMildSolOn (S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (F : ℝ → PDAEProductSpace E S → E) (L : S →L[ℝ] H) (G : ℝ → E → H)
    (V₀ : E) (T : ℝ) (U : ℝ → PDAEProductSpace E S) : Prop :=
  ContinuousOn U (Icc 0 T) ∧
    IsSemilinearMildSolOn S_sg (fun t V => F t (WithLp.toLp 1 (V, (U t).snd))) V₀ T
      (fun t => (U t).fst) ∧
    ∀ t ∈ Icc 0 T, L (U t).snd = G t (U t).fst

/-- A curve `U : ℝ → PDAEProductSpace E S` is a mild solution on `[0, tmax)` to the abstract
PDAE ([Benabdallah--Souilah, Theorem 3.1]). -/
@[nolint defsWithUnderscore, expose]
def IsPDAEMildSolIco (S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (F : ℝ → PDAEProductSpace E S → E) (L : S →L[ℝ] H) (G : ℝ → E → H)
    (V₀ : E) (tmax : WithTop ℝ≥0) (U : ℝ → PDAEProductSpace E S) : Prop :=
  ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < tmax → IsPDAEMildSolOn S_sg F L G V₀ T U

/-- Restriction of a PDAE mild solution on `[0, T]` to `[0, T']` for `T' ≤ T`. -/
theorem IsPDAEMildSolOn.mono
    {S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {F : ℝ → PDAEProductSpace E S → E} {L : S →L[ℝ] H} {G : ℝ → E → H}
    {V₀ : E} {T T' : ℝ} {U : ℝ → PDAEProductSpace E S}
    (hU : IsPDAEMildSolOn S_sg F L G V₀ T U) (hT' : T' ≤ T) :
    IsPDAEMildSolOn S_sg F L G V₀ T' U :=
  ⟨hU.1.mono (Icc_subset_Icc_right hT'), hU.2.1.mono hT',
    fun t ht => hU.2.2 t (Icc_subset_Icc_right hT' ht)⟩

/-- A PDAE mild solution on `[0, Tmax)` (`Tmax : ℝ≥0`) is continuous on `Ico 0 Tmax`. -/
theorem IsPDAEMildSolIco.continuousOn_Ico
    {S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {F : ℝ → PDAEProductSpace E S → E} {L : S →L[ℝ] H} {G : ℝ → E → H}
    {V₀ : E} {Tmax : ℝ≥0} {U : ℝ → PDAEProductSpace E S}
    (hU : IsPDAEMildSolIco S_sg F L G V₀ (Tmax : WithTop ℝ≥0) U) :
    ContinuousOn U (Ico 0 Tmax) := by
  intro t ⟨ht0, htT⟩
  obtain ⟨T, htT', hTTmax⟩ :=
    exists_between (NNReal.coe_lt_coe.mp htT : (⟨t, ht0⟩ : ℝ≥0) < Tmax)
  have hcont := (hU T (WithTop.coe_lt_coe.mpr hTTmax)).1.mono Ico_subset_Icc_self
  exact (hcont t ⟨ht0, NNReal.coe_lt_coe.mpr htT'⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ico (0 : ℝ) Tmax) (Iio_mem_nhds (NNReal.coe_lt_coe.mpr htT')))
      fun s hs => ⟨hs.1.1, hs.2⟩)

/-- A global PDAE mild solution on `[0, ∞)` (`tmax = ⊤`) is continuous on `Ici 0`. -/
theorem IsPDAEMildSolIco.continuousOn_Ici
    {S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {F : ℝ → PDAEProductSpace E S → E} {L : S →L[ℝ] H} {G : ℝ → E → H}
    {V₀ : E} {U : ℝ → PDAEProductSpace E S}
    (hU : IsPDAEMildSolIco S_sg F L G V₀ ⊤ U) :
    ContinuousOn U (Ici 0) := by
  intro t ht0
  have ht0' : 0 ≤ t := ht0
  let T1 : ℝ≥0 := ⟨t + 1, by linarith⟩
  have hT_lt : (T1 : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top _
  have hcont := (hU T1 hT_lt).1
  exact (hcont t ⟨ht0', by change t ≤ t + 1; linarith⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun s hs => ⟨hs.1, hs.2.le⟩)

end Definitions

/-! ## Reduced Operator `K(t, V) = F(t, V, L⁻¹ G(t, V))` -/

section Reduction

variable {E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The reduced semilinear operator `K(t, V) = F(t, V, L⁻¹ G(t, V))` on `E` obtained by solving
the algebraic constraint `L w = G(t, V)` ([Benabdallah--Souilah, Section 3]). -/
@[nolint defsWithUnderscore, expose]
def reducedPDAEOperator (F : ℝ → PDAEProductSpace E S → E) (L : S ≃L[ℝ] H)
    (G : ℝ → E → H) (t : ℝ) (V : E) : E :=
  F t (WithLp.toLp 1 (V, L.symm (G t V)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Unfolding lemma for `reducedPDAEOperator`. -/
theorem reducedPDAEOperator_def (F : ℝ → PDAEProductSpace E S → E) (L : S ≃L[ℝ] H)
    (G : ℝ → E → H) (t : ℝ) (V : E) :
    reducedPDAEOperator F L G t V = F t (WithLp.toLp 1 (V, L.symm (G t V))) := rfl

omit [NormedSpace ℝ E] in
/-- Continuity in time `t ≥ 0` of the reduced operator `K(t, V)`
([Benabdallah--Souilah, Section 3]). -/
theorem isTimeContinuous_reducedPDAEOperator
    {F : ℝ → PDAEProductSpace E S → E} {L : S ≃L[ℝ] H} {G : ℝ → E → H}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    (hG_cont : IsTimeContinuous G) :
    IsTimeContinuous (reducedPDAEOperator F L G) := by
  intro V
  have hcurve : ContinuousOn (fun t => (WithLp.toLp 1 (V, L.symm (G t V)) : PDAEProductSpace E S))
      (Ici 0) :=
    (WithLp.prod_continuous_toLp (p := 1) (α := E) (β := S)).continuousOn.comp
      (continuousOn_const.prodMk (L.symm.continuous.comp_continuousOn (hG_cont V)))
      (fun _ _ => mem_univ _)
  exact hF_cont.continuousOn_comp hF_lip hcurve (fun _ ht => ht)

omit [NormedSpace ℝ E] in
/-- Local Lipschitz continuity of `K(t, ·)` on `E`, uniformly in `t` on bounded intervals
`[0, t']`, following the explicit norm bound
`‖K(t, V₁) - K(t, V₂)‖_E ≤ L(t', C_X) (1 + L₁ L₂(t', C)) ‖V₁ - V₂‖_E`
([Benabdallah--Souilah, Section 3]). -/
theorem isLocallyLipUniformOnBounded_reducedPDAEOperator
    {F : ℝ → PDAEProductSpace E S → E} {L : S ≃L[ℝ] H} {G : ℝ → E → H}
    (hF_lip : IsLocallyLipUniformOnBounded F)
    (hG_cont : IsTimeContinuous G) (hG_lip : IsLocallyLipUniformOnBounded G) :
    IsLocallyLipUniformOnBounded (reducedPDAEOperator F L G) := by
  intro t' C ht' hC
  obtain ⟨K_G, hK_G, hG_bound⟩ := hG_cont.exists_bound_on_Icc_closedBall hG_lip ht' hC
  obtain ⟨L_2, hL_2, hG_l⟩ := hG_lip t' C ht' hC
  set L_1 : ℝ := ‖(L.symm : H →L[ℝ] S)‖
  set C_X : ℝ := C + L_1 * K_G
  have hC_X : 0 ≤ C_X := by positivity
  obtain ⟨L_F, hL_F, hF_l⟩ := hF_lip t' C_X ht' hC_X
  refine ⟨L_F * (1 + L_1 * L_2), by positivity, fun t ht V₁ V₂ hV₁ hV₂ => ?_⟩
  let U₁ : PDAEProductSpace E S := WithLp.toLp 1 (V₁, L.symm (G t V₁))
  let U₂ : PDAEProductSpace E S := WithLp.toLp 1 (V₂, L.symm (G t V₂))
  have hU₁_norm : ‖U₁‖ ≤ C_X := by
    rw [pdaeProductSpace_norm_toLp]
    have h1 : ‖L.symm (G t V₁)‖ ≤ L_1 * K_G :=
      (ContinuousLinearMap.le_opNorm (L.symm : H →L[ℝ] S) (G t V₁)).trans
        (mul_le_mul_of_nonneg_left (hG_bound t ht V₁ hV₁) (norm_nonneg _))
    linarith
  have hU₂_norm : ‖U₂‖ ≤ C_X := by
    rw [pdaeProductSpace_norm_toLp]
    have h2 : ‖L.symm (G t V₂)‖ ≤ L_1 * K_G :=
      (ContinuousLinearMap.le_opNorm (L.symm : H →L[ℝ] S) (G t V₂)).trans
        (mul_le_mul_of_nonneg_left (hG_bound t ht V₂ hV₂) (norm_nonneg _))
    linarith
  have hU_diff : ‖U₁ - U₂‖ ≤ (1 + L_1 * L_2) * ‖V₁ - V₂‖ := by
    rw [pdaeProductSpace_norm_eq]
    have hfst : (U₁ - U₂).fst = V₁ - V₂ := rfl
    have hsnd : (U₁ - U₂).snd = L.symm (G t V₁) - L.symm (G t V₂) := rfl
    rw [hfst, hsnd, ← map_sub]
    have hL1 : ‖L.symm (G t V₁ - G t V₂)‖ ≤ L_1 * (L_2 * ‖V₁ - V₂‖) :=
      (ContinuousLinearMap.le_opNorm (L.symm : H →L[ℝ] S) (G t V₁ - G t V₂)).trans
        (mul_le_mul_of_nonneg_left (hG_l t ht V₁ V₂ hV₁ hV₂) (norm_nonneg _))
    calc ‖V₁ - V₂‖ + ‖L.symm (G t V₁ - G t V₂)‖
        ≤ ‖V₁ - V₂‖ + L_1 * (L_2 * ‖V₁ - V₂‖) := by linarith
      _ = (1 + L_1 * L_2) * ‖V₁ - V₂‖ := by ring
  calc ‖reducedPDAEOperator F L G t V₁ - reducedPDAEOperator F L G t V₂‖
      = ‖F t U₁ - F t U₂‖ := rfl
    _ ≤ L_F * ‖U₁ - U₂‖ := hF_l t ht U₁ U₂ hU₁_norm hU₂_norm
    _ ≤ L_F * ((1 + L_1 * L_2) * ‖V₁ - V₂‖) := mul_le_mul_of_nonneg_left hU_diff hL_F
    _ = (L_F * (1 + L_1 * L_2)) * ‖V₁ - V₂‖ := by ring

/-- Equivalence on `[0, T]` between PDAE mild solutions `U = (V, w)` and mild solutions `V` of
the reduced Cauchy problem with `w(t) = L⁻¹ G(t, V(t))` ([Benabdallah--Souilah, Section 3]). -/
theorem isPDAEMildSolOn_iff_reduced
    {S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {F : ℝ → PDAEProductSpace E S → E} {L : S ≃L[ℝ] H} {G : ℝ → E → H}
    (hG_cont : IsTimeContinuous G) (hG_lip : IsLocallyLipUniformOnBounded G)
    {V₀ : E} {T : ℝ} {U : ℝ → PDAEProductSpace E S} :
    IsPDAEMildSolOn S_sg F (L : S →L[ℝ] H) G V₀ T U ↔
      IsSemilinearMildSolOn S_sg (reducedPDAEOperator F L G) V₀ T (fun t => (U t).fst) ∧
        ∀ t ∈ Icc 0 T, (U t).snd = L.symm (G t (U t).fst) := by
  constructor
  · rintro ⟨_, hV_mild, halg⟩
    have hw_eq : ∀ t ∈ Icc 0 T, (U t).snd = L.symm (G t (U t).fst) := fun t ht => by
      have h1 : L.symm (L (U t).snd) = L.symm (G t (U t).fst) := congrArg L.symm (halg t ht)
      simpa using h1
    refine ⟨⟨hV_mild.1, fun t ht => ?_⟩, hw_eq⟩
    rw [hV_mild.2 t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simp [reducedPDAEOperator, hw_eq s hs_mem]
  · rintro ⟨hV_red, hw_eq⟩
    have hw_cont : ContinuousOn (fun t => (U t).snd) (Icc 0 T) :=
      (L.symm.continuous.comp_continuousOn
        (hG_cont.continuousOn_comp hG_lip hV_red.1 (fun _ hs => hs.1))).congr
        (fun t ht => hw_eq t ht)
    have hU_cont : ContinuousOn U (Icc 0 T) :=
      (WithLp.prod_continuous_toLp (p := 1) (α := E) (β := S)).continuousOn.comp
        (hV_red.1.prodMk hw_cont) (fun _ _ => mem_univ _)
    refine ⟨hU_cont, ⟨hV_red.1, fun t ht => ?_⟩, fun t ht => ?_⟩
    · rw [hV_red.2 t ht]; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      simp [reducedPDAEOperator, hw_eq s hs_mem]
    · simp [hw_eq t ht]

/-- Equivalence on `[0, tmax)` between PDAE mild solutions `U = (V, w)` and mild solutions `V`
of the reduced Cauchy problem with `w(t) = L⁻¹ G(t, V(t))`. -/
theorem isPDAEMildSolIco_iff_reduced
    {S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E}
    {F : ℝ → PDAEProductSpace E S → E} {L : S ≃L[ℝ] H} {G : ℝ → E → H}
    (hG_cont : IsTimeContinuous G) (hG_lip : IsLocallyLipUniformOnBounded G)
    {V₀ : E} {tmax : WithTop ℝ≥0} {U : ℝ → PDAEProductSpace E S} :
    IsPDAEMildSolIco S_sg F (L : S →L[ℝ] H) G V₀ tmax U ↔
      IsSemilinearMildSolIco S_sg (reducedPDAEOperator F L G) V₀ tmax (fun t => (U t).fst) ∧
        ∀ t, InHalfOpenNNReal t tmax → (U t).snd = L.symm (G t (U t).fst) := by
  constructor
  · intro hU
    refine ⟨fun T hT => ((isPDAEMildSolOn_iff_reduced hG_cont hG_lip).mp (hU T hT)).1, ?_⟩
    rintro t ⟨r, rfl, hrt⟩
    exact ((isPDAEMildSolOn_iff_reduced hG_cont hG_lip).mp (hU r hrt)).2 r
      ⟨r.coe_nonneg, le_rfl⟩
  · rintro ⟨hV_red, hw_eq⟩ T hT
    refine (isPDAEMildSolOn_iff_reduced hG_cont hG_lip).mpr ⟨hV_red T hT, fun t ht => ?_⟩
    exact hw_eq t ⟨⟨t, ht.1⟩, rfl,
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp ht.2)) hT⟩

end Reduction

/-! ## Existence and Uniqueness of Maximal Local Mild Solutions (`Theorem 3.1`) -/

section MainTheorem

variable {E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Theorem 3.1** of Benabdallah and Souilah:
Let `F : ℝ_+ × X → E` and `G : ℝ_+ × E → H` be continuous in `t ≥ 0` and locally Lipschitz in
`U` and `V`, uniformly in `t` on bounded intervals. Let `L : S ≃L[ℝ] H` be a continuous linear
equivalence, and let `S_sg` be a `C₀`-semigroup on `E`. Then for every `V₀ ∈ E`, there exists
`0 < tmax ≤ +∞` and a unique maximal mild solution `U = (V, w) ∈ C([0, tmax), X)` to the
abstract PDAE in Equation (4). Moreover, if `tmax < +∞`, then `lim_{t → tmax⁻} ‖V(t)‖_E = +∞`
(and hence `lim_{t → tmax⁻} ‖U(t)‖_X = +∞`). -/
theorem existsUnique_maximal_pdaeMildSol
    (S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    {F : ℝ → PDAEProductSpace E S → E}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    (L : S ≃L[ℝ] H)
    {G : ℝ → E → H}
    (hG_cont : IsTimeContinuous G) (hG_lip : IsLocallyLipUniformOnBounded G)
    (V₀ : E) :
    ∃ (tmax : WithTop ℝ≥0) (U : ℝ → PDAEProductSpace E S),
      0 < tmax ∧
      (∀ t, ¬InHalfOpenNNReal t tmax → U t = 0) ∧
      IsPDAEMildSolIco S_sg F (L : S →L[ℝ] H) G V₀ tmax U ∧
      (∀ (tmax' : WithTop ℝ≥0) (U' : ℝ → PDAEProductSpace E S),
        IsPDAEMildSolIco S_sg F (L : S →L[ℝ] H) G V₀ tmax' U' →
          tmax' ≤ tmax ∧ ∀ t, InHalfOpenNNReal t tmax' → U' t = U t) ∧
      (∀ Tmax : ℝ≥0, tmax = (Tmax : WithTop ℝ≥0) →
        Tendsto (fun t => ‖(U t).fst‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop ∧
        Tendsto (fun t => ‖U t‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop) := by
  classical
  obtain ⟨tmax, V, htmax_pos, hV_zero, hV_sol, hV_max, hV_blowup⟩ :=
    existsUnique_maximal_semilinearMildSol S_sg
      (isTimeContinuous_reducedPDAEOperator hF_cont hF_lip hG_cont)
      (isLocallyLipUniformOnBounded_reducedPDAEOperator hF_lip hG_cont hG_lip)
      V₀
  let U : ℝ → PDAEProductSpace E S := fun t =>
    if InHalfOpenNNReal t tmax then WithLp.toLp 1 (V t, L.symm (G t (V t))) else 0
  have hU_fst : ∀ t, (U t).fst = V t := fun t => by
    by_cases ht : InHalfOpenNNReal t tmax
    · simp only [U, ht, ↓reduceIte, WithLp.toLp_fst]
    · simp only [U, ht, ↓reduceIte, WithLp.zero_fst]; exact (hV_zero t ht).symm
  have hU_snd : ∀ t, InHalfOpenNNReal t tmax → (U t).snd = L.symm (G t (U t).fst) := by
    intro t ht
    simp only [U, ht, ↓reduceIte, WithLp.toLp_snd, WithLp.toLp_fst]
  have hU_sol : IsPDAEMildSolIco S_sg F (L : S →L[ℝ] H) G V₀ tmax U :=
    (isPDAEMildSolIco_iff_reduced hG_cont hG_lip).mpr
      ⟨by simpa only [hU_fst] using hV_sol, hU_snd⟩
  refine ⟨tmax, U, htmax_pos, fun t ht => by simp only [U, ht, ↓reduceIte], hU_sol, ?_, ?_⟩
  · intro tmax' U' hU'
    obtain ⟨hV'_red, hw'_eq⟩ := (isPDAEMildSolIco_iff_reduced hG_cont hG_lip).mp hU'
    obtain ⟨hle, hV'_agree⟩ := hV_max tmax' (fun t => (U' t).fst) hV'_red
    refine ⟨hle, fun t ht' => ?_⟩
    have ht : InHalfOpenNNReal t tmax := ht'.mono hle
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (U' t).fst = (U t).fst
      rw [hU_fst t]; exact hV'_agree t ht'
    · change (U' t).snd = (U t).snd
      rw [hw'_eq t ht', hU_snd t ht, hU_fst t, hV'_agree t ht']
  · intro Tmax htmax_eq
    have hfst_tendsto :
        Tendsto (fun t => ‖(U t).fst‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop := by
      simpa only [hU_fst] using hV_blowup Tmax htmax_eq
    refine ⟨hfst_tendsto, tendsto_atTop_mono (fun t => pdaeProductSpace_fst_norm_le (U t))
      hfst_tendsto⟩

/-- **Theorem 3.1** stated directly in terms of an infinitesimal generator
`A : E →ₗ.[ℝ] E` of a `C₀`-semigroup on `E` and a continuous linear bijective operator
`L : S →L[ℝ] H` between Banach spaces `S` and `H` ([Benabdallah--Souilah, Theorem 3.1]). -/
theorem existsUnique_maximal_pdaeMildSol_of_generator [CompleteSpace S] [CompleteSpace H]
    (A : E →ₗ.[ℝ] E) (hA_gen : ∃ S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E,
      S_sg.generator = A)
    {F : ℝ → PDAEProductSpace E S → E}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    (L : S →L[ℝ] H) (hL_bij : Function.Bijective L)
    {G : ℝ → E → H}
    (hG_cont : IsTimeContinuous G) (hG_lip : IsLocallyLipUniformOnBounded G)
    (V₀ : E) :
    ∃ (S_sg : TauCeti.Semigroups.StronglyContinuousSemigroup E)
      (tmax : WithTop ℝ≥0) (U : ℝ → PDAEProductSpace E S),
      S_sg.generator = A ∧
      0 < tmax ∧
      (∀ t, ¬InHalfOpenNNReal t tmax → U t = 0) ∧
      IsPDAEMildSolIco S_sg F L G V₀ tmax U ∧
      (∀ (tmax' : WithTop ℝ≥0) (U' : ℝ → PDAEProductSpace E S),
        IsPDAEMildSolIco S_sg F L G V₀ tmax' U' →
          tmax' ≤ tmax ∧ ∀ t, InHalfOpenNNReal t tmax' → U' t = U t) ∧
      (∀ Tmax : ℝ≥0, tmax = (Tmax : WithTop ℝ≥0) →
        Tendsto (fun t => ‖(U t).fst‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop ∧
        Tendsto (fun t => ‖U t‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop) := by
  obtain ⟨S_sg, hS_gen⟩ := hA_gen
  let Leq : S ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL_bij.1) (LinearMap.range_eq_top.mpr hL_bij.2)
  have hLeq_coe : (Leq : S →L[ℝ] H) = L := by ext x; rfl
  obtain ⟨tmax, U, htmax, hzero, hsol, hmax, hblow⟩ :=
    existsUnique_maximal_pdaeMildSol S_sg hF_cont hF_lip Leq hG_cont hG_lip V₀
  rw [hLeq_coe] at hsol hmax
  exact ⟨S_sg, tmax, U, hS_gen, htmax, hzero, hsol, hmax, hblow⟩

end MainTheorem

end Papers.arxiv_2502_06454

end

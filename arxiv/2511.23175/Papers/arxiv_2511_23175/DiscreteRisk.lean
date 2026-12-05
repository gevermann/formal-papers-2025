module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import Papers.arxiv_2511_23175.QuantileExpectation

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Discrete $\alpha\text{--}\gamma$ Expectation, Minimax Representation, and Dual Polytope

This module formalizes Section 2.1 (discrete setting) of Chandra and Tawarmalani
(`arXiv:2511.23175v1`, `Manuscript.tex`, lines 729–883), built
on canonical `ProbabilityTheory.IsProbDist`, `finCdf`, `finVaR`, `finCVaR`, and
`Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn`.

## Main declarations

* `Papers.«arxiv-2511.23175».weightPolytope`, `stPolytope`: primal weight polytope and dual
  `(s, θ)`-polyhedron.
* `Papers.«arxiv-2511.23175».discTailIntegral`, `discUpperExp`, `discRangeExp`: discrete tail
  integral, upper expectation $\mathbb{E}_{\beta-1}$, and range-expectation splitting.
* `Papers.«arxiv-2511.23175».discTailIntegral_eq_mul_finCVaR`, `discUpperExp_eq_finCVaR`,
  `discRangeExp_eq_rangeExpectation`: bridges to `finCVaR` and `rangeExpectation`.
* `Papers.«arxiv-2511.23175».bilinearRangeKernel`, `discRangeExp_eq_maximin_and_minimax`:
  minimax problem `(8)` and Sion interchange.
* `Papers.«arxiv-2511.23175».dualInnerObj`, `sInf_dualInnerObj_stPolytope`,
  `discRangeExp_eq_sInf_dualInnerObj`, `exists_dualInnerObj_optimal`: dual `(9)` and `(11)`.

## Source correspondence

* Assumption `\label{assumption_discrete}` (line 730): finite `ι` and `IsProbDist p`.
* Equations `(5)`–`(7)` (`\label{LP_for_E_a1}`–`\label{eq:Exp_comp_alt_method}`, lines 739–759):
  `weightPolytope`, `discTailIntegral`, `discUpperExp`, `discRangeExp`.
* Equation `(8)` (`\label{eq:Exp_as_max_min_prob}`, lines 840–848): `bilinearRangeKernel`,
  `discRangeExp_eq_maximin_and_minimax`.
* Equations `(9)`–`(11)` (`\label{eq:dual_inner_max}`–`\label{eq:dual_E_a_g}`, lines 856–880):
  `stPolytope`, `dualInnerObj`, `sInf_dualInnerObj_stPolytope`,
  `discRangeExp_eq_sInf_dualInnerObj`, `exists_dualInnerObj_optimal`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Weight polytope, dual `(s, θ)` polyhedron, and discrete expectations -/

section DiscreteRiskDefs

variable {ι : Type*}

/-- The **weight polytope** $\mathcal{W}(p, \beta) = \{w \in [0, 1]^\iota : \sum_i w_i p_i =
1 - \beta\}$ for a probability weight vector $p$ and quantile level $\beta$. -/
def weightPolytope [Fintype ι] (p : ι → ℝ) (β : ℝ) : Set (ι → ℝ) :=
  {w | (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, w i * p i = 1 - β}

/-- Unfolding identity for `weightPolytope`. -/
lemma weightPolytope_def [Fintype ι] (p : ι → ℝ) (β : ℝ) :
    weightPolytope p β = {w | (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, w i * p i = 1 - β} :=
  rfl

/-- Membership characterization for `weightPolytope`. -/
@[simp, grind =]
lemma mem_weightPolytope_iff [Fintype ι] {p : ι → ℝ} {β : ℝ} {w : ι → ℝ} :
    w ∈ weightPolytope p β ↔ (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, w i * p i = 1 - β :=
  Iff.rfl

/-- The **dual $(s, \theta)$-polyhedron** $\mathscr{P}(p, T) = \{(s, \theta) : \theta_i + s p_i
\ge p_i T_i,\; \theta_i \ge 0\}$ associated with weights $p$ and realizations $T$. -/
def stPolytope (p T : ι → ℝ) : Set (ℝ × (ι → ℝ)) :=
  {q | (∀ i, p i * T i ≤ q.2 i + q.1 * p i) ∧ ∀ i, 0 ≤ q.2 i}

/-- Unfolding identity for `stPolytope`. -/
lemma stPolytope_def (p T : ι → ℝ) :
    stPolytope p T = {q | (∀ i, p i * T i ≤ q.2 i + q.1 * p i) ∧ ∀ i, 0 ≤ q.2 i} :=
  rfl

/-- Membership characterization for `stPolytope`. -/
@[simp, grind =]
lemma mem_stPolytope_iff {p T : ι → ℝ} {q : ℝ × (ι → ℝ)} :
    q ∈ stPolytope p T ↔ (∀ i, p i * T i ≤ q.2 i + q.1 * p i) ∧ ∀ i, 0 ≤ q.2 i :=
  Iff.rfl

/-- Unnormalized tail integral $\sup_{w \in \mathcal{W}(p, \beta)} \sum_i T_i w_i p_i$, equal to
$(1 - \beta)\mathbb{E}_{\beta-1}[T]$ for $\beta \in [0, 1]$ (including $0$ at $\beta = 1$). -/
noncomputable def discTailIntegral [Fintype ι] (p : ι → ℝ) (β : ℝ) (T : ι → ℝ) : ℝ :=
  sSup ((fun w ↦ ∑ i, T i * w i * p i) '' weightPolytope p β)

/-- Unfolding identity for `discTailIntegral`. -/
lemma discTailIntegral_def [Fintype ι] (p : ι → ℝ) (β : ℝ) (T : ι → ℝ) :
    discTailIntegral p β T = sSup ((fun w ↦ ∑ i, T i * w i * p i) '' weightPolytope p β) :=
  rfl

/-- Discrete upper expectation $\mathbb{E}_{\beta-1}[T]$ defined as
`(1 - \beta)⁻¹ * discTailIntegral p \beta T`. -/
noncomputable def discUpperExp [Fintype ι] (p : ι → ℝ) (β : ℝ) (T : ι → ℝ) : ℝ :=
  (1 - β)⁻¹ * discTailIntegral p β T

/-- Unfolding identity for `discUpperExp`. -/
lemma discUpperExp_def [Fintype ι] (p : ι → ℝ) (β : ℝ) (T : ι → ℝ) :
    discUpperExp p β T = (1 - β)⁻¹ * discTailIntegral p β T :=
  rfl

/-- Discrete $\alpha\text{--}\gamma$ expectation $\mathbb{E}_{\alpha-\gamma}[T]$ defined via the
tail-integral difference
`(\gamma - \alpha)⁻¹ * (discTailIntegral p \alpha T - discTailIntegral p \gamma T)`. -/
noncomputable def discRangeExp [Fintype ι] (p : ι → ℝ) (α γ : ℝ) (T : ι → ℝ) : ℝ :=
  (γ - α)⁻¹ * (discTailIntegral p α T - discTailIntegral p γ T)

/-- Unfolding identity for `discRangeExp`. -/
lemma discRangeExp_def [Fintype ι] (p : ι → ℝ) (α γ : ℝ) (T : ι → ℝ) :
    discRangeExp p α γ T = (γ - α)⁻¹ * (discTailIntegral p α T - discTailIntegral p γ T) :=
  rfl

/-- Two-stage minimax kernel $g(w, w') = (\gamma - \alpha)^{-1} \sum_i T_i p_i (w_i - w'_i)$,
ordered `(w', w)` to match `GameTheory.maximinValue` (`sup_w inf_{w'}`). -/
noncomputable def bilinearRangeKernel [Fintype ι] (p : ι → ℝ) (α γ : ℝ) (T : ι → ℝ)
    (w' w : ι → ℝ) : ℝ :=
  (γ - α)⁻¹ * (∑ i, T i * w i * p i - ∑ i, T i * w' i * p i)

/-- Unfolding identity for `bilinearRangeKernel`. -/
lemma bilinearRangeKernel_def [Fintype ι] (p : ι → ℝ) (α γ : ℝ) (T : ι → ℝ) (w' w : ι → ℝ) :
    bilinearRangeKernel p α γ T w' w =
      (γ - α)⁻¹ * (∑ i, T i * w i * p i - ∑ i, T i * w' i * p i) :=
  rfl

/-- Dualized inner objective
`(\gamma - \alpha)⁻¹ * ((1 - \alpha) * s + \sum_i \theta_i - \sum_i T_i p_i w'_i)`. -/
noncomputable def dualInnerObj [Fintype ι] (p : ι → ℝ) (α γ : ℝ) (T : ι → ℝ)
    (w' : ι → ℝ) (s : ℝ) (θ : ι → ℝ) : ℝ :=
  (γ - α)⁻¹ * ((1 - α) * s + ∑ i, θ i - ∑ i, T i * p i * w' i)

/-- Unfolding identity for `dualInnerObj`. -/
lemma dualInnerObj_def [Fintype ι] (p : ι → ℝ) (α γ : ℝ) (T : ι → ℝ) (w' : ι → ℝ) (s : ℝ)
    (θ : ι → ℝ) :
    dualInnerObj p α γ T w' s θ =
      (γ - α)⁻¹ * ((1 - α) * s + ∑ i, θ i - ∑ i, T i * p i * w' i) :=
  rfl

end DiscreteRiskDefs

/-! ### Geometric properties of `weightPolytope` and `stPolytope` -/

section PolytopeProperties

variable {ι : Type*}

/-- For `β ∈ [0, 1]` and `∑ i, p i = 1`, the constant vector `fun _ ↦ 1 - β` lies in
`weightPolytope p β`, so `weightPolytope p β` is nonempty. -/
lemma const_mem_weightPolytope [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : (fun _ : ι ↦ 1 - β) ∈ weightPolytope p β := by
  refine ⟨fun _ ↦ ⟨sub_nonneg.mpr hβ.2, sub_le_self 1 hβ.1⟩, ?_⟩
  rw [← Finset.mul_sum, hsum, mul_one]

/-- Nonemptiness of `weightPolytope p β` when `∑ i, p i = 1` and `β ∈ [0, 1]`. -/
lemma nonempty_weightPolytope [Fintype ι] {p : ι → ℝ} (hsum : ∑ i, p i = 1) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : (weightPolytope p β).Nonempty :=
  ⟨_, const_mem_weightPolytope hsum hβ⟩

/-- Convexity of `weightPolytope p β`. -/
theorem convex_weightPolytope [Fintype ι] (p : ι → ℝ) (β : ℝ) :
    Convex ℝ (weightPolytope p β) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact (convex_Icc (0 : ℝ) 1) (hu.1 i) (hv.1 i) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, (a * u i + b * v i) * p i
        = a * (∑ i, u i * p i) + b * (∑ i, v i * p i) := by
            simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = a * (1 - β) + b * (1 - β) := by rw [hu.2, hv.2]
      _ = 1 - β := by rw [← add_mul, hab, one_mul]

private lemma continuous_sum_mul [Fintype ι] (a : ι → ℝ) :
    Continuous fun w : ι → ℝ ↦ ∑ i, w i * a i := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((continuous_apply j).mul continuous_const).add ih

/-- Closedness of `weightPolytope p β` in `ι → ℝ`. -/
theorem isClosed_weightPolytope [Fintype ι] (p : ι → ℝ) (β : ℝ) :
    IsClosed (weightPolytope p β) := by
  have heq : weightPolytope p β =
      (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) ∩
        {w : ι → ℝ | ∑ i, w i * p i = 1 - β} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, mem_weightPolytope_iff]
  rw [heq]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter
    (isClosed_eq (continuous_sum_mul p) continuous_const)

/-- Compactness of `weightPolytope p β` in `ι → ℝ`. -/
theorem isCompact_weightPolytope [Fintype ι] (p : ι → ℝ) (β : ℝ) :
    IsCompact (weightPolytope p β) := by
  have hsub : weightPolytope p β ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 :=
    fun _ hw i _ ↦ hw.1 i
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_weightPolytope p β) hsub

/-- Canonical feasible solution `(Finset.univ.sup' hn T, 0)` of `stPolytope p T` when `p ≥ 0`. -/
lemma sup'_zero_mem_stPolytope [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (T : ι → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty T, (0 : ι → ℝ)) ∈ stPolytope p T := by
  refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
  dsimp only
  rw [Pi.zero_apply, zero_add, mul_comm (Finset.univ.sup' Finset.univ_nonempty T)]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' T (Finset.mem_univ i)) (hp i)

/-- Nonemptiness of `stPolytope p T`. -/
lemma nonempty_stPolytope (p T : ι → ℝ) : (stPolytope p T).Nonempty :=
  ⟨(0, fun i ↦ max (p i * T i) 0),
    fun i ↦ by simp only [zero_mul, add_zero, le_max_left], fun i ↦ le_max_right _ _⟩

/-- Convexity of `stPolytope p T`. -/
theorem convex_stPolytope (p T : ι → ℝ) : Convex ℝ (stPolytope p T) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hq₁.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hq₂.1 i) hb
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    calc p i * T i = a * (p i * T i) + b * (p i * T i) := by
            rw [← add_mul, hab, one_mul]
      _ ≤ a * (q₁.2 i + q₁.1 * p i) + b * (q₂.2 i + q₂.1 * p i) := add_le_add h1 h2
      _ = (a * q₁.2 i + b * q₂.2 i) + (a * q₁.1 + b * q₂.1) * p i := by ring
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hq₁.2 i)) (mul_nonneg hb (hq₂.2 i))

end PolytopeProperties

/-! ### Weak duality, primal–dual attainment, and `finCVaR` / `rangeExpectation` bridges -/

section PrimalDualAndBridges

variable {ι : Type*}

/-- **Weak LP duality** between `weightPolytope p β` and `stPolytope p T`:
`\sum_i T_i w_i p_i ≤ (1 - \beta) s + \sum_i \theta_i`. -/
theorem sum_mul_weight_le_dual [Fintype ι] {p T : ι → ℝ} {β : ℝ} {w : ι → ℝ}
    {q : ℝ × (ι → ℝ)} (hw : w ∈ weightPolytope p β) (hq : q ∈ stPolytope p T) :
    ∑ i, T i * w i * p i ≤ (1 - β) * q.1 + ∑ i, q.2 i := by
  have hterm : ∀ i, T i * w i * p i ≤ q.2 i + q.1 * (w i * p i) := fun i ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hq.1 i) (hw.1 i).1
    have h2 := mul_le_mul_of_nonneg_right (hw.1 i).2 (hq.2 i)
    linarith
  calc ∑ i, T i * w i * p i
      ≤ ∑ i, (q.2 i + q.1 * (w i * p i)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (1 - β) * q.1 + ∑ i, q.2 i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2]; ring

/-- Boundedness above of the primal LP objective over `weightPolytope p β` when `p ≥ 0`. -/
lemma bddAbove_weightPolytope_obj [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (β : ℝ) (T : ι → ℝ) :
    BddAbove ((fun w ↦ ∑ i, T i * w i * p i) '' weightPolytope p β) := by
  refine ⟨(1 - β) * Finset.univ.sup' Finset.univ_nonempty T + ∑ _ : ι, (0 : ℝ), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact sum_mul_weight_le_dual hw (sup'_zero_mem_stPolytope hp T)

private lemma sum_indicator_eq_sum_filter [Fintype ι] (p : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] :
    (∑ i : ι, {i | P i}.indicator p i) = ∑ i ∈ Finset.univ.filter P, p i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P (fun i ↦ {i | P i}.indicator p i)]
  have h1 : ∑ i ∈ Finset.univ.filter P, {i | P i}.indicator p i =
      ∑ i ∈ Finset.univ.filter P, p i :=
    Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (Finset.mem_filter.mp hi).2 p
  have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), {i | P i}.indicator p i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 p
  rw [h1, h2, add_zero]

private lemma exists_finVaR_primalDual [Fintype ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (T : ι → ℝ) :
    ∃ w ∈ weightPolytope p β,
      (finVaR p β T, fun i ↦ p i * max (T i - finVaR p β T) 0) ∈ stPolytope p T ∧
      ∑ i, T i * w i * p i =
        (1 - β) * finVaR p β T + ∑ i, p i * max (T i - finVaR p β T) 0 := by
  classical
  have : Nonempty ι := hp.nonempty
  set s := finVaR p β T
  let above := Finset.univ.filter fun i ↦ s < T i
  let eqSet := Finset.univ.filter fun i ↦ T i = s
  let below := Finset.univ.filter fun i ↦ T i < s
  let M_above := ∑ i ∈ above, p i
  let M_eq := ∑ i ∈ eqSet, p i
  have hle_sum : finCdf p T s = ∑ i ∈ Finset.univ.filter (fun i ↦ T i ≤ s), p i := by
    rw [finCdf_apply, sum_indicator_eq_sum_filter]
  have hpart1 : (∑ i ∈ Finset.univ.filter (fun i ↦ T i ≤ s), p i) + M_above = 1 := by
    have hnot : above = Finset.univ.filter (fun i ↦ ¬ T i ≤ s) := by ext i; simp [above, not_le]
    dsimp only [M_above]; rw [hnot, Finset.sum_filter_add_sum_filter_not, hp.sum_eq_one]
  have hpart2 : (∑ i ∈ below, p i) + (M_above + M_eq) = 1 := by
    have hdisj : Disjoint below eqSet := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1.ne h2
    have hunion : Finset.univ.filter (fun i ↦ T i ≤ s) = below ∪ eqSet := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        below, eqSet]; exact le_iff_lt_or_eq
    linarith [Finset.sum_union hdisj (f := p) |>.symm.trans (by rw [← hunion])]
  have hMa_le : M_above ≤ 1 - β := by linarith [le_finCdf_finVaR hp ⟨hβ0, hβ1.le⟩ T, hle_sum]
  have hlt_lt : ∑ i ∈ below, p i < β := by
    simpa only [below, ← sum_indicator_eq_sum_filter p (fun i ↦ T i < s)] using
      sum_lt_finVaR_lt hp ⟨hβ0, hβ1.le⟩ T
  have hMeq_pos : 0 < M_eq := by linarith
  let t := (1 - β - M_above) / M_eq
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hMa_le) hMeq_pos.le
  have ht1 : t ≤ 1 := (div_le_one hMeq_pos).mpr (by linarith)
  let w : ι → ℝ := fun i ↦ if s < T i then 1 else if T i = s then t else 0
  let θ : ι → ℝ := fun i ↦ p i * max (T i - s) 0
  have hw_mem : w ∈ weightPolytope p β := by
    refine ⟨fun i ↦ by dsimp only [w]; split_ifs <;> exact ⟨by linarith, by linarith⟩, ?_⟩
    have hsplit : ∀ i : ι, w i * p i =
        (if s < T i then p i else 0) + (if T i = s then t * p i else 0) := fun i ↦ by
      dsimp only [w]
      by_cases hgt : s < T i <;> by_cases heq : T i = s <;> simp_all
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [show (∑ i ∈ eqSet, t * p i) = t * M_eq from (Finset.mul_sum _ _ _).symm]
    dsimp only [t, M_above, above, eqSet]
    rw [div_mul_cancel₀ _ hMeq_pos.ne']; ring
  have hq_mem : (s, θ) ∈ stPolytope p T := by
    refine ⟨fun i ↦ ?_, fun i ↦ mul_nonneg (hp.nonneg i) (le_max_right _ _)⟩
    have h := mul_le_mul_of_nonneg_left (le_max_left (T i - s) 0) (hp.nonneg i)
    dsimp only [θ]; linarith
  refine ⟨w, hw_mem, hq_mem, ?_⟩
  calc ∑ i, T i * w i * p i
      = ∑ i, (s * (w i * p i) + θ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w, θ]
          by_cases hgt : s < T i
          · simp [hgt, max_eq_left (sub_nonneg.mpr hgt.le)]; ring
          · by_cases heq : T i = s
            · simp [heq]; ring
            · simp [hgt, heq, max_eq_right (sub_nonpos.mpr (le_of_not_gt hgt))]
    _ = (1 - β) * s + ∑ i, θ i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_mem.2]; ring

/-- Explicit primal–dual optimal pair `(w*, (s*, θ*))` for `weightPolytope p β` and
`stPolytope p T` when `IsProbDist p` and `β ∈ [0, 1]`, with `s* = finVaR p β T` and
`θ* i = p i * max (T i - s*) 0` when `β ∈ (0, 1)`. -/
theorem exists_primalDualOptimal_weightPolytope [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (T : ι → ℝ) :
    ∃ w ∈ weightPolytope p β, ∃ q ∈ stPolytope p T,
      ∑ i, T i * w i * p i = (1 - β) * q.1 + ∑ i, q.2 i := by
  rcases hβ.1.eq_or_lt with rfl | hβ0
  · let s := Finset.univ.inf' Finset.univ_nonempty T
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp [hp.sum_eq_one]⟩,
      (s, fun i ↦ p i * (T i - s)), ⟨fun i ↦ by ring_nf; rfl, fun i ↦ mul_nonneg (hp.nonneg i)
        (sub_nonneg.mpr (Finset.inf'_le T (Finset.mem_univ i)))⟩, ?_⟩
    simp only [sub_zero, one_mul, mul_one]
    calc ∑ i, T i * p i = s * (∑ i, p i) + ∑ i, p i * (T i - s) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = s + ∑ i, p i * (T i - s) := by rw [hp.sum_eq_one, mul_one]
  · rcases hβ.2.eq_or_lt with rfl | hβ1
    · refine ⟨fun _ ↦ 0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩,
        _, sup'_zero_mem_stPolytope hp.nonneg T, by simp⟩
    · obtain ⟨w, hw, hq, heq⟩ := exists_finVaR_primalDual hp hβ0 hβ1 T
      exact ⟨w, hw, _, hq, heq⟩

private lemma discTailIntegral_eq_of_primalDual [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} {T w : ι → ℝ} {q : ℝ × (ι → ℝ)}
    (hw : w ∈ weightPolytope p β) (hq : q ∈ stPolytope p T)
    (heq : ∑ i, T i * w i * p i = (1 - β) * q.1 + ∑ i, q.2 i) :
    discTailIntegral p β T = ∑ i, T i * w i * p i ∧
      discTailIntegral p β T = (1 - β) * q.1 + ∑ i, q.2 i := by
  have hP : discTailIntegral p β T = ∑ i, T i * w i * p i := by
    refine le_antisymm ?_ (le_csSup (bddAbove_weightPolytope_obj hp.nonneg β T) ⟨w, hw, rfl⟩)
    refine csSup_le ⟨_, ⟨w, hw, rfl⟩⟩ ?_
    rintro _ ⟨w', hw', rfl⟩
    exact (sum_mul_weight_le_dual hw' hq).trans_eq heq.symm
  exact ⟨hP, hP.trans heq⟩

/-- Attainment of `discTailIntegral p β T`: there exist `w ∈ weightPolytope p β` and
`q ∈ stPolytope p T` realizing `discTailIntegral p β T`. -/
theorem exists_optimal_discTailIntegral [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (T : ι → ℝ) :
    ∃ w ∈ weightPolytope p β, ∃ q ∈ stPolytope p T,
      ∑ i, T i * w i * p i = discTailIntegral p β T ∧
        (1 - β) * q.1 + ∑ i, q.2 i = discTailIntegral p β T := by
  obtain ⟨w, hw, q, hq, heq⟩ := exists_primalDualOptimal_weightPolytope hp hβ T
  obtain ⟨hP, hD⟩ := discTailIntegral_eq_of_primalDual hp hw hq heq
  exact ⟨w, hw, q, hq, hP.symm, hD.symm⟩

/-- Dual infimum formula for `discTailIntegral`: for `β ∈ [0, 1]` and `IsProbDist p`,
`discTailIntegral p β T = sInf ((fun q ↦ (1 - β) * q.1 + ∑ i, q.2 i) '' stPolytope p T)`. -/
theorem discTailIntegral_eq_sInf_stPolytope [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (T : ι → ℝ) :
    discTailIntegral p β T =
      sInf ((fun q : ℝ × (ι → ℝ) ↦ (1 - β) * q.1 + ∑ i, q.2 i) '' stPolytope p T) := by
  obtain ⟨w, hw, q, hq, hP, hD⟩ := exists_optimal_discTailIntegral hp hβ T
  refine le_antisymm (le_csInf ((nonempty_stPolytope p T).image _) ?_) ?_
  · rintro _ ⟨q', hq', rfl⟩
    exact hP.symm.trans_le (sum_mul_weight_le_dual hw hq')
  · have hmem : (1 - β) * q.1 + ∑ i, q.2 i ∈
        (fun q : ℝ × (ι → ℝ) ↦ (1 - β) * q.1 + ∑ i, q.2 i) '' stPolytope p T :=
      ⟨q, hq, rfl⟩
    refine (csInf_le ?_ hmem).trans_eq hD
    refine ⟨discTailIntegral p β T, ?_⟩
    rintro _ ⟨q', hq', rfl⟩
    exact hP.symm.trans_le (sum_mul_weight_le_dual hw hq')

/-- At `β = 1`, `discTailIntegral p 1 T = 0` when `IsProbDist p`. -/
theorem discTailIntegral_one [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) (T : ι → ℝ) :
    discTailIntegral p 1 T = 0 := by
  have : Nonempty ι := hp.nonempty
  obtain ⟨w, hw, q, _, hP, hD⟩ :=
    exists_optimal_discTailIntegral hp ⟨zero_le_one, le_rfl⟩ T
  have hw0 : ∀ i, w i * p i = 0 := fun i ↦ by
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ w j * p j := fun j _ ↦
      mul_nonneg (hw.1 j).1 (hp.nonneg j)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hw.2.trans (sub_self 1)) i
      (Finset.mem_univ i)
  calc discTailIntegral p 1 T = ∑ i, T i * w i * p i := hP.symm
    _ = ∑ i, T i * (w i * p i) := by refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hw0 i, mul_zero]

/-- Tail integral bridge: for `β ∈ [0, 1)` and `IsProbDist p`,
`discTailIntegral p β T = (1 - β) * finCVaR p β T`. -/
theorem discTailIntegral_eq_mul_finCVaR [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (T : ι → ℝ) :
    discTailIntegral p β T = (1 - β) * finCVaR p β T := by
  rcases hβ.1.eq_or_lt with rfl | hβ0
  · obtain ⟨w, hw, _, _, hP, _⟩ :=
      exists_optimal_discTailIntegral hp ⟨le_rfl, zero_le_one⟩ T
    have hw_eq : ∀ i, w i * p i = p i := fun i ↦ by
      have h0 : ∑ j, (1 - w j) * p j = 0 := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hp.sum_eq_one, hw.2]; ring
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (1 - w j) * p j := fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (hw.1 j).2) (hp.nonneg j)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
      linarith
    rw [← hP, sub_zero, one_mul, finCVaR_of_nonpos p le_rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, hw_eq i, mul_comm]
  · have hβIoo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ0, hβ.2⟩
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    obtain ⟨w, hw, hq, heq⟩ := exists_finVaR_primalDual hp hβ0 hβ.2 T
    have hD := (discTailIntegral_eq_of_primalDual hp hw hq heq).2
    rw [hD, finCVaR_of_mem_Ioo p hβIoo T, mul_add, mul_inv_cancel_left₀ h1β.ne']

/-- Bridge between discrete upper expectation `discUpperExp` and `ProbabilityTheory.finCVaR`
for `β ∈ [0, 1)`. -/
theorem discUpperExp_eq_finCVaR [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (T : ι → ℝ) :
    discUpperExp p β T = finCVaR p β T := by
  rw [discUpperExp_def, discTailIntegral_eq_mul_finCVaR hp hβ T,
    inv_mul_cancel_left₀ (sub_pos.mpr hβ.2).ne']

private lemma isProbabilityMeasure_map_toMeasure [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp : IsProbDist p) (T : ι → ℝ) :
    IsProbabilityMeasure (hp.toPMF.toMeasure.map T) := by
  have : Nonempty ι := hp.nonempty
  have : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite T).aemeasurable).mpr
    inferInstance

private lemma integrable_id_map_toMeasure [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp : IsProbDist p) (T : ι → ℝ) :
    Integrable id (hp.toPMF.toMeasure.map T) := by
  have : Nonempty ι := hp.nonempty
  have : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  exact (integrable_map_measure aestronglyMeasurable_id
    (measurable_of_finite T).aemeasurable).mpr Integrable.of_finite

private lemma mul_expectedShortfall_eq_discTailIntegral [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp : IsProbDist p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (T : ι → ℝ) :
    (1 - β) * expectedShortfall (hp.toPMF.toMeasure.map T) β = discTailIntegral p β T := by
  have : Nonempty ι := hp.nonempty
  rcases hβ.2.eq_or_lt with rfl | hβ1
  · simp [discTailIntegral_one hp T]
  · rw [discTailIntegral_eq_mul_finCVaR hp ⟨hβ.1, hβ1⟩ T]
    rcases hβ.1.eq_or_lt with rfl | hβ0
    · have : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
      rw [expectedShortfall_zero,
        integral_map (f := fun x : ℝ ↦ x) (measurable_of_finite T).aemeasurable
          aestronglyMeasurable_id,
        integral_fintype Integrable.of_finite, finCVaR_of_nonpos p le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
        hp.toReal_toPMF_apply, smul_eq_mul, mul_comm]
    · rw [← rvExpectedShortfall_apply, ← finCVaR_eq_rvExpectedShortfall hp ⟨hβ0, hβ1⟩ T]

/-- Bridge between discrete `discRangeExp p α γ T` and measure-theoretic `rangeExpectation` of the
pushforward distribution `hp.toPMF.toMeasure.map T` for `0 ≤ α < γ ≤ 1`. -/
theorem discRangeExp_eq_rangeExpectation [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α)
    (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    discRangeExp p α γ T = rangeExpectation (hp.toPMF.toMeasure.map T) α γ := by
  have : IsProbabilityMeasure (hp.toPMF.toMeasure.map T) :=
    isProbabilityMeasure_map_toMeasure hp T
  have hint := integrable_id_map_toMeasure hp T
  have hsplit := mul_rangeExpectation_eq_sub_expectedShortfall hint hα0 hαγ hγ1
  have hα_tail := mul_expectedShortfall_eq_discTailIntegral hp ⟨hα0, hαγ.le.trans hγ1⟩ T
  have hγ_tail := mul_expectedShortfall_eq_discTailIntegral hp ⟨hα0.trans hαγ.le, hγ1⟩ T
  have hmul_eq : (γ - α) * discRangeExp p α γ T =
      (γ - α) * rangeExpectation (hp.toPMF.toMeasure.map T) α γ := by
    rw [discRangeExp_def, mul_inv_cancel_left₀ (sub_pos.mpr hαγ).ne', hsplit, hα_tail, hγ_tail]
  exact mul_left_cancel₀ (sub_pos.mpr hαγ).ne' hmul_eq

end PrimalDualAndBridges

/-! ### Minimax representation, dual reformulation, and basic calculus -/

section MinimaxAndDual

variable {ι : Type*}

private lemma sSup_mul_sub_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hbdd : BddAbove (f '' S)) (b c : ℝ) (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * (f x - b)) '' S) = c * (sSup (f '' S) - b) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hS
    have himg : (fun x ↦ (0 : ℝ) * (f x - b)) '' S = {0} := by
      ext y; simp only [zero_mul, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, hx₀, h.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · have hbdd_sup : BddAbove ((fun y ↦ c * (f y - b)) '' S) := by
      refine ⟨c * (sSup (f '' S) - b), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_csSup hbdd ⟨y, hy, rfl⟩) b) hc_pos.le
    refine le_antisymm (csSup_le (hS.image _) ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_csSup hbdd ⟨y, hy, rfl⟩) b) hc_pos.le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hS.image f)
        (sub_lt_self (sSup (f '' S)) (div_pos hε hc_pos))
      have hmul : c * (sSup (f '' S) - ε / c) < c * f x := mul_lt_mul_of_pos_left hlt hc_pos
      rw [mul_sub, mul_div_cancel₀ _ hc_pos.ne'] at hmul
      linarith [le_csSup hbdd_sup ⟨x, hx, rfl⟩]

private lemma sInf_mul_sub_image {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hbdd : BddAbove (f '' S)) (a c : ℝ) (hc : 0 ≤ c) :
    sInf ((fun x ↦ c * (a - f x)) '' S) = c * (a - sSup (f '' S)) := by
  have hbdd' : BddAbove ((fun x ↦ c * (f x - a)) '' S) :=
    ⟨c * (sSup (f '' S) - a), by
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_csSup hbdd ⟨y, hy, rfl⟩) a) hc⟩
  have hlow : BddBelow ((fun x ↦ c * (a - f x)) '' S) :=
    ⟨-c * (sSup (f '' S) - a), by
      rintro _ ⟨y, hy, rfl⟩
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (le_csSup hbdd ⟨y, hy, rfl⟩) a) hc
      linarith⟩
  have heq : sInf ((fun x ↦ c * (a - f x)) '' S) = -sSup ((fun x ↦ c * (f x - a)) '' S) := by
    refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
    · rw [le_neg, csSup_le_iff hbdd' (hS.image _)]
      rintro _ ⟨x, hx, rfl⟩
      exact le_neg.mp ((csInf_le hlow ⟨x, hx, rfl⟩).trans_eq (by ring))
    · rintro _ ⟨y, hy, rfl⟩
      have h : c * (f y - a) ≤ sSup ((fun x ↦ c * (f x - a)) '' S) :=
        le_csSup hbdd' ⟨y, hy, rfl⟩
      linarith
  rw [heq, sSup_mul_sub_image hS f hbdd a c hc]; ring

private lemma sum_mul_affine_comb [Fintype ι] (T p u v : ι → ℝ) (a b : ℝ) :
    ∑ i, T i * (a * u i + b * v i) * p i =
      a * ∑ i, T i * u i * p i + b * ∑ i, T i * v i * p i := by
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuous_sum_mul_left [Fintype ι] (T p : ι → ℝ) :
    Continuous fun w : ι → ℝ ↦ ∑ i, T i * w i * p i := by
  have h : (fun w : ι → ℝ ↦ ∑ i, T i * w i * p i) =
      fun w ↦ ∑ i, w i * (T i * p i) :=
    funext fun _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]
  exact continuous_sum_mul (fun i ↦ T i * p i)

/-- **Two-stage max–min and Sion minimax interchange**: for `0 ≤ α < γ ≤ 1` and `IsProbDist p`,
`discRangeExp p α γ T` equals both `max_{w ∈ W} min_{w' ∈ W'} g(w, w')` and
`min_{w' ∈ W'} max_{w ∈ W} g(w, w')`. -/
theorem discRangeExp_eq_maximin_and_minimax [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    discRangeExp p α γ T =
      GameTheory.maximinValue (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) ∧
    discRangeExp p α γ T =
      GameTheory.minimaxValue (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) := by
  have hα_cc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hαγ.le.trans hγ1⟩
  have hγ_cc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.trans hαγ.le, hγ1⟩
  have hW_ne := nonempty_weightPolytope hp.sum_eq_one hα_cc
  have hW'_ne := nonempty_weightPolytope hp.sum_eq_one hγ_cc
  have hinv_nn : 0 ≤ (γ - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hαγ).le
  have hmaximin : GameTheory.maximinValue (weightPolytope p γ) (weightPolytope p α)
      (bilinearRangeKernel p α γ T) = discRangeExp p α γ T := by
    rw [GameTheory.maximinValue_def]
    have hinner : ∀ w : ι → ℝ,
        sInf ((fun w' ↦ bilinearRangeKernel p α γ T w' w) '' weightPolytope p γ) =
          (γ - α)⁻¹ * ((∑ i, T i * w i * p i) - discTailIntegral p γ T) := fun w ↦ by
      simp only [bilinearRangeKernel_def]
      exact sInf_mul_sub_image hW'_ne (fun w' ↦ ∑ i, T i * w' i * p i)
        (bddAbove_weightPolytope_obj hp.nonneg γ T) _ (γ - α)⁻¹ hinv_nn
    have himg : (fun w ↦ sInf ((fun w' ↦ bilinearRangeKernel p α γ T w' w) ''
          weightPolytope p γ)) '' weightPolytope p α =
        (fun w ↦ (γ - α)⁻¹ * ((∑ i, T i * w i * p i) - discTailIntegral p γ T)) ''
          weightPolytope p α := by ext y; simp [hinner]
    rw [himg, sSup_mul_sub_image hW_ne (fun w ↦ ∑ i, T i * w i * p i)
      (bddAbove_weightPolytope_obj hp.nonneg α T) (discTailIntegral p γ T) (γ - α)⁻¹ hinv_nn,
      ← discTailIntegral_def, ← discRangeExp_def]
  have hsion : GameTheory.maximinValue (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) =
      GameTheory.minimaxValue (weightPolytope p γ) (weightPolytope p α)
        (bilinearRangeKernel p α γ T) := by
    refine Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn hW'_ne hW_ne
      (isCompact_weightPolytope p α) ?_ ?_ ?_ ?_ ?_
    · intro w _
      obtain ⟨B, hB⟩ := bddAbove_weightPolytope_obj hp.nonneg γ T
      refine ⟨(γ - α)⁻¹ * (∑ i, T i * w i * p i - B), ?_⟩
      rintro _ ⟨w', hw', rfl⟩
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hB ⟨w', hw', rfl⟩) _) hinv_nn
    · intro w _
      exact (continuous_const.mul (continuous_const.sub
        (continuous_sum_mul_left T p))).continuousOn
    · intro w _
      refine ⟨convex_weightPolytope p γ, fun u _ v _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [bilinearRangeKernel_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_mul_affine_comb]
      calc (γ - α)⁻¹ * (∑ i, T i * w i * p i -
              (a * ∑ i, T i * u i * p i + b * ∑ i, T i * v i * p i))
          = (γ - α)⁻¹ * ((a + b) * ∑ i, T i * w i * p i -
              (a * ∑ i, T i * u i * p i + b * ∑ i, T i * v i * p i)) := by rw [hab, one_mul]
        _ = _ := by ring
    · intro w' _
      exact (continuous_const.mul ((continuous_sum_mul_left T p).sub
        continuous_const)).continuousOn
    · intro w' _
      refine ⟨convex_weightPolytope p α, fun u _ v _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [bilinearRangeKernel_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_mul_affine_comb]
      calc _ = (γ - α)⁻¹ * (a * ∑ i, T i * u i * p i + b * ∑ i, T i * v i * p i -
              (a + b) * ∑ i, T i * w' i * p i) := by ring
        _ = _ := by rw [hab, one_mul]
  exact ⟨hmaximin.symm, hmaximin.symm.trans hsion⟩

/-- Inner dual LP representation: for any fixed `w' : ι → ℝ`, the infimum of
`dualInnerObj p α γ T w' q.1 q.2` over `stPolytope p T` equals
`(\gamma - \alpha)⁻¹ * (discTailIntegral p \alpha T - \sum_i T_i p_i w'_i)`. -/
theorem sInf_dualInnerObj_stPolytope [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T w' : ι → ℝ) :
    sInf ((fun q : ℝ × (ι → ℝ) ↦ dualInnerObj p α γ T w' q.1 q.2) '' stPolytope p T) =
      (γ - α)⁻¹ * (discTailIntegral p α T - ∑ i, T i * p i * w' i) := by
  have hα_cc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hαγ.le.trans hγ1⟩
  have hinv_pos : 0 < (γ - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hαγ)
  obtain ⟨w, hw, q, hq, hP, hD⟩ := exists_optimal_discTailIntegral hp hα_cc T
  have hlow : ∀ q' ∈ stPolytope p T,
      (γ - α)⁻¹ * (discTailIntegral p α T - ∑ i, T i * p i * w' i) ≤
        dualInnerObj p α γ T w' q'.1 q'.2 := fun q' hq' ↦ by
    rw [dualInnerObj_def]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hinv_pos.le
    exact hP.symm.trans_le (sum_mul_weight_le_dual hw hq')
  refine le_antisymm ?_ (le_csInf ((nonempty_stPolytope p T).image _) ?_)
  · have hmem : dualInnerObj p α γ T w' q.1 q.2 ∈
        (fun q : ℝ × (ι → ℝ) ↦ dualInnerObj p α γ T w' q.1 q.2) '' stPolytope p T :=
      ⟨q, hq, rfl⟩
    refine (csInf_le ?_ hmem).trans_eq (by rw [dualInnerObj_def, hD])
    refine ⟨(γ - α)⁻¹ * (discTailIntegral p α T - ∑ i, T i * p i * w' i), ?_⟩
    rintro _ ⟨q', hq', rfl⟩
    exact hlow q' hq'
  · rintro _ ⟨q', hq', rfl⟩
    exact hlow q' hq'

/-- Attainment of the bilinear-dual minimum over `stPolytope p T × weightPolytope p γ`. -/
theorem exists_dualInnerObj_optimal [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    ∃ q ∈ stPolytope p T, ∃ w' ∈ weightPolytope p γ,
      dualInnerObj p α γ T w' q.1 q.2 = discRangeExp p α γ T := by
  obtain ⟨_, _, qα, hqα, _, hDα⟩ :=
    exists_optimal_discTailIntegral hp ⟨hα0, hαγ.le.trans hγ1⟩ T
  obtain ⟨w'γ, hw'γ, _, _, hPγ, _⟩ :=
    exists_optimal_discTailIntegral hp ⟨hα0.trans hαγ.le, hγ1⟩ T
  refine ⟨qα, hqα, w'γ, hw'γ, ?_⟩
  rw [dualInnerObj_def, hDα, discRangeExp_def]
  simp_rw [mul_right_comm (T _) (p _) (w'γ _), hPγ]

/-- **Bilinear-dual representation**: `discRangeExp p α γ T` equals the infimum of
`dualInnerObj p α γ T w' q.1 q.2` over `q ∈ stPolytope p T` and `w' ∈ weightPolytope p γ`. -/
theorem discRangeExp_eq_sInf_dualInnerObj [Fintype ι] [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    discRangeExp p α γ T =
      sInf {v | ∃ q ∈ stPolytope p T, ∃ w' ∈ weightPolytope p γ,
        v = dualInnerObj p α γ T w' q.1 q.2} := by
  have hinv_pos : 0 < (γ - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hαγ)
  obtain ⟨wα, hwα, _, _, hPα, _⟩ :=
    exists_optimal_discTailIntegral hp ⟨hα0, hαγ.le.trans hγ1⟩ T
  obtain ⟨qα, hqα, w'γ, hw'γ, hatt⟩ := exists_dualInnerObj_optimal hp hα0 hαγ hγ1 T
  have hlow : ∀ v ∈ {v | ∃ q ∈ stPolytope p T, ∃ w' ∈ weightPolytope p γ,
      v = dualInnerObj p α γ T w' q.1 q.2}, discRangeExp p α γ T ≤ v := by
    rintro v ⟨q, hq, w', hw', rfl⟩
    rw [discRangeExp_def, dualInnerObj_def]
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) hinv_pos.le
    · exact hPα.symm.trans_le (sum_mul_weight_le_dual hwα hq)
    · simp_rw [mul_right_comm (T _) (p _) (w' _)]
      exact le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ T) ⟨w', hw', rfl⟩
  refine le_antisymm (le_csInf ⟨_, ⟨qα, hqα, w'γ, hw'γ, rfl⟩⟩ hlow) ?_
  exact (csInf_le ⟨discRangeExp p α γ T, hlow⟩ ⟨qα, hqα, w'γ, hw'γ, rfl⟩).trans_eq hatt

/-- Constant-shift equivariance of `discTailIntegral`: for `β ∈ [0, 1]` and `∑ p i = 1`,
`discTailIntegral p β (fun i ↦ T i + c) = discTailIntegral p β T + (1 - β) * c`. -/
theorem discTailIntegral_add_const [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (T : ι → ℝ) (c : ℝ) :
    discTailIntegral p β (fun i ↦ T i + c) = discTailIntegral p β T + (1 - β) * c := by
  have : Nonempty ι := hp.nonempty
  have hsum_shift : ∀ w ∈ weightPolytope p β,
      ∑ i, (T i + c) * w i * p i = (∑ i, T i * w i * p i) + (1 - β) * c := fun w hw ↦ by
    calc ∑ i, (T i + c) * w i * p i
        = ∑ i, T i * w i * p i + c * ∑ i, w i * p i := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ = (∑ i, T i * w i * p i) + (1 - β) * c := by rw [hw.2]; ring
  rw [discTailIntegral_def, discTailIntegral_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_weightPolytope hp.sum_eq_one hβ).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [hsum_shift w hw]
    exact add_le_add (le_csSup (bddAbove_weightPolytope_obj hp.nonneg β T) ⟨w, hw, rfl⟩) le_rfl
  · rw [← le_sub_iff_add_le]
    refine csSup_le ((nonempty_weightPolytope hp.sum_eq_one hβ).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [le_sub_iff_add_le, ← hsum_shift w hw]
    exact le_csSup (bddAbove_weightPolytope_obj hp.nonneg β _) ⟨w, hw, rfl⟩

/-- Constant-shift equivariance of `discRangeExp` for `0 ≤ α < γ ≤ 1`. -/
theorem discRangeExp_add_const [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) (c : ℝ) :
    discRangeExp p α γ (fun i ↦ T i + c) = discRangeExp p α γ T + c := by
  rw [discRangeExp_def, discTailIntegral_add_const hp ⟨hα0, hαγ.le.trans hγ1⟩ T c,
    discTailIntegral_add_const hp ⟨hα0.trans hαγ.le, hγ1⟩ T c, discRangeExp_def]
  have hδαγ : γ - α ≠ 0 := (sub_pos.mpr hαγ).ne'
  field_simp [hδαγ]
  ring

/-- Constant random variables satisfy `discRangeExp p α γ (fun _ ↦ c) = c`. -/
theorem discRangeExp_const [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (c : ℝ) :
    discRangeExp p α γ (fun _ ↦ c) = c := by
  have hzero_tail : ∀ β, discTailIntegral p β (fun _ ↦ (0 : ℝ)) = 0 := fun β ↦ by
    simp only [discTailIntegral_def, zero_mul, Finset.sum_const_zero]
    rcases (weightPolytope p β).eq_empty_or_nonempty with h | h <;> simp [h]
  have hzero : discRangeExp p α γ (fun _ ↦ (0 : ℝ)) = 0 := by
    simp [discRangeExp_def, hzero_tail]
  have h := discRangeExp_add_const hp hα0 hαγ hγ1 (fun _ ↦ (0 : ℝ)) c
  simpa [hzero] using h

/-- Discrete quantile lower sandwich bound: `finVaR p α T ≤ discRangeExp p α γ T` for
`0 < α < γ ≤ 1`. -/
theorem finVaR_le_discRangeExp [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 < α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    finVaR p α T ≤ discRangeExp p α γ T := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (hp.toPMF.toMeasure.map T) :=
    isProbabilityMeasure_map_toMeasure hp T
  have hint := integrable_id_map_toMeasure hp T
  rw [discRangeExp_eq_rangeExpectation hp hα0.le hαγ hγ1 T,
    finVaR_eq_rvValueAtRisk hp ⟨hα0, hαγ.trans_le hγ1⟩ T, rvValueAtRisk_apply]
  exact valueAtRisk_le_rangeExpectation hint hα0 hαγ hγ1

/-- Discrete quantile upper sandwich bound: `discRangeExp p α γ T ≤ finVaR p γ T` for
`0 ≤ α < γ < 1`. -/
theorem discRangeExp_le_finVaR [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ < 1) (T : ι → ℝ) :
    discRangeExp p α γ T ≤ finVaR p γ T := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (hp.toPMF.toMeasure.map T) :=
    isProbabilityMeasure_map_toMeasure hp T
  have hint := integrable_id_map_toMeasure hp T
  rw [discRangeExp_eq_rangeExpectation hp hα0 hαγ hγ1.le T,
    finVaR_eq_rvValueAtRisk hp ⟨hα0.trans_lt hαγ, hγ1⟩ T, rvValueAtRisk_apply]
  exact rangeExpectation_le_valueAtRisk hint hα0 hαγ hγ1

end MinimaxAndDual

end Papers.arxiv_2511_23175

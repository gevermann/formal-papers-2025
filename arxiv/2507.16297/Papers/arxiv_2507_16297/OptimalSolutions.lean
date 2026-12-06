module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dietmar Ferger, "Epi-convergence in distribution of normal integrands with applications to sets
of epsilon-optimal solutions", arXiv:2507.16297 (v1), https://arxiv.org/abs/2507.16297. Original
paper copyright (c) 2025 Dietmar Ferger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2507_16297.EpiWeak

/-!
# Convergence in Distribution of $\epsilon$-Optimal Solutions and Measurable Selections (Section 4)

This module formalizes Section 4 of Dietmar Ferger, *"Epi-convergence in distribution of normal
integrands with applications to sets of epsilon-optimal solutions"* (`arXiv:2507.16297v1`), under
standard Lean axioms:

1. **Sets of $\epsilon$-optimal solutions and $\mathrm{Argmin}(f)$**
   (`Papers.arxiv_2507_16297.epsOptimalSet`, `Papers.arxiv_2507_16297.argminSet`):
   for any `f : EpiLSC E` and `ε : ℝ≥0`, the closed subset
   `A(f, ε) = {t : E | f t ≤ I_E(f) + ε}` in `ChabautyCloseds E` (including the three cases
   $I_E(f) \in \mathbb{R}$, $I_E(f) = +\infty$, and $I_E(f) = -\infty$), specializing at `ε = 0` to
   `argminSet f = {t : E | f t = I_E(f)}`.
2. **Painlevé–Kuratowski outer-limit inclusion (Proposition 4)**
   (`Papers.arxiv_2507_16297.seqSetLimsup_epsOptimalSet_subset`):
   when `f n → f₀` in `(EpiLSC E, τ_e)` and `limsup_{n → ∞} ε n ≤ ε₀`,
   `PK-limsup_{n → ∞} A(f n, ε n) ⊆ A(f₀, ε₀)`.
3. **Left-order topology $\mathcal{T}$ on $\mathbb{R}_+$ and continuity / measurability of $A$
   (Corollaries 1 and 2)**
   (`Papers.arxiv_2507_16297.leftOrderNNReal`,
   `Papers.arxiv_2507_16297.continuous_epsOptimalSet_leftOrder`,
   `Papers.arxiv_2507_16297.continuous_epsOptimalSet_natural`,
   `Papers.arxiv_2507_16297.IsNormalIntegrand.isRandomClosedSet_epsOptimalSet`):
   continuity of `A : (S × ℝ_+, τ_e × T) → (F, τ_{uF})` and `(S × ℝ_+, τ_e × T_n) → (F, τ_{uF})`,
   and random closed set measurability of `A(Z, ε)`.
4. **Upper-Fell and Fell convergence in distribution of $A(Z_\alpha, \epsilon_\alpha)$ and
   $\mathrm{Argmin}(Z_\alpha)$ (Theorems 5 and 6, Corollary 3, and Remark 3)**
   (`Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_epsOptimalSet_upperFell`,
   `Papers.arxiv_2507_16297.limsup_measure_iInter_epsOptimalSet_hit_le`,
   `Papers.arxiv_2507_16297.tendstoInDistribution_epsOptimalSet_fell`,
   `Papers.arxiv_2507_16297.tendstoInDistribution_argminSet_fell`,
   `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_ae_const`,
   `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_indepFun`).
5. **Measurable selections and Choquet capacity Portmanteau bound
   (Theorem 7 and Remarks 4–5)**
   (`Papers.arxiv_2507_16297.capacityFunctional`,
   `Papers.arxiv_2507_16297.limsup_measure_mem_isClosed_le_capacityFunctional`,
   `Papers.arxiv_2507_16297.capacityFunctional_univ_eq_one_of_tight_selection`,
   `Papers.arxiv_2507_16297.tendstoInDistribution_selection_of_subset_singleton`),
   paired with a concrete joint witness on `ℝ`.

## Main declarations

- `Papers.arxiv_2507_16297.epsOptimalSet`, `Papers.arxiv_2507_16297.mem_epsOptimalSet_iff`,
  `Papers.arxiv_2507_16297.argminSet`, `Papers.arxiv_2507_16297.mem_argminSet_iff`:
  $\epsilon$-optimal solution sets $A(f, \epsilon)$ and $\mathrm{Argmin}(f)$.
- `Papers.arxiv_2507_16297.seqSetLimsup_epsOptimalSet_subset`: Proposition 4.
- `Papers.arxiv_2507_16297.leftOrderNNReal`,
  `Papers.arxiv_2507_16297.isOpen_leftOrderNNReal_iff`,
  `Papers.arxiv_2507_16297.tendsto_atTop_leftOrderNNReal_iff_limsup_le`,
  `Papers.arxiv_2507_16297.continuous_epsOptimalSet_leftOrder`,
  `Papers.arxiv_2507_16297.continuous_epsOptimalSet_natural`,
  `Papers.arxiv_2507_16297.IsNormalIntegrand.isRandomClosedSet_epsOptimalSet`: Corollaries 1 and 2.
- `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_epsOptimalSet_upperFell`,
  `Papers.arxiv_2507_16297.limsup_measure_iInter_epsOptimalSet_hit_le`: Theorem 5.
- `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_ae_const`,
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_indepFun`,
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_const_seq`: Remark 3.
- `Papers.arxiv_2507_16297.tendstoInDistribution_epsOptimalSet_fell`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_argminSet_fell`: Theorem 6 and Corollary 3.
- `Papers.arxiv_2507_16297.capacityFunctional`,
  `Papers.arxiv_2507_16297.limsup_measure_mem_isClosed_le_capacityFunctional`,
  `Papers.arxiv_2507_16297.capacityFunctional_univ_eq_one_of_tight_selection`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_selection_of_subset_singleton`: Theorem 7 and
  Remarks 4–5.

## Source correspondence

In `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`):
- Section 4, lines 515–526 ($A(f, \epsilon)$, $\mathrm{Argmin}(f)$):
  `Papers.arxiv_2507_16297.epsOptimalSet`, `Papers.arxiv_2507_16297.argminSet`.
- Section 4, lines 531–563 (Proposition 4):
  `Papers.arxiv_2507_16297.seqSetLimsup_epsOptimalSet_subset`.
- Section 4, lines 566–597 (left-order topology $\mathcal{T}$ and Corollary 1):
  `Papers.arxiv_2507_16297.leftOrderNNReal`,
  `Papers.arxiv_2507_16297.continuous_epsOptimalSet_leftOrder`,
  `Papers.arxiv_2507_16297.continuous_epsOptimalSet_natural`.
- Section 4, lines 599–609 (Corollary 2):
  `Papers.arxiv_2507_16297.IsNormalIntegrand.isRandomClosedSet_epsOptimalSet`.
- Section 4, lines 614–630 (Theorem 5):
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_epsOptimalSet_upperFell`,
  `Papers.arxiv_2507_16297.limsup_measure_iInter_epsOptimalSet_hit_le`.
- Section 4, lines 634–649 (Remark 3):
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_ae_const`,
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_indepFun`,
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_prodMk_leftOrder_of_const_seq`.
- Section 4, lines 653–677 (Theorem 6 and Corollary 3):
  `Papers.arxiv_2507_16297.tendstoInDistribution_epsOptimalSet_fell`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_argminSet_fell`.
- Section 4, lines 680–715 (Theorem 7, Remarks 4 and 5):
  `Papers.arxiv_2507_16297.capacityFunctional`,
  `Papers.arxiv_2507_16297.limsup_measure_mem_isClosed_le_capacityFunctional`,
  `Papers.arxiv_2507_16297.capacityFunctional_univ_eq_one_of_tight_selection`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_selection_of_subset_singleton`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_16297

open TopologicalSpace TopologicalSpace.ChabautyCloseds ChabautyCloseds EpiLSC

/-! ### 1. Sets of $\epsilon$-optimal solutions and $\mathrm{Argmin}(f)$ -/

section EpsOptimalSet

variable {E : Type*} [TopologicalSpace E]

/-- **Set of $\epsilon$-optimal solutions $A(f, \epsilon)$**: for `f : EpiLSC E` and `ε : ℝ≥0`,
the closed set `{t : E | f t ≤ infOnSet Set.univ f + (ε : EReal)}` in `ChabautyCloseds E`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def epsOptimalSet (f : EpiLSC E) (ε : ℝ≥0) : ChabautyCloseds E :=
  ⟨{t : E | f t ≤ infOnSet Set.univ f + ((ε : ℝ) : EReal)},
    f.lowerSemicontinuous.isClosed_preimage (infOnSet Set.univ f + ((ε : ℝ) : EReal))⟩

/-- Definitional membership characterization of `epsOptimalSet`. -/
@[simp, grind =]
theorem mem_epsOptimalSet {f : EpiLSC E} {ε : ℝ≥0} {t : E} :
    t ∈ epsOptimalSet f ε ↔ f t ≤ infOnSet Set.univ f + ((ε : ℝ) : EReal) :=
  Iff.rfl

/-- Definitional carrier membership characterization of `epsOptimalSet`. -/
theorem mem_epsOptimalSet_iff {f : EpiLSC E} {ε : ℝ≥0} {t : E} :
    t ∈ (epsOptimalSet f ε : Set E) ↔ f t ≤ infOnSet Set.univ f + ((ε : ℝ) : EReal) :=
  Iff.rfl

/-- Explicit carrier equality for `epsOptimalSet`. -/
theorem coe_epsOptimalSet (f : EpiLSC E) (ε : ℝ≥0) :
    (epsOptimalSet f ε : Set E) = {t : E | f t ≤ infOnSet Set.univ f + ((ε : ℝ) : EReal)} :=
  rfl

/-- When `infOnSet Set.univ f = ⊤`, every point is $\epsilon$-optimal (`epsOptimalSet f ε = ⊤`). -/
theorem epsOptimalSet_eq_top_of_infOnSet_eq_top {f : EpiLSC E} (hf : infOnSet Set.univ f = ⊤)
    (ε : ℝ≥0) : epsOptimalSet f ε = ⊤ := by
  ext t
  simp [epsOptimalSet, hf]

/-- When `infOnSet Set.univ f = ⊥`, `A(f, ε) = {t | f t = ⊥} = ⋂ n : ℕ, {t | f t ≤ -n}`
(lines 520 of `arXiv:2507.16297v1`). -/
theorem coe_epsOptimalSet_of_infOnSet_eq_bot {f : EpiLSC E} (hf : infOnSet Set.univ f = ⊥)
    (ε : ℝ≥0) :
    (epsOptimalSet f ε : Set E) = ⋂ n : ℕ, {t : E | f t ≤ ((-n : ℝ) : EReal)} := by
  ext t
  simp only [mem_epsOptimalSet_iff, hf, EReal.bot_add, le_bot_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · intro hft n
    rw [hft]
    exact bot_le
  · intro hall
    cases hft : f t using EReal.rec with
    | bot => rfl
    | top =>
      have h0 := hall 0
      rw [hft] at h0
      exact absurd h0 (by simp)
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt (-r)
      have hfn := hall n
      rw [hft, EReal.coe_le_coe_iff] at hfn
      linarith

/-- Monotonicity of `epsOptimalSet` in the tolerance parameter `ε`. -/
theorem epsOptimalSet_mono (f : EpiLSC E) {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂) :
    epsOptimalSet f ε₁ ≤ epsOptimalSet f ε₂ := by
  intro t ht
  change t ∈ (epsOptimalSet f ε₁ : Set E) at ht
  change t ∈ (epsOptimalSet f ε₂ : Set E)
  simp only [mem_epsOptimalSet_iff] at ht ⊢
  have hcoe : ((ε₁ : ℝ) : EReal) ≤ ((ε₂ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hε
  exact ht.trans (add_le_add_right hcoe _)

/-- **Set of global minimizers $\mathrm{Argmin}(f) = A(f, 0)$** (line 526 of
`arXiv:2507.16297v1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def argminSet (f : EpiLSC E) : ChabautyCloseds E :=
  epsOptimalSet f 0

/-- Definitional unfolding of `argminSet`. -/
theorem argminSet_def (f : EpiLSC E) : argminSet f = epsOptimalSet f 0 := rfl

/-- Carrier membership characterization $\mathrm{Argmin}(f) = \{t \in E : f(t) = I_E(f)\}$. -/
theorem mem_argminSet_iff {f : EpiLSC E} {t : E} :
    t ∈ (argminSet f : Set E) ↔ f t = infOnSet Set.univ f := by
  simp only [argminSet_def, mem_epsOptimalSet_iff, NNReal.coe_zero, EReal.coe_zero, add_zero]
  exact ⟨fun hle ↦ le_antisymm hle (infOnSet_le_apply (mem_univ t)), fun heq ↦ heq.le⟩

/-- Membership characterization $\mathrm{Argmin}(f) = \{t \in E : f(t) = I_E(f)\}$. -/
@[simp, grind =]
theorem mem_argminSet {f : EpiLSC E} {t : E} :
    t ∈ argminSet f ↔ f t = infOnSet Set.univ f :=
  mem_argminSet_iff

end EpsOptimalSet

/-! ### 2. Proposition 4: Painlevé–Kuratowski outer-limit inclusion -/

section PKConvergence

variable {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]

omit [FirstCountableTopology E] in
private lemma exists_lt_add_of_notMem_epsOptimalSet {f : EpiLSC E} {ε : ℝ≥0} {t : E}
    (ht : t ∉ (epsOptimalSet f ε : Set E)) :
    ∃ s : E, f s + ((ε : ℝ) : EReal) < f t := by
  by_contra hno
  push Not at hno
  apply ht
  rw [mem_epsOptimalSet_iff]
  have hbot : ((ε : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have htop : ((ε : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hle : f t - ((ε : ℝ) : EReal) ≤ infOnSet Set.univ f := by
    rw [le_infOnSet_iff]
    intro s _
    exact (EReal.sub_le_iff_le_add (Or.inl hbot) (Or.inl htop)).mpr (hno s)
  exact (EReal.sub_le_iff_le_add (Or.inl hbot) (Or.inl htop)).mp hle

omit [FirstCountableTopology E] in
private lemma tendsto_add_coe_ereal_atTop {u : ℕ → EReal} {a : EReal} (ha : a ≠ ⊤)
    (hu : Tendsto u atTop (𝓝 a)) {ε : ℕ → ℝ≥0} {ε₀ : ℝ≥0}
    (hε : limsup (fun n ↦ (ε n : ℝ≥0∞)) atTop ≤ (ε₀ : ℝ≥0∞)) :
    limsup (fun n ↦ u n + ((ε n : ℝ) : EReal)) atTop ≤ a + ((ε₀ : ℝ) : EReal) := by
  rw [limsup_le_iff]
  intro y hy
  obtain ⟨z, hz1, hz2⟩ := exists_between hy
  cases z using EReal.rec with
  | bot => exact absurd hz1 not_lt_bot
  | top => exact absurd hz2 (not_lt_of_ge le_top)
  | coe r =>
    have hε_lt1 : ∀ᶠ n in atTop, (ε n : ℝ≥0∞) < ((ε₀ + 1 : ℝ≥0) : ℝ≥0∞) :=
      eventually_lt_of_limsup_lt (hε.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_one ε₀)))
    cases a using EReal.rec with
    | bot =>
      have hu_lt : ∀ᶠ n in atTop, u n < ((r - ((ε₀ : ℝ) + 1) : ℝ) : EReal) :=
        hu.eventually (Iio_mem_nhds (EReal.bot_lt_coe _))
      filter_upwards [hu_lt, hε_lt1] with n hun hεn
      have hεn' : (ε n : ℝ) < (ε₀ : ℝ) + 1 := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hεn)
      calc u n + ((ε n : ℝ) : EReal)
          ≤ ((r - ((ε₀ : ℝ) + 1) : ℝ) : EReal) + (((ε₀ : ℝ) + 1 : ℝ) : EReal) :=
            add_le_add hun.le (EReal.coe_le_coe_iff.mpr hεn'.le)
        _ = (r : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
        _ < y := hz2
    | top => exact absurd rfl ha
    | coe a₀ =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hz1
      let δ : ℝ := (r - (a₀ + (ε₀ : ℝ))) / 2
      have hδ : 0 < δ := by
        dsimp [δ]
        linarith
      have hu_lt : ∀ᶠ n in atTop, u n < ((a₀ + δ : ℝ) : EReal) :=
        hu.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right a₀ hδ)))
      let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
      have hε_lt : ∀ᶠ n in atTop, (ε n : ℝ≥0∞) < ((ε₀ + δ' : ℝ≥0) : ℝ≥0∞) :=
        eventually_lt_of_limsup_lt
          (hε.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right ε₀ hδ)))
      filter_upwards [hu_lt, hε_lt] with n hun hεn
      have hεn' : (ε n : ℝ) < (ε₀ : ℝ) + δ :=
        NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hεn)
      calc u n + ((ε n : ℝ) : EReal)
          ≤ ((a₀ + δ : ℝ) : EReal) + (((ε₀ : ℝ) + δ : ℝ) : EReal) :=
            add_le_add hun.le (EReal.coe_le_coe_iff.mpr hεn'.le)
        _ = ((a₀ + (ε₀ : ℝ) + 2 * δ : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
        _ = (r : EReal) := by
            congr 1
            dsimp [δ]
            ring
        _ < y := hz2

/-- **Proposition 4**: if `(f n)` converges to `f₀` in
`(EpiLSC E, τ_e)` and `(ε n)` is a sequence in `ℝ≥0` with `limsup_{n → ∞} ε n ≤ ε₀`, then
`PK-limsup_{n → ∞} A(f n, ε n) ⊆ A(f₀, ε₀)`. -/
theorem seqSetLimsup_epsOptimalSet_subset {f : ℕ → EpiLSC E} {f₀ : EpiLSC E}
    (hf : Tendsto f atTop (𝓝 f₀)) {ε : ℕ → ℝ≥0} {ε₀ : ℝ≥0}
    (hε : limsup (fun n ↦ (ε n : ℝ≥0∞)) atTop ≤ (ε₀ : ℝ≥0∞)) :
    seqSetLimsup (fun n ↦ (epsOptimalSet (f n) (ε n) : Set E)) ⊆ (epsOptimalSet f₀ ε₀ : Set E) := by
  intro t ht
  obtain ⟨φ, u, hφ_mono, hu_tend, hu_mem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp ht
  by_contra ht_notMem
  obtain ⟨s, hs_lt⟩ := exists_lt_add_of_notMem_epsOptimalSet ht_notMem
  have hfs_ne_top : f₀ s ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at hs_lt
    exact not_top_lt hs_lt
  have hgamma := EpiLSC.tendsto_atTop_iff_tendstoGamma.mp hf
  obtain ⟨v, hv_tend, hv_limsup⟩ := hgamma.exists_tendsto_limsup_le s
  have hv_liminf : f₀ s ≤ liminf (fun n ↦ f n (v n)) atTop := hgamma.le_liminf hv_tend
  have hv_tend_val : Tendsto (fun n ↦ f n (v n)) atTop (𝓝 (f₀ s)) :=
    tendsto_of_le_liminf_of_limsup_le hv_liminf hv_limsup
  have hsub_tend : Tendsto (fun j ↦ f (φ j) (v (φ j))) atTop (𝓝 (f₀ s)) :=
    hv_tend_val.comp hφ_mono.tendsto_atTop
  have hsub_eps : limsup (fun j ↦ (ε (φ j) : ℝ≥0∞)) atTop ≤ (ε₀ : ℝ≥0∞) := by
    rw [limsup_le_iff]
    intro r hr
    have hev := eventually_lt_of_limsup_lt (hε.trans_lt hr)
    exact hφ_mono.tendsto_atTop.eventually hev
  have h_upper : limsup (fun j ↦ f (φ j) (v (φ j)) + ((ε (φ j) : ℝ) : EReal)) atTop ≤
      f₀ s + ((ε₀ : ℝ) : EReal) :=
    tendsto_add_coe_ereal_atTop hfs_ne_top hsub_tend hsub_eps
  have h_pointwise : ∀ j : ℕ,
      f (φ j) (u j) ≤ f (φ j) (v (φ j)) + ((ε (φ j) : ℝ) : EReal) := fun j ↦
    (mem_epsOptimalSet_iff.mp (hu_mem j)).trans
      (add_le_add (infOnSet_le_apply (mem_univ (v (φ j)))) le_rfl)
  have h_sub_epi : Tendsto (fun j ↦ f (φ j)) atTop (𝓝 f₀) :=
    hf.comp hφ_mono.tendsto_atTop
  have h_lower : f₀ t ≤ liminf (fun j ↦ f (φ j) (u j)) atTop :=
    EpiLSC.le_liminf_of_tendsto h_sub_epi hu_tend
  have h_chain : f₀ t ≤ f₀ s + ((ε₀ : ℝ) : EReal) :=
    h_lower.trans ((liminf_le_liminf (Eventually.of_forall h_pointwise)).trans
      ((liminf_le_limsup).trans h_upper))
  exact not_lt_of_ge h_chain hs_lt

end PKConvergence

/-! ### 3. Left-order topology $\mathcal{T}$ on $\mathbb{R}_+$ and continuity / measurability -/

section LeftOrderAndContinuity

/-- The **left-order topology** $\mathcal{T} = \{[0, r) : 0 < r\} \cup \{\emptyset, \mathbb{R}_+\}$
on `ℝ≥0`, generated by initial segments `Set.Iio r`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def leftOrderNNReal : TopologicalSpace ℝ≥0 :=
  TopologicalSpace.generateFrom {Set.Iio r | r : ℝ≥0}

/-- Explicit generator characterization of `leftOrderNNReal`. -/
theorem leftOrderNNReal_eq_generateFrom :
    leftOrderNNReal = TopologicalSpace.generateFrom {Set.Iio r | r : ℝ≥0} := rfl

/-- Every initial segment `Set.Iio r` is open in `leftOrderNNReal`. -/
theorem isOpen_Iio_leftOrderNNReal (r : ℝ≥0) : IsOpen[leftOrderNNReal] (Set.Iio r) :=
  isOpen_generateFrom_of_mem ⟨r, rfl⟩

/-- `leftOrderNNReal` is coarser than the natural order/metric topology on `ℝ≥0`. -/
theorem leftOrderNNReal_le_nhds :
    (inferInstance : TopologicalSpace ℝ≥0) ≤ leftOrderNNReal := by
  rw [leftOrderNNReal_eq_generateFrom, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨r, rfl⟩
  exact @isOpen_Iio ℝ≥0 _ _ _ r

/-- Exact characterization of open sets in `leftOrderNNReal`:
`O` is open iff `O = ∅ ∨ O = Set.univ ∨ ∃ r > 0, O = Set.Iio r`. -/
theorem isOpen_leftOrderNNReal_iff {O : Set ℝ≥0} :
    IsOpen[leftOrderNNReal] O ↔ O = ∅ ∨ O = Set.univ ∨ ∃ r : ℝ≥0, 0 < r ∧ O = Set.Iio r := by
  constructor
  · intro hO
    rw [leftOrderNNReal_eq_generateFrom] at hO
    induction hO with
    | basic S hS =>
      obtain ⟨r, rfl⟩ := hS
      rcases eq_or_ne r 0 with rfl | hr
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr ⟨r, pos_iff_ne_zero.mpr hr, rfl⟩)
    | univ => exact Or.inr (Or.inl rfl)
    | inter S T _ _ ihS ihT =>
      rcases ihS with rfl | rfl | ⟨r₁, hr₁, rfl⟩
      · exact Or.inl (empty_inter T)
      · rw [univ_inter]
        exact ihT
      · rcases ihT with rfl | rfl | ⟨r₂, hr₂, rfl⟩
        · exact Or.inl (inter_empty _)
        · rw [inter_univ]
          exact Or.inr (Or.inr ⟨r₁, hr₁, rfl⟩)
        · exact Or.inr (Or.inr ⟨min r₁ r₂, lt_min hr₁ hr₂, Set.Iio_inter_Iio⟩)
    | sUnion 𝒮 _ ih =>
      by_cases huniv : Set.univ ∈ 𝒮
      · exact Or.inr (Or.inl (Subset.antisymm (subset_univ _) (subset_sUnion_of_mem huniv)))
      · by_cases hbdd : BddAbove {r : ℝ≥0 | ∃ T ∈ 𝒮, T = Set.Iio r}
        · by_cases hne : {r : ℝ≥0 | ∃ T ∈ 𝒮, T = Set.Iio r}.Nonempty
          · let R : ℝ≥0 := sSup {r : ℝ≥0 | ∃ T ∈ 𝒮, T = Set.Iio r}
            rcases eq_or_ne R 0 with hR0 | hRpos
            · refine Or.inl (Subset.antisymm (sUnion_subset fun S hS ↦ ?_) (empty_subset _))
              rcases ih S hS with rfl | rfl | ⟨r, hr, rfl⟩
              · exact Subset.rfl
              · exact absurd hS huniv
              · have hr_le : r ≤ R := le_csSup hbdd ⟨Set.Iio r, hS, rfl⟩
                rw [hR0] at hr_le
                exact absurd (hr.trans_le hr_le) (lt_irrefl 0)
            · refine Or.inr (Or.inr ⟨R, pos_iff_ne_zero.mpr hRpos, Subset.antisymm ?_ ?_⟩)
              · refine sUnion_subset fun S hS ↦ ?_
                rcases ih S hS with rfl | rfl | ⟨r, _, rfl⟩
                · exact empty_subset _
                · exact absurd hS huniv
                · exact Set.Iio_subset_Iio (le_csSup hbdd ⟨Set.Iio r, hS, rfl⟩)
              · intro x hx
                obtain ⟨r, ⟨T, hT, hTr⟩, hxr⟩ := (lt_csSup_iff hbdd hne).mp hx
                exact mem_sUnion.mpr ⟨T, hT, hTr.symm ▸ (hxr : x ∈ Set.Iio r)⟩
          · refine Or.inl (Subset.antisymm (sUnion_subset fun S hS ↦ ?_) (empty_subset _))
            rcases ih S hS with rfl | rfl | ⟨r, _, rfl⟩
            · exact Subset.rfl
            · exact absurd hS huniv
            · exact absurd ⟨r, Set.Iio r, hS, rfl⟩ hne
        · refine Or.inr (Or.inl (Subset.antisymm (subset_univ _) fun x _ ↦ ?_))
          rw [not_bddAbove_iff] at hbdd
          obtain ⟨r, ⟨T, hT, hTr⟩, hxr⟩ := hbdd x
          exact mem_sUnion.mpr ⟨T, hT, hTr.symm ▸ (hxr : x ∈ Set.Iio r)⟩
  · rintro (rfl | rfl | ⟨r, _, rfl⟩)
    · exact @isOpen_empty ℝ≥0 leftOrderNNReal
    · exact @isOpen_univ ℝ≥0 leftOrderNNReal
    · exact isOpen_Iio_leftOrderNNReal r

/-- `(ℝ≥0, leftOrderNNReal)` is second countable. -/
theorem secondCountableTopology_leftOrderNNReal :
    @SecondCountableTopology ℝ≥0 leftOrderNNReal := by
  let ℬ : Set (Set ℝ≥0) := range fun q : ℚ ↦ Set.Iio (Real.toNNReal q)
  refine @SecondCountableTopology.mk ℝ≥0 leftOrderNNReal ⟨ℬ, countable_range _, ?_⟩
  refine le_antisymm ?_ ?_
  · dsimp only [ℬ]
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨q, rfl⟩
    exact isOpen_Iio_leftOrderNNReal (Real.toNNReal q)
  · rw [leftOrderNNReal_eq_generateFrom, le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨r, rfl⟩
    have h_eq : (Set.Iio r : Set ℝ≥0) =
        ⋃ (q : ℚ) (_ : (q : ℝ) < (r : ℝ)), Set.Iio (Real.toNNReal q) := by
      ext x
      simp only [mem_Iio, mem_iUnion, exists_prop]
      constructor
      · intro hxr
        obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hxr)
        refine ⟨q, hqr, ?_⟩
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal]
        · exact hxq
        · exact le_trans (NNReal.coe_nonneg x) hxq.le
      · rintro ⟨q, hqr, hxq⟩
        rw [← NNReal.coe_lt_coe] at hxq ⊢
        exact hxq.trans_le (Real.toNNReal_le_iff_le_coe.mpr hqr.le)
    rw [h_eq]
    let : TopologicalSpace ℝ≥0 := TopologicalSpace.generateFrom ℬ
    exact isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ isOpen_generateFrom_of_mem (mem_range_self q)

/-- **Sequential convergence in `(ℝ≥0, leftOrderNNReal)` equals `limsup ≤`** (line 567 of
`arXiv:2507.16297v1`): `ε n → ε₀` in `leftOrderNNReal` iff `limsup_{n → ∞} ε n ≤ ε₀`. -/
theorem tendsto_atTop_leftOrderNNReal_iff_limsup_le {ε : ℕ → ℝ≥0} {ε₀ : ℝ≥0} :
    Tendsto ε atTop (@nhds ℝ≥0 leftOrderNNReal ε₀) ↔
      limsup (fun n ↦ (ε n : ℝ≥0∞)) atTop ≤ (ε₀ : ℝ≥0∞) := by
  let : TopologicalSpace ℝ≥0 := leftOrderNNReal
  constructor
  · intro h_tend
    rw [limsup_le_iff]
    intro r hr
    obtain ⟨z, hz1, hz2⟩ := exists_between hr
    cases z with
    | top => exact absurd hz2 (not_lt_of_ge le_top)
    | coe r' =>
      have hε₀ : ε₀ ∈ Set.Iio r' := ENNReal.coe_lt_coe.mp hz1
      have hev := h_tend.eventually ((isOpen_Iio_leftOrderNNReal r').mem_nhds hε₀)
      exact hev.mono fun _ hn ↦ (ENNReal.coe_lt_coe.mpr hn).trans hz2
  · intro h_sup
    rw [_root_.tendsto_nhds]
    intro O hO hε₀
    rcases isOpen_leftOrderNNReal_iff.mp hO with rfl | rfl | ⟨r, _, rfl⟩
    · exact absurd hε₀ (notMem_empty _)
    · exact Eventually.of_forall fun _ ↦ mem_univ _
    · have hev := eventually_lt_of_limsup_lt (h_sup.trans_lt (ENNReal.coe_lt_coe.mpr hε₀))
      exact hev.mono fun _ hn ↦ ENNReal.coe_lt_coe.mp hn

/-- At `ε₀ = 0`, convergence in `(ℝ≥0, leftOrderNNReal)` is equivalent to ordinary convergence
`ε n → 0` in the natural topology on `ℝ≥0` (lines 567–568 of `arXiv:2507.16297v1`). -/
theorem tendsto_atTop_leftOrderNNReal_zero_iff {ε : ℕ → ℝ≥0} :
    Tendsto ε atTop (@nhds ℝ≥0 leftOrderNNReal 0) ↔ Tendsto ε atTop (𝓝 0) := by
  rw [tendsto_atTop_leftOrderNNReal_iff_limsup_le]
  constructor
  · intro h_sup
    rw [← ENNReal.tendsto_coe, tendsto_order]
    exact ⟨fun _ ha ↦ absurd ha not_lt_bot,
      fun _ ha ↦ eventually_lt_of_limsup_lt (h_sup.trans_lt ha)⟩
  · intro h_tend
    have h_coe : Tendsto (fun n ↦ (ε n : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) :=
      ENNReal.tendsto_coe.mpr h_tend
    exact h_coe.limsup_eq.le

section

variable {E : Type*} [TopologicalSpace E]

/-- **Corollary 1 (left-order topology)**: on any locally compact,
Hausdorff, second-countable space `E`, the $\epsilon$-optimal solution map
`(f, ε) ↦ epsOptimalSet f ε` is continuous from `(EpiLSC E × ℝ≥0, τ_e × T)` to
`(ChabautyCloseds E, τ_{uF})`. -/
theorem continuous_epsOptimalSet_leftOrder [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] :
    @Continuous (EpiLSC E × ℝ≥0) (ChabautyCloseds E)
      (@instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance leftOrderNNReal)
      (upperFellTopology E)
      (fun p ↦ epsOptimalSet p.1 p.2) := by
  let : TopologicalSpace ℝ≥0 := leftOrderNNReal
  have : SecondCountableTopology ℝ≥0 := secondCountableTopology_leftOrderNNReal
  let : TopologicalSpace (ChabautyCloseds E) := upperFellTopology E
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  have hp_pair : Tendsto p atTop (𝓝 p₀.1 ×ˢ 𝓝 p₀.2) := by rwa [nhds_prod_eq] at hp
  have hf : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p₀.1) := tendsto_fst.comp hp_pair
  have hε : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) := tendsto_snd.comp hp_pair
  rw [tendsto_atTop_upperFell_iff_seqSetLimsup_subset]
  exact seqSetLimsup_epsOptimalSet_subset hf (tendsto_atTop_leftOrderNNReal_iff_limsup_le.mp hε)

private lemma instTopologicalSpaceProd_le_epiLeftOrder :
    (@instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance NNReal.instTopologicalSpace) ≤
      @instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance leftOrderNNReal := by
  rw [TopologicalSpace.le_def]
  intro s hs
  rw [@isOpen_prod_iff (EpiLSC E) ℝ≥0 inferInstance leftOrderNNReal] at hs
  rw [@isOpen_prod_iff (EpiLSC E) ℝ≥0 inferInstance NNReal.instTopologicalSpace]
  intro x y hxy
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := hs x y hxy
  exact ⟨u, v, hu, leftOrderNNReal_le_nhds _ hv, hxu, hyv, huv⟩

/-- **Corollary 1 (natural topology)**: on any locally compact,
Hausdorff, second-countable space `E`, `(f, ε) ↦ epsOptimalSet f ε` is continuous from
`(EpiLSC E × ℝ≥0, τ_e × T_n)` (with the natural topology on `ℝ≥0`) to
`(ChabautyCloseds E, τ_{uF})`. -/
theorem continuous_epsOptimalSet_natural [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] :
    @Continuous (EpiLSC E × ℝ≥0) (ChabautyCloseds E) inferInstance (upperFellTopology E)
      (fun p ↦ epsOptimalSet p.1 p.2) :=
  @Continuous.comp (EpiLSC E × ℝ≥0) (EpiLSC E × ℝ≥0) (ChabautyCloseds E)
    (@instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance NNReal.instTopologicalSpace)
    (@instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance leftOrderNNReal)
    (upperFellTopology E) _ _
    continuous_epsOptimalSet_leftOrder
    (continuous_id_of_le instTopologicalSpaceProd_le_epiLeftOrder)

/-- **Corollary 2**: if `Z : Ω → EpiLSC E` is a normal integrand and
`ε : Ω → ℝ≥0` is measurable on `(Ω, 𝒜)`, then `ω ↦ epsOptimalSet (Z ω) (ε ω)` is a random closed
set (`IsRandomClosedSet`). -/
theorem IsNormalIntegrand.isRandomClosedSet_epsOptimalSet {Ω : Type*} [MeasurableSpace Ω]
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    {Z : Ω → EpiLSC E} (hZ : IsNormalIntegrand Z) {ε : Ω → ℝ≥0} (hε : Measurable ε) :
    IsRandomClosedSet (fun ω ↦ epsOptimalSet (Z ω) (ε ω)) := by
  rw [isRandomClosedSet_iff]
  have h_meas_uF : @Measurable (EpiLSC E × ℝ≥0) (ChabautyCloseds E)
      inferInstance (@borel (ChabautyCloseds E) (upperFellTopology E))
      (fun p ↦ epsOptimalSet p.1 p.2) := by
    let : TopologicalSpace (ChabautyCloseds E) := upperFellTopology E
    let : MeasurableSpace (ChabautyCloseds E) := borel (ChabautyCloseds E)
    have : BorelSpace (ChabautyCloseds E) := ⟨rfl⟩
    exact continuous_epsOptimalSet_natural.measurable
  rw [ChabautyCloseds.borel_upperFell_eq_borel] at h_meas_uF
  exact h_meas_uF.comp (hZ.measurable.prodMk hε)

end

end LeftOrderAndContinuity

/-! ### 4. Theorems 5 and 6, Corollary 3, and Remark 3 -/

section DistributionalConvergence

/-- Product topology `τ_e × T` on `EpiLSC E × ℝ≥0` where `ℝ≥0` carries `leftOrderNNReal`. -/
@[nolint defsWithUnderscore]
abbrev epiLeftOrderTopology (E : Type*) [TopologicalSpace E] :
    TopologicalSpace (EpiLSC E × ℝ≥0) :=
  @instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance leftOrderNNReal

/-- Every open set of `epiLeftOrderTopology E` is Borel measurable on `EpiLSC E × ℝ≥0`. -/
theorem opensMeasurableSpace_epiLeftOrder (E : Type*) [TopologicalSpace E] :
    @OpensMeasurableSpace (EpiLSC E × ℝ≥0) (epiLeftOrderTopology E) inferInstance := by
  have h := @borel_anti (EpiLSC E × ℝ≥0)
    (@instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance NNReal.instTopologicalSpace)
    (epiLeftOrderTopology E) instTopologicalSpaceProd_le_epiLeftOrder
  have h_eq : (inferInstance : MeasurableSpace (EpiLSC E × ℝ≥0)) =
      @borel (EpiLSC E × ℝ≥0)
        (@instTopologicalSpaceProd (EpiLSC E) ℝ≥0 inferInstance NNReal.instTopologicalSpace) :=
    BorelSpace.measurable_eq
  exact @OpensMeasurableSpace.mk (EpiLSC E × ℝ≥0) (epiLeftOrderTopology E) inferInstance
    (h.trans h_eq.ge)

/-- Convergence in distribution in `(EpiLSC E × ℝ≥0, τ_e × T)`. -/
@[nolint defsWithUnderscore]
abbrev TendstoInDistributionEpiLeftOrder {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} [TopologicalSpace E]
    (Z : (i : ι) → Ω i → EpiLSC E) (ε : (i : ι) → Ω i → ℝ≥0) (l : Filter ι)
    (Z₀ : Ω' → EpiLSC E) (ε₀ : Ω' → ℝ≥0)
    (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω') [IsProbabilityMeasure P'] : Prop :=
  @TendstoInDistributionTopsoe ι (EpiLSC E × ℝ≥0) Ω' Ω m m' inferInstance
    (epiLeftOrderTopology E) (opensMeasurableSpace_epiLeftOrder E)
    (fun i ω ↦ (Z i ω, ε i ω)) l (fun ω' ↦ (Z₀ ω', ε₀ ω')) P _ P' _

variable {ι E Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {m' : MeasurableSpace Ω'} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E]

/-- **Theorem 5 (upper-Fell convergence in distribution)**: if
`(Z i, ε i) →_D (Z₀, ε₀)` in `(EpiLSC E × ℝ≥0, τ_e × T)` along a filter `l`, then
`A(Z i, ε i) →_D A(Z₀, ε₀)` in `(ChabautyCloseds E, τ_{uF})`. -/
theorem tendstoInDistributionTopsoe_epsOptimalSet_upperFell
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0} {l : Filter ι}
    {Z₀ : Ω' → EpiLSC E} {ε₀ : Ω' → ℝ≥0}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZε : TendstoInDistributionEpiLeftOrder Z ε l Z₀ ε₀ P P') :
    @TendstoInDistributionTopsoe ι (ChabautyCloseds E) Ω' Ω m m' inferInstance
      (upperFellTopology E) opensMeasurableSpace_upperFell
      (fun i ω ↦ epsOptimalSet (Z i ω) (ε i ω)) l
      (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')) P _ P' _ := by
  let tUF : TopologicalSpace (ChabautyCloseds E) := upperFellTopology E
  have h_meas_A : @Measurable (EpiLSC E × ℝ≥0) (ChabautyCloseds E)
      inferInstance inferInstance (fun p ↦ epsOptimalSet p.1 p.2) := by
    have h : @Measurable (EpiLSC E × ℝ≥0) (ChabautyCloseds E)
        inferInstance (@borel (ChabautyCloseds E) tUF) (fun p ↦ epsOptimalSet p.1 p.2) := by
      let : TopologicalSpace (ChabautyCloseds E) := tUF
      let : MeasurableSpace (ChabautyCloseds E) := borel (ChabautyCloseds E)
      have : BorelSpace (ChabautyCloseds E) := ⟨rfl⟩
      exact continuous_epsOptimalSet_natural.measurable
    rwa [borel_upperFell_eq_borel] at h
  exact @TendstoInDistributionTopsoe.continuous_comp_measurable
    ι (EpiLSC E × ℝ≥0) (ChabautyCloseds E) Ω' Ω m m' inferInstance inferInstance
    (epiLeftOrderTopology E) (opensMeasurableSpace_epiLeftOrder E)
    tUF opensMeasurableSpace_upperFell
    (fun i ω ↦ (Z i ω, ε i ω)) l (fun ω' ↦ (Z₀ ω', ε₀ ω')) P _ P' _
    (fun p ↦ epsOptimalSet p.1 p.2) continuous_epsOptimalSet_leftOrder h_meas_A hZε

/-- **Theorem 5 (compact-hitting `limsup` bound)**: under the joint convergence hypothesis,
for every collection `𝒦* : Set (Set E)` of compact subsets of `E`,
`limsup_i P i (⋂ K ∈ 𝒦*, {A(Z i, ε i) ∩ K ≠ ∅}) ≤ P' (⋂ K ∈ 𝒦*, {A(Z₀, ε₀) ∩ K ≠ ∅})`. -/
theorem limsup_measure_iInter_epsOptimalSet_hit_le
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0} {l : Filter ι}
    {Z₀ : Ω' → EpiLSC E} {ε₀ : Ω' → ℝ≥0}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZε : TendstoInDistributionEpiLeftOrder Z ε l Z₀ ε₀ P P')
    {𝒦 : Set (Set E)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K) :
    l.limsup (fun i ↦
        P i (⋂ K ∈ 𝒦, {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ K).Nonempty})) ≤
      P' (⋂ K ∈ 𝒦, {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ K).Nonempty}) := by
  rcases tendstoInDistributionTopsoe_epsOptimalSet_upperFell hZε with ⟨hA_ae, hA_lim, hA_top⟩
  let C : Set (ChabautyCloseds E) := ⋂ K ∈ 𝒦, chabautyHit K
  have hC_closed : IsClosed[upperFellTopology E] C :=
    isClosed_upperFell_iff_exists_biInter_chabautyHit.mpr ⟨𝒦, h𝒦, rfl⟩
  have hC_meas : MeasurableSet C := by
    let : TopologicalSpace (ChabautyCloseds E) := upperFellTopology E
    have : OpensMeasurableSpace (ChabautyCloseds E) := opensMeasurableSpace_upperFell
    exact hC_closed.measurableSet
  have h_sup := (@tendstoTopsoe_iff_forall_isClosed_limsup_le ι (ChabautyCloseds E)
    (upperFellTopology E) inferInstance opensMeasurableSpace_upperFell _ l _).mp
      hA_top C hC_closed
  have h_lhs : ∀ i,
      ((⟨(P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)), inferInstance⟩ :
        ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E)) C =
      P i (⋂ K ∈ 𝒦, {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ K).Nonempty}) := fun i ↦ by
    change (P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)) C = _
    rw [Measure.map_apply_of_aemeasurable (hA_ae i) hC_meas]
    congr 1
    ext ω
    simp [C]
  have h_rhs :
      ((⟨P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')), inferInstance⟩ :
        ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E)) C =
      P' (⋂ K ∈ 𝒦, {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ K).Nonempty}) := by
    change P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')) C = _
    rw [Measure.map_apply_of_aemeasurable hA_lim hC_meas]
    congr 1
    ext ω'
    simp [C]
  calc l.limsup (fun i ↦
        P i (⋂ K ∈ 𝒦, {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ K).Nonempty}))
      = l.limsup (fun i ↦
          ((⟨(P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)), inferInstance⟩ :
            ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E)) C) := by
        congr 1
        ext i
        exact (h_lhs i).symm
    _ ≤ ((⟨P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')), inferInstance⟩ :
          ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E)) C := h_sup
    _ = P' (⋂ K ∈ 𝒦, {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ K).Nonempty}) := h_rhs

/-- **Remark 3 (1) (Slutsky criterion for nets)**: if `Z i →_D Z₀` in
`(EpiLSC E, τ_e)` and `ε i →_D ε₀` in `(ℝ≥0, T_n)` where `ε₀` is `P'`-almost surely constant, then
`(Z i, ε i) →_D (Z₀, ε₀)` in `(EpiLSC E × ℝ≥0, τ_e × T)`. -/
theorem tendstoInDistributionTopsoe_prodMk_leftOrder_of_ae_const
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0} {l : Filter ι}
    {Z₀ : Ω' → EpiLSC E} {ε₀ : Ω' → ℝ≥0}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : TendstoInDistribution Z l Z₀ P P') (hε : TendstoInDistribution ε l ε₀ P P')
    (hε_const : ∃ c : ℝ≥0, ε₀ =ᵐ[P'] Function.const Ω' c) :
    TendstoInDistributionEpiLeftOrder Z ε l Z₀ ε₀ P P' := by
  let : MetricSpace (EpiLSC E) := metrizableSpaceMetric (EpiLSC E)
  have hprod_nat : TendstoInDistribution (fun i ω ↦ (Z i ω, ε i ω)) l
      (fun ω' ↦ (Z₀ ω', ε₀ ω')) P P' :=
    TendstoInDistribution.prodMk_of_ae_const hZ hε hε_const
  exact (tendstoInDistribution_iff_tendstoInDistributionTopsoe.mp hprod_nat).mono_top
    (prod_mono le_rfl leftOrderNNReal_le_nhds)

/-- **Remark 3 (2) (Independent nets)**: if `(Z i, ε i)` are `P i`-independent,
`(Z₀, ε₀)` are `P'`-independent, `Z i →_D Z₀` in `(EpiLSC E, τ_e)`, and `ε i →_D ε₀` in
`(ℝ≥0, T_n)`, then `(Z i, ε i) →_D (Z₀, ε₀)` in `(EpiLSC E × ℝ≥0, τ_e × T)`. -/
theorem tendstoInDistributionTopsoe_prodMk_leftOrder_of_indepFun
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0} {l : Filter ι}
    {Z₀ : Ω' → EpiLSC E} {ε₀ : Ω' → ℝ≥0}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : TendstoInDistribution Z l Z₀ P P') (hε : TendstoInDistribution ε l ε₀ P P')
    (h_indep : ∀ i, IndepFun (Z i) (ε i) (P i)) (h_indep₀ : IndepFun Z₀ ε₀ P') :
    TendstoInDistributionEpiLeftOrder Z ε l Z₀ ε₀ P P' := by
  let : MetricSpace (EpiLSC E) := metrizableSpaceMetric (EpiLSC E)
  have hprod_nat : TendstoInDistribution (fun i ω ↦ (Z i ω, ε i ω)) l
      (fun ω' ↦ (Z₀ ω', ε₀ ω')) P P' :=
    TendstoInDistribution.prodMk_of_indepFun hZ hε h_indep h_indep₀
  exact (tendstoInDistribution_iff_tendstoInDistributionTopsoe.mp hprod_nat).mono_top
    (prod_mono le_rfl leftOrderNNReal_le_nhds)

/-- **Remark 3 (2) (Special case of deterministic convergent tolerances)**:
if `Z i →_D Z₀` in `(EpiLSC E, τ_e)` and `c i → c₀` in `ℝ≥0`, then
`(Z i, fun _ ↦ c i) →_D (Z₀, fun _ ↦ c₀)` in `(EpiLSC E × ℝ≥0, τ_e × T)`. -/
theorem tendstoInDistributionTopsoe_prodMk_leftOrder_of_const_seq
    {Z : (i : ι) → Ω i → EpiLSC E} {l : Filter ι} {Z₀ : Ω' → EpiLSC E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : TendstoInDistribution Z l Z₀ P P') {c : ι → ℝ≥0} {c₀ : ℝ≥0}
    (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInDistributionEpiLeftOrder Z (fun i _ ↦ c i) l Z₀ (fun _ ↦ c₀) P P' := by
  have hc_dist : TendstoInDistribution (fun i (_ : Ω i) ↦ c i) l (fun _ : Ω' ↦ c₀) P P' := by
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, ?_⟩
    have hmap : ∀ i, (⟨(P i).map (fun _ : Ω i ↦ c i), inferInstance⟩ : ProbabilityMeasure ℝ≥0) =
        diracProba (c i) := fun i ↦ by
      ext s hs
      simp [diracProba, Measure.map_const, hs]
    have hmap₀ : (⟨P'.map (fun _ : Ω' ↦ c₀), inferInstance⟩ : ProbabilityMeasure ℝ≥0) =
        diracProba c₀ := by
      ext s hs
      simp [diracProba, Measure.map_const, hs]
    simp_rw [hmap, hmap₀]
    exact (continuous_diracProba.tendsto c₀).comp hc
  exact tendstoInDistributionTopsoe_prodMk_leftOrder_of_ae_const hZ hc_dist
    ⟨c₀, Eventually.of_forall fun _ ↦ rfl⟩

/-- **Theorem 6**: assume `(Z i, ε i) →_D (Z₀, 0)` in `(EpiLSC E × ℝ≥0, τ_e × T)`,
for every `η > 0` there is a compact set `K ⊆ E` with
`1 - η ≤ liminf_i P i {∅ ≠ A(Z i, ε i) ⊆ K}`, and `Z₀` has at most one minimizing point `P'`-a.s.
(`P' {argminSet Z₀ ∈ F_{0,1}} = 1`). Then `A(Z i, ε i) →_D argminSet Z₀` in the full Fell
topology `(ChabautyCloseds E, τ_F)`. -/
theorem tendstoInDistribution_epsOptimalSet_fell
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0} {l : Filter ι}
    {Z₀ : Ω' → EpiLSC E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZε : TendstoInDistributionEpiLeftOrder Z ε l Z₀ (fun _ ↦ (0 : ℝ≥0)) P P')
    (h_tight : ∀ η : ℝ≥0, 0 < η → ∃ K : Set E, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ l.liminf fun i ↦
        P i {ω | (epsOptimalSet (Z i ω) (ε i ω) : Set E).Nonempty ∧
          (epsOptimalSet (Z i ω) (ε i ω) : Set E) ⊆ K})
    (h_sub : P' {ω' | argminSet (Z₀ ω') ∈ subsingletonSet E} = 1) :
    TendstoInDistribution (fun i ω ↦ epsOptimalSet (Z i ω) (ε i ω)) l
      (fun ω' ↦ argminSet (Z₀ ω')) P P' := by
  rcases tendstoInDistributionTopsoe_epsOptimalSet_upperFell hZε with ⟨hA_ae, hA_lim, hA_top⟩
  have h_tight_Q : ∀ η : ℝ≥0, 0 < η → ∃ K : Set E, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ l.liminf fun i ↦
        ((⟨(P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)), inferInstance⟩ :
          ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
            {F | (F : Set E).Nonempty ∧ (F : Set E) ⊆ K} := by
    intro η hη
    obtain ⟨K, hK, hlim⟩ := h_tight η hη
    refine ⟨K, hK, ?_⟩
    have h_meas_K :
        MeasurableSet {F : ChabautyCloseds E | (F : Set E).Nonempty ∧ (F : Set E) ⊆ K} := by
      have h_eq : {F : ChabautyCloseds E | (F : Set E).Nonempty ∧ (F : Set E) ⊆ K} =
          chabautyHit K ∩ chabautyMiss Kᶜ := by
        ext F
        simp only [mem_ofPred_eq, mem_inter_iff, mem_chabautyHit, mem_chabautyMiss,
          disjoint_compl_right_iff_subset]
        exact ⟨fun ⟨⟨y, hyF⟩, hFK⟩ ↦ ⟨⟨y, hyF, hFK hyF⟩, hFK⟩,
          fun ⟨⟨y, hyF, _⟩, hFK⟩ ↦ ⟨⟨y, hyF⟩, hFK⟩⟩
      rw [h_eq]
      exact (isClosed_chabautyHit hK).measurableSet.inter
        (isClosed_chabautyMiss hK.isClosed.isOpen_compl).measurableSet
    have h_map : ∀ i,
        ((⟨(P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)), inferInstance⟩ :
          ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
            {F | (F : Set E).Nonempty ∧ (F : Set E) ⊆ K} =
        P i {ω | (epsOptimalSet (Z i ω) (ε i ω) : Set E).Nonempty ∧
          (epsOptimalSet (Z i ω) (ε i ω) : Set E) ⊆ K} := fun i ↦ by
      change (P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)) _ = _
      exact Measure.map_apply_of_aemeasurable (hA_ae i) h_meas_K
    simpa only [h_map] using hlim
  have h_sub_Q :
      ((⟨P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (0 : ℝ≥0)), inferInstance⟩ :
        ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
          (subsingletonSet E) = 1 := by
    change P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (0 : ℝ≥0)) (subsingletonSet E) = 1
    rw [Measure.map_apply_of_aemeasurable hA_lim isClosed_subsingletonSet.measurableSet]
    exact h_sub
  exact ⟨hA_ae, hA_lim,
    ChabautyCloseds.tendsto_of_tendstoTopsoe_upperFell_of_tight_of_subsingleton
      hA_top h_tight_Q h_sub_Q⟩

/-- **Corollary 3**: if `Z i →_D Z₀` in `(EpiLSC E, τ_e)` where `argminSet Z₀`
has at most one element `P'`-a.s. and `(argminSet (Z i))` is asymptotically contained in compact
sets with probability `≥ 1 - η`, then `argminSet (Z i) →_D argminSet Z₀` in
`(ChabautyCloseds E, τ_F)`. -/
theorem tendstoInDistribution_argminSet_fell
    {Z : (i : ι) → Ω i → EpiLSC E} {l : Filter ι} {Z₀ : Ω' → EpiLSC E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : TendstoInDistribution Z l Z₀ P P')
    (h_tight : ∀ η : ℝ≥0, 0 < η → ∃ K : Set E, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ l.liminf fun i ↦
        P i {ω | (argminSet (Z i ω) : Set E).Nonempty ∧ (argminSet (Z i ω) : Set E) ⊆ K})
    (h_sub : P' {ω' | argminSet (Z₀ ω') ∈ subsingletonSet E} = 1) :
    TendstoInDistribution (fun i ω ↦ argminSet (Z i ω)) l (fun ω' ↦ argminSet (Z₀ ω')) P P' :=
  tendstoInDistribution_epsOptimalSet_fell
    (tendstoInDistributionTopsoe_prodMk_leftOrder_of_const_seq hZ tendsto_const_nhds)
    h_tight h_sub

end DistributionalConvergence

/-! ### 5. Theorem 7: Measurable selections and Choquet capacity Portmanteau -/

section MeasurableSelections

variable {ι E Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {m' : MeasurableSpace Ω'} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E]

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
/-- **Choquet capacity functional** `T(B) = P(C ∩ B ≠ ∅)` of a random closed set `C` under `P`
(line 695 of `arXiv:2507.16297v1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def capacityFunctional (C : Ω' → ChabautyCloseds E) (P' : Measure Ω')
    (B : Set E) : ℝ≥0∞ :=
  P' {ω' | ((C ω' : Set E) ∩ B).Nonempty}

omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
/-- Definitional unfolding of `capacityFunctional`. -/
theorem capacityFunctional_def (C : Ω' → ChabautyCloseds E) (P' : Measure Ω') (B : Set E) :
    capacityFunctional C P' B = P' {ω' | ((C ω' : Set E) ∩ B).Nonempty} := rfl

section WithBorelE

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma ennreal_limsup_add_le {α : Type*} (l : Filter α) (u v : α → ℝ≥0∞) :
    l.limsup (fun i ↦ u i + v i) ≤ l.limsup u + l.limsup v := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε_pos hfin ↦ ?_
  have hu_top : l.limsup u ≠ ⊤ := (lt_of_le_of_lt le_self_add hfin).ne
  have hv_top : l.limsup v ≠ ⊤ := (lt_of_le_of_lt le_add_self hfin).ne
  let δ : ℝ≥0∞ := ((ε / 2 : ℝ≥0) : ℝ≥0∞)
  have hδ_pos : 0 < δ := ENNReal.coe_pos.mpr (half_pos hε_pos)
  have hu_lt : l.limsup u < l.limsup u + δ :=
    ENNReal.lt_add_right hu_top hδ_pos.ne'
  have hv_lt : l.limsup v < l.limsup v + δ :=
    ENNReal.lt_add_right hv_top hδ_pos.ne'
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt hu_lt, eventually_lt_of_limsup_lt hv_lt] with i hiu hiv
  calc u i + v i
      ≤ (l.limsup u + δ) + (l.limsup v + δ) := add_le_add hiu.le hiv.le
    _ = l.limsup u + l.limsup v + (δ + δ) := by ac_rfl
    _ = l.limsup u + l.limsup v + (ε : ℝ≥0∞) := by
        congr 1
        dsimp [δ]
        rw [← ENNReal.coe_add, add_halves]

/-- **Theorem 7 (Choquet capacity Portmanteau bound)**: if `(ξ i)` are measurable
selections of `A(Z i, ε i)`, `(Z i, ε i) →_D (Z₀, ε₀)` in `(EpiLSC E × ℝ≥0, τ_e × T)`, and
`(ξ i)` is asymptotically tight in compact
sets of `E`, then `limsup_i P i {ξ i ∈ F} ≤ T(F)` for every closed set `F ⊆ E`, where `T` is the
capacity functional of `A(Z₀, ε₀)`. -/
theorem limsup_measure_mem_isClosed_le_capacityFunctional
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0} {l : Filter ι}
    {Z₀ : Ω' → EpiLSC E} {ε₀ : Ω' → ℝ≥0}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZε : TendstoInDistributionEpiLeftOrder Z ε l Z₀ ε₀ P P')
    {ξ : (i : ι) → Ω i → E} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_sel : ∀ i, ∀ᵐ ω ∂P i, ξ i ω ∈ (epsOptimalSet (Z i ω) (ε i ω) : Set E))
    (h_tight : ∀ η : ℝ≥0, 0 < η → ∃ K : Set E, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ l.liminf fun i ↦ P i {ω | ξ i ω ∈ K})
    {F : Set E} (hF : IsClosed F) :
    l.limsup (fun i ↦ P i {ω | ξ i ω ∈ F}) ≤
      capacityFunctional (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')) P' F := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  rcases tendstoInDistributionTopsoe_epsOptimalSet_upperFell hZε with ⟨hA_ae, hA_lim, hA_top⟩
  have hQ_hit : ∀ {K : Set E}, IsCompact K →
      l.limsup (fun i ↦ P i {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ K).Nonempty}) ≤
        P' {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ K).Nonempty} := by
    intro K hK
    have h_sup := (@tendstoTopsoe_iff_forall_isClosed_limsup_le ι (ChabautyCloseds E)
      (upperFellTopology E) inferInstance opensMeasurableSpace_upperFell _ l _).mp
        hA_top (chabautyHit K) (isClosed_chabautyHit_upperFell hK)
    have h_lhs : ∀ i,
        ((⟨(P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)), inferInstance⟩ :
          ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
            (chabautyHit K) =
        P i {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ K).Nonempty} := fun i ↦ by
      change (P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)) (chabautyHit K) = _
      rw [Measure.map_apply_of_aemeasurable (hA_ae i) (isClosed_chabautyHit hK).measurableSet]
      rfl
    have h_rhs :
        ((⟨P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')), inferInstance⟩ :
          ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
            (chabautyHit K) =
        P' {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ K).Nonempty} := by
      change P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')) (chabautyHit K) = _
      rw [Measure.map_apply_of_aemeasurable hA_lim (isClosed_chabautyHit hK).measurableSet]
      rfl
    calc l.limsup (fun i ↦ P i {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ K).Nonempty})
        = l.limsup (fun i ↦
            ((⟨(P i).map (fun ω ↦ epsOptimalSet (Z i ω) (ε i ω)), inferInstance⟩ :
              ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
                (chabautyHit K)) := by
          congr 1
          ext i
          exact (h_lhs i).symm
      _ ≤ ((⟨P'.map (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')), inferInstance⟩ :
            ProbabilityMeasure (ChabautyCloseds E)) : Measure (ChabautyCloseds E))
              (chabautyHit K) := h_sup
      _ = P' {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ K).Nonempty} := h_rhs
  refine ENNReal.le_of_forall_pos_le_add fun η hη_pos hfin ↦ ?_
  obtain ⟨K, hK, htight_K⟩ := h_tight η hη_pos
  have hFK : IsCompact (F ∩ K) := hK.inter_left hF
  have h_step : ∀ i,
      P i {ω | ξ i ω ∈ F} ≤
        P i {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ (F ∩ K)).Nonempty} +
          P i {ω | ξ i ω ∈ K}ᶜ := fun i ↦ by
    have h_ae : P i {ω | ξ i ω ∈ F} =
        P i ({ω | ξ i ω ∈ F} ∩ {ω | ξ i ω ∈ (epsOptimalSet (Z i ω) (ε i ω) : Set E)}) := by
      refine measure_congr ?_
      filter_upwards [hξ_sel i] with ω hω
      exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    rw [h_ae]
    have h_sub_union :
        {ω | ξ i ω ∈ F} ∩ {ω | ξ i ω ∈ (epsOptimalSet (Z i ω) (ε i ω) : Set E)} ⊆
          {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ (F ∩ K)).Nonempty} ∪
            {ω | ξ i ω ∈ K}ᶜ := by
      intro ω ⟨hωF, hωA⟩
      by_cases hωK : ξ i ω ∈ K
      · exact Or.inl ⟨ξ i ω, hωA, hωF, hωK⟩
      · exact Or.inr hωK
    exact (measure_mono h_sub_union).trans (measure_union_le _ _)
  have h_compl_limsup :
      l.limsup (fun i ↦ P i {ω | ξ i ω ∈ K}ᶜ) ≤ (η : ℝ≥0∞) := by
    have h_eq_compl : ∀ i, P i {ω | ξ i ω ∈ K}ᶜ = 1 - P i {ω | ξ i ω ∈ K} := fun i ↦
      prob_compl_eq_one_sub ((hξ_meas i) hK.isClosed.measurableSet)
    simp_rw [h_eq_compl]
    have h_sub_lim :
        l.limsup (fun i ↦ (1 : ℝ≥0∞) - P i {ω | ξ i ω ∈ K}) ≤
          1 - l.liminf (fun i ↦ P i {ω | ξ i ω ∈ K}) := by
      rw [limsup_le_iff]
      intro b hb
      rcases le_or_gt b 1 with hb1_le | h1b_lt
      · have hb1 : 1 < l.liminf (fun i ↦ P i {ω | ξ i ω ∈ K}) + b :=
          ENNReal.lt_add_of_sub_lt_left (Or.inl ENNReal.one_ne_top) hb
        have h_lt : 1 - b < l.liminf (fun i ↦ P i {ω | ξ i ω ∈ K}) :=
          ENNReal.sub_lt_of_lt_add hb1_le hb1
        filter_upwards [eventually_lt_of_lt_liminf h_lt] with i hi
        exact ENNReal.sub_lt_of_lt_add prob_le_one
          (ENNReal.lt_add_of_sub_lt_left (Or.inl ENNReal.one_ne_top) hi)
      · exact Eventually.of_forall fun i ↦
          (tsub_le_self : 1 - P i {ω | ξ i ω ∈ K} ≤ 1).trans_lt h1b_lt
    refine h_sub_lim.trans ?_
    have h_one_sub : (1 : ℝ≥0∞) - (1 - (η : ℝ≥0∞)) ≤ (η : ℝ≥0∞) :=
      tsub_tsub_le
    exact (tsub_le_tsub_left htight_K 1).trans h_one_sub
  calc l.limsup (fun i ↦ P i {ω | ξ i ω ∈ F})
      ≤ l.limsup (fun i ↦
          P i {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ (F ∩ K)).Nonempty} +
            P i {ω | ξ i ω ∈ K}ᶜ) :=
        limsup_le_limsup (Eventually.of_forall h_step)
    _ ≤ l.limsup (fun i ↦
          P i {ω | ((epsOptimalSet (Z i ω) (ε i ω) : Set E) ∩ (F ∩ K)).Nonempty}) +
          l.limsup (fun i ↦ P i {ω | ξ i ω ∈ K}ᶜ) :=
        ennreal_limsup_add_le l _ _
    _ ≤ P' {ω' | ((epsOptimalSet (Z₀ ω') (ε₀ ω') : Set E) ∩ (F ∩ K)).Nonempty} + (η : ℝ≥0∞) :=
        add_le_add (hQ_hit hFK) h_compl_limsup
    _ ≤ capacityFunctional (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')) P' F + (η : ℝ≥0∞) :=
        add_le_add (measure_mono fun ω' ⟨x, hxA, hxF, _⟩ ↦ ⟨x, hxA, hxF⟩) le_rfl

/-- **Remark 5**: when `Filter.NeBot l`, choosing `F = Set.univ` in
Theorem 7 gives `T(E) = 1`, i.e. `A(Z₀, ε₀)` is `P'`-almost surely
nonempty. -/
theorem capacityFunctional_univ_eq_one_of_tight_selection
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0}
    {l : Filter ι} [Filter.NeBot l]
    {Z₀ : Ω' → EpiLSC E} {ε₀ : Ω' → ℝ≥0}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZε : TendstoInDistributionEpiLeftOrder Z ε l Z₀ ε₀ P P')
    {ξ : (i : ι) → Ω i → E} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_sel : ∀ i, ∀ᵐ ω ∂P i, ξ i ω ∈ (epsOptimalSet (Z i ω) (ε i ω) : Set E))
    (h_tight : ∀ η : ℝ≥0, 0 < η → ∃ K : Set E, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ l.liminf fun i ↦ P i {ω | ξ i ω ∈ K}) :
    capacityFunctional (fun ω' ↦ epsOptimalSet (Z₀ ω') (ε₀ ω')) P' Set.univ = 1 := by
  have h_bound := limsup_measure_mem_isClosed_le_capacityFunctional hZε hξ_meas hξ_sel h_tight
    isClosed_univ
  have h_univ : ∀ i, P i {ω | ξ i ω ∈ (Set.univ : Set E)} = 1 := fun i ↦ by
    simp
  simp only [h_univ] at h_bound
  rw [limsup_const] at h_bound
  exact le_antisymm prob_le_one h_bound

/-- **Theorem 7 (pointwise convergence in distribution to an a.s. unique
minimizer)** and **Remark 5**: when `Filter.NeBot l`, `ε₀ = 0`, and
`Argmin(Z₀) ⊆ {ξ₀}` `P'`-almost surely, `Argmin(Z₀) = {ξ₀}` `P'`-almost surely and
`ξ i →_D ξ₀` in `(E, 𝒢)`. -/
theorem tendstoInDistribution_selection_of_subset_singleton
    {Z : (i : ι) → Ω i → EpiLSC E} {ε : (i : ι) → Ω i → ℝ≥0}
    {l : Filter ι} [Filter.NeBot l]
    {Z₀ : Ω' → EpiLSC E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZε : TendstoInDistributionEpiLeftOrder Z ε l Z₀ (fun _ ↦ (0 : ℝ≥0)) P P')
    {ξ : (i : ι) → Ω i → E} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_sel : ∀ i, ∀ᵐ ω ∂P i, ξ i ω ∈ (epsOptimalSet (Z i ω) (ε i ω) : Set E))
    (h_tight : ∀ η : ℝ≥0, 0 < η → ∃ K : Set E, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ l.liminf fun i ↦ P i {ω | ξ i ω ∈ K})
    {ξ₀ : Ω' → E} (hξ₀_meas : AEMeasurable ξ₀ P')
    (h_argmin_sub : ∀ᵐ ω' ∂P', (argminSet (Z₀ ω') : Set E) ⊆ {ξ₀ ω'}) :
    (∀ᵐ ω' ∂P', (argminSet (Z₀ ω') : Set E) = {ξ₀ ω'}) ∧
      TendstoInDistribution ξ l ξ₀ P P' := by
  have hT_univ := capacityFunctional_univ_eq_one_of_tight_selection hZε hξ_meas hξ_sel h_tight
  rcases tendstoInDistributionTopsoe_epsOptimalSet_upperFell hZε with ⟨_, hA_lim, _⟩
  let A₀ : Ω' → ChabautyCloseds E := hA_lim.mk (fun ω' ↦ argminSet (Z₀ ω'))
  have hA₀_ae : (fun ω' ↦ argminSet (Z₀ ω')) =ᵐ[P'] A₀ := hA_lim.ae_eq_mk
  have h_ne_ae : ∀ᵐ ω' ∂P', (argminSet (Z₀ ω') : Set E).Nonempty := by
    have h_meas_ne : MeasurableSet {ω' | (A₀ ω' : Set E).Nonempty} := by
      have h_eq : {ω' | (A₀ ω' : Set E).Nonempty} = A₀ ⁻¹' chabautyHit Set.univ := by
        ext ω'
        simp [mem_chabautyHit]
      rw [h_eq]
      exact hA_lim.measurable_mk (isOpen_chabautyHit isOpen_univ).measurableSet
    have h_ae_A₀ : ∀ᵐ ω' ∂P', (A₀ ω' : Set E).Nonempty := by
      have h_compl : {a | ¬(A₀ a : Set E).Nonempty} = {ω' | (A₀ ω' : Set E).Nonempty}ᶜ := rfl
      rw [ae_iff, h_compl, prob_compl_eq_one_sub h_meas_ne]
      have h_eq : P' {ω' | (A₀ ω' : Set E).Nonempty} = 1 := by
        have h_congr : P' {ω' | (A₀ ω' : Set E).Nonempty} =
            P' {ω' | (argminSet (Z₀ ω') : Set E).Nonempty} := by
          refine measure_congr ?_
          filter_upwards [hA₀_ae] with ω' hω'
          simp [hω']
        rw [h_congr]
        simpa [capacityFunctional_def, argminSet_def] using hT_univ
      rw [h_eq, tsub_self]
    filter_upwards [hA₀_ae, h_ae_A₀] with ω' hω' hne
    rwa [hω']
  have h_eq_ae : ∀ᵐ ω' ∂P', (argminSet (Z₀ ω') : Set E) = {ξ₀ ω'} := by
    filter_upwards [h_ne_ae, h_argmin_sub] with ω' hne hsub
    obtain ⟨x, hx⟩ := hne
    have hx_eq : x = ξ₀ ω' := mem_singleton_iff.mp (hsub hx)
    exact Subset.antisymm hsub (singleton_subset_iff.mpr (hx_eq ▸ hx))
  refine ⟨h_eq_ae, ?_⟩
  have h_top : TendstoInDistributionTopsoe ξ l ξ₀ P P' := by
    refine ⟨fun i ↦ (hξ_meas i).aemeasurable, hξ₀_meas, ?_⟩
    refine tendstoTopsoe_iff_forall_isClosed_limsup_le.mpr fun F hF ↦ ?_
    have h_sup := limsup_measure_mem_isClosed_le_capacityFunctional hZε hξ_meas hξ_sel h_tight hF
    have h_lhs : ∀ i,
        ((⟨(P i).map (ξ i), inferInstance⟩ : ProbabilityMeasure E) : Measure E) F =
          P i {ω | ξ i ω ∈ F} := fun i ↦ by
      change (P i).map (ξ i) F = _
      exact Measure.map_apply (hξ_meas i) hF.measurableSet
    have h_rhs :
        ((⟨P'.map ξ₀, inferInstance⟩ : ProbabilityMeasure E) : Measure E) F =
          capacityFunctional (fun ω' ↦ epsOptimalSet (Z₀ ω') (0 : ℝ≥0)) P' F := by
      change P'.map ξ₀ F = P' {ω' | ((argminSet (Z₀ ω') : Set E) ∩ F).Nonempty}
      rw [Measure.map_apply_of_aemeasurable hξ₀_meas hF.measurableSet]
      refine measure_congr ?_
      filter_upwards [h_eq_ae] with ω' hω'
      simp only [mem_preimage, hω', singleton_inter_nonempty]
    calc l.limsup (fun i ↦
          ((⟨(P i).map (ξ i), inferInstance⟩ : ProbabilityMeasure E) : Measure E) F)
        = l.limsup (fun i ↦ P i {ω | ξ i ω ∈ F}) := by
          congr 1
          ext i
          exact h_lhs i
      _ ≤ capacityFunctional (fun ω' ↦ epsOptimalSet (Z₀ ω') (0 : ℝ≥0)) P' F := h_sup
      _ = ((⟨P'.map ξ₀, inferInstance⟩ : ProbabilityMeasure E) : Measure E) F := h_rhs.symm
  exact h_top.tendstoInDistribution

end WithBorelE

end MeasurableSelections

/-! ### 6. Joint intended-domain non-vacuity witness on `ℝ` -/

section RealWitness

/-- On `ℝ`, the `ε`-optimal solution set of `shiftedQuadReal n` (`x ↦ (x - 1/(n+1))^2`) for
`ε = Real.toNNReal (1 / (n + 1)^2)` is the closed interval `[0, 2/(n+1)]`, and its unique
minimizer is `{1 / (n + 1)}`. -/
theorem argminSet_shiftedQuadReal (n : ℕ) :
    argminSet (shiftedQuadReal n) = ChabautyCloseds.singleton (1 / ((n : ℝ) + 1)) := by
  ext x
  change x ∈ (argminSet (shiftedQuadReal n) : Set ℝ) ↔
    x ∈ (ChabautyCloseds.singleton (1 / ((n : ℝ) + 1)) : Set ℝ)
  simp only [mem_argminSet_iff, ChabautyCloseds.coe_singleton, mem_singleton_iff]
  have h_inf : infOnSet Set.univ (shiftedQuadReal n) = (0 : EReal) := by
    refine le_antisymm ?_ (le_infOnSet_iff.mpr fun y _ ↦ ?_)
    · have h_at := infOnSet_le_apply (mem_univ (1 / ((n : ℝ) + 1))) (f := shiftedQuadReal n)
      simpa [shiftedQuadReal] using h_at
    · simp only [shiftedQuadReal, EpiLSC.ofContinuousReal_apply, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact sq_nonneg _
  rw [h_inf]
  simp only [shiftedQuadReal, EpiLSC.ofContinuousReal_apply, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff, sq_eq_zero_iff, sub_eq_zero]

/-- On `ℝ`, the unique minimizer of `quadReal` (`x ↦ x^2`) is `{0}`. -/
theorem argminSet_quadReal :
    argminSet quadReal = ChabautyCloseds.singleton (0 : ℝ) := by
  ext x
  change x ∈ (argminSet quadReal : Set ℝ) ↔ x ∈ (ChabautyCloseds.singleton (0 : ℝ) : Set ℝ)
  simp only [mem_argminSet_iff, ChabautyCloseds.coe_singleton, mem_singleton_iff]
  have h_inf : infOnSet Set.univ quadReal = (0 : EReal) := by
    refine le_antisymm ?_ (le_infOnSet_iff.mpr fun y _ ↦ ?_)
    · have h_at := infOnSet_le_apply (mem_univ (0 : ℝ)) (f := quadReal)
      simpa [quadReal] using h_at
    · simp only [quadReal, EpiLSC.ofContinuousReal_apply, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact sq_nonneg _
  rw [h_inf]
  simp only [quadReal, EpiLSC.ofContinuousReal_apply, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff, sq_eq_zero_iff]

/-- **Joint intended-domain witness on `ℝ`**: over the non-degenerate two-point probability space
`Bool` equipped with the fair coin measure `(2⁻¹) • δ_false + (2⁻¹) • δ_true`, for the
non-constant normal integrands `Z_n(b) = shiftedQuadReal (n + if b then 1 else 0)`,
`Z_0(b) = quadReal` (`x ↦ x^2`), tolerances `ε_n = Real.toNNReal (1 / (n + 1))`, and selections
`ξ_n(b) = 1 / (n + if b then 2 else 1)`, every hypothesis of Theorem 6 and Theorem 7 holds jointly,
yielding both `A(Z_n, ε_n) →_D {0}` in `(ChabautyCloseds ℝ, τ_F)` and `ξ_n →_D 0` in `ℝ`. -/
theorem joint_witness_shiftedQuadReal :
    let Z : ℕ → Bool → EpiLSC ℝ := fun n b ↦
      if b then shiftedQuadReal (n + 1) else shiftedQuadReal n
    let Z₀ : Bool → EpiLSC ℝ := fun _ ↦ quadReal
    let ε : ℕ → Bool → ℝ≥0 := fun n _ ↦ Real.toNNReal (1 / ((n : ℝ) + 1))
    let ξ : ℕ → Bool → ℝ := fun n b ↦
      if b then 1 / ((n : ℝ) + 2) else 1 / ((n : ℝ) + 1)
    let ξ₀ : Bool → ℝ := fun _ ↦ 0
    let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    have : IsProbabilityMeasure μ := ⟨by
      change ((2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true) Set.univ = 1
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      simp only [measure_univ, mul_one]
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
    let P : ℕ → Measure Bool := fun _ ↦ μ
    let P₀ : Measure Bool := μ
    TendstoInDistribution (fun n ω ↦ epsOptimalSet (Z n ω) (ε n ω)) atTop
      (fun ω' ↦ argminSet (Z₀ ω')) P P₀ ∧
    TendstoInDistribution ξ atTop ξ₀ P P₀ := by
  intro Z Z₀ ε ξ ξ₀ μ hμ P P₀
  have h_inf_shift : ∀ k : ℕ, infOnSet Set.univ (shiftedQuadReal k) = (0 : EReal) := fun k ↦ by
    refine le_antisymm ?_ (le_infOnSet_iff.mpr fun y _ ↦ ?_)
    · simpa [shiftedQuadReal] using infOnSet_le_apply (mem_univ (1 / ((k : ℝ) + 1)))
        (f := shiftedQuadReal k)
    · simp only [shiftedQuadReal, EpiLSC.ofContinuousReal_apply, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact sq_nonneg _
  have hZ_dist : TendstoInDistribution Z atTop Z₀ P P₀ := by
    refine ⟨fun _ ↦ measurable_from_top.aemeasurable, measurable_from_top.aemeasurable,
      ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mpr fun O hO ↦ ?_⟩
    change P₀.map Z₀ O ≤ atTop.liminf fun n ↦ (P n).map (Z n) O
    by_cases hmem : quadReal ∈ O
    · have hev₀ : ∀ᶠ n in atTop, shiftedQuadReal n ∈ O :=
        tendsto_shiftedQuadReal_atTop (hO.mem_nhds hmem)
      have hev₁ : ∀ᶠ n in atTop, shiftedQuadReal (n + 1) ∈ O :=
        (tendsto_add_atTop_nat 1).eventually hev₀
      have h_rhs : P₀.map Z₀ O = 1 := by
        rw [Measure.map_apply measurable_from_top hO.measurableSet]
        have hpre : Z₀ ⁻¹' O = Set.univ := by ext b; simp [Z₀, hmem]
        rw [hpre, measure_univ]
      have h_lhs : ∀ᶠ n in atTop, (P n).map (Z n) O = 1 := by
        filter_upwards [hev₀, hev₁] with n hn₀ hn₁
        rw [Measure.map_apply measurable_from_top hO.measurableSet]
        have hpre : Z n ⁻¹' O = Set.univ := by
          ext b; cases b <;> simp [Z, hn₀, hn₁]
        rw [hpre, measure_univ]
      rw [h_rhs]
      exact le_of_eq_of_le (liminf_const (1 : ℝ≥0∞)).symm
        (liminf_le_liminf (h_lhs.mono fun _ h ↦ h.ge))
    · have h_rhs : P₀.map Z₀ O = 0 := by
        rw [Measure.map_apply measurable_from_top hO.measurableSet]
        have hpre : Z₀ ⁻¹' O = ∅ := by ext b; simp [Z₀, hmem]
        rw [hpre, measure_empty]
      rw [h_rhs]
      exact zero_le
  have hε_tend : Tendsto (fun n : ℕ ↦ Real.toNNReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h_eq : (fun n : ℕ ↦ ((Real.toNNReal (1 / ((n : ℝ) + 1)) : ℝ≥0) : ℝ)) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n
      exact Real.coe_toNNReal _ (by positivity)
    rw [h_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hZε := tendstoInDistributionTopsoe_prodMk_leftOrder_of_const_seq hZ_dist hε_tend
  have h_sub_eps : ∀ (n : ℕ) (b : Bool),
      (epsOptimalSet (Z n b) (ε n b) : Set ℝ) ⊆ Metric.closedBall (0 : ℝ) 2 := by
    intro n b x hx
    let k : ℕ := if b then n + 1 else n
    have hk_eq : Z n b = shiftedQuadReal k := by cases b <;> rfl
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have h_inv_n_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_pos
    have h_inv_k_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := div_pos zero_lt_one hk_pos
    rw [mem_epsOptimalSet_iff, hk_eq, h_inf_shift k, zero_add] at hx
    simp only [shiftedQuadReal, EpiLSC.ofContinuousReal_apply, EReal.coe_le_coe_iff, ε,
      Real.coe_toNNReal _ h_inv_n_pos.le] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have h_inv_n_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
    have h_inv_k_le : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
    have h_sq_le : (x - 1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 := by linarith
    have h_abs_le : |x - 1 / ((k : ℝ) + 1)| ≤ 1 := by
      nlinarith [sq_abs (x - 1 / ((k : ℝ) + 1)), abs_nonneg (x - 1 / ((k : ℝ) + 1))]
    have h_tri : |x| ≤ |x - 1 / ((k : ℝ) + 1)| + |1 / ((k : ℝ) + 1)| := by
      simpa using abs_add_le (x - 1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1))
    have h_abs_inv : |1 / ((k : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_pos h_inv_k_pos]
      exact h_inv_k_le
    linarith
  have h_mem_self : ∀ (n : ℕ) (b : Bool),
      ξ n b ∈ (epsOptimalSet (Z n b) (ε n b) : Set ℝ) := fun n b ↦ by
    cases b <;> dsimp [Z, ε, ξ] <;> rw [mem_epsOptimalSet_iff]
    · rw [h_inf_shift n, zero_add, shiftedQuadReal_apply, sub_self]
      norm_num
    · rw [h_inf_shift (n + 1), zero_add, shiftedQuadReal_apply, Nat.cast_add, Nat.cast_one]
      have h_zero : (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1 + 1)) ^ 2 = 0 := by ring
      rw [h_zero, EReal.coe_zero]
      exact EReal.coe_nonneg.mpr (NNReal.coe_nonneg _)
  have hξ_sel : ∀ n : ℕ, ∀ᵐ ω ∂P n,
      ξ n ω ∈ (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ) := fun n ↦
    Eventually.of_forall (h_mem_self n)
  have h_tight_A : ∀ η : ℝ≥0, 0 < η → ∃ K : Set ℝ, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ atTop.liminf fun n ↦
        P n {ω | (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ).Nonempty ∧
          (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ) ⊆ K} := fun η _ ↦ by
    refine ⟨Metric.closedBall (0 : ℝ) 2, isCompact_closedBall 0 2, ?_⟩
    have h_one : ∀ n : ℕ,
        P n {ω | (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ).Nonempty ∧
          (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ) ⊆ Metric.closedBall 0 2} = 1 := fun n ↦ by
      have h_univ : {ω : Bool | (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ).Nonempty ∧
          (epsOptimalSet (Z n ω) (ε n ω) : Set ℝ) ⊆ Metric.closedBall 0 2} = Set.univ := by
        ext b
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨ξ n b, h_mem_self n b⟩, h_sub_eps n b⟩⟩
      rw [h_univ, measure_univ]
    simp only [h_one, liminf_const]
    exact tsub_le_self
  have h_tight_ξ : ∀ η : ℝ≥0, 0 < η → ∃ K : Set ℝ, IsCompact K ∧
      1 - (η : ℝ≥0∞) ≤ atTop.liminf fun n ↦ P n {ω | ξ n ω ∈ K} := fun η _ ↦ by
    refine ⟨Metric.closedBall (0 : ℝ) 2, isCompact_closedBall 0 2, ?_⟩
    have h_one : ∀ n : ℕ, P n {ω | ξ n ω ∈ Metric.closedBall 0 2} = 1 := fun n ↦ by
      have h_univ : {ω : Bool | ξ n ω ∈ Metric.closedBall 0 2} = Set.univ := by
        ext b
        simp only [mem_ofPred_eq, mem_univ, iff_true, Metric.mem_closedBall, Real.dist_eq, sub_zero]
        cases b
        · simp only [ξ, Bool.false_eq_true, ↓reduceIte]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h_den_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
          rw [abs_of_pos (div_pos zero_lt_one h_den_pos)]
          exact (div_le_one_of_le₀ hn1 h_den_pos.le).trans one_le_two
        · simp only [ξ, ↓reduceIte]
          have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h_den_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
          rw [abs_of_pos (div_pos zero_lt_one h_den_pos)]
          exact (div_le_one_of_le₀ hn2 h_den_pos.le).trans one_le_two
      rw [h_univ, measure_univ]
    simp only [h_one, liminf_const]
    exact tsub_le_self
  have h_sub_Z₀ : P₀ {ω' | argminSet (Z₀ ω') ∈ subsingletonSet ℝ} = 1 := by
    have h_univ : {ω' : Bool | argminSet (Z₀ ω') ∈ subsingletonSet ℝ} = Set.univ := by
      ext b
      simp [Z₀, argminSet_quadReal]
    rw [h_univ, measure_univ]
  have h_argmin_sub : ∀ᵐ ω' ∂P₀, (argminSet (Z₀ ω') : Set ℝ) ⊆ {ξ₀ ω'} :=
    Eventually.of_forall fun _ ↦ by simp [Z₀, ξ₀, argminSet_quadReal]
  exact ⟨tendstoInDistribution_epsOptimalSet_fell hZε h_tight_A h_sub_Z₀,
    (tendstoInDistribution_selection_of_subset_singleton hZε (fun _ ↦ measurable_from_top)
      hξ_sel h_tight_ξ measurable_from_top.aemeasurable h_argmin_sub).2⟩

end RealWitness

end Papers.arxiv_2507_16297

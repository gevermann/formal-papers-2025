module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2512_08601.FVIConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Main FVI Convergence Theorems (`thm:fvi`, Causal Trajectory, and Fubini Bound)

Formalization of the main FVI convergence theorem in Section 4.7 (`thm:fvi`, `L1284–1303`) and
Appendix A.2 (`L2054–2108`) of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`), under
standard Lean axioms:

- **Section 1 (Product Space, Causal Trajectory, and Fubini One-Step Bound)**: multi-iteration
  i.i.d. sampling law `fviProdMeasure`, causal trajectory `fviTraj`, coordinate splitting via
  `MeasureTheory.measurePreserving_piFinSuccAbove`, and conditional expectation bound
  `fvi_oneStep_integral_le` via `lem_projection_angle_optVal`, `lem_sigma_l2_tau_inf`, and
  `shapiro_saa_prob_bound`.
- **Section 2 (Theorem `thm:fvi`)**: finite-horizon expectation bound (`thm_fvi`) and
  asymptotic `L¹` convergence `E[‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] → 0`, plus the concrete affine PGD
  specialization `thm_fvi_affine_pgd` using `PGD.pgdIter`.

## Formalization Notes

- In `thm:fvi` (`L1295, L1300, L2096–2101`), PGD requires `η_t * L_∇ ≤ 1` rather than
  `η_t ≤ 1 / κ_t^*`, and the `γ^{T - t}` term bounds `sup_{θ ∈ Θ} ‖V_θ - Ṽ*‖_{τ, ∞}` by a
  uniform radius `ρ_init` (e.g., `‖L‖_{τ, ∞} D_Θ` or `2 ρ` when `V_Θ ⊆ B_ρ^τ(0)` and
  `V* ∈ V_Θ`) rather than `ρ`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_08601

/-! ### 1. Product Sampling Law, Causal FVI Trajectory, and Fubini One-Step Bound -/

section TrajectoryAndFubini

private lemma measurableSet_of_finite_fvi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {n : ℕ} (A : Set (Fin n → S)) : MeasurableSet A := by
  have hsing : ∀ x : Fin n → S, MeasurableSet ({x} : Set (Fin n → S)) := fun x ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)
  rw [show A = ⋃ x ∈ (Set.toFinite A).toFinset, ({x} : Set (Fin n → S)) by ext x; simp]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ hsing x

private lemma sigmaNorm_sub_symm {S : Type*} [Fintype S] (σ : S → ℝ) (U V : S → ℝ) :
    sigmaNorm σ (U - V) = sigmaNorm σ (V - U) := by
  rw [sigmaNorm_def, sigmaNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Pi.sub_apply]
  rw [sub_sq, sub_sq]
  ring

private lemma geom_sum_tail_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, γ ^ (m - 1 - j) ≤ 1 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [Finset.sum_range_reflect (fun i ↦ γ ^ i) m, geom_sum_eq hγ1.ne]
  have hnum : 1 - γ ^ m ≤ 1 := by linarith [pow_nonneg hγ0 m]
  rw [show (γ ^ m - 1) / (γ - 1) = (1 - γ ^ m) / (1 - γ) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  exact div_le_div_of_nonneg_right hnum h1γ.le

/-- Multi-iteration independent sampling probability measure
`⨂_{t < T} σ^{n(t)}` on `∀ t : Fin T, Fin (n t.1) → S`. -/
noncomputable def fviProdMeasure {S : Type*} [MeasurableSpace S] (σ : PMF S) (n : ℕ → ℕ)
    (T : ℕ) : Measure (∀ t : Fin T, Fin (n t.1) → S) :=
  Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin (n t.1) ↦ σ.toMeasure

theorem fviProdMeasure_isProbability {S : Type*} [MeasurableSpace S] (σ : PMF S)
    (n : ℕ → ℕ) (T : ℕ) : IsProbabilityMeasure (fviProdMeasure σ n T) :=
  MeasureTheory.Measure.pi.instIsProbabilityMeasure _

/-- Causal FVI parameter trajectory `θ̃_0, θ̃_1, ..., θ̃_T` driven by iteration-dependent
estimator rules `est k Vtarget samples θ_curr` and multi-round sample batches `ω`. -/
def fviTraj {S P : Type*} [DecidableEq S] [TopologicalSpace P] {s_infty : S} {K : ℕ}
    (scheme : ApproxScheme S s_infty P K) (B : (S → ℝ) → (S → ℝ)) {n : ℕ → ℕ}
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n k) → S) → P → P) (θ₀ : P) {T : ℕ}
    (ω : ∀ t : Fin T, Fin (n t.1) → S) : ℕ → P
  | 0 => θ₀
  | k + 1 =>
    if hk : k < T then
      est k (B (scheme.val (fviTraj scheme B est θ₀ ω k))) (ω ⟨k, hk⟩)
        (fviTraj scheme B est θ₀ ω k)
    else fviTraj scheme B est θ₀ ω k

@[simp, grind =]
theorem fviTraj_zero {S P : Type*} [DecidableEq S] [TopologicalSpace P] {s_infty : S} {K : ℕ}
    (scheme : ApproxScheme S s_infty P K) (B : (S → ℝ) → (S → ℝ)) {n : ℕ → ℕ}
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n k) → S) → P → P) (θ₀ : P) {T : ℕ}
    (ω : ∀ t : Fin T, Fin (n t.1) → S) :
    fviTraj scheme B est θ₀ ω 0 = θ₀ :=
  rfl

theorem fviTraj_succ_of_lt {S P : Type*} [DecidableEq S] [TopologicalSpace P] {s_infty : S}
    {K : ℕ} (scheme : ApproxScheme S s_infty P K) (B : (S → ℝ) → (S → ℝ)) {n : ℕ → ℕ}
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n k) → S) → P → P) (θ₀ : P) {T : ℕ}
    (ω : ∀ t : Fin T, Fin (n t.1) → S) {k : ℕ} (hk : k < T) :
    fviTraj scheme B est θ₀ ω (k + 1) =
      est k (B (scheme.val (fviTraj scheme B est θ₀ ω k))) (ω ⟨k, hk⟩)
        (fviTraj scheme B est θ₀ ω k) := by
  simp [fviTraj, hk]

theorem fviTraj_congr_lt {S P : Type*} [DecidableEq S] [TopologicalSpace P] {s_infty : S}
    {K : ℕ} (scheme : ApproxScheme S s_infty P K) (B : (S → ℝ) → (S → ℝ)) {n : ℕ → ℕ}
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n k) → S) → P → P) (θ₀ : P) {T : ℕ}
    {ω₁ ω₂ : ∀ t : Fin T, Fin (n t.1) → S} {k : ℕ}
    (hω : ∀ t : Fin T, t.1 < k → ω₁ t = ω₂ t) :
    fviTraj scheme B est θ₀ ω₁ k = fviTraj scheme B est θ₀ ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun t ht ↦ hω t (Nat.lt_succ_of_lt ht)
    by_cases hk : k < T
    · rw [fviTraj_succ_of_lt scheme B est θ₀ ω₁ hk,
        fviTraj_succ_of_lt scheme B est θ₀ ω₂ hk, ih', hω ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp [fviTraj, hk, ih']

theorem fviTraj_mem {S P : Type*} [DecidableEq S] [TopologicalSpace P] {s_infty : S} {K : ℕ}
    (scheme : ApproxScheme S s_infty P K) (B : (S → ℝ) → (S → ℝ)) {n : ℕ → ℕ}
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n k) → S) → P → P)
    (hest : ∀ k Vtarget samples θ, θ ∈ scheme.paramSet → est k Vtarget samples θ ∈ scheme.paramSet)
    {θ₀ : P} (hθ₀ : θ₀ ∈ scheme.paramSet) {T : ℕ}
    (ω : ∀ t : Fin T, Fin (n t.1) → S) (k : ℕ) :
    fviTraj scheme B est θ₀ ω k ∈ scheme.paramSet := by
  induction k with
  | zero => exact hθ₀
  | succ k ih =>
    by_cases hk : k < T
    · rw [fviTraj_succ_of_lt scheme B est θ₀ ω hk]
      exact hest k _ _ _ ih
    · simp only [fviTraj, hk, ↓reduceDIte]
      exact ih

/-- Uniform `‖·‖_{τ, ∞}` bound `‖V_θ - Ṽ*‖_{τ, ∞} ≤ ‖L‖_{τ, ∞} D_Θ` holding for all `θ ∈ Θ`
from statewise Lipschitz continuity and `Ṽ* ∈ V_Θ` (`lem:Vtheta_state_bound` / Erratum 6b). -/
theorem tauNorm_sub_pviLimit_le_diam {S A P : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [PseudoMetricSpace P] {s_infty : S} {P_mdp : S → A → PMF S} {r : S → A → ℝ}
    {σ : S → ℝ} {τ : S → ℝ} {γ : ℝ} {K : ℕ} {scheme : ApproxScheme S s_infty P K}
    {L : S → ℝ} (hL : IsStateLipschitz scheme L)
    (hcontr : IsContractivePVI σ scheme.valSet P_mdp r s_infty τ γ)
    {θ : P} (hθ : θ ∈ scheme.paramSet) :
    tauNorm τ (scheme.val θ - pviLimit hcontr) ≤ tauNorm τ L * Metric.diam scheme.paramSet := by
  have hmem := pviLimit_mem scheme.valSet_nonempty scheme.isCompact_valSet hcontr
  obtain ⟨θStar, hθStar, hval⟩ := (scheme.mem_valSet_iff _).mp hmem
  refine (tauNorm_le_iff τ _ (mul_nonneg (tauNorm_nonneg hcontr.τ_pos L)
    Metric.diam_nonneg)).mpr fun s ↦ ?_
  rw [Pi.sub_apply, ← hval]
  calc
    |scheme.val θ s - scheme.val θStar s| / τ s
        ≤ (L s * dist θ θStar) / τ s :=
          div_le_div_of_nonneg_right (hL.lip s θ hθ θStar hθStar) (hcontr.τ_pos s).le
    _ = (L s / τ s) * dist θ θStar := by ring
    _ ≤ tauNorm τ L * Metric.diam scheme.paramSet :=
        mul_le_mul ((abs_of_nonneg (hL.nonneg s) ▸ abs_div_tau_le_tauNorm τ L s))
          (Metric.dist_le_diam_of_mem scheme.isCompact_paramSet.isBounded hθ hθStar)
          dist_nonneg (tauNorm_nonneg hcontr.τ_pos L)

/-- Single-step conditional expectation bound (`L2070–2087`): for any fixed target `B Vtilde`,
an estimator returning `θtilde ∈ Θ` that lies outside `Θ_{t, ε}^*` with probability `≤ α`
satisfies `E[‖V_{θtilde} - Π^σ_Θ B Vtilde‖_{τ, ∞}] ≤ ‖L‖_{τ, ∞} α D_Θ + √ε / c(σ, τ)`. -/
theorem fvi_oneStep_sample_integral_le {S A P : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] [PseudoMetricSpace P]
    {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (hconv : Convex ℝ scheme.valSet)
    {L : S → ℝ} (hL : IsStateLipschitz scheme L) (σ : PMF S)
    (hσ_pos : ∀ s ≠ s_infty, 0 < (σ s).toReal) (P_mdp : S → A → PMF S) (r : S → A → ℝ)
    {τ : S → ℝ} (hτ_pos : ∀ s : S, 0 < τ s) (Vtilde : S → ℝ) {n : ℕ} {ε α : ℝ}
    (hα : 0 ≤ α) (θtilde : (Fin n → S) → P)
    (hθ_mem : ∀ samples : Fin n → S, θtilde samples ∈ scheme.paramSet)
    (hprob : Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S |
          θtilde samples ∉ fviEpsOptSet scheme σ (undiscBellman P_mdp r Vtilde) ε} ≤
      ENNReal.ofReal α) :
    ∫ samples : Fin n → S,
        tauNorm τ
          (scheme.val (θtilde samples) -
            pviOp (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r Vtilde)
        ∂Measure.pi (fun _ : Fin n ↦ σ.toMeasure) ≤
      tauNorm τ L * α * Metric.diam scheme.paramSet +
        Real.sqrt ε / cSigmaTau (fun s ↦ (σ s).toReal) τ := by
  let μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ σ.toMeasure
  let σR : S → ℝ := fun s ↦ (σ s).toReal
  let Vtarget : S → ℝ := undiscBellman P_mdp r Vtilde
  have hσ_prob : IsProbDist σR := ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one σ⟩
  have hτ_le_max : ∃ τ₀ : ℝ, ∀ s : S, τ s ≤ τ₀ := by
    obtain ⟨s₀, _⟩ := σ.support_nonempty
    exact ⟨Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ τ,
      fun s ↦ Finset.le_sup' τ (Finset.mem_univ s)⟩
  obtain ⟨τ₀, hτ_le⟩ := hτ_le_max
  have hc_pos : 0 < cSigmaTau σR τ := cSigmaTau_pos hσ_prob hτ_pos
  obtain ⟨θStar, hθStar⟩ := fviOptSet_nonempty scheme σ Vtarget
  have hproj_eq : scheme.val θStar = pviOp σR scheme.valSet P_mdp r Vtilde := by
    rw [pviOp_apply]
    refine eq_sigmaProj_of_isMinOn (fun _ ↦ ENNReal.toReal_nonneg) hσ_pos scheme.valSet_nonempty
      scheme.isCompact_valSet hconv scheme.valSet_subset_V0Space
      ⟨θStar, hθStar.1, rfl⟩ ?_
    rintro V ⟨θ, hθ, rfl⟩
    refine (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp ?_
    rw [sigmaNorm_sub_symm σR (scheme.val θStar) Vtarget,
      sigmaNorm_sub_symm σR (scheme.val θ) Vtarget,
      ← fviLossExp_eq_sigmaNorm_sq, ← fviLossExp_eq_sigmaNorm_sq]
    exact hθStar.2 hθ
  let G : Set (Fin n → S) :=
    {samples : Fin n → S | θtilde samples ∈ fviEpsOptSet scheme σ Vtarget ε}
  let C : ℝ := tauNorm τ L * Metric.diam scheme.paramSet
  have hC_nn : 0 ≤ C := mul_nonneg (tauNorm_nonneg hτ_pos L) Metric.diam_nonneg
  have hgood : ∀ samples ∈ G,
      tauNorm τ (scheme.val (θtilde samples) - scheme.val θStar) ≤
        Real.sqrt ε / cSigmaTau σR τ := by
    intro samples hG
    have hV0 : ∀ s : S, σR s = 0 → (scheme.val (θtilde samples) - scheme.val θStar) s = 0 := by
      intro s hs0
      have hs_inf : s = s_infty := by
        by_contra hne
        exact (hσ_pos s hne).ne' hs0
      rw [Pi.sub_apply, hs_inf, scheme.val_apply_self, scheme.val_apply_self, sub_self]
    have hl2 := (lem_sigma_l2_tau_inf hσ_prob hτ_pos hτ_le hV0).1
    have hangle := lem_projection_angle_optVal scheme σ Vtarget hconv hθStar (hθ_mem samples)
    have hopt : fviLossExp scheme σ Vtarget (θtilde samples) - fviOptVal scheme σ Vtarget ≤ ε := by
      rw [Set.mem_ofPred_eq, mem_fviEpsOptSet_iff] at hG
      linarith [hG.2]
    have hsq_le : sigmaNorm σR (scheme.val (θtilde samples) - scheme.val θStar) ^ 2 ≤ ε :=
      hangle.trans hopt
    have hsqrt_le : sigmaNorm σR (scheme.val (θtilde samples) - scheme.val θStar) ≤ Real.sqrt ε :=
      Real.le_sqrt_of_sq_le hsq_le
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact hl2.trans hsqrt_le
  have hdiam_bd : ∀ samples : Fin n → S,
      tauNorm τ (scheme.val (θtilde samples) - scheme.val θStar) ≤ C := fun samples ↦ by
    refine (tauNorm_le_iff τ _ hC_nn).mpr fun s ↦ ?_
    rw [Pi.sub_apply]
    calc
      |scheme.val (θtilde samples) s - scheme.val θStar s| / τ s
          ≤ (L s * dist (θtilde samples) θStar) / τ s :=
            div_le_div_of_nonneg_right
              (hL.lip s _ (hθ_mem samples) _ hθStar.1) (hτ_pos s).le
      _ = (L s / τ s) * dist (θtilde samples) θStar := by ring
      _ ≤ tauNorm τ L * Metric.diam scheme.paramSet :=
          mul_le_mul (abs_of_nonneg (hL.nonneg s) ▸ abs_div_tau_le_tauNorm τ L s)
            (Metric.dist_le_diam_of_mem scheme.isCompact_paramSet.isBounded
              (hθ_mem samples) hθStar.1)
            dist_nonneg (tauNorm_nonneg hτ_pos L)
  have hpt : ∀ samples : Fin n → S,
      tauNorm τ (scheme.val (θtilde samples) - pviOp σR scheme.valSet P_mdp r Vtilde) ≤
        Real.sqrt ε / cSigmaTau σR τ + Gᶜ.indicator (fun _ ↦ C) samples := fun samples ↦ by
    rw [← hproj_eq]
    by_cases hG : samples ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hG), add_zero]
      exact hgood samples hG
    · rw [Set.indicator_of_mem hG]
      linarith [hdiam_bd samples, div_nonneg (Real.sqrt_nonneg ε) hc_pos.le]
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_indicator_const C (measurableSet_of_finite_fvi Gᶜ), smul_eq_mul] at hint
  have hprob' : μ Gᶜ ≤ ENNReal.ofReal α := hprob
  have hreal_le : μ.real Gᶜ ≤ α := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob').trans_eq (ENNReal.toReal_ofReal hα)
  have hmul : μ.real Gᶜ * C ≤ α * C := mul_le_mul_of_nonneg_right hreal_le hC_nn
  linarith [show α * C = tauNorm τ L * α * Metric.diam scheme.paramSet by dsimp only [C]; ring]

/-- Global Fubini single-step expectation bound for causal FVI trajectories `fviTraj` (`L2085`):
for every step `t < T`, `E[‖V_{θ̃_{t+1}} - Π^σ_Θ B V_{θ̃_t}‖_{τ, ∞}] ≤ ‖L‖_{τ, ∞} α_t D_Θ +
√ε_t / c(σ, τ)`. -/
theorem fvi_oneStep_integral_le {S A P : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] [PseudoMetricSpace P]
    {s_infty : S} {K : ℕ} (scheme : ApproxScheme S s_infty P K) (hconv : Convex ℝ scheme.valSet)
    {L : S → ℝ} (hL : IsStateLipschitz scheme L) (σ : PMF S)
    (hσ_pos : ∀ s ≠ s_infty, 0 < (σ s).toReal) (P_mdp : S → A → PMF S) (r : S → A → ℝ)
    {τ : S → ℝ} (hτ_pos : ∀ s : S, 0 < τ s) {n_seq : ℕ → ℕ}
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n_seq k) → S) → P → P)
    (hest_mem : ∀ k Vtarget samples θ,
      θ ∈ scheme.paramSet → est k Vtarget samples θ ∈ scheme.paramSet)
    {θ₀ : P} (hθ₀ : θ₀ ∈ scheme.paramSet) {T : ℕ} (t : Fin T) {ε_t α_t : ℝ}
    (hα : 0 ≤ α_t)
    (hprob : ∀ Vtilde ∈ scheme.valSet, ∀ θ_curr ∈ scheme.paramSet,
      Measure.pi (fun _ : Fin (n_seq t.1) ↦ σ.toMeasure)
          {samples : Fin (n_seq t.1) → S |
            est t.1 (undiscBellman P_mdp r Vtilde) samples θ_curr ∉
              fviEpsOptSet scheme σ (undiscBellman P_mdp r Vtilde) ε_t} ≤
        ENNReal.ofReal α_t) :
    ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
        tauNorm τ
          (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + 1)) -
            pviOp (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r
              (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω t.1)))
        ∂fviProdMeasure σ n_seq T ≤
      tauNorm τ L * α_t * Metric.diam scheme.paramSet +
        Real.sqrt ε_t / cSigmaTau (fun s ↦ (σ s).toReal) τ := by
  cases T with
  | zero => exact Fin.elim0 t
  | succ m =>
    let μ_fam : (i : Fin (m + 1)) → Measure (Fin (n_seq i.1) → S) :=
      fun i ↦ Measure.pi fun _ : Fin (n_seq i.1) ↦ σ.toMeasure
    let e :=
      (MeasurableEquiv.piFinSuccAbove (fun i : Fin (m + 1) ↦ Fin (n_seq i.1) → S) t).symm
    have hmp : MeasurePreserving e
        ((μ_fam t).prod (Measure.pi fun j : Fin m ↦ μ_fam (t.succAbove j)))
        (fviProdMeasure σ n_seq (m + 1)) :=
      (measurePreserving_piFinSuccAbove μ_fam t).symm
    let g : (∀ i : Fin (m + 1), Fin (n_seq i.1) → S) → ℝ := fun ω ↦
      tauNorm τ
        (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + 1)) -
          pviOp (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r
            (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω t.1)))
    change ∫ ω, g ω ∂fviProdMeasure σ n_seq (m + 1) ≤ _
    rw [← hmp.integral_comp', integral_prod_symm _ Integrable.of_finite]
    obtain ⟨s_init, _⟩ := σ.support_nonempty
    let s₀ : Fin (n_seq t.1) → S := fun _ ↦ s_init
    let bound : ℝ := tauNorm τ L * α_t * Metric.diam scheme.paramSet +
      Real.sqrt ε_t / cSigmaTau (fun s ↦ (σ s).toReal) τ
    have hinner : ∀ ω_rest : ∀ j : Fin m, Fin (n_seq (t.succAbove j).1) → S,
        ∫ s_t : Fin (n_seq t.1) → S, g (e (s_t, ω_rest)) ∂μ_fam t ≤ bound := fun ω_rest ↦ by
      let θ_prev : P := fviTraj scheme (undiscBellman P_mdp r) est θ₀ (e (s₀, ω_rest)) t.1
      have hθ_prev : θ_prev ∈ scheme.paramSet :=
        fviTraj_mem scheme _ est hest_mem hθ₀ (e (s₀, ω_rest)) t.1
      have hcongr_t : ∀ (s_t : Fin (n_seq t.1) → S) (u : Fin (m + 1)),
          u.1 < t.1 → e (s_t, ω_rest) u = e (s₀, ω_rest) u := fun s_t u hu ↦ by
        have hne : u ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ hu
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        subst hj
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
      have hprev_eq : ∀ s_t : Fin (n_seq t.1) → S,
          fviTraj scheme (undiscBellman P_mdp r) est θ₀ (e (s_t, ω_rest)) t.1 = θ_prev :=
        fun s_t ↦ fviTraj_congr_lt scheme _ est θ₀ (hcongr_t s_t)
      have hsucc_eq : ∀ s_t : Fin (n_seq t.1) → S,
          fviTraj scheme (undiscBellman P_mdp r) est θ₀ (e (s_t, ω_rest)) (t.1 + 1) =
            est t.1 (undiscBellman P_mdp r (scheme.val θ_prev)) s_t θ_prev := fun s_t ↦ by
        rw [fviTraj_succ_of_lt scheme _ est θ₀ _ t.2, hprev_eq s_t]
        have he_same : e (s_t, ω_rest) t = s_t := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]
        congr 2
      have hfun_eq : (fun s_t : Fin (n_seq t.1) → S ↦ g (e (s_t, ω_rest))) =
          fun s_t ↦ tauNorm τ
            (scheme.val (est t.1 (undiscBellman P_mdp r (scheme.val θ_prev)) s_t θ_prev) -
              pviOp (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r (scheme.val θ_prev)) := by
        ext s_t; simp only [g, hsucc_eq s_t, hprev_eq s_t]
      rw [hfun_eq]
      exact fvi_oneStep_sample_integral_le scheme hconv hL σ hσ_pos P_mdp r hτ_pos
        (scheme.val θ_prev) hα
        (fun s_t ↦ est t.1 (undiscBellman P_mdp r (scheme.val θ_prev)) s_t θ_prev)
        (fun s_t ↦ hest_mem t.1 _ s_t θ_prev hθ_prev)
        (hprob (scheme.val θ_prev) ⟨θ_prev, hθ_prev, rfl⟩ θ_prev hθ_prev)
    have houter := integral_mono (μ := Measure.pi fun j : Fin m ↦ μ_fam (t.succAbove j))
      Integrable.of_finite (integrable_const bound) hinner
    simpa only [integral_const, probReal_univ, one_smul] using houter

end TrajectoryAndFubini

/-! ### 2. Main FVI Convergence Theorem (`thm:fvi`, `L1284–1303`) -/

section MainFVITheorem

/-- **Theorem `thm:fvi` (`L1284–1303`, Appendix A.2 `L2054–2108`, finite-horizon bound and `L¹`
convergence)**, generalized to any contractive PVI with `τ > 0` and any positive monotone-null
accuracy sequence `ε_seq > 0` (without requiring `ε_seq < 1 / 4`, `IsAbsorbingState`, or
`StrictAnti τ_seq`):
1. At each horizon `T ≥ 1`, `E[‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] ≤ min_{t < T} (γ^{T-t} ρ_init + ...)`.
2. As `T → ∞`, `E[‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] → 0`. -/
theorem thm_fvi {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {s_infty : S} {P_mdp : S → A → PMF S}
    {r : S → A → ℝ} {d N K : ℕ} (L_layer : LayeredStructure P_mdp s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ_seq : IsValidWeightSeq τ_seq) (σ : PMF S)
    (hσ_pos : ∀ s ≠ s_infty, 0 < (σ s).toReal)
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (hconv_val : Convex ℝ scheme.valSet) {L : S → ℝ} (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {ρ_init : ℝ}
    (hρ_init : ∀ θ ∈ scheme.paramSet,
      tauNorm (tauFn L_layer.layer τ_seq) (scheme.val θ - pviLimit hcontr) ≤ ρ_init)
    {ε_seq ω_seq κ_hat_seq ν_seq : ℕ → ℝ} (κ_seq : ℕ → S → ℝ) (n_seq : ℕ → ℕ)
    (Net_seq : ℕ → Finset (EuclideanSpace ℝ (Fin N)))
    (hε_pos : ∀ k, 0 < ε_seq k) (hε_anti : Antitone ε_seq)
    (hε_lim : Tendsto ε_seq atTop (𝓝 0))
    (hω_nn : ∀ k, 0 ≤ ω_seq k) (hν_nn : ∀ k, 0 ≤ ν_seq k)
    (hκ_nn : ∀ k s, 0 ≤ κ_seq k s)
    (hκ_lip : ∀ k, ∀ Vtilde ∈ scheme.valSet, ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      ∀ s : S,
        |fviLossSample scheme (undiscBellman P_mdp r Vtilde) θ s -
            fviLossSample scheme (undiscBellman P_mdp r Vtilde) θ' s| ≤
          κ_seq k s * dist θ θ')
    (hsubG : ∀ k, ∀ Vtilde ∈ scheme.valSet, ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF
        (shapiroCenteredDiff scheme σ (undiscBellman P_mdp r Vtilde) θ θ')
        (Real.toNNReal (ω_seq k) ^ 2) σ.toMeasure)
    (hκ_gt : ∀ k, ∫ s, κ_seq k s ∂σ.toMeasure < κ_hat_seq k)
    (hNet_sub : ∀ k, (Net_seq k : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet)
    (hNet_cov : ∀ k,
      Metric.IsCover (Real.toNNReal (ε_seq k / (16 * κ_hat_seq k))) scheme.paramSet (Net_seq k))
    (hNet_card : ∀ k,
      ((Net_seq k).card : ℝ) ≤
        (ν_seq k * Metric.diam scheme.paramSet / (ε_seq k / (16 * κ_hat_seq k))) ^ N)
    (hn1 : ∀ k, 1 ≤ n_seq k)
    (hn_hoeff : ∀ k, (32 * ω_seq k ^ 2 / ε_seq k ^ 2) *
      ((N : ℝ) * Real.log (16 * ν_seq k * Metric.diam scheme.paramSet * κ_hat_seq k / ε_seq k) +
        (1 / 2 : ℝ) * Real.log (1 / ε_seq k)) ≤ (n_seq k : ℝ))
    (hn_cramer : ∀ k, cramerRatePos (κ_seq k) σ.toMeasure (κ_hat_seq k) = ⊤ ∨
      (cramerRatePos (κ_seq k) σ.toMeasure (κ_hat_seq k)).toReal⁻¹ *
        ((1 / 2 : ℝ) * Real.log (1 / ε_seq k)) ≤ (n_seq k : ℝ))
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n_seq k) → S) →
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hest_mem : ∀ k Vtarget samples θ,
      θ ∈ scheme.paramSet → est k Vtarget samples θ ∈ scheme.paramSet)
    (hest_min : ∀ k, ∀ Vtilde ∈ scheme.valSet, ∀ θ_curr ∈ scheme.paramSet,
      ∀ samples : Fin (n_seq k) → S, ∀ θ ∈ scheme.paramSet,
        fviLossEmp scheme (undiscBellman P_mdp r Vtilde) samples
            (est k (undiscBellman P_mdp r Vtilde) samples θ_curr) ≤
          fviLossEmp scheme (undiscBellman P_mdp r Vtilde) samples θ + ε_seq k / 2)
    {θ₀ : EuclideanSpace ℝ (Fin N)} (hθ₀ : θ₀ ∈ scheme.paramSet) :
    let σR : S → ℝ := fun s ↦ (σ s).toReal
    let τ : S → ℝ := tauFn L_layer.layer τ_seq
    let VtildeStar : S → ℝ := pviLimit hcontr
    let C_err : ℝ := 2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ
    (∀ (T : ℕ) (hT : 1 ≤ T),
      let hneT : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
          tauNorm τ
            (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar)
          ∂fviProdMeasure σ n_seq T ≤
        Finset.univ.inf' hneT fun t : Fin T ↦
          γ ^ (T - t.1) * ρ_init + (Real.sqrt (ε_seq t.1) / (1 - γ)) * C_err) ∧
      Tendsto (fun T : ℕ ↦
          ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
            tauNorm τ
              (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar)
            ∂fviProdMeasure σ n_seq T)
        atTop (𝓝 0) := by
  intro σR τ VtildeStar C_err
  have hσ_prob : IsProbDist σR := ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one σ⟩
  have hτ_pos : ∀ s : S, 0 < τ s := tauFn_pos L_layer.layer hτ_seq
  have hc_pos : 0 < cSigmaTau σR τ := cSigmaTau_pos hσ_prob hτ_pos
  have hC_nn : 0 ≤ C_err := by
    dsimp only [C_err]
    exact add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (tauNorm_nonneg hτ_pos L)) Metric.diam_nonneg)
      (div_nonneg zero_le_one hc_pos.le)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hcontr.γ_lt_one
  have hlog_eq : ∀ k : ℕ,
      Real.log (2 / (2 * Real.sqrt (ε_seq k))) = (1 / 2 : ℝ) * Real.log (1 / ε_seq k) := by
    intro k
    have hεk := hε_pos k
    have hsqrt_pos : 0 < Real.sqrt (ε_seq k) := Real.sqrt_pos.mpr hεk
    have h2 : 2 / (2 * Real.sqrt (ε_seq k)) = 1 / Real.sqrt (ε_seq k) := by
      field_simp [hsqrt_pos.ne']
    have hsq : (1 / Real.sqrt (ε_seq k)) ^ 2 = 1 / ε_seq k := by
      rw [div_pow, one_pow, Real.sq_sqrt hεk.le]
    have hlog2 : Real.log (1 / ε_seq k) = 2 * Real.log (1 / Real.sqrt (ε_seq k)) := by
      rw [← hsq, Real.log_pow]; norm_num
    rw [h2, hlog2]; ring
  have hstep_prob : ∀ k, ∀ Vtilde ∈ scheme.valSet, ∀ θ_curr ∈ scheme.paramSet,
      Measure.pi (fun _ : Fin (n_seq k) ↦ σ.toMeasure)
          {samples : Fin (n_seq k) → S |
            est k (undiscBellman P_mdp r Vtilde) samples θ_curr ∉
              fviEpsOptSet scheme σ (undiscBellman P_mdp r Vtilde) (ε_seq k)} ≤
        ENNReal.ofReal (2 * Real.sqrt (ε_seq k)) := by
    intro k Vtilde hVtilde θ_curr hθ_curr
    have hα_pos : 0 < 2 * Real.sqrt (ε_seq k) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (hε_pos k))
    have hhoeff_k := hn_hoeff k
    have hcramer_k := hn_cramer k
    rw [← hlog_eq k] at hhoeff_k hcramer_k
    exact (shapiro_saa_prob_bound scheme σ (undiscBellman P_mdp r Vtilde) (hκ_nn k)
      (hκ_lip k Vtilde hVtilde) (hω_nn k) (hsubG k Vtilde hVtilde) (hε_pos k) hα_pos
      (hκ_gt k) (hν_nn k) (hNet_sub k) (hNet_cov k) (hNet_card k) (hn1 k) hhoeff_k hcramer_k
      (fun samples ↦ est k (undiscBellman P_mdp r Vtilde) samples θ_curr)
      (fun samples ↦ hest_mem k _ samples θ_curr hθ_curr)
      (hest_min k Vtilde hVtilde θ_curr hθ_curr)).1
  have hbound_t : ∀ (T : ℕ) (t : Fin T),
      ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
          tauNorm τ
            (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar)
          ∂fviProdMeasure σ n_seq T ≤
        γ ^ (T - t.1) * ρ_init + (Real.sqrt (ε_seq t.1) / (1 - γ)) * C_err := by
    intro T t
    let μT := fviProdMeasure σ n_seq T
    have : IsProbabilityMeasure μT := fviProdMeasure_isProbability σ n_seq T
    have hpt_conv : ∀ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
        tauNorm τ (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar) ≤
          γ ^ (T - t.1) * ρ_init +
            ∑ j ∈ Finset.range (T - t.1),
              γ ^ (T - t.1 - 1 - j) *
                tauNorm τ
                  (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + j + 1)) -
                    pviOp σR scheme.valSet P_mdp r
                      (scheme.val
                        (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + j)))) := by
      intro ω
      have hconv := norm_sub_pviLimit_le_of_inexact_sum hcontr
        (Vtilde := fun k ↦ scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω k))
        (fun k ↦ scheme.val_mem_V0Space _) (Nat.le_of_lt t.2)
      have hinit_le : γ ^ (T - t.1) *
            tauNorm τ
              (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω t.1) - VtildeStar) ≤
          γ ^ (T - t.1) * ρ_init :=
        mul_le_mul_of_nonneg_left
          (hρ_init _ (fviTraj_mem scheme _ est hest_mem hθ₀ ω t.1))
          (pow_nonneg hcontr.γ_nonneg _)
      exact hconv.trans (add_le_add hinit_le le_rfl)
    have hint_conv := integral_mono (μ := μT) Integrable.of_finite Integrable.of_finite hpt_conv
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_finsetSum (Finset.range (T - t.1)) (fun _ _ ↦ Integrable.of_finite)]
      at hint_conv
    have hsum_le :
        ∑ j ∈ Finset.range (T - t.1),
          ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
              γ ^ (T - t.1 - 1 - j) *
                tauNorm τ
                  (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + j + 1)) -
                    pviOp σR scheme.valSet P_mdp r
                      (scheme.val
                        (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + j))))
              ∂μT ≤
          (Real.sqrt (ε_seq t.1) / (1 - γ)) * C_err := by
      have hterm : ∀ j ∈ Finset.range (T - t.1),
          ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
              γ ^ (T - t.1 - 1 - j) *
                tauNorm τ
                  (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + j + 1)) -
                    pviOp σR scheme.valSet P_mdp r
                      (scheme.val
                        (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω (t.1 + j))))
              ∂μT ≤
            γ ^ (T - t.1 - 1 - j) * (Real.sqrt (ε_seq t.1) * C_err) := by
        intro j hj
        have hlt_T : t.1 + j < T := by
          have := Finset.mem_range.mp hj; omega
        rw [integral_const_mul]
        have hstep_j := fvi_oneStep_integral_le scheme hconv_val hL σ hσ_pos P_mdp r hτ_pos
          est hest_mem hθ₀ ⟨t.1 + j, hlt_T⟩
          (mul_nonneg zero_le_two (Real.sqrt_nonneg (ε_seq (t.1 + j)))) (hstep_prob (t.1 + j))
        have hbd_eq :
            tauNorm τ L * (2 * Real.sqrt (ε_seq (t.1 + j))) * Metric.diam scheme.paramSet +
                Real.sqrt (ε_seq (t.1 + j)) / cSigmaTau σR τ =
              Real.sqrt (ε_seq (t.1 + j)) * C_err := by
          dsimp only [C_err]; ring
        have hsqrt_mono : Real.sqrt (ε_seq (t.1 + j)) ≤ Real.sqrt (ε_seq t.1) :=
          Real.sqrt_le_sqrt (hε_anti (Nat.le_add_right t.1 j))
        have hj_bd : Real.sqrt (ε_seq (t.1 + j)) * C_err ≤ Real.sqrt (ε_seq t.1) * C_err :=
          mul_le_mul_of_nonneg_right hsqrt_mono hC_nn
        exact mul_le_mul_of_nonneg_left (hstep_j.trans (hbd_eq ▸ hj_bd))
          (pow_nonneg hcontr.γ_nonneg _)
      calc
        ∑ j ∈ Finset.range (T - t.1),
            ∫ ω, _ ∂μT ≤
          ∑ j ∈ Finset.range (T - t.1),
            γ ^ (T - t.1 - 1 - j) * (Real.sqrt (ε_seq t.1) * C_err) :=
          Finset.sum_le_sum hterm
        _ = (Real.sqrt (ε_seq t.1) * C_err) *
              ∑ j ∈ Finset.range (T - t.1), γ ^ (T - t.1 - 1 - j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (Real.sqrt (ε_seq t.1) * C_err) * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_tail_le hcontr.γ_nonneg hcontr.γ_lt_one (T - t.1))
            (mul_nonneg (Real.sqrt_nonneg _) hC_nn)
        _ = (Real.sqrt (ε_seq t.1) / (1 - γ)) * C_err := by ring
    exact hint_conv.trans (add_le_add le_rfl hsum_le)
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · refine Finset.le_inf' _ _ fun t _ ↦ hbound_t T t
  · have hhalf : ∀ᶠ T : ℕ in atTop,
        ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
            tauNorm τ
              (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar)
            ∂fviProdMeasure σ n_seq T ≤
          γ ^ (T - T / 2) * ρ_init + (Real.sqrt (ε_seq (T / 2)) / (1 - γ)) * C_err := by
      refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
      exact hbound_t T ⟨T / 2, by omega⟩
    have htend_div2 : Tendsto (fun T : ℕ ↦ T / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro u; refine ⟨2 * u, fun T hT ↦ by omega⟩
    have htend_sub : Tendsto (fun T : ℕ ↦ T - T / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro u; refine ⟨2 * u, fun T hT ↦ by omega⟩
    have h1 : Tendsto (fun T : ℕ ↦ γ ^ (T - T / 2) * ρ_init) atTop (𝓝 0) := by
      simpa [zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hcontr.γ_nonneg hcontr.γ_lt_one).comp
          htend_sub).mul_const ρ_init
    have h2 : Tendsto (fun T : ℕ ↦ (Real.sqrt (ε_seq (T / 2)) / (1 - γ)) * C_err)
        atTop (𝓝 0) := by
      have hs : Tendsto (fun T : ℕ ↦ Real.sqrt (ε_seq (T / 2))) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.tendsto 0).comp (hε_lim.comp htend_div2)
      simpa [zero_div, zero_mul] using (hs.div_const (1 - γ)).mul_const C_err
    have hsum_lim : Tendsto (fun T : ℕ ↦
        γ ^ (T - T / 2) * ρ_init + (Real.sqrt (ε_seq (T / 2)) / (1 - γ)) * C_err)
        atTop (𝓝 0) := by
      simpa [add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun T ↦ ?_) hhalf hsum_lim
    exact integral_nonneg fun ω ↦ tauNorm_nonneg hτ_pos _

/-- Concrete affine PGD specialization of `thm_fvi` (`L1291–1303`), instantiating `est` directly
via `PGD.pgdIter` with gradient-Lipschitz stepsize `0 < η_t` and `η_t * affineGradLip φ ≤ 1`
(repaired Erratum 6a) and PGD step count `c_t ≥ D_Θ^2 / (η_t ε_t)`. -/
theorem thm_fvi_affine_pgd {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {s_infty : S} {P_mdp : S → A → PMF S}
    {r : S → A → ℝ} {d N K : ℕ} (L_layer : LayeredStructure P_mdp s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ_seq : IsValidWeightSeq τ_seq) (σ : PMF S)
    (hσ_pos : ∀ s ≠ s_infty, 0 < (σ s).toReal)
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (hconv_param : Convex ℝ scheme.paramSet) (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫)
    {L : S → ℝ} (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {ρ_init : ℝ}
    (hρ_init : ∀ θ ∈ scheme.paramSet,
      tauNorm (tauFn L_layer.layer τ_seq) (scheme.val θ - pviLimit hcontr) ≤ ρ_init)
    {ε_seq ω_seq κ_hat_seq ν_seq η_seq : ℕ → ℝ} (κ_seq : ℕ → S → ℝ) (n_seq c_seq : ℕ → ℕ)
    (Net_seq : ℕ → Finset (EuclideanSpace ℝ (Fin N)))
    (hε_pos : ∀ k, 0 < ε_seq k) (hε_anti : Antitone ε_seq)
    (hε_lim : Tendsto ε_seq atTop (𝓝 0))
    (hω_nn : ∀ k, 0 ≤ ω_seq k) (hν_nn : ∀ k, 0 ≤ ν_seq k) (hκ_nn : ∀ k s, 0 ≤ κ_seq k s)
    (hκ_lip : ∀ k, ∀ Vtilde ∈ scheme.valSet, ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      ∀ s : S,
        |fviLossSample scheme (undiscBellman P_mdp r Vtilde) θ s -
            fviLossSample scheme (undiscBellman P_mdp r Vtilde) θ' s| ≤
          κ_seq k s * dist θ θ')
    (hsubG : ∀ k, ∀ Vtilde ∈ scheme.valSet, ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF
        (shapiroCenteredDiff scheme σ (undiscBellman P_mdp r Vtilde) θ θ')
        (Real.toNNReal (ω_seq k) ^ 2) σ.toMeasure)
    (hκ_gt : ∀ k, ∫ s, κ_seq k s ∂σ.toMeasure < κ_hat_seq k)
    (hNet_sub : ∀ k, (Net_seq k : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet)
    (hNet_cov : ∀ k,
      Metric.IsCover (Real.toNNReal (ε_seq k / (16 * κ_hat_seq k))) scheme.paramSet (Net_seq k))
    (hNet_card : ∀ k,
      ((Net_seq k).card : ℝ) ≤
        (ν_seq k * Metric.diam scheme.paramSet / (ε_seq k / (16 * κ_hat_seq k))) ^ N)
    (hn1 : ∀ k, 1 ≤ n_seq k)
    (hn_hoeff : ∀ k, (32 * ω_seq k ^ 2 / ε_seq k ^ 2) *
      ((N : ℝ) * Real.log (16 * ν_seq k * Metric.diam scheme.paramSet * κ_hat_seq k / ε_seq k) +
        (1 / 2 : ℝ) * Real.log (1 / ε_seq k)) ≤ (n_seq k : ℝ))
    (hn_cramer : ∀ k, cramerRatePos (κ_seq k) σ.toMeasure (κ_hat_seq k) = ⊤ ∨
      (cramerRatePos (κ_seq k) σ.toMeasure (κ_hat_seq k)).toReal⁻¹ *
        ((1 / 2 : ℝ) * Real.log (1 / ε_seq k)) ≤ (n_seq k : ℝ))
    (hη_pos : ∀ k, 0 < η_seq k) (hη_lip : ∀ k, η_seq k * affineGradLip φ ≤ 1)
    (hc_seq : ∀ k, Metric.diam scheme.paramSet ^ 2 ≤ η_seq k * ε_seq k * (c_seq k : ℝ))
    {θ₀ : EuclideanSpace ℝ (Fin N)} (hθ₀ : θ₀ ∈ scheme.paramSet) :
    let est : ∀ k : ℕ, (S → ℝ) → (Fin (n_seq k) → S) →
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k Vtarget samples θ_curr ↦
        PGD.pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) (η_seq k) θ_curr
          (c_seq k)
    let σR : S → ℝ := fun s ↦ (σ s).toReal
    let τ : S → ℝ := tauFn L_layer.layer τ_seq
    let VtildeStar : S → ℝ := pviLimit hcontr
    let C_err : ℝ := 2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ
    (∀ (T : ℕ) (hT : 1 ≤ T),
      let hneT : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
          tauNorm τ
            (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar)
          ∂fviProdMeasure σ n_seq T ≤
        Finset.univ.inf' hneT fun t : Fin T ↦
          γ ^ (T - t.1) * ρ_init + (Real.sqrt (ε_seq t.1) / (1 - γ)) * C_err) ∧
      Tendsto (fun T : ℕ ↦
          ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
            tauNorm τ
              (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω T) - VtildeStar)
            ∂fviProdMeasure σ n_seq T)
        atTop (𝓝 0) := by
  have hconv_val : Convex ℝ scheme.valSet := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ u v hu hv huv
    refine ⟨u • θ₁ + v • θ₂, hconv_param hθ₁ hθ₂ hu hv huv, ?_⟩
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, haff, inner_add_right,
      real_inner_smul_right]
    have h1 : u + v = 1 := huv
    linarith [show u * b s + v * b s = b s by rw [← add_mul, h1, one_mul]]
  refine thm_fvi L_layer hτ_seq σ hσ_pos scheme hconv_val hL hcontr hρ_init
    κ_seq n_seq Net_seq hε_pos hε_anti hε_lim hω_nn hν_nn hκ_nn hκ_lip hsubG hκ_gt
    hNet_sub hNet_cov hNet_card hn1 hn_hoeff hn_cramer
    (fun k Vtarget samples θ_curr ↦
      PGD.pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) (η_seq k) θ_curr
        (c_seq k))
    (fun k _ _ _ hθ ↦ PGD.pgdIter_mem scheme.paramSet_nonempty scheme.isCompact_paramSet.isClosed
      hconv_param _ _ hθ _)
    (fun k Vtilde _ θ_curr hθ_curr samples θ hθ ↦
      pgdIter_fviLossEmp_sub_le_half_eps scheme hconv_param b φ haff
        (undiscBellman P_mdp r Vtilde) samples (hη_pos k) (hη_lip k) (hε_pos k) hθ_curr
        (hc_seq k) θ hθ)
    hθ₀

end MainFVITheorem

end Papers.arxiv_2512_08601

end

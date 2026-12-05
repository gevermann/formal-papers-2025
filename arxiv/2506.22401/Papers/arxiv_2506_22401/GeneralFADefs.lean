module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Papers.arxiv_2506_22401.EpisodicDefs
public import Papers.arxiv_2506_22401.TechnicalLemmas

/-!
# General Function Approximation Classes, GEC, and Softmax Approximation

This module formalizes Appendix C (`appendix_general_fa.tex`) of Tong Yang, Bo Dai, Lin Xiao,
and Yuejie Chi, *"Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods
for Sample-Efficient Online RL"* (`arXiv:2506.22401v1`), under standard Lean axioms:

- `IsGeneralFAQClass`, `boltzmannStagePolicy`, `generalFAPolicyClass`, `SatisfiesGECBound`,
  `HasLowGEC`, `gecDimension`, `qClassSupCoveringMax`, and `HasFiniteSupCovering`.
- `generalFABoltzmannOptPolicy` and stagewise / initial-distribution Boltzmann policy gap bounds.
- `general_fa_opt_value_diff_stage`, `general_fa_opt_value_diff_init`, and
  `general_fa_opt_value_diff_rho_argmax` (`lm:V_opt_diff_general_fa`).
-/

public section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. General Function Approximation Classes, GEC, and Uniform Covering Numbers -/

/-- General function approximation critic-class conditions on `Qcal = ∏_{h} Qcal_h` relative to
policy class `Pcal = ∏_{h} Pcal_h`: realizability of `Q^\star`, Bellman completeness under
`episodicBellmanOp`, stagewise measurability, and stagewise uniform norm bound `H - h`. -/
structure IsGeneralFAQClass {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (M : EpisodicMDP S A H)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ)) : Prop where
  /-- Optimal action-value realizability `Q^\star ∈ ∏_h Qcal_h`. -/
  realizable : episodicOptQVal M ∈ Set.pi Set.univ Qcal
  /-- Bellman completeness: `ℙ^\pi f ∈ ∏_h Qcal_h` for `π ∈ ∏_h Pcal_h`, `f ∈ ∏_h Qcal_h`. -/
  bellman_complete : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal →
    ∀ ⦃f⦄, f ∈ Set.pi Set.univ Qcal → episodicBellmanOp M π f ∈ Set.pi Set.univ Qcal
  /-- Stagewise measurability of every `f_h ∈ Qcal_h`. -/
  measurable_mem : ∀ h, ∀ f_h ∈ Qcal h, Measurable f_h
  /-- Stagewise uniform bound `|f_h(s, a)| ≤ H - h`. -/
  norm_le : ∀ h, ∀ f_h ∈ Qcal h, ∀ sa, |f_h sa| ≤ ((H - h.1 : ℕ) : ℝ)

section QClassAPI
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H : ℕ}
  {M : EpisodicMDP S A H} {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}

theorem IsGeneralFAQClass.optQVal_mem (hQ : IsGeneralFAQClass M Qcal Pcal) (h : Fin H) :
    episodicOptQVal M h ∈ Qcal h := hQ.realizable h (Set.mem_univ h)
theorem IsGeneralFAQClass.nonempty_stage (hQ : IsGeneralFAQClass M Qcal Pcal) (h : Fin H) :
    (Qcal h).Nonempty := ⟨episodicOptQVal M h, hQ.optQVal_mem h⟩
theorem IsGeneralFAQClass.measurable_of_mem (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) (h : Fin H) : Measurable (f h) :=
  hQ.measurable_mem h (f h) (hf h (Set.mem_univ h))
theorem IsGeneralFAQClass.abs_le_sub (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) (h : Fin H) (sa : S × A) :
    |f h sa| ≤ (H : ℝ) - (h.1 : ℝ) :=
  (hQ.norm_le h (f h) (hf h (Set.mem_univ h)) sa).trans_eq (Nat.cast_sub h.2.le)
theorem IsGeneralFAQClass.abs_le_horizon (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) (h : Fin H) (sa : S × A) :
    |f h sa| ≤ (H : ℝ) := by linarith [hQ.abs_le_sub hf h sa, Nat.cast_nonneg (α := ℝ) h.1]

end QClassAPI

/-- Single-stage Boltzmann (softmax) policy
`π(a | s) = exp(B Q_h(s, a)) / ∑_{a'} exp(B Q_h(s, a'))`. -/
noncomputable def boltzmannStagePolicy {S A : Type*} [Fintype A] (B : ℝ)
    (Q_h : S × A → ℝ) (s : S) (a : A) : ℝ :=
  (Finset.univ : Finset A).softmax (fun a' ↦ B * Q_h (s, a')) a

theorem boltzmannStagePolicy_def {S A : Type*} [Fintype A] (B : ℝ) (Q_h : S × A → ℝ) :
    boltzmannStagePolicy B Q_h =
      fun s a ↦ (Finset.univ : Finset A).softmax (fun a' ↦ B * Q_h (s, a')) a := by rfl

@[simp, grind =] theorem boltzmannStagePolicy_apply {S A : Type*} [Fintype A] (B : ℝ)
    (Q_h : S × A → ℝ) (s : S) (a : A) : boltzmannStagePolicy B Q_h s a =
      (Finset.univ : Finset A).softmax (fun a' ↦ B * Q_h (s, a')) a := by rfl

/-- Stage-`h` Boltzmann policy class `{boltzmannStagePolicy B Q_h | Q_h ∈ Qcal_h}`. -/
noncomputable def generalFAPolicyClass {S A : Type*} [Fintype A] {H : ℕ}
    (Qcal : Fin H → Set (S × A → ℝ)) (B : ℝ) (h : Fin H) : Set (S → A → ℝ) :=
  boltzmannStagePolicy B '' Qcal h

theorem generalFAPolicyClass_def {S A : Type*} [Fintype A] {H : ℕ}
    (Qcal : Fin H → Set (S × A → ℝ)) (B : ℝ) :
    generalFAPolicyClass Qcal B = fun h ↦ boltzmannStagePolicy B '' Qcal h := by rfl

@[simp, grind =] theorem generalFAPolicyClass_apply {S A : Type*} [Fintype A] {H : ℕ}
    (Qcal : Fin H → Set (S × A → ℝ)) (B : ℝ) (h : Fin H) :
    generalFAPolicyClass Qcal B h = boltzmannStagePolicy B '' Qcal h := by rfl

@[grind =] theorem mem_generalFAPolicyClass_iff {S A : Type*} [Fintype A] {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} {B : ℝ} {h : Fin H} {π_h : S → A → ℝ} :
    π_h ∈ generalFAPolicyClass Qcal B h ↔ ∃ Q_h ∈ Qcal h, boltzmannStagePolicy B Q_h = π_h :=
  Iff.rfl

/-- Every measurable `Q_h : S × A → ℝ` induces a valid Markov `IsStagePolicy`. -/
theorem isStagePolicy_boltzmannStagePolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (B : ℝ) {Q_h : S × A → ℝ} (hQ_meas : Measurable Q_h) :
    IsStagePolicy (boltzmannStagePolicy B Q_h) := by
  have hsl : ∀ a' : A, Measurable (fun s ↦ Real.exp (B * Q_h (s, a'))) := fun a' ↦
    Real.measurable_exp.comp (measurable_const.mul
      (hQ_meas.comp (measurable_id.prodMk measurable_const)))
  refine isStagePolicy_iff.mpr ⟨fun a ↦ ?_, fun s ↦ ?_⟩
  · have hdiv : Measurable fun s ↦
        Real.exp (B * Q_h (s, a)) / ∑ a' : A, Real.exp (B * Q_h (s, a')) :=
      (hsl a).div (Finset.measurable_sum Finset.univ fun a' _ ↦ hsl a')
    simpa [boltzmannStagePolicy_apply, Finset.softmax_apply] using hdiv
  · simpa [boltzmannStagePolicy_apply] using
      Finset.isSimplexWeightOn_softmax (s := (Finset.univ : Finset A)) Finset.univ_nonempty
        (fun a' ↦ B * Q_h (s, a'))

/-- Every policy profile in `∏_h generalFAPolicyClass Qcal B h` is an `IsEpisodicPolicy`
whenever all members of `Qcal` are stagewise measurable. -/
theorem isEpisodicPolicy_of_mem_generalFAPolicyClass {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [Fintype A] [Nonempty A] {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} (hmeas : ∀ h, ∀ Q_h ∈ Qcal h, Measurable Q_h) {B : ℝ}
    ⦃π : Fin H → S → A → ℝ⦄ (hπ : π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B)) :
    IsEpisodicPolicy π := isEpisodicPolicy_iff.mpr fun h ↦ by
  rcases hπ h (Set.mem_univ h) with ⟨Q_h, hQ_mem, hQ_eq⟩
  exact hQ_eq ▸ isStagePolicy_boltzmannStagePolicy B (hmeas h Q_h hQ_mem)

theorem IsGeneralFAQClass.isEpisodicPolicy_generalFA {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [Fintype A] [Nonempty A] {H : ℕ} {M : EpisodicMDP S A H}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    (hQ : IsGeneralFAQClass M Qcal Pcal) {B : ℝ}
    ⦃π : Fin H → S → A → ℝ⦄ (hπ : π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B)) :
    IsEpisodicPolicy π := isEpisodicPolicy_of_mem_generalFAPolicyClass hQ.measurable_mem hπ

section GEC
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H : ℕ}

/-- Generalized Eluder Coefficient (GEC) bound at regularization scale `lam_tilde` and dimension
level `d_val` over `T` episodes. -/
def SatisfiesGECBound (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π)
    (T : ℕ) (lam_tilde d_val : ℝ) : Prop :=
  0 ≤ d_val ∧ ∀ (f_seq : ℕ → Fin H → S × A → ℝ) (π_seq : ℕ → Fin H → S → A → ℝ),
    (∀ t < T, f_seq t ∈ Set.pi Set.univ Qcal) →
    ∀ hπ : (∀ t < T, π_seq t ∈ Set.pi Set.univ Pcal), ∀ η : ℝ, 0 < η →
      ∑ t ∈ Finset.range T, (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)) ≤
        η * (∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
          ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
            ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2))) h)) +
          d_val / η + Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) + lam_tilde * (H : ℝ) * (T : ℝ)

theorem satisfiesGECBound_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π)
    (T : ℕ) (lam_tilde d_val : ℝ) :
    SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val =
      (0 ≤ d_val ∧ ∀ (f_seq : ℕ → Fin H → S × A → ℝ) (π_seq : ℕ → Fin H → S → A → ℝ),
        (∀ t < T, f_seq t ∈ Set.pi Set.univ Qcal) →
        ∀ hπ : (∀ t < T, π_seq t ∈ Set.pi Set.univ Pcal), ∀ η : ℝ, 0 < η →
          ∑ t ∈ Finset.range T,
              (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)) ≤
            η * (∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
              ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
                ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2)))
                  h)) + d_val / η + Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) +
              lam_tilde * (H : ℝ) * (T : ℝ)) := by rfl

@[simp, grind =] theorem satisfiesGECBound_iff {M : EpisodicMDP S A H} {ρ : Measure S}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {T : ℕ} {lam_tilde d_val : ℝ} :
    SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val ↔
      0 ≤ d_val ∧ ∀ (f_seq : ℕ → Fin H → S × A → ℝ) (π_seq : ℕ → Fin H → S → A → ℝ),
        (∀ t < T, f_seq t ∈ Set.pi Set.univ Qcal) →
        ∀ hπ : (∀ t < T, π_seq t ∈ Set.pi Set.univ Pcal), ∀ η : ℝ, 0 < η →
          ∑ t ∈ Finset.range T,
              (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)) ≤
            η * (∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
              ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
                ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2)))
                  h)) + d_val / η + Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) +
              lam_tilde * (H : ℝ) * (T : ℝ) := Iff.rfl

/-- Monotonicity of `SatisfiesGECBound` in `d_val`. -/
theorem SatisfiesGECBound.mono_d {M : EpisodicMDP S A H} {ρ : Measure S}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {T : ℕ} {lam_tilde d₁ d₂ : ℝ}
    (h1 : SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d₁) (hd : d₁ ≤ d₂) :
    SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d₂ := by
  refine ⟨h1.1.trans hd, fun f_seq π_seq hf hπ η hη ↦ (h1.2 f_seq π_seq hf hπ η hη).trans ?_⟩
  linarith [div_le_div_of_nonneg_right hd hη.le, Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg H))
      (Nat.cast_nonneg T))]

/-- Equivalence between the universal-`η > 0` GEC formulation and `sInf` over `{η | 0 < η}`. -/
theorem satisfiesGECBound_iff_le_sInf {M : EpisodicMDP S A H} {ρ : Measure S}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {T : ℕ} {lam_tilde d_val : ℝ} (hlam : 0 ≤ lam_tilde) :
    SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val ↔
      0 ≤ d_val ∧ ∀ (f_seq : ℕ → Fin H → S × A → ℝ) (π_seq : ℕ → Fin H → S → A → ℝ),
        (∀ t < T, f_seq t ∈ Set.pi Set.univ Qcal) →
        ∀ hπ : (∀ t < T, π_seq t ∈ Set.pi Set.univ Pcal),
          ∑ t ∈ Finset.range T,
              (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)) ≤
            sInf ((fun η : ℝ ↦
              η * (∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
                ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
                  ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2)))
                    h)) + d_val / η + Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) +
                lam_tilde * (H : ℝ) * (T : ℝ)) '' {η : ℝ | 0 < η}) := by
  rw [satisfiesGECBound_iff]
  refine and_congr_right fun hd0 ↦ forall_congr' fun f_seq ↦ forall_congr' fun π_seq ↦
    forall_congr' fun _hf ↦ forall_congr' fun hπ ↦ ?_
  have hS_nn : 0 ≤ ∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
      ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
        ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2))) h) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ episodicSqBellmanErr_nonneg _ _ _ _ _
  let F : ℝ → ℝ := fun η ↦ η * (∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
    ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
      ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2))) h)) +
    d_val / η + Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) + lam_tilde * (H : ℝ) * (T : ℝ)
  have hne : (F '' {η : ℝ | 0 < η}).Nonempty := ⟨F 1, 1, Set.mem_ofPred.mpr zero_lt_one, rfl⟩
  have hbdd : BddBelow (F '' {η : ℝ | 0 < η}) :=
    ⟨0, by rintro _ ⟨η, hη : 0 < η, rfl⟩; dsimp only [F]; positivity⟩
  rw [le_csInf_iff hbdd hne]
  exact ⟨fun hall _ ⟨η, hη, h_eq⟩ ↦ h_eq ▸ hall η hη, fun hall η hη ↦ hall _ ⟨η, hη, rfl⟩⟩

/-- Existence of a finite Generalized Eluder Coefficient at every `lam_tilde > 0`. -/
def HasLowGEC (M : EpisodicMDP S A H) (ρ : Measure S) (Qcal : Fin H → Set (S × A → ℝ))
    (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π) (T : ℕ) : Prop :=
  ∀ lam_tilde : ℝ, 0 < lam_tilde →
    ∃ d_val : ℝ, SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val

theorem hasLowGEC_def (M : EpisodicMDP S A H) (ρ : Measure S) (Qcal : Fin H → Set (S × A → ℝ))
    (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π) (T : ℕ) :
    HasLowGEC M ρ Qcal Pcal hPcal_sub T = ∀ lam_tilde : ℝ, 0 < lam_tilde →
      ∃ d_val : ℝ, SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val := by rfl

@[simp, grind =] theorem hasLowGEC_iff {M : EpisodicMDP S A H} {ρ : Measure S}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π} {T : ℕ} :
    HasLowGEC M ρ Qcal Pcal hPcal_sub T ↔ ∀ lam_tilde : ℝ, 0 < lam_tilde →
      ∃ d_val : ℝ, SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val := Iff.rfl

/-- Generalized Eluder Coefficient `d_GEC(lam_tilde)`. -/
noncomputable def gecDimension (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π)
    (T : ℕ) (lam_tilde : ℝ) : ℝ :=
  sInf {d_val : ℝ | SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val}

theorem gecDimension_def (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π) (T : ℕ) :
    gecDimension M ρ Qcal Pcal hPcal_sub T = fun lam_tilde ↦
      sInf {d_val : ℝ | SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val} := by rfl

@[simp, grind =] theorem gecDimension_apply (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π)
    (T : ℕ) (lam_tilde : ℝ) : gecDimension M ρ Qcal Pcal hPcal_sub T lam_tilde =
      sInf {d_val : ℝ | SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val} := by rfl

theorem gecDimension_nonneg (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π)
    (T : ℕ) (lam_tilde : ℝ) : 0 ≤ gecDimension M ρ Qcal Pcal hPcal_sub T lam_tilde :=
  Real.sInf_nonneg fun _ hd ↦ hd.1

theorem gecDimension_le {M : EpisodicMDP S A H} {ρ : Measure S} {Qcal : Fin H → Set (S × A → ℝ)}
    {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {T : ℕ} {lam_tilde d_val : ℝ}
    (hd : SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val) :
    gecDimension M ρ Qcal Pcal hPcal_sub T lam_tilde ≤ d_val := csInf_le ⟨0, fun _ h ↦ h.1⟩ hd

/-- The set of dimension parameters satisfying `SatisfiesGECBound` is closed in `ℝ`. -/
theorem isClosed_setOf_satisfiesGECBound (M : EpisodicMDP S A H) (ρ : Measure S)
    (Qcal : Fin H → Set (S × A → ℝ)) (Pcal : Fin H → Set (S → A → ℝ))
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π)
    (T : ℕ) (lam_tilde : ℝ) :
    IsClosed {d_val : ℝ | SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val} := by
  rw [show {d_val : ℝ | SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde d_val} =
      Set.Ici 0 ∩ ⋂ (f_seq : ℕ → Fin H → S × A → ℝ) (π_seq : ℕ → Fin H → S → A → ℝ)
        (_ : ∀ t < T, f_seq t ∈ Set.pi Set.univ Qcal)
        (hπ : ∀ t < T, π_seq t ∈ Set.pi Set.univ Pcal) (η : ℝ) (_ : 0 < η),
        {d_val : ℝ | ∑ t ∈ Finset.range T,
            (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)) ≤
          η * (∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
            ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
              ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2)))
                h)) + d_val / η + Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) +
            lam_tilde * (H : ℝ) * (T : ℝ)} by ext; simp [SatisfiesGECBound]]
  exact isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun η ↦
      isClosed_iInter fun _ ↦ isClosed_le continuous_const
        (((continuous_const.add (continuous_id.div_const η)).add (Real.continuous_sqrt.comp
          ((continuous_id.mul continuous_const).mul continuous_const))).add continuous_const))

/-- Under `HasLowGEC`, `gecDimension ... lam_tilde` itself satisfies `SatisfiesGECBound`. -/
theorem satisfiesGECBound_gecDimension {M : EpisodicMDP S A H} {ρ : Measure S}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {T : ℕ} (hgec : HasLowGEC M ρ Qcal Pcal hPcal_sub T) {lam_tilde : ℝ}
    (hlam : 0 < lam_tilde) : SatisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde
      (gecDimension M ρ Qcal Pcal hPcal_sub T lam_tilde) :=
  (isClosed_setOf_satisfiesGECBound M ρ Qcal Pcal hPcal_sub T lam_tilde).csInf_mem
    (hgec lam_tilde hlam) ⟨0, fun _ hd ↦ hd.1⟩

end GEC

/-- Stage-maximum uniform (`ℓ_∞`) covering number `max_h N(Qcal_h, ε, ‖·‖_∞)`. -/
noncomputable def qClassSupCoveringMax {S A : Type*} {H : ℕ}
    (Qcal : Fin H → Set (S × A → ℝ)) (ε : ℝ≥0) : ℕ∞ :=
  ⨆ h : Fin H, Metric.coveringNumber ε (UniformFun.ofFun '' Qcal h)
theorem qClassSupCoveringMax_def {S A : Type*} {H : ℕ} (Qcal : Fin H → Set (S × A → ℝ)) :
    qClassSupCoveringMax Qcal = fun ε ↦
      ⨆ h : Fin H, Metric.coveringNumber ε (UniformFun.ofFun '' Qcal h) := by rfl
@[simp, grind =] theorem qClassSupCoveringMax_apply {S A : Type*} {H : ℕ}
    (Qcal : Fin H → Set (S × A → ℝ)) (ε : ℝ≥0) : qClassSupCoveringMax Qcal ε =
      ⨆ h : Fin H, Metric.coveringNumber ε (UniformFun.ofFun '' Qcal h) := by rfl

/-- Finiteness of stagewise uniform `ε`-covering numbers at every positive scale `ε > 0`. -/
def HasFiniteSupCovering {S A : Type*} {H : ℕ} (Qcal : Fin H → Set (S × A → ℝ)) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → qClassSupCoveringMax Qcal ε < ⊤
theorem hasFiniteSupCovering_def {S A : Type*} {H : ℕ} (Qcal : Fin H → Set (S × A → ℝ)) :
    HasFiniteSupCovering Qcal = ∀ ε : ℝ≥0, 0 < ε → qClassSupCoveringMax Qcal ε < ⊤ := by rfl
@[simp, grind =] theorem hasFiniteSupCovering_iff {S A : Type*} {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} :
    HasFiniteSupCovering Qcal ↔ ∀ ε : ℝ≥0, 0 < ε → qClassSupCoveringMax Qcal ε < ⊤ := Iff.rfl

theorem qClassSupCoveringMax_anti {S A : Type*} {H : ℕ} (Qcal : Fin H → Set (S × A → ℝ))
    {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂) : qClassSupCoveringMax Qcal ε₂ ≤ qClassSupCoveringMax Qcal ε₁ :=
  iSup_mono fun _ ↦ Metric.coveringNumber_anti hε
theorem toNat_qClassSupCoveringMax_anti {S A : Type*} {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂)
    (hfin : qClassSupCoveringMax Qcal ε₁ < ⊤) :
    (qClassSupCoveringMax Qcal ε₂).toNat ≤ (qClassSupCoveringMax Qcal ε₁).toNat :=
  ENat.toNat_le_toNat (qClassSupCoveringMax_anti Qcal hε) hfin.ne
theorem one_le_toNat_qClassSupCoveringMax {S A : Type*} {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} {ε : ℝ≥0} (h : Fin H) (hne : (Qcal h).Nonempty)
    (hfin : qClassSupCoveringMax Qcal ε < ⊤) : 1 ≤ (qClassSupCoveringMax Qcal ε).toNat := by
  have hpos : 0 < Metric.coveringNumber ε (UniformFun.ofFun '' Qcal h) :=
    Metric.coveringNumber_pos_iff.mpr (hne.image UniformFun.ofFun)
  simpa using ENat.toNat_le_toNat ((Order.one_le_iff_pos.mpr hpos).trans
    (le_iSup (fun h' : Fin H ↦ Metric.coveringNumber ε (UniformFun.ofFun '' Qcal h')) h)) hfin.ne

/-- Extraction of a finite internal `ε`-`ℓ_∞` net `N_h ⊆ Qcal h` of cardinality at most
`(qClassSupCoveringMax Qcal ε).toNat`. -/
theorem exists_finset_sup_net_of_lt_top {S A : Type*} {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} {ε : ℝ≥0} (hfin : qClassSupCoveringMax Qcal ε < ⊤)
    (h : Fin H) (hne : (Qcal h).Nonempty) :
    ∃ N_h : Finset (S × A → ℝ), (N_h : Set (S × A → ℝ)) ⊆ Qcal h ∧ N_h.Nonempty ∧
      N_h.card ≤ (qClassSupCoveringMax Qcal ε).toNat ∧
      ∀ f_h ∈ Qcal h, ∃ g_h ∈ N_h, ∀ sa, |f_h sa - g_h sa| ≤ (ε : ℝ) := by
  classical
  have hle := le_iSup (fun h' : Fin H ↦ Metric.coveringNumber ε (UniformFun.ofFun '' Qcal h')) h
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_enc⟩ :=
    Metric.exists_set_encard_eq_coveringNumber (hle.trans_lt hfin).ne
  let N_h := (hC_fin.image UniformFun.toFun).toFinset
  have hcov : ∀ f_h ∈ Qcal h, ∃ g_h ∈ N_h, ∀ sa, |f_h sa - g_h sa| ≤ (ε : ℝ) := fun f_h hf ↦ by
    obtain ⟨u, huC, hd⟩ := hC_cov (Set.mem_image_of_mem UniformFun.ofFun hf)
    refine ⟨UniformFun.toFun u, (hC_fin.image _).mem_toFinset.mpr ⟨u, huC, rfl⟩, fun sa ↦ ?_⟩
    simpa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] using
      (UniformFun.edist_le.mp hd) sa
  obtain ⟨f₀, hf₀⟩ := hne; obtain ⟨g₀, hg₀, _⟩ := hcov f₀ hf₀
  have hcard : (N_h.card : ℕ∞) ≤ qClassSupCoveringMax Qcal ε :=
    (Set.encard_coe_eq_coe_finsetCard N_h).symm.trans_le ((by rw [Set.Finite.coe_toFinset] :
      (N_h : Set (S × A → ℝ)).encard = (UniformFun.toFun '' C).encard).trans_le
      ((Set.encard_image_le _ _).trans (hC_enc.trans_le hle)))
  refine ⟨N_h, fun g hg ↦ ?_, ⟨g₀, hg₀⟩, by simpa using ENat.toNat_le_toNat hcard hfin.ne, hcov⟩
  rcases (hC_fin.image _).mem_toFinset.mp hg with ⟨u, huC, rfl⟩
  rcases hC_sub huC with ⟨f, hfQ, rfl⟩; exact hfQ

/-- Image of an `(ε / B)`-`ℓ_∞` critic net under `boltzmannStagePolicy B` yields a `(2 * ε)`-`ℓ_1`
stagewise policy net for `generalFAPolicyClass Qcal B h`. -/
theorem exists_finset_generalFAPolicy_l1_net {S A : Type*} [Fintype A] [Nonempty A] {H : ℕ}
    {Qcal : Fin H → Set (S × A → ℝ)} {B ε : ℝ} (hB : 0 < B) {h : Fin H}
    {Qnet_h : Finset (S × A → ℝ)} (hQ_sub : (Qnet_h : Set (S × A → ℝ)) ⊆ Qcal h)
    (hQ_cov : ∀ Q_h ∈ Qcal h, ∃ Q'_h ∈ Qnet_h, ∀ sa, |Q_h sa - Q'_h sa| ≤ ε / B) :
    ∃ Pnet_h : Finset (S → A → ℝ), (Pnet_h : Set (S → A → ℝ)) ⊆ generalFAPolicyClass Qcal B h ∧
      Pnet_h.card ≤ Qnet_h.card ∧ ∀ π_h ∈ generalFAPolicyClass Qcal B h, ∃ π'_h ∈ Pnet_h,
        ∀ s, ∑ a : A, |π_h s a - π'_h s a| ≤ 2 * ε := by
  classical
  refine ⟨Qnet_h.image (boltzmannStagePolicy B), fun _ hπ ↦ ?_, Finset.card_image_le,
    fun _ ⟨Q_h, hQm, hpeq⟩ ↦ ?_⟩
  · rcases Finset.mem_image.mp hπ with ⟨Q_h, hQm, rfl⟩; exact ⟨Q_h, hQ_sub hQm, rfl⟩
  · rcases hQ_cov Q_h hQm with ⟨Q'_h, hQ'm, hQ'd⟩
    refine ⟨boltzmannStagePolicy B Q'_h, Finset.mem_image_of_mem _ hQ'm, fun s ↦ ?_⟩
    rw [← hpeq]; refine (softmax_l1_sub_le_two_linf _ _).trans (mul_le_mul_of_nonneg_left
      ((Finset.sup'_le_iff _ _).mpr fun a _ ↦ ?_) zero_le_two)
    rw [← mul_sub, abs_mul, abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left (hQ'd (s, a)) hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')

/-! ### 2. Softmax Comparator Policy and Value Approximation Error -/

section SoftmaxOpt
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H : ℕ}

/-- Optimal-`Q` Boltzmann comparator policy profile
`π̃^\star_h = boltzmannStagePolicy B Q^\star_h`. -/
noncomputable def generalFABoltzmannOptPolicy (M : EpisodicMDP S A H) (B : ℝ) :
    Fin H → S → A → ℝ := fun h ↦ boltzmannStagePolicy B (episodicOptQVal M h)
theorem generalFABoltzmannOptPolicy_def (M : EpisodicMDP S A H) (B : ℝ) :
    generalFABoltzmannOptPolicy M B =
      fun h ↦ boltzmannStagePolicy B (episodicOptQVal M h) := by rfl
@[simp, grind =] theorem generalFABoltzmannOptPolicy_apply (M : EpisodicMDP S A H) (B : ℝ)
    (h : Fin H) (s : S) (a : A) : generalFABoltzmannOptPolicy M B h s a =
      boltzmannStagePolicy B (episodicOptQVal M h) s a := by rfl
theorem generalFABoltzmannOptPolicy_mem {M : EpisodicMDP S A H}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    (hQ : IsGeneralFAQClass M Qcal Pcal) (B : ℝ) :
    generalFABoltzmannOptPolicy M B ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B) :=
  fun h _ ↦ ⟨episodicOptQVal M h, hQ.optQVal_mem h, rfl⟩
theorem isEpisodicPolicy_generalFABoltzmannOptPolicy (M : EpisodicMDP S A H) (B : ℝ) :
    IsEpisodicPolicy (generalFABoltzmannOptPolicy M B) :=
  isEpisodicPolicy_iff.mpr fun h ↦
    isStagePolicy_boltzmannStagePolicy B (measurable_episodicOptQVal M h)

/-- Uniform stagewise value-gap bound for `generalFABoltzmannOptPolicy`. -/
theorem general_fa_opt_value_diff_stage (M : EpisodicMDP S A H) {B : ℝ} (hB : 0 < B)
    (h : Fin H) (s : S) :
    0 ≤ episodicOptVVal M h.castSucc s -
        proxyVStage (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) h s ∧
      episodicOptVVal M h.castSucc s -
        proxyVStage (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) h s ≤
        Real.log (Fintype.card A) / B := by
  rw [episodicOptVVal_castSucc, proxyVStage_apply]
  simpa [generalFABoltzmannOptPolicy_apply, boltzmannStagePolicy_apply] using
    boltzmann_softmax_gap_bounds (fun a ↦ episodicOptQVal M h (s, a)) hB

private theorem integrable_of_meas_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
  (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
private theorem abs_integral_le_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have hi := integrable_of_meas_abs_le (μ := μ) hg hC
  exact abs_le.mpr
    ⟨by simpa using integral_mono (integrable_const (-C)) hi fun x ↦ (abs_le.mp (hC x)).1,
      (integral_mono hi (integrable_const C) fun x ↦ (abs_le.mp (hC x)).2).trans_eq (by simp)⟩
private theorem integrable_optVVal_castSucc (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] (h : Fin H) : Integrable (episodicOptVVal M h.castSucc) ρ :=
  integrable_of_meas_abs_le (measurable_episodicOptVVal M h.castSucc) (C := (H : ℝ)) fun s ↦ by
    rw [abs_of_nonneg (episodicOptVVal_nonneg M h.castSucc s)]
    linarith [episodicOptVVal_le M h.castSucc s, Nat.cast_nonneg (α := ℝ) h.1]
private theorem integrable_proxyVStage_optQVal (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H) :
    Integrable (proxyVStage (episodicOptQVal M) π h) ρ :=
  integrable_of_meas_abs_le (by
    rw [show proxyVStage (episodicOptQVal M) π h =
        fun s ↦ ∑ a, π h s a * episodicOptQVal M h (s, a) by ext s; simp]
    exact (hπ.stage h).measurable_sum_mul (measurable_episodicOptQVal M h))
    (C := (H : ℝ)) fun s ↦ by
    rw [proxyVStage_apply]; exact (hπ.stage h).abs_sum_mul_le (C := (H : ℝ)) fun a ↦ by
      rw [abs_of_nonneg (episodicOptQVal_nonneg M h (s, a))]
      linarith [episodicOptVVal_le M h.castSucc s, episodicOptQVal_le M h (s, a),
        Nat.cast_nonneg (α := ℝ) h.1]

/-- Initial-distribution value-gap bound
`0 ≤ V^\star(ρ) - V^{\tilde{\pi}^\star}_{Q^\star}(ρ) ≤ log|A| / B` under `ρ`. -/
theorem general_fa_opt_value_diff_init (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B) :
    0 ≤ episodicOptVInit M ρ -
        proxyVInit H ρ (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) ∧
      episodicOptVInit M ρ -
        proxyVInit H ρ (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) ≤
        Real.log (Fintype.card A) / B := by
  by_cases hH : 0 < H
  · let h₀ : Fin H := ⟨0, hH⟩
    have hi :=
      integrable_proxyVStage_optQVal M ρ (isEpisodicPolicy_generalFABoltzmannOptPolicy M B) h₀
    rw [episodicOptVInit_apply, show (0 : Fin (H + 1)) = h₀.castSucc from rfl,
      proxyVInit_of_pos hH, proxyVStageInit_apply,
      ← integral_sub (integrable_optVVal_castSucc M ρ h₀) hi]
    exact ⟨integral_nonneg fun s ↦ (general_fa_opt_value_diff_stage M hB h₀ s).1,
      (integral_mono ((integrable_optVVal_castSucc M ρ h₀).sub hi) (integrable_const _)
        fun s ↦ (general_fa_opt_value_diff_stage M hB h₀ s).2).trans_eq (by simp)⟩
  · obtain rfl : H = 0 := by omega
    simp only [proxyVInit_zero, episodicOptVInit_apply, show (0 : Fin 1) = Fin.last 0 from rfl,
      episodicOptVVal_last, integral_zero, sub_zero]
    exact ⟨le_rfl, div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hB.le⟩

/-- Initial-distribution value-gap bound for any `ρ`-expected value maximizer `π_star` over
`generalFAPolicyClass Qcal B`. -/
theorem general_fa_opt_value_diff_rho_argmax {M : EpisodicMDP S A H}
    {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}
    (hQ : IsGeneralFAQClass M Qcal Pcal) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {B : ℝ} (hB : 0 < B) {π_star : Fin H → S → A → ℝ}
    (hπ_mem : π_star ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B))
    (hπ_max : ∀ π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B),
      proxyVInit H ρ (episodicOptQVal M) π ≤ proxyVInit H ρ (episodicOptQVal M) π_star) :
    0 ≤ episodicOptVInit M ρ - proxyVInit H ρ (episodicOptQVal M) π_star ∧
      episodicOptVInit M ρ - proxyVInit H ρ (episodicOptQVal M) π_star ≤
        Real.log (Fintype.card A) / B := by
  have hboltz := general_fa_opt_value_diff_init M ρ hB
  have hmax := hπ_max (generalFABoltzmannOptPolicy M B) (generalFABoltzmannOptPolicy_mem hQ B)
  refine ⟨?_, by linarith [hboltz.2]⟩
  by_cases hH : 0 < H
  · let h₀ : Fin H := ⟨0, hH⟩; have hpol := (hQ.isEpisodicPolicy_generalFA hπ_mem).stage h₀
    rw [episodicOptVInit_apply, show (0 : Fin (H + 1)) = h₀.castSucc from rfl,
      proxyVInit_of_pos hH, proxyVStageInit_apply, ← integral_sub
        (integrable_optVVal_castSucc M ρ h₀)
        (integrable_proxyVStage_optQVal M ρ (hQ.isEpisodicPolicy_generalFA hπ_mem) h₀)]
    refine integral_nonneg fun s ↦ sub_nonneg.mpr ?_
    rw [proxyVStage_apply, episodicOptVVal_castSucc]
    let M_sup := Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ episodicOptQVal M h₀ (s, a'))
    have hle : ∀ a : A, episodicOptQVal M h₀ (s, a) ≤ M_sup := fun a ↦
      Finset.le_sup' (f := fun a' ↦ episodicOptQVal M h₀ (s, a')) (Finset.mem_univ a)
    calc ∑ a : A, π_star h₀ s a * episodicOptQVal M h₀ (s, a)
        ≤ ∑ a : A, π_star h₀ s a * M_sup :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle a) (hpol.nonneg s a)
      _ = M_sup := by rw [← Finset.sum_mul, hpol.sum_eq_one s, one_mul]
  · obtain rfl : H = 0 := by omega
    rw [proxyVInit_zero, sub_zero, episodicOptVInit_apply]
    exact integral_nonneg fun s ↦ episodicOptVVal_nonneg M 0 s

end SoftmaxOpt


end Papers.arxiv_2506_22401

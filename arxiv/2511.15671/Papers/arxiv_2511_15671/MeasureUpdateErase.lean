module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Rao, "Information Efficiency of
   Scientific Automation", arXiv:2511.15671 (v1), https://arxiv.org/abs/2511.15671v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measure-Update-Erase Cycles and Information-Work Efficiency

Formalization of Section 2 ("Measure-Update-Erase Cycles") of Mihir Rao,
*Information Efficiency of Scientific Automation* (`arXiv:2511.15671v1`).

## Main declarations

- `Papers.arxiv_2511_15671.prefixSeq`, `Papers.arxiv_2511_15671.roundMutualInfo`,
  `Papers.arxiv_2511_15671.cumulativeMutualInfo`,
  `Papers.arxiv_2511_15671.IsAdaptedControls`,
  `Papers.arxiv_2511_15671.isAdaptedControls_of_policy`: sequential Bayesian learning history,
  per-round conditional mutual information $I_t = I(\Theta; Y_t \mid Y_{1:t-1}, U_{1:t})$,
  cumulative mutual information $I_{1:\tau}$, and history-adapted control processes.
- `Papers.arxiv_2511_15671.shannonEntropyRVReal_sub_cond_history_eq_sum`,
  `Papers.arxiv_2511_15671.cumulativeMutualInfo_eq_sub_cond_history`,
  `Papers.arxiv_2511_15671.cumulativeMutualInfo_le_prior`,
  `Papers.arxiv_2511_15671.cumulativeMutualInfo_eq_prior_iff`: chain-rule telescoping
  $I_{1:\tau} = H(\Theta_0) - H(\Theta_0 \mid Y_{1:\tau}, U_{1:\tau}) \le H(\Theta_0)$.
- `Papers.arxiv_2511_15671.roundWork_ge_sagawa_landauer`,
  `Papers.arxiv_2511_15671.roundWork_ge_idealized`,
  `Papers.arxiv_2511_15671.totalWork_ge_sum_roundEntropyBound`,
  `Papers.arxiv_2511_15671.compressed_roundEntropyBound_le`: Sagawa-Ueda and Landauer
  thermodynamic work lower bounds across $\tau$ rounds and compression monotonicity.
- `Papers.arxiv_2511_15671.invTemp`, `Papers.arxiv_2511_15671.infoWorkEfficiency`,
  `Papers.arxiv_2511_15671.infoWorkEfficiency_le_ratio_le_one`,
  `Papers.arxiv_2511_15671.infoWorkEfficiency_eq_one_iff`: scale-free information-work
  efficiency $\eta_\tau = I_{1:\tau} / (\beta W_{\mathrm{tot}})$ and its universal upper bound
  $\eta_\tau \le \sum_t I_t / \sum_t (I_t + H(Y_t)) \le 1$.

## Source correspondence

In `main.tex` (Section 2, lines 41-104):
- Equation at line 46: `roundMutualInfo`.
- : `cumulativeMutualInfo`, `cumulativeMutualInfo_eq_sub_cond_history`,
  `cumulativeMutualInfo_le_prior`, `cumulativeMutualInfo_eq_prior_iff`.
- , , ,
  , : `roundWork_ge_sagawa_landauer`,
  `roundWork_ge_idealized`, `roundEntropyBound`, `totalWork_ge_sum_roundEntropyBound`,
  `compressed_roundEntropyBound_le`.
- , : `invTemp`, `infoWorkEfficiency`,
  `infoWorkEfficiency_le_ratio_le_one`, `infoWorkEfficiency_eq_one_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15671

open MeasureTheory InformationTheory

@[expose] public section
noncomputable section

/-! ### Sequential Bayesian Learning and Telescoping Mutual Information -/

/-- Prefix sequence `(X_0, ..., X_{k-1})` of length `k ≤ τ` extracted from a `τ`-round process. -/
def prefixSeq {Ω : Type*} {τ : ℕ} {α : Fin τ → Type*}
    (X : ∀ t : Fin τ, Ω → α t) (k : ℕ) (hk : k ≤ τ) (ω : Ω) :
    ∀ i : Fin k, α (Fin.castLE hk i) :=
  fun i ↦ X (Fin.castLE hk i) ω

/-- Definitional unfolding of `prefixSeq`. -/
lemma prefixSeq_def {Ω : Type*} {τ : ℕ} {α : Fin τ → Type*}
    (X : ∀ t : Fin τ, Ω → α t) (k : ℕ) (hk : k ≤ τ) :
    prefixSeq X k hk = fun ω (i : Fin k) ↦ X (Fin.castLE hk i) ω := rfl

/-- Evaluation of `prefixSeq` at index `i : Fin k`. -/
@[simp, grind =] lemma prefixSeq_apply {Ω : Type*} {τ : ℕ} {α : Fin τ → Type*}
    (X : ∀ t : Fin τ, Ω → α t) (k : ℕ) (hk : k ≤ τ) (ω : Ω) (i : Fin k) :
    prefixSeq X k hk ω i = X (Fin.castLE hk i) ω := rfl

/-- Measurability of the prefix projection `prefixSeq X k hk`. -/
lemma measurable_prefixSeq {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, MeasurableSpace (α t)] {X : ∀ t : Fin τ, Ω → α t}
    (hX : ∀ t, Measurable (X t)) (k : ℕ) (hk : k ≤ τ) :
    Measurable (prefixSeq X k hk) :=
  measurable_pi_iff.mpr fun i ↦ hX (Fin.castLE hk i)

/-- Almost-everywhere measurability of the prefix projection `prefixSeq X k hk`. -/
lemma aemeasurable_prefixSeq {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, MeasurableSpace (α t)] {X : ∀ t : Fin τ, Ω → α t} {P : Measure Ω}
    (hX : ∀ t, AEMeasurable (X t) P) (k : ℕ) (hk : k ≤ τ) :
    AEMeasurable (prefixSeq X k hk) P :=
  aemeasurable_pi_iff.mpr fun i ↦ hX (Fin.castLE hk i)

/-- Conditional mutual information `I_t = I(Θ; Y_t | Y_{1:t-1}, U_{1:t})` acquired at round
`k < τ` (indexing rounds `0, ..., τ - 1`). -/
def roundMutualInfo {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) (k : ℕ) (hk : k < τ) : ℝ :=
  condMutualInfoRVReal Θ (Y ⟨k, hk⟩)
    (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) P

/-- Definitional unfolding of `roundMutualInfo`. -/
lemma roundMutualInfo_def {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) (k : ℕ) (hk : k < τ) :
    roundMutualInfo Θ Y U P k hk =
      condMutualInfoRVReal Θ (Y ⟨k, hk⟩)
        (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) P := rfl

/-- Nonnegativity of per-round conditional mutual information `I_t ≥ 0`. -/
theorem roundMutualInfo_nonneg {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (k : ℕ) (hk : k < τ) :
    0 ≤ roundMutualInfo Θ Y U P k hk := by
  rw [roundMutualInfo_def]
  exact condMutualInfoRVReal_nonneg hΘ (hY ⟨k, hk⟩)
    ((aemeasurable_prefixSeq hY k hk.le).prodMk
      (aemeasurable_prefixSeq hU (k + 1) (Nat.succ_le_of_lt hk)))

/-- Cumulative mutual information `I_{1:τ} = ∑_{t=1}^τ I_t` acquired over `τ` rounds. -/
def cumulativeMutualInfo {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) : ℝ :=
  ∑ k ∈ Finset.range τ, if hk : k < τ then roundMutualInfo Θ Y U P k hk else 0

/-- Definitional unfolding of `cumulativeMutualInfo`. -/
lemma cumulativeMutualInfo_def {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) :
    cumulativeMutualInfo Θ Y U P =
      ∑ k ∈ Finset.range τ, if hk : k < τ then roundMutualInfo Θ Y U P k hk else 0 := rfl

/-- Nonnegativity of cumulative mutual information `I_{1:τ} ≥ 0`. -/
theorem cumulativeMutualInfo_nonneg {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P) :
    0 ≤ cumulativeMutualInfo Θ Y U P := by
  rw [cumulativeMutualInfo_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · exact roundMutualInfo_nonneg hΘ hY hU k hk
  · exact le_rfl

/-- History-adaptedness of the control process `(U_t)`: at every round `k < τ`, the control
`U_k` carries zero additional information about `Θ` beyond the past history `(Y_{1:k}, U_{1:k})`. -/
def IsAdaptedControls {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) : Prop :=
  ∀ (k : ℕ) (hk : k < τ),
    condMutualInfoRVReal Θ (U ⟨k, hk⟩)
      (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P = 0

/-- Definitional unfolding of `IsAdaptedControls`. -/
lemma isAdaptedControls_def {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) :
    IsAdaptedControls Θ Y U P =
      (∀ (k : ℕ) (hk : k < τ),
        condMutualInfoRVReal Θ (U ⟨k, hk⟩)
          (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P = 0) := rfl

private def snocEquiv {k : ℕ} {β : Fin (k + 1) → Type*} :
    (∀ i : Fin (k + 1), β i) ≃ β (Fin.last k) × (∀ i : Fin k, β i.castSucc) where
  toFun f := (f (Fin.last k), fun i ↦ f i.castSucc)
  invFun p := Fin.lastCases p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext <;> simp

private lemma condEntropyRVReal_prefixSeq_succ_left {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω}
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (k : ℕ) (hk : k < τ) :
    condEntropyRVReal Θ
      (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) P =
    condEntropyRVReal Θ
      (fun ω ↦ (U ⟨k, hk⟩ ω, (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω))) P := by
  let β : Fin (k + 1) → Type _ := fun i ↦ γ (Fin.castLE (Nat.succ_le_of_lt hk) i)
  let e : ((∀ i : Fin k, α (Fin.castLE hk.le i)) × (∀ i : Fin (k + 1), β i)) ≃ᵐ
      (γ ⟨k, hk⟩ ×
        ((∀ i : Fin k, α (Fin.castLE hk.le i)) × (∀ i : Fin k, γ (Fin.castLE hk.le i)))) :=
    { toEquiv := ((Equiv.refl _).prodCongr (snocEquiv (β := β))).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _)))
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp :
      (e ∘ fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) =
      fun ω ↦ (U ⟨k, hk⟩ ω, (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) := by
    ext ω <;> rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right e hΘ
    ((aemeasurable_prefixSeq hY k hk.le).prodMk
      (aemeasurable_prefixSeq hU (k + 1) (Nat.succ_le_of_lt hk)))).symm

private lemma condEntropyRVReal_prefixSeq_succ_right {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω}
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (k : ℕ) (hk : k < τ) :
    condEntropyRVReal Θ
      (fun ω ↦ (prefixSeq Y (k + 1) (Nat.succ_le_of_lt hk) ω,
        prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) P =
    condEntropyRVReal Θ
      (fun ω ↦ (Y ⟨k, hk⟩ ω,
        (prefixSeq Y k hk.le ω, prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω))) P := by
  let β : Fin (k + 1) → Type _ := fun i ↦ α (Fin.castLE (Nat.succ_le_of_lt hk) i)
  let e : ((∀ i : Fin (k + 1), β i) ×
        (∀ i : Fin (k + 1), γ (Fin.castLE (Nat.succ_le_of_lt hk) i))) ≃ᵐ
      (α ⟨k, hk⟩ × ((∀ i : Fin k, α (Fin.castLE hk.le i)) ×
        (∀ i : Fin (k + 1), γ (Fin.castLE (Nat.succ_le_of_lt hk) i)))) :=
    { toEquiv := ((snocEquiv (β := β)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (e ∘ fun ω ↦ (prefixSeq Y (k + 1) (Nat.succ_le_of_lt hk) ω,
        prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) =
      fun ω ↦ (Y ⟨k, hk⟩ ω,
        (prefixSeq Y k hk.le ω, prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) := by
    ext ω <;> rfl
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right e hΘ
    ((aemeasurable_prefixSeq hY (k + 1) (Nat.succ_le_of_lt hk)).prodMk
      (aemeasurable_prefixSeq hU (k + 1) (Nat.succ_le_of_lt hk)))).symm

/-- Any control sequence given at each round `k < τ` by a deterministic policy
`U_k = π_k(Y_{1:k}, U_{1:k})` is history-adapted (`IsAdaptedControls`). -/
theorem isAdaptedControls_of_policy {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (π : ∀ (k : ℕ) (hk : k < τ),
      ((∀ i : Fin k, α (Fin.castLE hk.le i)) × (∀ i : Fin k, γ (Fin.castLE hk.le i))) →
        γ ⟨k, hk⟩)
    (hpol : ∀ (k : ℕ) (hk : k < τ) (ω : Ω),
      U ⟨k, hk⟩ ω = π k hk (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) :
    IsAdaptedControls Θ Y U P := by
  intro k hk
  have hW : AEMeasurable (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P :=
    (aemeasurable_prefixSeq hY k hk.le).prodMk (aemeasurable_prefixSeq hU k hk.le)
  rw [condMutualInfoRVReal_eq_cond_sub hΘ (hU ⟨k, hk⟩) hW]
  have hle₁ :
      condEntropyRVReal Θ
        (fun ω ↦ (U ⟨k, hk⟩ ω, (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω))) P ≤
      condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P :=
    condEntropyRVReal_prod_right_le hΘ (hU ⟨k, hk⟩) hW
  have hle₂ :
      condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P ≤
      condEntropyRVReal Θ
        (fun ω ↦ (U ⟨k, hk⟩ ω, (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω))) P := by
    have hcomp :
        (fun ω ↦ (U ⟨k, hk⟩ ω, (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω))) =
        (fun w ↦ (π k hk w, w)) ∘
          fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω) := by
      ext ω <;> simp [hpol k hk ω]
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hΘ hW
      ((measurable_of_countable (π k hk)).prodMk measurable_id)
  linarith

/-- Single-step entropy drop of `Θ` across round `k < τ`:
`H(Θ | Y_{1:k}, U_{1:k}) - H(Θ | Y_{1:k+1}, U_{1:k+1}) = I(Θ; U_k | Y_{1:k}, U_{1:k}) + I_k`. -/
theorem condEntropyRVReal_history_step {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (k : ℕ) (hk : k < τ) :
    condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P -
      condEntropyRVReal Θ
        (fun ω ↦ (prefixSeq Y (k + 1) (Nat.succ_le_of_lt hk) ω,
          prefixSeq U (k + 1) (Nat.succ_le_of_lt hk) ω)) P =
    condMutualInfoRVReal Θ (U ⟨k, hk⟩)
      (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P +
      roundMutualInfo Θ Y U P k hk := by
  have h1 := condMutualInfoRVReal_eq_cond_sub hΘ (hU ⟨k, hk⟩)
    ((aemeasurable_prefixSeq hY k hk.le).prodMk (aemeasurable_prefixSeq hU k hk.le))
  have h2 := condMutualInfoRVReal_eq_cond_sub hΘ (hY ⟨k, hk⟩)
    ((aemeasurable_prefixSeq hY k hk.le).prodMk
      (aemeasurable_prefixSeq hU (k + 1) (Nat.succ_le_of_lt hk)))
  rw [← condEntropyRVReal_prefixSeq_succ_left hΘ hY hU k hk] at h1
  rw [← condEntropyRVReal_prefixSeq_succ_right hΘ hY hU k hk, ← roundMutualInfo_def] at h2
  linarith

private lemma condEntropyRVReal_prefix_drop {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (m : ℕ) (hm : m ≤ τ) :
    shannonEntropyRVReal Θ P -
      condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y m hm ω, prefixSeq U m hm ω)) P =
    ∑ k ∈ Finset.range m,
      if hk : k < τ then
        condMutualInfoRVReal Θ (U ⟨k, hk⟩)
          (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P +
          roundMutualInfo Θ Y U P k hk
      else 0 := by
  induction m with
  | zero =>
    have hconst :
        (fun ω ↦ (prefixSeq Y 0 (Nat.zero_le τ) ω, prefixSeq U 0 (Nat.zero_le τ) ω)) =
        fun _ : Ω ↦ (fun i : Fin 0 ↦ Fin.elim0 i, fun i : Fin 0 ↦ Fin.elim0 i) :=
      funext fun _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
    rw [hconst, condEntropyRVReal_const_right
      (fun i : Fin 0 ↦ Fin.elim0 i, fun i : Fin 0 ↦ Fin.elim0 i) hΘ, sub_self,
      Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    have hm' : m < τ := Nat.lt_of_succ_le hm
    rw [Finset.sum_range_succ, ← ih hm'.le, dite_eq_left hm']
    linarith [condEntropyRVReal_history_step hΘ hY hU m hm']

/-- General chain rule for sequential Bayesian learning across `τ` rounds:
`H(Θ_0) - H(Θ_0 | Y_{1:τ}, U_{1:τ}) = ∑_{k < τ} (I(Θ; U_k | Y_{1:k}, U_{1:k}) + I_k)`. -/
theorem shannonEntropyRVReal_sub_cond_history_eq_sum {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P) :
    shannonEntropyRVReal Θ P -
      condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y τ le_rfl ω, prefixSeq U τ le_rfl ω)) P =
    ∑ k ∈ Finset.range τ,
      if hk : k < τ then
        condMutualInfoRVReal Θ (U ⟨k, hk⟩)
          (fun ω ↦ (prefixSeq Y k hk.le ω, prefixSeq U k hk.le ω)) P +
          roundMutualInfo Θ Y U P k hk
      else 0 :=
  condEntropyRVReal_prefix_drop hΘ hY hU τ le_rfl

/-- Telescoping cumulative mutual information identity (`eq:telescoping`) under history-adapted
controls: `I_{1:τ} = H(Θ_0) - H(Θ_0 | Y_{1:τ}, U_{1:τ})`. -/
theorem cumulativeMutualInfo_eq_sub_cond_history {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : IsAdaptedControls Θ Y U P) :
    cumulativeMutualInfo Θ Y U P =
      shannonEntropyRVReal Θ P -
        condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y τ le_rfl ω, prefixSeq U τ le_rfl ω)) P := by
  rw [shannonEntropyRVReal_sub_cond_history_eq_sum hΘ hY hU, cumulativeMutualInfo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [hadapt k hk, zero_add]
  · rfl

/-- Prior-entropy upper bound (`eq:telescoping`): cumulative mutual information acquired over `τ`
rounds cannot exceed the prior entropy `H(Θ_0)`. -/
theorem cumulativeMutualInfo_le_prior {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : IsAdaptedControls Θ Y U P) :
    cumulativeMutualInfo Θ Y U P ≤ shannonEntropyRVReal Θ P := by
  rw [cumulativeMutualInfo_eq_sub_cond_history hΘ hY hU hadapt]
  linarith [condEntropyRVReal_nonneg Θ
    (fun ω ↦ (prefixSeq Y τ le_rfl ω, prefixSeq U τ le_rfl ω)) P]

/-- Characterization of saturating the prior entropy (`I_{1:τ} = H(Θ_0)`): equality holds if and
only if the expected posterior entropy `H(Θ_0 | Y_{1:τ}, U_{1:τ})` vanishes. -/
theorem cumulativeMutualInfo_eq_prior_iff {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : IsAdaptedControls Θ Y U P) :
    cumulativeMutualInfo Θ Y U P = shannonEntropyRVReal Θ P ↔
      condEntropyRVReal Θ (fun ω ↦ (prefixSeq Y τ le_rfl ω, prefixSeq U τ le_rfl ω)) P = 0 := by
  rw [cumulativeMutualInfo_eq_sub_cond_history hΘ hY hU hadapt]
  constructor <;> intro h <;> linarith

/-! ### Measure-Update-Erase Work Bounds and Efficiency -/

/-- Combined information-and-erasure entropy term `I_t + H(Y_t)` for round `k < τ`. -/
def roundEntropyBound {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) (k : ℕ) (hk : k < τ) : ℝ :=
  roundMutualInfo Θ Y U P k hk + shannonEntropyRVReal (Y ⟨k, hk⟩) P

/-- Definitional unfolding of `roundEntropyBound`. -/
lemma roundEntropyBound_def {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) (k : ℕ) (hk : k < τ) :
    roundEntropyBound Θ Y U P k hk =
      roundMutualInfo Θ Y U P k hk + shannonEntropyRVReal (Y ⟨k, hk⟩) P := rfl

/-- Total cumulative outcome entropy `∑_{t=1}^τ H(Y_t)` over `τ` rounds. -/
def cumulativeOutcomeEntropy {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t) (P : Measure Ω) : ℝ :=
  ∑ k ∈ Finset.range τ, if hk : k < τ then shannonEntropyRVReal (Y ⟨k, hk⟩) P else 0

/-- Definitional unfolding of `cumulativeOutcomeEntropy`. -/
lemma cumulativeOutcomeEntropy_def {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t) (P : Measure Ω) :
    cumulativeOutcomeEntropy Y P =
      ∑ k ∈ Finset.range τ, if hk : k < τ then shannonEntropyRVReal (Y ⟨k, hk⟩) P else 0 := rfl

/-- Nonnegativity of `cumulativeOutcomeEntropy`. -/
theorem cumulativeOutcomeEntropy_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ cumulativeOutcomeEntropy Y P := by
  rw [cumulativeOutcomeEntropy_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · exact shannonEntropyReal_nonneg _
  · exact le_rfl

/-- Sum of `roundEntropyBound` across `τ` rounds decomposes as
`I_{1:τ} + ∑_{t=1}^τ H(Y_t)`. -/
theorem sum_roundEntropyBound_eq {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) :
    (∑ k ∈ Finset.range τ, if hk : k < τ then roundEntropyBound Θ Y U P k hk else 0) =
      cumulativeMutualInfo Θ Y U P + cumulativeOutcomeEntropy Y P := by
  rw [cumulativeMutualInfo_def, cumulativeOutcomeEntropy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · exact roundEntropyBound_def Θ Y U P k hk
  · ring

/-- General Sagawa-Ueda and Landauer lower bound for a single measure-update-erase cycle
(`eq:meas-step` and `eq:erase-step`). -/
theorem roundWork_ge_sagawa_landauer {W_meas W_erase deltaF kBT I_t H_mem : ℝ}
    (hmeas : deltaF + kBT * I_t ≤ W_meas) (herase : kBT * H_mem ≤ W_erase) :
    deltaF + kBT * (I_t + H_mem) ≤ W_meas + W_erase := by
  linarith

/-- Idealized single-round work lower bound (`eq:meas-simplified` and `eq:round-bound`) when
`ΔF_{mem,t} ≥ 0` and the full outcome `Y_t` is stored in memory. -/
theorem roundWork_ge_idealized {W_meas W_erase deltaF kBT I_t H_Y : ℝ}
    (hF : 0 ≤ deltaF) (hmeas : deltaF + kBT * I_t ≤ W_meas) (herase : kBT * H_Y ≤ W_erase) :
    kBT * (I_t + H_Y) ≤ W_meas + W_erase := by
  linarith

/-- Total work lower bound across `τ` measure-update-erase rounds (`eq:sum-rounds`):
`W_{tot} = ∑_{t=1}^τ ⟨W_t⟩ ≥ k_B T ∑_{t=1}^τ (I_t + H(Y_t))`. -/
theorem totalWork_ge_sum_roundEntropyBound {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (P : Measure Ω) {kBT : ℝ}
    (W : ℕ → ℝ)
    (hW : ∀ (k : ℕ) (hk : k < τ), kBT * roundEntropyBound Θ Y U P k hk ≤ W k) :
    kBT * (cumulativeMutualInfo Θ Y U P + cumulativeOutcomeEntropy Y P) ≤
      ∑ k ∈ Finset.range τ, W k := by
  rw [← sum_roundEntropyBound_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hkmem ↦ ?_
  have hk : k < τ := Finset.mem_range.mp hkmem
  simp only [hk, ↓reduceDIte]
  exact hW k hk

/-- Compression monotonicity (Section 2, line 82): compressing `Y_t` via any measurable
statistic `S_t = g_t ∘ Y_t` reduces `H(S_t) ≤ H(Y_t)` and hence lowers the per-round
thermodynamic bound `I_t + H(S_t) ≤ I_t + H(Y_t)`. -/
theorem compressed_roundEntropyBound_le {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    {τ : ℕ} {α γ σ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    [∀ t, Fintype (σ t)] [∀ t, MeasurableSpace (σ t)] [∀ t, MeasurableSingletonClass (σ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ t, AEMeasurable (Y t) P)
    (g : ∀ t : Fin τ, α t → σ t) (hg : ∀ t, Measurable (g t))
    (k : ℕ) (hk : k < τ) :
    roundMutualInfo Θ Y U P k hk + shannonEntropyRVReal (g ⟨k, hk⟩ ∘ Y ⟨k, hk⟩) P ≤
      roundEntropyBound Θ Y U P k hk := by
  rw [roundEntropyBound_def]
  linarith [shannonEntropyRVReal_comp_le (hY ⟨k, hk⟩) (hg ⟨k, hk⟩)]

/-- Inverse thermal energy `β = (k_B T)⁻¹`. -/
def invTemp (kBT : ℝ) : ℝ := kBT⁻¹

/-- Definitional unfolding of `invTemp`. -/
lemma invTemp_def (kBT : ℝ) : invTemp kBT = kBT⁻¹ := rfl

/-- Positivity of `β = (k_B T)⁻¹` when `k_B T > 0`. -/
lemma invTemp_pos {kBT : ℝ} (hkBT : 0 < kBT) : 0 < invTemp kBT :=
  inv_pos.mpr hkBT

/-- `β * (k_B T) = 1` when `k_B T ≠ 0`. -/
@[simp] lemma invTemp_mul_self {kBT : ℝ} (hkBT : kBT ≠ 0) : invTemp kBT * kBT = 1 :=
  inv_mul_cancel₀ hkBT

/-- Scale-free information-work efficiency `η_τ = I_{1:τ} / (β W_{tot})` (`eq:eta-def`). -/
def infoWorkEfficiency (I_tot beta W_tot : ℝ) : ℝ :=
  I_tot / (beta * W_tot)

/-- Definitional unfolding of `infoWorkEfficiency`. -/
lemma infoWorkEfficiency_def (I_tot beta W_tot : ℝ) :
    infoWorkEfficiency I_tot beta W_tot = I_tot / (beta * W_tot) := rfl

/-- Universal efficiency upper bound (`eq:eta-upper-entropy`):
`η_τ ≤ (∑_{t=1}^τ I_t) / (∑_{t=1}^τ (I_t + H(Y_t))) ≤ 1`. -/
theorem infoWorkEfficiency_le_ratio_le_one {I_tot H_Y_tot kBT W_tot : ℝ}
    (hkBT : 0 < kBT) (hI : 0 ≤ I_tot) (hHY : 0 ≤ H_Y_tot) (hden : 0 < I_tot + H_Y_tot)
    (hW : kBT * (I_tot + H_Y_tot) ≤ W_tot) :
    infoWorkEfficiency I_tot (invTemp kBT) W_tot ≤ I_tot / (I_tot + H_Y_tot) ∧
      I_tot / (I_tot + H_Y_tot) ≤ 1 := by
  have hbetaW : I_tot + H_Y_tot ≤ invTemp kBT * W_tot := by
    have hmul := mul_le_mul_of_nonneg_left hW (invTemp_pos hkBT).le
    rw [← mul_assoc, invTemp_mul_self hkBT.ne', one_mul] at hmul
    exact hmul
  constructor
  · rw [infoWorkEfficiency_def]
    exact div_le_div_of_nonneg_left hI hden hbetaW
  · rw [div_le_one hden]
    linarith

/-- Equality `η_τ = 1` holds (for `I_{1:τ} > 0`) if and only if both
`W_{tot} = k_B T (I_{1:τ} + H_Y)` and the outcome entropy vanishes (`H_Y = 0`). -/
theorem infoWorkEfficiency_eq_one_iff {I_tot H_Y_tot kBT W_tot : ℝ}
    (hkBT : 0 < kBT) (hI : 0 < I_tot) (hHY : 0 ≤ H_Y_tot)
    (hW : kBT * (I_tot + H_Y_tot) ≤ W_tot) :
    infoWorkEfficiency I_tot (invTemp kBT) W_tot = 1 ↔
      W_tot = kBT * (I_tot + H_Y_tot) ∧ H_Y_tot = 0 := by
  have hden : 0 < I_tot + H_Y_tot := by linarith
  have hbetaW_pos : 0 < invTemp kBT * W_tot := by
    have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le (mul_pos hkBT hden) hW) (invTemp_pos hkBT)
    simpa using hmul
  rw [infoWorkEfficiency_def, div_eq_one_iff_eq hbetaW_pos.ne']
  constructor
  · intro heq
    have h1 : I_tot + H_Y_tot ≤ invTemp kBT * W_tot := by
      have hmul := mul_le_mul_of_nonneg_left hW (invTemp_pos hkBT).le
      rw [← mul_assoc, invTemp_mul_self hkBT.ne', one_mul] at hmul
      exact hmul
    have hHY0 : H_Y_tot = 0 := by linarith
    have hWeq : W_tot = kBT * (I_tot + H_Y_tot) := by
      have hmul := congrArg (kBT * ·) heq
      rw [← mul_assoc, invTemp_def, mul_inv_cancel₀ hkBT.ne', one_mul] at hmul
      rw [hHY0, add_zero, hmul]
    exact ⟨hWeq, hHY0⟩
  · rintro ⟨hWeq, hHY0⟩
    rw [hWeq, hHY0, add_zero, ← mul_assoc, invTemp_mul_self hkBT.ne', one_mul]

end
end

end Papers.arxiv_2511_15671

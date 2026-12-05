module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, "Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO", arXiv:2502.05538 (v1),
https://arxiv.org/abs/2502.05538. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_05538.FederatedTransfer

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Heterogeneous Federated Learning (HFL) Split Model and Distillation

This module formalizes Section III-C (Equation (14), Steps 1–6, Figures 3–4, and Remark 1) of
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, *Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO* (`arXiv:2502.05538v1`).

## Main declarations

- **HFL split model decomposition (Section III-C, Figure 4 `Model1.jpg`, line 373)**:
  `HflSplitModel`.
- **Shared-part parameter aggregation (Step 3, Equation (14), lines 397–402)**:
  `hflAggregateShared`, `hflAggregateShared_def`, `hflAggregateShared_empty`,
  `hflAggregateShared_const`, `hflAggregateShared_eq_flGlobalGradient_of_sum_eq_card`.
- **Global model formation, privacy invariance, and distillation (Steps 1–6, Figure 3
  `HFL_2.jpg` line 367, Remark 1 lines 416–424)**:
  `hflFormGlobalModel`, `hflFormGlobalModel_shared`, `hflFormGlobalModel_distill`,
  `hflFormGlobalModel_shared_congr`, `hflDistillModel`, `hflDistillModel_shared`,
  `hflDistillModel_distill`, `hflRoundUpdate`, `hflRoundUpdate_def`, `hflRoundUpdate_shared_eq`.

## Source correspondence

- `single_col.tex` (`arXiv:2502.05538v1`):
  Section III-C (lines 357–424), Figure 3 (`figuresEH/HFL_2.jpg`,
  `\label{Heterogeneous Federated-learning}`, line 367), Figure 4 (`figuresEH/Model1.jpg`,
  `\label{Model}`, line 373), Steps 1–6 (lines 383–415), Equation (14) (lines 397–402), and
  Remark 1 (lines 416–424).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_05538

open scoped BigOperators

/-! ### Heterogeneous Federated Learning (HFL) Split Model, Aggregation, and Distillation -/

/-- Decomposed neural network model $(W^1, W^2)$ in the Heterogeneous Federated Learning (HFL)
framework (Section III-C, lines 357–424; Figure 4 `Model1.jpg`, line 373; Steps 1–6,
lines 383–415), consisting of a shared parameter part $W^1 \in W_1$ (common across the global
server model $W_g$ and distilled/user models $W_f, W_l$) and a distillation parameter part
$W^2 \in W_2$. -/
@[ext]
structure HflSplitModel (W₁ W₂ : Type*) where
  /-- Shared model parameters $W^1$ uploaded by local users and aggregated at the central
  server. -/
  shared : W₁
  /-- Distillation model parameters $W^2$ (large $W_g^2$ at the server, compact $W_f^2 / W_l^2$
  at local users). -/
  distill : W₂

/-- Shared-part parameter aggregation of the global model at the central server (Step 3,
Equation (14), Section III-C, lines 397–402):
$$W_g^1 = \frac{\sum_{l=1}^L \beta_l W_l^1}{L}.$$ -/
def hflAggregateShared {ι W₁ : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ) (localShared : ι → W₁) : W₁ :=
  (1 / (users.card : ℝ)) • ∑ l ∈ users, β l • localShared l

/-- Definitional expansion of `hflAggregateShared`. -/
lemma hflAggregateShared_def {ι W₁ : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ) (localShared : ι → W₁) :
    hflAggregateShared users β localShared =
      (1 / (users.card : ℝ)) • ∑ l ∈ users, β l • localShared l := by rfl

@[simp, grind =]
lemma hflAggregateShared_empty {ι W₁ : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (β : ι → ℝ) (localShared : ι → W₁) :
    hflAggregateShared (∅ : Finset ι) β localShared = 0 := by simp [hflAggregateShared_def]

/-- Under unit weights $\beta_l = 1$ and identical local shared parameters $W_l^1 = w$ on a
nonempty set of users, Equation (14) (lines 397–402) preserves $W_g^1 = w$. -/
@[simp]
theorem hflAggregateShared_const {ι W₁ : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    {users : Finset ι} (hu : users.Nonempty) (w : W₁) :
    hflAggregateShared users (fun _ ↦ 1) (fun _ ↦ w) = w := by
  rw [hflAggregateShared_def]
  have hcard : (users.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.card_ne_zero
  simp only [one_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ hcard]

/-- Equivalence between Equation (14) (Section III-C, lines 397–402) and Equation (9)
(Section II-C, line 298): when the aggregation weights satisfy $\sum_{l \in \mathcal{L}} \beta_l =
|\mathcal{L}|$ (in particular, for any nonempty user set), `hflAggregateShared` coincides with
the normalized weighted average `flGlobalGradient`. -/
theorem hflAggregateShared_eq_flGlobalGradient_of_sum_eq_card
    {ι W₁ : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    {users : Finset ι} {β : ι → ℝ}
    (hsum : ∑ l ∈ users, β l = (users.card : ℝ)) (localShared : ι → W₁) :
    hflAggregateShared users β localShared = flGlobalGradient users β localShared := by
  rw [hflAggregateShared_def, flGlobalGradient_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [flNormalizedWeight_def, hsum, smul_smul, one_div_mul_eq_div]

/-- Step 3 & Step 4 global model construction (Section III-C, Figure 3 `HFL_2.jpg` line 367,
Equation (14) lines 397–402, Step 4 lines 406–408): combining the aggregated shared parameters
$W_g^1$ with the server's trained distillation part $W_g^2$. -/
def hflFormGlobalModel {ι W₁ W₂_local W₂_global : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ) (localModels : ι → HflSplitModel W₁ W₂_local)
    (serverDistill : W₂_global) : HflSplitModel W₁ W₂_global where
  shared := hflAggregateShared users β (fun l ↦ (localModels l).shared)
  distill := serverDistill

@[simp, grind =]
lemma hflFormGlobalModel_shared {ι W₁ W₂_local W₂_global : Type*}
    [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ) (localModels : ι → HflSplitModel W₁ W₂_local)
    (serverDistill : W₂_global) :
    (hflFormGlobalModel users β localModels serverDistill).shared =
      hflAggregateShared users β (fun l ↦ (localModels l).shared) := by rfl

@[simp, grind =]
lemma hflFormGlobalModel_distill {ι W₁ W₂_local W₂_global : Type*}
    [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ) (localModels : ι → HflSplitModel W₁ W₂_local)
    (serverDistill : W₂_global) :
    (hflFormGlobalModel users β localModels serverDistill).distill = serverDistill := by rfl

/-- Step 3 / Remark 1 partial-upload privacy invariance (Section III-C, Step 3 lines 389–402,
Remark 1 lines 416–424): because local users transmit only their shared parameters $W_l^1$,
the server's aggregated shared parameters $W_g^1$ depend solely on `(localModels l).shared` for
$l \in \mathrm{users}$ and are completely independent of users' private distillation parts
$W_l^2$. -/
theorem hflFormGlobalModel_shared_congr
    {ι W₁ W₂_local₁ W₂_local₂ W₂_global : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ)
    (localModels₁ : ι → HflSplitModel W₁ W₂_local₁)
    (localModels₂ : ι → HflSplitModel W₁ W₂_local₂)
    (serverDistill : W₂_global)
    (hshared : ∀ l ∈ users, (localModels₁ l).shared = (localModels₂ l).shared) :
    (hflFormGlobalModel users β localModels₁ serverDistill).shared =
      (hflFormGlobalModel users β localModels₂ serverDistill).shared := by
  simp only [hflFormGlobalModel_shared, hflAggregateShared_def]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hshared l hl]

/-- Step 5 global model distillation (`Global model distilling`, Section III-C, Figure 3
`HFL_2.jpg` line 367, Figure 4 `Model1.jpg` line 373, lines 411–412): distilling the server
global model $W_g = (W_g^1, W_g^2)$ into the compact user-structured model $W_f = (W_f^1, W_f^2)$
with $W_f^1 = W_g^1$ and $W_f^2$ produced by the distillation training operator on $W_g$. -/
def hflDistillModel {W₁ W₂_global W₂_local : Type*}
    (Wg : HflSplitModel W₁ W₂_global)
    (distillStep : HflSplitModel W₁ W₂_global → W₂_local) : HflSplitModel W₁ W₂_local where
  shared := Wg.shared
  distill := distillStep Wg

@[simp, grind =]
lemma hflDistillModel_shared {W₁ W₂_global W₂_local : Type*}
    (Wg : HflSplitModel W₁ W₂_global)
    (distillStep : HflSplitModel W₁ W₂_global → W₂_local) :
    (hflDistillModel Wg distillStep).shared = Wg.shared := by rfl

@[simp, grind =]
lemma hflDistillModel_distill {W₁ W₂_global W₂_local : Type*}
    (Wg : HflSplitModel W₁ W₂_global)
    (distillStep : HflSplitModel W₁ W₂_global → W₂_local) :
    (hflDistillModel Wg distillStep).distill = distillStep Wg := by rfl

/-- Complete 6-step HFL round operator (Section III-C, Figure 3 `HFL_2.jpg` line 367, Steps 1–6
lines 383–415): starting from a broadcast compact model $W_f$, each user $l$ trains locally to
produce $W_l = \mathrm{localTrain}_l(W_f)$ (Step 2), uploads only $W_l^1$ for shared aggregation
$W_g^1$ (Step 3, Equation (14) lines 397–402), the server updates $W_g^2$ (Step 4) to form $W_g$,
and distills $W_g$ into the next round's broadcast model $W_f'$ (Steps 5–6). -/
def hflRoundUpdate {ι W₁ W₂_local W₂_global : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ)
    (localTrain : ι → HflSplitModel W₁ W₂_local → HflSplitModel W₁ W₂_local)
    (serverTrainDistill : W₁ → W₂_global)
    (distillStep : HflSplitModel W₁ W₂_global → W₂_local)
    (Wf : HflSplitModel W₁ W₂_local) : HflSplitModel W₁ W₂_local :=
  let Wg := hflFormGlobalModel users β (fun l ↦ localTrain l Wf)
    (serverTrainDistill (hflAggregateShared users β (fun l ↦ (localTrain l Wf).shared)))
  hflDistillModel Wg distillStep

/-- Definitional expansion of `hflRoundUpdate`. -/
lemma hflRoundUpdate_def {ι W₁ W₂_local W₂_global : Type*} [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ)
    (localTrain : ι → HflSplitModel W₁ W₂_local → HflSplitModel W₁ W₂_local)
    (serverTrainDistill : W₁ → W₂_global)
    (distillStep : HflSplitModel W₁ W₂_global → W₂_local)
    (Wf : HflSplitModel W₁ W₂_local) :
    hflRoundUpdate users β localTrain serverTrainDistill distillStep Wf =
      hflDistillModel
        (hflFormGlobalModel users β (fun l ↦ localTrain l Wf)
          (serverTrainDistill (hflAggregateShared users β (fun l ↦ (localTrain l Wf).shared))))
        distillStep := by rfl

/-- Step 5 shared-parameter invariant of the 6-step HFL round (Section III-C, line 411;
Equation (14), lines 397–402): the broadcast distilled model $W_f'$ preserves the exact
aggregated shared parameters $W_f'^1 = W_g^1 = \frac{1}{L}\sum_{l=1}^L \beta_l W_l^1$. -/
@[simp, grind =]
theorem hflRoundUpdate_shared_eq {ι W₁ W₂_local W₂_global : Type*}
    [AddCommMonoid W₁] [Module ℝ W₁]
    (users : Finset ι) (β : ι → ℝ)
    (localTrain : ι → HflSplitModel W₁ W₂_local → HflSplitModel W₁ W₂_local)
    (serverTrainDistill : W₁ → W₂_global)
    (distillStep : HflSplitModel W₁ W₂_global → W₂_local)
    (Wf : HflSplitModel W₁ W₂_local) :
    (hflRoundUpdate users β localTrain serverTrainDistill distillStep Wf).shared =
      hflAggregateShared users β (fun l ↦ (localTrain l Wf).shared) := by rfl

end Papers.arxiv_2502_05538

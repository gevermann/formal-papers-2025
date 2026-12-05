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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Federated Learning, Neighbor-Augmented DCE Loss, and Transfer Similarity Weights

This module formalizes Sections II-B, II-C, III-A, and III-B (Equations (5)–(13)) of Nan Qi,
Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou, Shi Jin,
and Qihui Wu, *Coalition Formation for Heterogeneous Federated Learning Enabled Channel Estimation
in RIS-assisted Cell-free MIMO* (`arXiv:2502.05538v1`).

## Main declarations

- **Local DNN empirical MSE loss and gradient descent (Section II-B, Eqs. (5)–(8))**:
  `empiricalMseLoss`, `empiricalMseLoss_nonneg`, `empiricalMseLoss_eq_zero_iff`, `gdStep`.
- **FL normalized weighted gradient aggregation (Section II-C, Eqs. (9)–(10))**:
  `flNormalizedWeight`, `flGlobalGradient`, `flGlobalStep`, `sum_flNormalizedWeight`,
  `flGlobalGradient_const`, `flGlobalGradient_smul`, `flGlobalGradient_const_weight`,
  `norm_flGlobalGradient_le`.
- **Neighbor-augmented DCE loss and complex-to-real representation (Section III-A, Eq. (11))**:
  `complexMatrixRealPart`, `complexMatrixImagPart`, `complexMatrixToRealVec`,
  `complexMatrix_frobenius_sq_eq_real_add_imag`,
  `sum_sq_complexMatrixToRealVec_sub_eq_frobenius_sq`, `dceSampleVolumeConstraint`,
  `dceAugmentedLoss`, `dceAugmentedLoss_nonneg`, `empiricalMseLoss_le_dceAugmentedLoss`,
  `dceAugmentedLoss_eq_zero_iff`.
- **Transfer learning similarity weights (`FL+Dis` and `FL+RSRP+Dis`, Section III-B,
  Eqs. (12)–(13))**:
  `distTransferWeight`, `distTransferWeight_nonneg`, `distTransferWeight_le_one`,
  `distTransferWeight_pos_iff`, `distTransferWeight_antitone`, `rsrpDistTransferWeight`,
  `mem_rsrpWindow_iff_abs_lt`, `rsrpDistTransferWeight_nonneg`,
  `rsrpDistTransferWeight_le_distTransferWeight`, `rsrpDistTransferWeight_le_one`,
  `rsrpDistTransferWeight_center`, `rsrpDistTransferWeight_symm`, `rsrpDistTransferWeight_pos_iff`,
  `flDisGlobalGradient`, `flRsrpDisGlobalGradient`, `flRsrpDisGlobalGradient_const_center`.

## Source correspondence

- `single_col.tex` (`arXiv:2502.05538v1`):
  Section II-B (`\label{mapping}`, `\label{Loss}`, `\label{Loss_min}`, `\label{Iteration}`,
  Equations (5)–(8), lines 249–284), Section II-C (`\label{r_t}`, Equations (9)–(10),
  lines 285–309), Section III-A (`\label{Loss_sum_min}`, Equation (11), lines 314–330), and
  Section III-B (`\label{am'}`, `\label{am''}`, Equations (12)–(13), lines 332–356).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_05538

open scoped BigOperators

/-! ### 1. Local DNN Empirical MSE Loss and Gradient Descent (Section II-B, Equations (5)–(8)) -/

/-- Empirical mean-squared error (MSE) loss function over a finite training dataset $D_{b,k}$
(Equations (6)–(7), `\label{Loss}`, `\label{Loss_min}`, Section II-B, lines 260, 269):
$$\mathcal{L}(\boldsymbol{\omega}) = \frac{1}{|D_{b,k}|}
  \sum_{d \in D_{b,k}} \|f_{\boldsymbol{\omega}}(y_{b,k}^{(d)}) - \mathbf{h}_{b,k}^{(d)}\|_2^2.$$ -/
def empiricalMseLoss {D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples : Finset D) (f : W → Y → H) (y : D → Y) (h : D → H) (ω : W) : ℝ :=
  (1 / (samples.card : ℝ)) * ∑ d ∈ samples, ‖f ω (y d) - h d‖ ^ 2

/-- Definitional expansion of `empiricalMseLoss`. -/
lemma empiricalMseLoss_def {D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples : Finset D) (f : W → Y → H) (y : D → Y) (h : D → H) (ω : W) :
    empiricalMseLoss samples f y h ω =
      (1 / (samples.card : ℝ)) * ∑ d ∈ samples, ‖f ω (y d) - h d‖ ^ 2 := by rfl

@[simp, grind =]
lemma empiricalMseLoss_empty {D W Y H : Type*} [SeminormedAddCommGroup H]
    (f : W → Y → H) (y : D → Y) (h : D → H) (ω : W) :
    empiricalMseLoss (∅ : Finset D) f y h ω = 0 := by simp [empiricalMseLoss_def]

/-- The empirical MSE loss $\mathcal{L}(\boldsymbol{\omega})$ in Equations (6)–(7) is
non-negative. -/
theorem empiricalMseLoss_nonneg {D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples : Finset D) (f : W → Y → H) (y : D → Y) (h : D → H) (ω : W) :
    0 ≤ empiricalMseLoss samples f y h ω := by
  rw [empiricalMseLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- If the estimator $f_{\boldsymbol{\omega}}$ matches the target channel on every sample in
$D_{b,k}$, then $\mathcal{L}(\boldsymbol{\omega}) = 0$. -/
theorem empiricalMseLoss_eq_zero_of_eq {D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples : Finset D) (f : W → Y → H) (y : D → Y) (h : D → H) (ω : W)
    (heq : ∀ d ∈ samples, f ω (y d) = h d) :
    empiricalMseLoss samples f y h ω = 0 := by
  rw [empiricalMseLoss_def, Finset.sum_eq_zero fun d hd ↦ by simp [heq d hd], mul_zero]

/-- On a nonempty training dataset $D_{b,k}$, the empirical MSE loss vanishes if and only if
$f_{\boldsymbol{\omega}}(y_{b,k}^{(d)}) = \mathbf{h}_{b,k}^{(d)}$ for every sample
$d \in D_{b,k}$. -/
theorem empiricalMseLoss_eq_zero_iff {D W Y H : Type*} [NormedAddCommGroup H]
    {samples : Finset D} (hs : samples.Nonempty) (f : W → Y → H) (y : D → Y) (h : D → H) (ω : W) :
    empiricalMseLoss samples f y h ω = 0 ↔ ∀ d ∈ samples, f ω (y d) = h d := by
  refine ⟨fun hloss d hd ↦ ?_, empiricalMseLoss_eq_zero_of_eq samples f y h ω⟩
  have hinv : (1 / (samples.card : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hs.card_ne_zero)
  rw [empiricalMseLoss_def] at hloss
  have hsum := (mul_eq_zero.mp hloss).resolve_left hinv
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum d hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- One iteration of local DNN gradient descent (Equation (8), `\label{Iteration}`, Section II-B,
line 277): $\boldsymbol{\omega}_{t+1} = \boldsymbol{\omega}_t -
\eta_t \mathbf{g}(\boldsymbol{\omega}_t)$. -/
def gdStep {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) (g : W → W) (ω : W) : W :=
  ω - η • g ω

/-- Definitional expansion of `gdStep`. -/
lemma gdStep_def {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) (g : W → W) (ω : W) :
    gdStep η g ω = ω - η • g ω := by rfl

@[simp, grind =]
lemma gdStep_zero_lr {W : Type*} [AddCommGroup W] [Module ℝ W] (g : W → W) (ω : W) :
    gdStep 0 g ω = ω := by simp [gdStep_def]

@[simp, grind =]
lemma gdStep_zero_grad {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) (ω : W) :
    gdStep η (fun _ ↦ 0) ω = ω := by simp [gdStep_def]

@[simp, grind =]
lemma gdStep_sub_self {W : Type*} [AddCommGroup W] [Module ℝ W] (η : ℝ) (g : W → W) (ω : W) :
    gdStep η g ω - ω = -(η • g ω) := by simp [gdStep_def]

/-! ### 2. Federated Learning Gradient Aggregation (Section II-C, Equations (9)–(10)) -/

/-- Normalized aggregation weight $\alpha_m / \sum_{i \in \widehat{\boldsymbol{M}}_t} \alpha_i$
assigned to active UE $m \in \widehat{\boldsymbol{M}}_t$ in Equation (9) (`\label{r_t}`,
Section II-C, line 298). -/
def flNormalizedWeight {ι : Type*} (active : Finset ι) (α : ι → ℝ) (m : ι) : ℝ :=
  α m / ∑ i ∈ active, α i

/-- Definitional expansion of `flNormalizedWeight`. -/
lemma flNormalizedWeight_def {ι : Type*} (active : Finset ι) (α : ι → ℝ) (m : ι) :
    flNormalizedWeight active α m = α m / ∑ i ∈ active, α i := by rfl

/-- Weighted global gradient vector aggregated by the central node across active UEs
$\widehat{\boldsymbol{M}}_t$ (Equation (9), `\label{r_t}`, Section II-C, line 298):
$$\mathbf{r}_t = \sum_{m \in \widehat{\boldsymbol{M}}_t}
  \left\{\frac{\alpha_m}{\sum_{i \in \widehat{\boldsymbol{M}}_t} \alpha_i}
    \mathbf{g}(\boldsymbol{\omega}_{m,t}^l)\right\}.$$ -/
def flGlobalGradient {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (α : ι → ℝ) (g : ι → W) : W :=
  ∑ m ∈ active, flNormalizedWeight active α m • g m

/-- Definitional expansion of `flGlobalGradient`. -/
lemma flGlobalGradient_def {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (α : ι → ℝ) (g : ι → W) :
    flGlobalGradient active α g = ∑ m ∈ active, flNormalizedWeight active α m • g m := by rfl

/-- Federated learning global parameter update (Equation (10), Section II-C, line 305):
$\boldsymbol{\omega}_{t+1} = \boldsymbol{\omega}_t - \eta_t \mathbf{r}_t$. -/
def flGlobalStep {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (active : Finset ι) (α : ι → ℝ) (η : ℝ) (g : ι → W) (ω : W) : W :=
  ω - η • flGlobalGradient active α g

/-- Definitional expansion of `flGlobalStep`. -/
lemma flGlobalStep_def {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    (active : Finset ι) (α : ι → ℝ) (η : ℝ) (g : ι → W) (ω : W) :
    flGlobalStep active α η g ω = ω - η • flGlobalGradient active α g := by rfl

@[simp, grind =]
lemma flGlobalGradient_empty {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (α : ι → ℝ) (g : ι → W) :
    flGlobalGradient (∅ : Finset ι) α g = 0 := by simp [flGlobalGradient_def]

/-- Non-negativity of the normalized FL weight when $\alpha_m \ge 0$ and the total active weight
$\sum_{i \in \widehat{\boldsymbol{M}}_t} \alpha_i$ is strictly positive. -/
theorem flNormalizedWeight_nonneg {ι : Type*} {active : Finset ι} {α : ι → ℝ} {m : ι}
    (hαm : 0 ≤ α m) (hsum : 0 < ∑ i ∈ active, α i) :
    0 ≤ flNormalizedWeight active α m := by
  rw [flNormalizedWeight_def]
  exact div_nonneg hαm hsum.le

/-- The normalized FL weights across active UEs sum to $1$ when the total weight is nonzero. -/
@[simp]
theorem sum_flNormalizedWeight {ι : Type*} {active : Finset ι} {α : ι → ℝ}
    (hsum : ∑ i ∈ active, α i ≠ 0) :
    ∑ m ∈ active, flNormalizedWeight active α m = 1 := by
  simp_rw [flNormalizedWeight_def, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hsum]

/-- Every active UE's normalized FL weight is at most $1$ under non-negative weights with strictly
positive total active weight $\sum_{i \in \widehat{\boldsymbol{M}}_t} \alpha_i > 0$. -/
theorem flNormalizedWeight_le_one {ι : Type*} {active : Finset ι} {α : ι → ℝ} {m : ι}
    (hm : m ∈ active) (hα : ∀ i ∈ active, 0 ≤ α i) (hsum : 0 < ∑ i ∈ active, α i) :
    flNormalizedWeight active α m ≤ 1 := by
  rw [flNormalizedWeight_def, div_le_one hsum]
  exact Finset.single_le_sum hα hm

/-- Scale invariance of normalized FL weights under $\alpha_i \mapsto c \alpha_i$ for $c \ne 0$. -/
@[simp]
theorem flNormalizedWeight_smul {ι : Type*} (active : Finset ι) (α : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) (m : ι) :
    flNormalizedWeight active (fun i ↦ c * α i) m = flNormalizedWeight active α m := by
  rw [flNormalizedWeight_def, flNormalizedWeight_def, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Scale invariance of the FL global gradient $\mathbf{r}_t$ in Equation (9). -/
@[simp]
theorem flGlobalGradient_smul {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (α : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (g : ι → W) :
    flGlobalGradient active (fun i ↦ c * α i) g = flGlobalGradient active α g := by
  simp [flGlobalGradient_def, flNormalizedWeight_smul active α hc]

/-- Consensus preservation of Equation (9): if every active UE computes the same gradient vector
$v$, then the aggregated global gradient equals $v$. -/
@[simp]
theorem flGlobalGradient_const {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    {active : Finset ι} {α : ι → ℝ} (hsum : ∑ i ∈ active, α i ≠ 0) (v : W) :
    flGlobalGradient active α (fun _ ↦ v) = v := by
  rw [flGlobalGradient_def, ← Finset.sum_smul, sum_flNormalizedWeight hsum, one_smul]

/-- Under uniform nonzero weights $\alpha_m = c \ne 0$, the FL global gradient in Equation (9)
reduces to the arithmetic mean of active UE gradients. -/
theorem flGlobalGradient_const_weight {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) {c : ℝ} (hc : c ≠ 0) (g : ι → W) :
    flGlobalGradient active (fun _ ↦ c) g = (1 / (active.card : ℝ)) • ∑ m ∈ active, g m := by
  rcases active.eq_empty_or_nonempty with rfl | _
  · simp
  · rw [flGlobalGradient_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [flNormalizedWeight_def, Finset.sum_const, nsmul_eq_mul, mul_comm (active.card : ℝ) c,
      div_mul_eq_div_div, div_self hc]

/-- Convex-combination norm bound for the FL global gradient $\mathbf{r}_t$ in Equation (9):
if all local gradients satisfy $\|\mathbf{g}_m\| \le B$, then $\|\mathbf{r}_t\| \le B$. -/
theorem norm_flGlobalGradient_le {ι W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {active : Finset ι} {α : ι → ℝ} {g : ι → W} {B : ℝ}
    (hα : ∀ i ∈ active, 0 ≤ α i) (hsum : 0 < ∑ i ∈ active, α i)
    (hg : ∀ m ∈ active, ‖g m‖ ≤ B) :
    ‖flGlobalGradient active α g‖ ≤ B := by
  rw [flGlobalGradient_def]
  calc
    ‖∑ m ∈ active, flNormalizedWeight active α m • g m‖
      ≤ ∑ m ∈ active, ‖flNormalizedWeight active α m • g m‖ := norm_sum_le _ _
    _ = ∑ m ∈ active, flNormalizedWeight active α m * ‖g m‖ :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [norm_smul, Real.norm_of_nonneg (flNormalizedWeight_nonneg (hα m hm) hsum)]
    _ ≤ ∑ m ∈ active, flNormalizedWeight active α m * B :=
      Finset.sum_le_sum fun m hm ↦
        mul_le_mul_of_nonneg_left (hg m hm) (flNormalizedWeight_nonneg (hα m hm) hsum)
    _ = B := by rw [← Finset.sum_mul, sum_flNormalizedWeight hsum.ne', one_mul]

/-! ### 3. Neighbor-Augmented DCE Loss and Complex-to-Real Representation (Section III-A) -/

/-- Real-part matrix $\mathrm{Re}(\mathbf{h})$ of a complex channel matrix
$\mathbf{h} \in \mathbb{C}^{N \times M}$ (Section III-A, line 319). -/
def complexMatrixRealPart {n m : Type*} (H : Matrix n m ℂ) : Matrix n m ℝ :=
  fun i j ↦ (H i j).re

/-- Definitional expansion of `complexMatrixRealPart`. -/
lemma complexMatrixRealPart_def {n m : Type*} (H : Matrix n m ℂ) :
    complexMatrixRealPart H = fun i j ↦ (H i j).re := by rfl

@[simp, grind =]
lemma complexMatrixRealPart_apply {n m : Type*} (H : Matrix n m ℂ) (i : n) (j : m) :
    complexMatrixRealPart H i j = (H i j).re := by rfl

/-- Imaginary-part matrix $\mathrm{Im}(\mathbf{h})$ of a complex channel matrix
$\mathbf{h} \in \mathbb{C}^{N \times M}$ (Section III-A, line 319). -/
def complexMatrixImagPart {n m : Type*} (H : Matrix n m ℂ) : Matrix n m ℝ :=
  fun i j ↦ (H i j).im

/-- Definitional expansion of `complexMatrixImagPart`. -/
lemma complexMatrixImagPart_def {n m : Type*} (H : Matrix n m ℂ) :
    complexMatrixImagPart H = fun i j ↦ (H i j).im := by rfl

@[simp, grind =]
lemma complexMatrixImagPart_apply {n m : Type*} (H : Matrix n m ℂ) (i : n) (j : m) :
    complexMatrixImagPart H i j = (H i j).im := by rfl

/-- Real-valued $2NM$-entry stacked vector representation of a complex channel matrix
$\mathbf{h} \in \mathbb{C}^{N \times M}$ (Section III-A, line 319): the `false` block stores
the $NM$ real parts $\mathrm{Re}(h_{i,j})$ and the `true` block stores the $NM$ imaginary parts
$\mathrm{Im}(h_{i,j})$. -/
def complexMatrixToRealVec {n m : Type*} (H : Matrix n m ℂ) : Bool × n × m → ℝ :=
  fun ⟨b, i, j⟩ ↦ if b then (H i j).im else (H i j).re

/-- Definitional expansion of `complexMatrixToRealVec`. -/
lemma complexMatrixToRealVec_def {n m : Type*} (H : Matrix n m ℂ) :
    complexMatrixToRealVec H =
      fun ⟨b, i, j⟩ ↦ if b then (H i j).im else (H i j).re := by rfl

@[simp, grind =]
lemma complexMatrixToRealVec_apply_false {n m : Type*} (H : Matrix n m ℂ) (i : n) (j : m) :
    complexMatrixToRealVec H (false, i, j) = (H i j).re := by rfl

@[simp, grind =]
lemma complexMatrixToRealVec_apply_true {n m : Type*} (H : Matrix n m ℂ) (i : n) (j : m) :
    complexMatrixToRealVec H (true, i, j) = (H i j).im := by rfl

/-- The complex-to-real channel representation in Section III-A (line 319) preserves the squared
Frobenius estimation error:
$$\sum_{i, j} |\hat{h}_{i,j} - h_{i,j}|^2 =
  \sum_{i, j} (\mathrm{Re}(\hat{h}_{i,j}) - \mathrm{Re}(h_{i,j}))^2 +
  \sum_{i, j} (\mathrm{Im}(\hat{h}_{i,j}) - \mathrm{Im}(h_{i,j}))^2.$$ -/
theorem complexMatrix_frobenius_sq_eq_real_add_imag {n m : Type*} [Fintype n] [Fintype m]
    (Hhat H : Matrix n m ℂ) :
    (∑ i : n, ∑ j : m, ‖Hhat i j - H i j‖ ^ 2) =
      (∑ i : n, ∑ j : m,
        (complexMatrixRealPart Hhat i j - complexMatrixRealPart H i j) ^ 2) +
      (∑ i : n, ∑ j : m,
        (complexMatrixImagPart Hhat i j - complexMatrixImagPart H i j) ^ 2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [complexMatrixRealPart_apply, complexMatrixImagPart_apply, Complex.sub_re,
    Complex.sub_im, sq]

/-- The squared Euclidean error of the $2NM$-entry stacked real vector `complexMatrixToRealVec`
equals the squared Frobenius error of the complex channel matrix (Section III-A, line 319). -/
theorem sum_sq_complexMatrixToRealVec_sub_eq_frobenius_sq {n m : Type*} [Fintype n] [Fintype m]
    (Hhat H : Matrix n m ℂ) :
    (∑ p : Bool × n × m,
      (complexMatrixToRealVec Hhat p - complexMatrixToRealVec H p) ^ 2) =
      ∑ i : n, ∑ j : m, ‖Hhat i j - H i j‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, complexMatrixToRealVec_apply_false,
    complexMatrixToRealVec_apply_true]
  rw [add_comm, complexMatrix_frobenius_sq_eq_real_add_imag]
  simp only [complexMatrixRealPart_apply, complexMatrixImagPart_apply]

/-- Neighbor sample-volume constraint $D_z \ge a D_k$ for neighbor-assisted downlink channel
estimation (Equation (11), Section III-A, line 329, where $a$ is typically $0.1$). -/
def dceSampleVolumeConstraint {Z D : Type*}
    (a : ℝ) (samples_k : Finset D) (neighbors : Finset Z) (samples_z : Z → Finset D) : Prop :=
  ∀ z ∈ neighbors, a * (samples_k.card : ℝ) ≤ ((samples_z z).card : ℝ)

/-- Definitional expansion of `dceSampleVolumeConstraint`. -/
@[simp, grind =]
lemma dceSampleVolumeConstraint_iff {Z D : Type*}
    (a : ℝ) (samples_k : Finset D) (neighbors : Finset Z) (samples_z : Z → Finset D) :
    dceSampleVolumeConstraint a samples_k neighbors samples_z ↔
      ∀ z ∈ neighbors, a * (samples_k.card : ℝ) ≤ ((samples_z z).card : ℝ) := by rfl

/-- Neighbor-augmented downlink channel estimation (DCE) objective function (Equation (11),
`\label{Loss_sum_min}`, Section III-A, lines 322–329):
$$\mathcal{L}_{\mathrm{DCE}}(\boldsymbol{\omega}) =
  \frac{1}{|D_k|} \sum_{d \in D_k} \|f_{\boldsymbol{\omega}}(y_k^{(d)}) - \mathbf{h}_k^{(d)}\|_2^2 +
  \sum_{z=1}^Z \left\{\frac{1}{|D_z|}
    \sum_{d \in D_z} \|f_{\boldsymbol{\omega}}(y_z^{(d)}) - \mathbf{h}_z^{(d)}\|_2^2\right\}.$$ -/
def dceAugmentedLoss {Z D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples_k : Finset D) (y_k : D → Y) (h_k : D → H)
    (neighbors : Finset Z) (samples_z : Z → Finset D) (y_z : Z → D → Y) (h_z : Z → D → H)
    (f : W → Y → H) (ω : W) : ℝ :=
  empiricalMseLoss samples_k f y_k h_k ω +
    ∑ z ∈ neighbors, empiricalMseLoss (samples_z z) f (y_z z) (h_z z) ω

/-- Definitional expansion of `dceAugmentedLoss`. -/
lemma dceAugmentedLoss_def {Z D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples_k : Finset D) (y_k : D → Y) (h_k : D → H)
    (neighbors : Finset Z) (samples_z : Z → Finset D) (y_z : Z → D → Y) (h_z : Z → D → H)
    (f : W → Y → H) (ω : W) :
    dceAugmentedLoss samples_k y_k h_k neighbors samples_z y_z h_z f ω =
      empiricalMseLoss samples_k f y_k h_k ω +
        ∑ z ∈ neighbors, empiricalMseLoss (samples_z z) f (y_z z) (h_z z) ω := by rfl

/-- With no neighboring UEs ($Z = \emptyset$), the DCE loss reduces to UE $k$'s MSE loss. -/
@[simp, grind =]
lemma dceAugmentedLoss_empty_neighbors {Z D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples_k : Finset D) (y_k : D → Y) (h_k : D → H)
    (samples_z : Z → Finset D) (y_z : Z → D → Y) (h_z : Z → D → H)
    (f : W → Y → H) (ω : W) :
    dceAugmentedLoss samples_k y_k h_k (∅ : Finset Z) samples_z y_z h_z f ω =
      empiricalMseLoss samples_k f y_k h_k ω := by simp [dceAugmentedLoss_def]

/-- Non-negativity of the neighbor-augmented DCE loss in Equation (11). -/
theorem dceAugmentedLoss_nonneg {Z D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples_k : Finset D) (y_k : D → Y) (h_k : D → H)
    (neighbors : Finset Z) (samples_z : Z → Finset D) (y_z : Z → D → Y) (h_z : Z → D → H)
    (f : W → Y → H) (ω : W) :
    0 ≤ dceAugmentedLoss samples_k y_k h_k neighbors samples_z y_z h_z f ω := by
  rw [dceAugmentedLoss_def]
  exact add_nonneg (empiricalMseLoss_nonneg samples_k f y_k h_k ω)
    (Finset.sum_nonneg fun z _ ↦ empiricalMseLoss_nonneg (samples_z z) f (y_z z) (h_z z) ω)

/-- The neighbor-augmented DCE loss dominates UE $k$'s own local empirical MSE loss. -/
theorem empiricalMseLoss_le_dceAugmentedLoss {Z D W Y H : Type*} [SeminormedAddCommGroup H]
    (samples_k : Finset D) (y_k : D → Y) (h_k : D → H)
    (neighbors : Finset Z) (samples_z : Z → Finset D) (y_z : Z → D → Y) (h_z : Z → D → H)
    (f : W → Y → H) (ω : W) :
    empiricalMseLoss samples_k f y_k h_k ω ≤
      dceAugmentedLoss samples_k y_k h_k neighbors samples_z y_z h_z f ω := by
  rw [dceAugmentedLoss_def]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun z _ ↦ empiricalMseLoss_nonneg (samples_z z) f (y_z z) (h_z z) ω)

/-- When UE $k$ has a nonempty dataset $D_k$ and $|D_z| \ge a |D_k|$ with $a > 0$, every neighbor
dataset $D_z$ is nonempty, and $\mathcal{L}_{\mathrm{DCE}}(\boldsymbol{\omega}) = 0$ if and only
if $f_{\boldsymbol{\omega}}$ interpolates all samples of UE $k$ and all neighbors $z \in Z$. -/
theorem dceAugmentedLoss_eq_zero_iff {Z D W Y H : Type*} [NormedAddCommGroup H]
    {samples_k : Finset D} (hsk : samples_k.Nonempty) (y_k : D → Y) (h_k : D → H)
    (neighbors : Finset Z) (samples_z : Z → Finset D) (y_z : Z → D → Y) (h_z : Z → D → H)
    {a : ℝ} (ha : 0 < a) (hvol : dceSampleVolumeConstraint a samples_k neighbors samples_z)
    (f : W → Y → H) (ω : W) :
    dceAugmentedLoss samples_k y_k h_k neighbors samples_z y_z h_z f ω = 0 ↔
      (∀ d ∈ samples_k, f ω (y_k d) = h_k d) ∧
        (∀ z ∈ neighbors, ∀ d ∈ samples_z z, f ω (y_z z d) = h_z z d) := by
  have hsz_nonempty : ∀ z ∈ neighbors, (samples_z z).Nonempty := fun z hz ↦
    Finset.card_pos.mp <| Nat.cast_pos.mp <|
      lt_of_lt_of_le (mul_pos ha (Nat.cast_pos.mpr hsk.card_pos)) (hvol z hz)
  rw [dceAugmentedLoss_def,
    add_eq_zero_iff_of_nonneg (empiricalMseLoss_nonneg samples_k f y_k h_k ω)
      (Finset.sum_nonneg fun z _ ↦ empiricalMseLoss_nonneg (samples_z z) f (y_z z) (h_z z) ω),
    empiricalMseLoss_eq_zero_iff hsk,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ ↦ empiricalMseLoss_nonneg (samples_z z) f (y_z z) (h_z z) ω)]
  exact and_congr_right' (forall₂_congr fun z hz ↦
    empiricalMseLoss_eq_zero_iff (hsz_nonempty z hz) f (y_z z) (h_z z) ω)

/-! ### 4. Transfer Learning Similarity Weights (`FL+Dis` and `FL+RSRP+Dis`, Section III-B) -/

/-- Distance-similarity transfer learning weight $\alpha_m'$ (`FL+Dis` strategy, Equation (12),
`\label{am'}`, Section III-B, lines 336–342):
$\alpha_m' = 1 - L_m / L$ if $L_m \le L$, and $0$ otherwise. -/
def distTransferWeight (L L_m : ℝ) : ℝ :=
  if L_m ≤ L then 1 - L_m / L else 0

/-- Definitional expansion of `distTransferWeight`. -/
lemma distTransferWeight_def (L L_m : ℝ) :
    distTransferWeight L L_m = if L_m ≤ L then 1 - L_m / L else 0 := by rfl

lemma distTransferWeight_of_le {L L_m : ℝ} (h : L_m ≤ L) :
    distTransferWeight L L_m = 1 - L_m / L := by simp [distTransferWeight_def, h]

lemma distTransferWeight_of_gt {L L_m : ℝ} (h : L < L_m) :
    distTransferWeight L L_m = 0 := by simp [distTransferWeight_def, not_le.mpr h]

@[simp, grind =]
lemma distTransferWeight_zero_dist {L : ℝ} (hL : 0 < L) :
    distTransferWeight L 0 = 1 := by simp [distTransferWeight_def, hL.le]

@[simp, grind =]
lemma distTransferWeight_self {L : ℝ} (hL : L ≠ 0) :
    distTransferWeight L L = 0 := by simp [distTransferWeight_def, div_self hL]

/-- For positive reference distance $L > 0$, $\alpha_m'$ in Equation (12) is non-negative. -/
theorem distTransferWeight_nonneg {L : ℝ} (hL : 0 < L) (L_m : ℝ) :
    0 ≤ distTransferWeight L L_m := by
  rw [distTransferWeight_def]
  split_ifs with h
  · exact sub_nonneg.mpr ((div_le_one hL).mpr h)
  · exact le_rfl

/-- For $L > 0$ and $L_m \ge 0$, the distance-similarity weight satisfies $\alpha_m' \le 1$. -/
theorem distTransferWeight_le_one {L L_m : ℝ} (hL : 0 < L) (hLm : 0 ≤ L_m) :
    distTransferWeight L L_m ≤ 1 := by
  rw [distTransferWeight_def]
  split_ifs <;> linarith [div_nonneg hLm hL.le]

/-- For $L > 0$, $\alpha_m' > 0$ if and only if $L_m < L$. -/
theorem distTransferWeight_pos_iff {L : ℝ} (hL : 0 < L) (L_m : ℝ) :
    0 < distTransferWeight L L_m ↔ L_m < L := by
  rw [distTransferWeight_def]
  split_ifs with h
  · rw [sub_pos, div_lt_one hL]
  · simp [not_lt.mpr (not_le.mp h).le]

/-- The distance-similarity transfer weight $\alpha_m'$ is antitone in $L_m$ for $L > 0$. -/
theorem distTransferWeight_antitone {L : ℝ} (hL : 0 < L) {d₁ d₂ : ℝ} (h12 : d₁ ≤ d₂) :
    distTransferWeight L d₂ ≤ distTransferWeight L d₁ := by
  rw [distTransferWeight_def, distTransferWeight_def]
  by_cases h₂ : d₂ ≤ L
  · simp only [le_trans h12 h₂, h₂, ↓reduceIte]
    linarith [div_le_div_of_nonneg_right h12 hL.le]
  · simp only [h₂, ↓reduceIte]
    split_ifs with h₁
    · exact sub_nonneg.mpr ((div_le_one hL).mpr h₁)
    · exact le_rfl

/-- Combined RSRP and distance-similarity transfer learning weight $\alpha_m''$
(`FL+RSRP+Dis` strategy, Equation (13), `\label{am''}`, Section III-B, lines 348–355):
$$\alpha_m'' = \begin{cases}
  \left(1 - \frac{|P_m - P_{\mathrm{center}}|}{2\Delta}\right) \alpha_m', &
    P_{\mathrm{center}} - \Delta < P_m < P_{\mathrm{center}} + \Delta, \\
  0, & \text{otherwise}.
\end{cases}$$ -/
def rsrpDistTransferWeight (L Δ P_center L_m P_m : ℝ) : ℝ :=
  if P_center - Δ < P_m ∧ P_m < P_center + Δ then
    (1 - |P_m - P_center| / (2 * Δ)) * distTransferWeight L L_m
  else 0

/-- Definitional expansion of `rsrpDistTransferWeight`. -/
lemma rsrpDistTransferWeight_def (L Δ P_center L_m P_m : ℝ) :
    rsrpDistTransferWeight L Δ P_center L_m P_m =
      if P_center - Δ < P_m ∧ P_m < P_center + Δ then
        (1 - |P_m - P_center| / (2 * Δ)) * distTransferWeight L L_m
      else 0 := by rfl

/-- The RSRP window condition $P_{\mathrm{center}} - \Delta < P_m < P_{\mathrm{center}} + \Delta$
in Equation (13) is equivalent to $|P_m - P_{\mathrm{center}}| < \Delta$. -/
theorem mem_rsrpWindow_iff_abs_lt (P_center Δ P_m : ℝ) :
    (P_center - Δ < P_m ∧ P_m < P_center + Δ) ↔ |P_m - P_center| < Δ := by
  rw [abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem half_lt_rsrpFactor {Δ P_center P_m : ℝ} (h : |P_m - P_center| < Δ) :
    (1 : ℝ) / 2 < 1 - |P_m - P_center| / (2 * Δ) := by
  have hΔ : 0 < Δ := lt_of_le_of_lt (abs_nonneg _) h
  have hdiv : |P_m - P_center| / (2 * Δ) < Δ / (2 * Δ) :=
    div_lt_div_of_pos_right h (by positivity)
  have hhalf : Δ / (2 * Δ) = (1 : ℝ) / 2 := by field_simp [hΔ.ne']
  linarith

private theorem rsrpFactor_le_one {Δ : ℝ} (hΔ : 0 < Δ) (P_center P_m : ℝ) :
    1 - |P_m - P_center| / (2 * Δ) ≤ 1 := by
  linarith [div_nonneg (abs_nonneg (P_m - P_center)) (show (0 : ℝ) ≤ 2 * Δ by positivity)]

/-- Non-negativity of the combined `RSRP+Dis` transfer weight $\alpha_m''$ in Equation (13) for
$L > 0$. -/
theorem rsrpDistTransferWeight_nonneg {L : ℝ} (hL : 0 < L) (Δ P_center L_m P_m : ℝ) :
    0 ≤ rsrpDistTransferWeight L Δ P_center L_m P_m := by
  rw [rsrpDistTransferWeight_def]
  split_ifs with h
  · have hfac : 0 ≤ 1 - |P_m - P_center| / (2 * Δ) := by
      linarith [half_lt_rsrpFactor ((mem_rsrpWindow_iff_abs_lt P_center Δ P_m).mp h)]
    exact mul_nonneg hfac (distTransferWeight_nonneg hL L_m)
  · exact le_rfl

/-- The combined `RSRP+Dis` transfer weight $\alpha_m''$ in Equation (13) never exceeds the
distance-only transfer weight $\alpha_m'$ in Equation (12). -/
theorem rsrpDistTransferWeight_le_distTransferWeight {L : ℝ} (hL : 0 < L)
    (Δ P_center L_m P_m : ℝ) :
    rsrpDistTransferWeight L Δ P_center L_m P_m ≤ distTransferWeight L L_m := by
  rw [rsrpDistTransferWeight_def]
  split_ifs with h
  · have hΔ : 0 < Δ :=
      lt_of_le_of_lt (abs_nonneg _) ((mem_rsrpWindow_iff_abs_lt P_center Δ P_m).mp h)
    calc
      (1 - |P_m - P_center| / (2 * Δ)) * distTransferWeight L L_m
        ≤ 1 * distTransferWeight L L_m :=
          mul_le_mul_of_nonneg_right (rsrpFactor_le_one hΔ P_center P_m)
            (distTransferWeight_nonneg hL L_m)
      _ = distTransferWeight L L_m := one_mul _
  · exact distTransferWeight_nonneg hL L_m

/-- For $L > 0$ and $L_m \ge 0$, the `RSRP+Dis` transfer weight satisfies $\alpha_m'' \le 1$. -/
theorem rsrpDistTransferWeight_le_one {L L_m : ℝ} (hL : 0 < L) (hLm : 0 ≤ L_m)
    (Δ P_center P_m : ℝ) :
    rsrpDistTransferWeight L Δ P_center L_m P_m ≤ 1 :=
  le_trans (rsrpDistTransferWeight_le_distTransferWeight hL Δ P_center L_m P_m)
    (distTransferWeight_le_one hL hLm)

/-- When UE $m$'s received power matches $P_{\mathrm{center}}$ and $\Delta > 0$,
$\alpha_m'' = \alpha_m'$. -/
@[simp, grind =]
theorem rsrpDistTransferWeight_center {L Δ : ℝ} (hΔ : 0 < Δ) (P_center L_m : ℝ) :
    rsrpDistTransferWeight L Δ P_center L_m P_center = distTransferWeight L L_m := by
  rw [rsrpDistTransferWeight_def]
  have hwin : P_center - Δ < P_center ∧ P_center < P_center + Δ := ⟨by linarith, by linarith⟩
  simp [hwin]

/-- Symmetry of the `RSRP+Dis` transfer weight $\alpha_m''$ with respect to power deviations
$\pm \delta$ around $P_{\mathrm{center}}$. -/
theorem rsrpDistTransferWeight_symm (L Δ P_center L_m δ : ℝ) :
    rsrpDistTransferWeight L Δ P_center L_m (P_center + δ) =
      rsrpDistTransferWeight L Δ P_center L_m (P_center - δ) := by
  rw [rsrpDistTransferWeight_def, rsrpDistTransferWeight_def]
  split_ifs with h1 h2 h3
  · congr 2
    rw [add_sub_cancel_left, sub_sub_cancel_left, abs_neg]
  · exact absurd ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩ h2
  · exact absurd ⟨by linarith [h3.1, h3.2], by linarith [h3.1, h3.2]⟩ h1
  · rfl

/-- Characterization of strict positivity of $\alpha_m''$: for $L > 0$, $\alpha_m'' > 0$ if and
only if $|P_m - P_{\mathrm{center}}| < \Delta$ and $L_m < L$. -/
theorem rsrpDistTransferWeight_pos_iff {L : ℝ} (hL : 0 < L) (Δ P_center L_m P_m : ℝ) :
    0 < rsrpDistTransferWeight L Δ P_center L_m P_m ↔
      |P_m - P_center| < Δ ∧ L_m < L := by
  rw [rsrpDistTransferWeight_def, ← mem_rsrpWindow_iff_abs_lt]
  split_ifs with h
  · have hfac_pos : 0 < 1 - |P_m - P_center| / (2 * Δ) :=
      lt_trans (by norm_num) (half_lt_rsrpFactor ((mem_rsrpWindow_iff_abs_lt P_center Δ P_m).mp h))
    rw [mul_pos_iff_of_pos_left hfac_pos, distTransferWeight_pos_iff hL]
    exact ⟨fun hLm ↦ ⟨h, hLm⟩, fun ⟨_, hLm⟩ ↦ hLm⟩
  · simp [h]

/-- Aggregated global gradient under `FL+Dis`, substituting $\alpha_m'$ from Equation (12) into
Equation (9) (Section III-B, line 342). -/
def flDisGlobalGradient {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (L : ℝ) (dist_m : ι → ℝ) (g : ι → W) : W :=
  flGlobalGradient active (fun m ↦ distTransferWeight L (dist_m m)) g

/-- Definitional expansion of `flDisGlobalGradient`. -/
lemma flDisGlobalGradient_def {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (L : ℝ) (dist_m : ι → ℝ) (g : ι → W) :
    flDisGlobalGradient active L dist_m g =
      flGlobalGradient active (fun m ↦ distTransferWeight L (dist_m m)) g := by rfl

/-- Aggregated global gradient under `FL+RSRP+Dis`, substituting $\alpha_m''$ from Equation (13)
into Equation (9) (Section III-B, line 355). -/
def flRsrpDisGlobalGradient {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (L Δ P_center : ℝ) (dist_m power_m : ι → ℝ) (g : ι → W) : W :=
  flGlobalGradient active
    (fun m ↦ rsrpDistTransferWeight L Δ P_center (dist_m m) (power_m m)) g

/-- Definitional expansion of `flRsrpDisGlobalGradient`. -/
lemma flRsrpDisGlobalGradient_def {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (L Δ P_center : ℝ) (dist_m power_m : ι → ℝ) (g : ι → W) :
    flRsrpDisGlobalGradient active L Δ P_center dist_m power_m g =
      flGlobalGradient active
        (fun m ↦ rsrpDistTransferWeight L Δ P_center (dist_m m) (power_m m)) g := by rfl

/-- If every active UE's received power matches $P_{\mathrm{center}}$ (with $\Delta > 0$), then
the `FL+RSRP+Dis` aggregated gradient coincides with `FL+Dis`. -/
@[simp, grind =]
theorem flRsrpDisGlobalGradient_const_center {ι W : Type*} [AddCommMonoid W] [Module ℝ W]
    (active : Finset ι) (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (P_center : ℝ)
    (dist_m : ι → ℝ) (g : ι → W) :
    flRsrpDisGlobalGradient active L Δ P_center dist_m (fun _ ↦ P_center) g =
      flDisGlobalGradient active L dist_m g := by
  simp [flRsrpDisGlobalGradient_def, flDisGlobalGradient_def, hΔ]

end Papers.arxiv_2502_05538

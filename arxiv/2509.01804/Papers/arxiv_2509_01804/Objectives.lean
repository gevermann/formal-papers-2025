module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Lan, Xin Cai, Jun Cheng, Shan Tan,
   "Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition",
   arXiv:2509.01804 (v1), https://arxiv.org/abs/2509.01804v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2509_01804.Rebalancing

/-!
# BIB and MBIB Training Objectives, Self-Distillation Loss, and Multi-BIB Architectures

Formalizes the loss functions and network architectures introduced in Sections 3.2, 3.3, and 5
of Yifan Lan, Xin Cai, Jun Cheng, and Shan Tan,
*Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition*
(`arXiv:2509.01804v1`):

* Balanced Softmax Cross-Entropy Loss (`BSCLoss`, Equations (23)–(24)) with optional
  inverse-frequency class re-balancing weights (Equation (20)).
* Temperature-scaled Variational Self-Distillation Loss (`VSDLoss`, Equation (8)) with
  class-dependent temperatures $T_i = (n_{\max} / n_i)^\gamma$, entropy/cross-entropy
  decomposition, Gibbs non-negativity, and zero-loss characterization.
* Balanced Information Bottleneck objective (`BIB`, Equation (25)) and ensemble classifier
  prediction $(f(v; \theta) + g(z; \theta)) / 2$ (Figure 1, Section 4.2).
* Mixture of Balanced Information Bottlenecks objective (`MBIB`, Equations (26)–(27)),
  degeneration to `BIB` when $a = 0$ and $b = 0$, expanded multi-branch decomposition
  (Figure 2), and alternative multi-BIB topologies `SE-MBIB` and `ALL-MBIB` (Section 5,
  Figure 8).

## Main declarations

* `Papers.arxiv_2509_01804.bscLoss`,
  `Papers.arxiv_2509_01804.weightedBscLoss`,
  `Papers.arxiv_2509_01804.bscLoss_nonneg`,
  `Papers.arxiv_2509_01804.weightedBscLoss_zero_exponent`,
  `Papers.arxiv_2509_01804.bscLoss_eq_neg_log_softmax_add_log`: balanced softmax cross-entropy
  loss and logit-adjusted cross-entropy equivalence.
* `Papers.arxiv_2509_01804.distillationTemperature`,
  `Papers.arxiv_2509_01804.vsdLoss`,
  `Papers.arxiv_2509_01804.vsdLoss_eq_neg_entropy_sub_crossEntropy`,
  `Papers.arxiv_2509_01804.vsdLoss_nonneg`,
  `Papers.arxiv_2509_01804.vsdLoss_self`: temperature-scaled variational self-distillation
  loss and Gibbs' inequality.
* `Papers.arxiv_2509_01804.bibLoss`,
  `Papers.arxiv_2509_01804.bibEnsembleLogits`,
  `Papers.arxiv_2509_01804.mbibLoss`,
  `Papers.arxiv_2509_01804.mbibLoss_zero_weights`,
  `Papers.arxiv_2509_01804.mbibLoss_expanded`,
  `Papers.arxiv_2509_01804.seMbibLoss`,
  `Papers.arxiv_2509_01804.allMbibLoss`,
  `Papers.arxiv_2509_01804.allMbibLoss_add_bibLoss_eq`: BIB, MBIB, and alternative multi-BIB
  objectives.

## Source correspondence

* Section 3.2 (`\label{eq23}`, Equations (8),
  (23)–(25), and Figure 1 `\label{fig1}` in `main.tex`,
  lines 173–247): `bscLoss`, `weightedBscLoss`, `distillationTemperature`, `vsdLoss`,
  `vsdLoss_eq_neg_entropy_sub_crossEntropy`, `vsdLoss_nonneg`, `bibLoss`, `bibEnsembleLogits`.
* Section 3.3 (`\label{eq26}`, Equations (26)–(27), and Figure 2 `\label{fig2}`
  in `main.tex`, lines 278–298): `mbibLoss`,
  `mbibLoss_zero_weights`, `mbibLoss_expanded`.
* Section 5 (`\label{section_discussion}` and Figure 8 `\label{fig8}` in
  `main.tex`, lines 624–635): `seMbibLoss`, `allMbibLoss`,
  `allMbibLoss_add_bibLoss_eq`.
* Appendix H & Appendix J (`main.tex`, lines 854 and 922–974):
  `weightedBscLoss_zero_exponent`, `distillationTemperature_zero`,
  `bscLoss_eq_neg_log_softmax_add_log`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2509_01804

section BSCLoss

variable {ι : Type*} [Fintype ι]

/-- Balanced Softmax Cross-Entropy Loss $-\log q_s(y \mid v)$, where
$q_s(\cdot \mid v) = \mathrm{balancedSoftmax}(n, f)$ is the balanced softmax posterior for
class sample counts $n$ and logits $f$. -/
@[expose] noncomputable def bscLoss (n : ι → ℝ) (f : ι → ℝ) (y : ι) : ℝ :=
  -Real.log (balancedSoftmax n f y)

/-- Definitional unfolding of `bscLoss`. -/
lemma bscLoss_def (n : ι → ℝ) (f : ι → ℝ) (y : ι) :
    bscLoss n f y = -Real.log (balancedSoftmax n f y) :=
  rfl

/-- Class-weighted Balanced Softmax Cross-Entropy Loss $w_y \cdot (-\log q_s(y \mid v))$, where
$w = \mathrm{rebalanceWeight}(d, m)$. -/
@[expose] noncomputable def weightedBscLoss (n d : ι → ℝ) (m : ℝ) (f : ι → ℝ) (y : ι) : ℝ :=
  rebalanceWeight d m y * bscLoss n f y

/-- Definitional unfolding of `weightedBscLoss`. -/
lemma weightedBscLoss_def (n d : ι → ℝ) (m : ℝ) (f : ι → ℝ) (y : ι) :
    weightedBscLoss n d m f y = rebalanceWeight d m y * bscLoss n f y :=
  rfl

/-- When all class counts are strictly positive, `bscLoss` is non-negative because
$0 < q_s(y \mid v) \le 1$. -/
theorem bscLoss_nonneg [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) (f : ι → ℝ) (y : ι) :
    0 ≤ bscLoss n f y := by
  have hpos : 0 < balancedSoftmax n f y := balancedSoftmax_pos hn f y
  have hle : balancedSoftmax n f y ≤ 1 := by
    have hsum := sum_balancedSoftmax hn f
    have hle_sum : balancedSoftmax n f y ≤ ∑ i : ι, balancedSoftmax n f i :=
      Finset.single_le_sum (fun i _ ↦ (balancedSoftmax_pos hn f i).le) (Finset.mem_univ y)
    linarith
  rw [bscLoss_def, neg_nonneg]
  exact Real.log_nonpos hpos.le hle

/-- When class counts and frequencies are strictly positive, `weightedBscLoss` is non-negative.
-/
theorem weightedBscLoss_nonneg [Nonempty ι] {n d : ι → ℝ} (hn : ∀ j, 0 < n j) (hd : ∀ j, 0 < d j)
    (m : ℝ) (f : ι → ℝ) (y : ι) :
    0 ≤ weightedBscLoss n d m f y :=
  mul_nonneg (rebalanceWeight_pos hd m y).le (bscLoss_nonneg hn f y)

/-- When the weighting exponent $m = 0$, `weightedBscLoss` reduces to unweighted `bscLoss`. -/
@[simp]
theorem weightedBscLoss_zero_exponent [Nonempty ι] (n d : ι → ℝ) (f : ι → ℝ) (y : ι) :
    weightedBscLoss n d 0 f y = bscLoss n f y := by
  rw [weightedBscLoss_def, rebalanceWeight_zero, one_mul]

/-- Logit-adjusted cross-entropy formula: `bscLoss n f y` equals the cross-entropy
$-\log \mathrm{softmax}(f + \log n)_y$ of the log-frequency adjusted logits. -/
theorem bscLoss_eq_neg_log_softmax_add_log {n : ι → ℝ} (hn : ∀ j, 0 < n j)
    (f : ι → ℝ) (y : ι) :
    bscLoss n f y = -Real.log (Finset.univ.softmax (fun j ↦ f j + Real.log (n j)) y) := by
  rw [bscLoss_def, balancedSoftmax_eq_softmax_add_log hn]

end BSCLoss

section VSDLoss

variable {ι : Type*} [Fintype ι]

/-- Class-dependent self-distillation temperature $T_i = (n_{\max} / n_i)^\gamma$, where
$n_{\max} = \max_{j} n_j$ and $\gamma \in \mathbb{R}$. -/
@[expose] noncomputable def distillationTemperature [Nonempty ι] (n : ι → ℝ) (γ : ℝ) (i : ι) :
    ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty n / n i) ^ γ

/-- Definitional unfolding of `distillationTemperature`. -/
lemma distillationTemperature_def [Nonempty ι] (n : ι → ℝ) (γ : ℝ) (i : ι) :
    distillationTemperature n γ i = (Finset.univ.sup' Finset.univ_nonempty n / n i) ^ γ :=
  rfl

/-- When all class counts are strictly positive, `distillationTemperature` is strictly positive.
-/
theorem distillationTemperature_pos [Nonempty ι] {n : ι → ℝ} (hn : ∀ j, 0 < n j) (γ : ℝ) (i : ι) :
    0 < distillationTemperature n γ i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmax : 0 < Finset.univ.sup' Finset.univ_nonempty n :=
    lt_of_lt_of_le (hn i₀) (Finset.le_sup' n (Finset.mem_univ i₀))
  rw [distillationTemperature_def]
  exact Real.rpow_pos_of_pos (div_pos hmax (hn i)) γ

/-- When $\gamma = 0$, every class has unit temperature $T_i = 1$. -/
@[simp]
theorem distillationTemperature_zero [Nonempty ι] (n : ι → ℝ) (i : ι) :
    distillationTemperature n 0 i = 1 := by
  rw [distillationTemperature_def, Real.rpow_zero]

/-- Temperature-scaled softmax distribution $q_T(y_i \mid v) = \mathrm{softmax}(f / T)_i$. -/
@[expose] noncomputable def tempSoftmax (f T : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.softmax (fun j ↦ f j / T j) i

/-- Definitional unfolding of `tempSoftmax`. -/
lemma tempSoftmax_def (f T : ι → ℝ) (i : ι) :
    tempSoftmax f T i = Finset.univ.softmax (fun j ↦ f j / T j) i :=
  rfl

/-- Variational Self-Distillation Loss (`VSDLoss`)
$D_{\mathrm{KL}}(q_T(\cdot \mid v) \,\|\, q_T(\cdot \mid z)) =
\sum_{i=1}^K q_T(y_i \mid v) \log \frac{q_T(y_i \mid v)}{q_T(y_i \mid z)}$. -/
@[expose] noncomputable def vsdLoss (f g T : ι → ℝ) : ℝ :=
  discreteKLDiv (tempSoftmax f T) (tempSoftmax g T)

/-- Definitional unfolding of `vsdLoss`. -/
lemma vsdLoss_def (f g T : ι → ℝ) :
    vsdLoss f g T = discreteKLDiv (tempSoftmax f T) (tempSoftmax g T) :=
  rfl

/-- Entropy and cross-entropy expansion of `VSDLoss`:
$D_{\mathrm{KL}}(q_T(\cdot \mid v) \,\|\, q_T(\cdot \mid z)) =
-H(q_T(\cdot \mid v)) - \sum_{i=1}^K q_T(y_i \mid v) \log q_T(y_i \mid z)$. -/
theorem vsdLoss_eq_neg_entropy_sub_crossEntropy [Nonempty ι] (f g T : ι → ℝ) :
    vsdLoss f g T =
      -(∑ i : ι, Real.negMulLog (tempSoftmax f T i)) -
        ∑ i : ι, tempSoftmax f T i * Real.log (tempSoftmax g T i) := by
  rw [vsdLoss_def, discreteKLDiv_eq_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : 0 < tempSoftmax f T i := Finset.softmax_pos Finset.univ_nonempty _ i
  have hq : 0 < tempSoftmax g T i := Finset.softmax_pos Finset.univ_nonempty _ i
  rw [Real.log_div hp.ne' hq.ne', Real.negMulLog]
  ring

/-- Gibbs non-negativity of `VSDLoss`: for any logits $f, g$ and temperatures $T$,
$0 \le \mathrm{VSDLoss}(f, g, T)$. -/
theorem vsdLoss_nonneg [Nonempty ι] (f g T : ι → ℝ) : 0 ≤ vsdLoss f g T := by
  rw [vsdLoss_def]
  have hp := Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (fun j ↦ f j / T j)
  have hq := Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (fun j ↦ g j / T j)
  exact discreteKLDiv_nonneg (fun i ↦ hp.1 i (Finset.mem_univ i))
    (fun i ↦ hq.1 i (Finset.mem_univ i)) hp.2 hq.2
    (fun i hqi ↦ absurd hqi (Finset.softmax_pos Finset.univ_nonempty _ i).ne')

/-- When the teacher logits $f$ and student logits $g$ coincide, `VSDLoss` vanishes identically.
-/
@[simp]
theorem vsdLoss_self (f T : ι → ℝ) : vsdLoss f f T = 0 := by
  rw [vsdLoss_def, discreteKLDiv_self]

/-- Adding a constant shift $c \cdot T_i$ to all student logits leaves `VSDLoss` invariant. -/
theorem vsdLoss_add_const_mul_temp {T : ι → ℝ} (hT : ∀ j, T j ≠ 0) (f g : ι → ℝ) (c : ℝ) :
    vsdLoss f (fun j ↦ g j + c * T j) T = vsdLoss f g T := by
  rw [vsdLoss_def, vsdLoss_def]
  congr 1
  ext i
  rw [tempSoftmax_def, tempSoftmax_def]
  have hdiv : (fun j ↦ (g j + c * T j) / T j) = fun j ↦ g j / T j + c := by
    ext j
    field_simp [hT j]
  rw [hdiv, Finset.softmax_add_const]

end VSDLoss

section EnsembleLogits

variable {ι : Type*}

/-- Test-time ensemble prediction logits $\frac{1}{2}(f_v + g_z)$ combining the observation and
bottleneck classifier heads. -/
@[expose] noncomputable def bibEnsembleLogits (f_v g_z : ι → ℝ) (i : ι) : ℝ :=
  (f_v i + g_z i) / 2

/-- Definitional unfolding of `bibEnsembleLogits`. -/
lemma bibEnsembleLogits_def (f_v g_z : ι → ℝ) (i : ι) :
    bibEnsembleLogits f_v g_z i = (f_v i + g_z i) / 2 :=
  rfl

end EnsembleLogits

section BIBAndMBIB

variable {ι : Type*} [Fintype ι]

/-- Balanced Information Bottleneck (`BIB`) loss combining balanced softmax cross-entropy
losses on observation logits $f_v$ and bottleneck logits $g_z$ with $\beta$-weighted
variational self-distillation loss. -/
@[expose] noncomputable def bibLoss (n d : ι → ℝ) (m β : ℝ) (T f_v g_z : ι → ℝ) (y : ι) : ℝ :=
  weightedBscLoss n d m f_v y + weightedBscLoss n d m g_z y + β * vsdLoss f_v g_z T

/-- Definitional unfolding of `bibLoss`. -/
lemma bibLoss_def (n d : ι → ℝ) (m β : ℝ) (T f_v g_z : ι → ℝ) (y : ι) :
    bibLoss n d m β T f_v g_z y =
      weightedBscLoss n d m f_v y + weightedBscLoss n d m g_z y + β * vsdLoss f_v g_z T :=
  rfl

/-- When class counts and frequencies are positive and $\beta \ge 0$, `bibLoss` is non-negative.
-/
theorem bibLoss_nonneg [Nonempty ι] {n d : ι → ℝ} (hn : ∀ j, 0 < n j) (hd : ∀ j, 0 < d j)
    (m : ℝ) {β : ℝ} (hβ : 0 ≤ β) (T f_v g_z : ι → ℝ) (y : ι) :
    0 ≤ bibLoss n d m β T f_v g_z y := by
  rw [bibLoss_def]
  exact add_nonneg (add_nonneg (weightedBscLoss_nonneg hn hd m f_v y)
    (weightedBscLoss_nonneg hn hd m g_z y)) (mul_nonneg hβ (vsdLoss_nonneg f_v g_z T))

/-- Mixture of Balanced Information Bottlenecks (`MBIB`) loss
$a \cdot \mathrm{Loss}_{\mathrm{BIB}}(v_1, z) + b \cdot \mathrm{Loss}_{\mathrm{BIB}}(v_2, z) +
\mathrm{Loss}_{\mathrm{BIB}}(v_3, z)$. -/
@[expose] noncomputable def mbibLoss (n d : ι → ℝ) (m β a b : ℝ) (T f₁ f₂ f₃ g_z : ι → ℝ)
    (y : ι) : ℝ :=
  a * bibLoss n d m β T f₁ g_z y + b * bibLoss n d m β T f₂ g_z y +
    bibLoss n d m β T f₃ g_z y

/-- Definitional unfolding of `mbibLoss`. -/
lemma mbibLoss_def (n d : ι → ℝ) (m β a b : ℝ) (T f₁ f₂ f₃ g_z : ι → ℝ) (y : ι) :
    mbibLoss n d m β a b T f₁ f₂ f₃ g_z y =
      a * bibLoss n d m β T f₁ g_z y + b * bibLoss n d m β T f₂ g_z y +
        bibLoss n d m β T f₃ g_z y :=
  rfl

/-- Degeneration of `MBIB` to `BIB`: when $a = 0$ and $b = 0$, `mbibLoss` reduces identically to
`bibLoss n d m β T f₃ g_z y`. -/
@[simp]
theorem mbibLoss_zero_weights (n d : ι → ℝ) (m β : ℝ) (T f₁ f₂ f₃ g_z : ι → ℝ) (y : ι) :
    mbibLoss n d m β 0 0 T f₁ f₂ f₃ g_z y = bibLoss n d m β T f₃ g_z y := by
  rw [mbibLoss_def]
  ring

/-- Expanded multi-branch decomposition of `MBIB` into weighted branch cross-entropy losses on
$v_1, v_2, v_3$, shared bottleneck cross-entropy loss $(a + b + 1)\,\mathrm{BSCLoss}(z)$, and
the three self-distillation losses between $(v_1, z)$, $(v_2, z)$, and $(v_3, z)$. -/
theorem mbibLoss_expanded (n d : ι → ℝ) (m β a b : ℝ) (T f₁ f₂ f₃ g_z : ι → ℝ) (y : ι) :
    mbibLoss n d m β a b T f₁ f₂ f₃ g_z y =
      a * weightedBscLoss n d m f₁ y + b * weightedBscLoss n d m f₂ y +
      weightedBscLoss n d m f₃ y + (a + b + 1) * weightedBscLoss n d m g_z y +
      β * (a * vsdLoss f₁ g_z T + b * vsdLoss f₂ g_z T + vsdLoss f₃ g_z T) := by
  rw [mbibLoss_def, bibLoss_def, bibLoss_def, bibLoss_def]
  ring

/-- When class counts and frequencies are positive and $a, b, \beta \ge 0$, `mbibLoss` is
non-negative. -/
theorem mbibLoss_nonneg [Nonempty ι] {n d : ι → ℝ} (hn : ∀ j, 0 < n j) (hd : ∀ j, 0 < d j)
    (m : ℝ) {β a b : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (T f₁ f₂ f₃ g_z : ι → ℝ) (y : ι) :
    0 ≤ mbibLoss n d m β a b T f₁ f₂ f₃ g_z y := by
  rw [mbibLoss_def]
  exact add_nonneg (add_nonneg (mul_nonneg ha (bibLoss_nonneg hn hd m hβ T f₁ g_z y))
    (mul_nonneg hb (bibLoss_nonneg hn hd m hβ T f₂ g_z y)))
    (bibLoss_nonneg hn hd m hβ T f₃ g_z y)

/-- Sequential multi-BIB objective (`SE-MBIB`) summing pairwise BIB objectives along the
chain $(v_1, v_2)$, $(v_2, v_3)$, and $(v_3, z)$. -/
@[expose] noncomputable def seMbibLoss (n d : ι → ℝ) (m β : ℝ) (T f₁ f₂ f₃ g_z : ι → ℝ)
    (y : ι) : ℝ :=
  bibLoss n d m β T f₁ f₂ y + bibLoss n d m β T f₂ f₃ y + bibLoss n d m β T f₃ g_z y

/-- All-pairs multi-BIB objective (`ALL-MBIB`) summing BIB objectives across all six ordered
feature pairs among $(v_1, v_2, v_3, z)$. -/
@[expose] noncomputable def allMbibLoss (n d : ι → ℝ) (m β : ℝ) (T f₁ f₂ f₃ g_z : ι → ℝ)
    (y : ι) : ℝ :=
  bibLoss n d m β T f₁ f₂ y + bibLoss n d m β T f₂ f₃ y + bibLoss n d m β T f₃ g_z y +
  bibLoss n d m β T f₁ f₃ y + bibLoss n d m β T f₁ g_z y + bibLoss n d m β T f₂ g_z y

/-- Relation between `ALL-MBIB` (all 6 ordered pairs), `SE-MBIB` (3 sequential pairs),
unit-weight `MBIB` ($a = b = 1$, 3 pairs to $z$), and the skip-connection pair $(v_1, v_3)$. -/
theorem allMbibLoss_add_bibLoss_eq (n d : ι → ℝ) (m β : ℝ)
    (T f₁ f₂ f₃ g_z : ι → ℝ) (y : ι) :
    allMbibLoss n d m β T f₁ f₂ f₃ g_z y + bibLoss n d m β T f₃ g_z y =
      seMbibLoss n d m β T f₁ f₂ f₃ g_z y + mbibLoss n d m β 1 1 T f₁ f₂ f₃ g_z y +
      bibLoss n d m β T f₁ f₃ y := by
  rw [allMbibLoss, seMbibLoss, mbibLoss_def]
  ring

end BIBAndMBIB

end Papers.arxiv_2509_01804

end

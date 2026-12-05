module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2505_07244.Discretization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth Delay Families and Three-Delay Discretization

Formalization of the second half of Section 2.1 (*Choice of the Delay Functions* and the explicit
three-delay discretization example) of Christian Kuehn and Sara-Viola Kuntz, *The Influence of the
Memory Capacity of Neural DDEs on the Universal Approximation Property*, `arXiv:2505.07244v2`,
proved under standard Lean axioms.

We formalize the $C^\infty$ bump transition $\gamma_{r_1, r_2} \in C^\infty(\mathbb{R}, [0, 1])$,
the three smooth delay families $\tau_{j, A}$, $\tau_{j, B}$, and $\tau_{j, C}$ together with their
$C^\infty$ regularity, range bounds in $[0, R \delta]$, piecewise evaluations, and grid-alignment
(`IsGridAlignedDelay`) and non-negative grid-lag (`HasNonnegGridLags`) properties, as well as the
explicit five-regime `DenseResNet` layer expansion for the three-delay system
$(\tau_{1, A}, \tau_{2, B}, \tau_{1, C})$ with maximal delay $\tau = 3 \delta$ across
$l = 0, 1, 2, 3$ and $l \ge 4$.

## Main declarations

- `Papers.arxiv_2505_07244.smoothBumpTransition`: $C^\infty$ transition function
  $\gamma_{r_1, r_2} : \mathbb{R} \to [0, 1]$ vanishing on $(-\infty, r_1]$, equal to $1$ on
  $[r_2, \infty)$, and strictly in $(0, 1)$ on $(r_1, r_2)$.
- `Papers.arxiv_2505_07244.delayA`, `Papers.arxiv_2505_07244.delayB`,
  `Papers.arxiv_2505_07244.delayC1`, `Papers.arxiv_2505_07244.delayC2`,
  `Papers.arxiv_2505_07244.delayC`: the three $C^\infty$ delay families $\tau_{j, A}$,
  $\tau_{j, B}$, and $\tau_{j, C}$ with their smoothness (`contDiff_delayA`, `contDiff_delayB`,
  `contDiff_delayC`), range bounds in $[0, R \delta]$, piecewise simplifications, and
  `isGridAlignedDelay_delayA`, `isGridAlignedDelay_delayB`, `hasNonnegGridLags_delayB`,
  `isGridAlignedDelay_delayC`, `hasNonnegGridLags_delayC`.
- `Papers.arxiv_2505_07244.example23Delays`,
  `Papers.arxiv_2505_07244.isGridAlignedDelay_example23Delays`,
  `Papers.arxiv_2505_07244.not_hasNonnegGridLags_example23Delays`,
  `Papers.arxiv_2505_07244.denseResNetLayer_example23_eq_eulerDDESeq`: three-delay tuple
  $(\tau_{1, A}, \tau_{2, B}, \tau_{1, C})$ with maximal delay $\tau = 3 \delta$ and its exact
  trajectory equivalence under constant initial data.
- `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_zero`,
  `Papers.arxiv_2505_07244.eulerDDESeq_example23_zero`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_one`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_two`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_three`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_of_four_le`,
  `Papers.arxiv_2505_07244.denseResNetLayer_example23_succ_of_four_le`: explicit `DenseResNet`
  layer reduction across all five regimes $l = 0, 1, 2, 3$ and $l \ge 4$.

## Source correspondence

- Section 2.1 (*Choice of the Delay Functions*):
  `Papers.arxiv_2505_07244.smoothBumpTransition`, `Papers.arxiv_2505_07244.delayA`,
  `Papers.arxiv_2505_07244.delayB`, `Papers.arxiv_2505_07244.delayC`,
  `Papers.arxiv_2505_07244.contDiff_delayA`, `Papers.arxiv_2505_07244.contDiff_delayB`,
  `Papers.arxiv_2505_07244.contDiff_delayC`,
  `Papers.arxiv_2505_07244.isGridAlignedDelay_delayA`,
  `Papers.arxiv_2505_07244.isGridAlignedDelay_delayB`,
  `Papers.arxiv_2505_07244.hasNonnegGridLags_delayB`,
  `Papers.arxiv_2505_07244.isGridAlignedDelay_delayC`,
  `Papers.arxiv_2505_07244.hasNonnegGridLags_delayC`.
- `\label{ex:discretization}`: `Papers.arxiv_2505_07244.example23Delays`,
  `Papers.arxiv_2505_07244.isGridAlignedDelay_example23Delays`,
  `Papers.arxiv_2505_07244.not_hasNonnegGridLags_example23Delays`,
  `Papers.arxiv_2505_07244.denseResNetLayer_example23_eq_eulerDDESeq`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_zero`,
  `Papers.arxiv_2505_07244.eulerDDESeq_example23_zero`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_one`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_two`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_three`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField_example23_of_four_le`,
  `Papers.arxiv_2505_07244.denseResNetLayer_example23_succ_of_four_le`.
-/

public section

namespace Papers.arxiv_2505_07244

open scoped ContDiff Topology

/-! ### 1. Smooth Transition Bump $\gamma_{r_1, r_2}$ and Smooth Delay Families
$\tau_{j, A}, \tau_{j, B}, \tau_{j, C}$ -/

section SmoothDelays

/-- Smooth transition function $\gamma_{r_1, r_2} : \mathbb{R} \to \mathbb{R}$ defined by
rescaling `Real.smoothTransition` to $[r_1, r_2]$: for $r_1 < r_2$, $\gamma_{r_1, r_2}$ vanishes on
$(-\infty, r_1]$, equals $1$ on $[r_2, \infty)$, and takes values strictly in $(0, 1)$ on
$(r_1, r_2)$. -/
noncomputable def smoothBumpTransition (r₁ r₂ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - r₁) / (r₂ - r₁))

theorem smoothBumpTransition_def (r₁ r₂ t : ℝ) :
    smoothBumpTransition r₁ r₂ t = Real.smoothTransition ((t - r₁) / (r₂ - r₁)) := by rfl

/-- Smoothness of $\gamma_{r_1, r_2}$: $\gamma_{r_1, r_2} \in C^n(\mathbb{R}, \mathbb{R})$ for
every $n \in \mathbb{N}_\infty$, and in particular $\gamma_{r_1, r_2} \in C^\infty(\mathbb{R},
\mathbb{R})$. -/
@[fun_prop]
theorem contDiff_smoothBumpTransition {n : ℕ∞} (r₁ r₂ : ℝ) :
    ContDiff ℝ n (smoothBumpTransition r₁ r₂) := by
  unfold smoothBumpTransition
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (r₂ - r₁))

theorem contDiff_top_smoothBumpTransition (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (smoothBumpTransition r₁ r₂) := contDiff_smoothBumpTransition (n := ⊤) r₁ r₂

theorem smoothBumpTransition_nonneg (r₁ r₂ t : ℝ) : 0 ≤ smoothBumpTransition r₁ r₂ t :=
  Real.smoothTransition.nonneg _

theorem smoothBumpTransition_le_one (r₁ r₂ t : ℝ) : smoothBumpTransition r₁ r₂ t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothBumpTransition_mem_Icc (r₁ r₂ t : ℝ) :
    smoothBumpTransition r₁ r₂ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothBumpTransition_nonneg r₁ r₂ t, smoothBumpTransition_le_one r₁ r₂ t⟩

/-- For $r_1 < r_2$ and $t \le r_1$ (in particular $t \in [0, r_1]$), $\gamma_{r_1, r_2}(t) = 0$.
-/
theorem smoothBumpTransition_of_le_left {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : t ≤ r₁) :
    smoothBumpTransition r₁ r₂ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- For $r_1 < r_2$ and $r_2 \le t$ (in particular $t \in [r_2, T]$ or $t \in [r_2, 1]$),
$\gamma_{r_1, r_2}(t) = 1$. -/
theorem smoothBumpTransition_of_right_le {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : r₂ ≤ t) :
    smoothBumpTransition r₁ r₂ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

/-- On the open transition interval $(r_1, r_2)$, $0 < \gamma_{r_1, r_2}(t) < 1$. -/
theorem smoothBumpTransition_mem_Ioo {r₁ r₂ t : ℝ} (ht : t ∈ Set.Ioo r₁ r₂) :
    smoothBumpTransition r₁ r₂ t ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases ht with ⟨ht₁, ht₂⟩
  have hsub : 0 < r₂ - r₁ := by linarith
  refine ⟨Real.smoothTransition.pos_of_pos (div_pos (by linarith) hsub),
    Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hsub).mpr (by linarith))⟩

/-! #### First Smooth Delay Family $\tau_{j, A}$ -/

/-- Constant smooth delay function $\tau_{j, A}(t) = j \delta$ corresponding to a fixed inter-layer
skip distance $j \in \{1, \dots, R\}$. -/
def delayA (δ : ℝ) (j : ℕ) : ℝ → ℝ := fun _ ↦ (j : ℝ) * δ

theorem delayA_def (δ : ℝ) (j : ℕ) : delayA δ j = fun _ ↦ (j : ℝ) * δ := by rfl

@[simp, grind =]
theorem delayA_apply (δ : ℝ) (j : ℕ) (t : ℝ) : delayA δ j t = (j : ℝ) * δ := by rfl

/-- $\tau_{j, A} \in C^\infty(\mathbb{R}, \mathbb{R})$. -/
@[fun_prop]
theorem contDiff_delayA {n : ℕ∞} (δ : ℝ) (j : ℕ) : ContDiff ℝ n (delayA δ j) := contDiff_const

theorem contDiff_top_delayA (δ : ℝ) (j : ℕ) : ContDiff ℝ ∞ (delayA δ j) := contDiff_const

/-- For $\delta \ge 0$ and $j \le R$, $0 \le \tau_{j, A}(t) \le R \delta$. -/
theorem delayA_mem_Icc {δ : ℝ} {j R : ℕ} (hδ : 0 ≤ δ) (hj : j ≤ R) (t : ℝ) :
    delayA δ j t ∈ Set.Icc (0 : ℝ) ((R : ℝ) * δ) :=
  ⟨mul_nonneg (Nat.cast_nonneg j) hδ, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hδ⟩

/-- Single-delay grid alignment for $\tau_{j, A}$ when $j \le R$: at $t_l = l \delta$,
$l \delta - \tau_{j, A}(l \delta) = (l - j) \delta$ with $-R \le l - j \le l$. -/
theorem delayA_grid_witness {R : ℕ} (δ : ℝ) {j : ℕ} (hj : j ≤ R) (l : ℕ) :
    (-(R : ℤ) ≤ (l : ℤ) - (j : ℤ) ∧ (l : ℤ) - (j : ℤ) ≤ (l : ℤ)) ∧
      (l : ℝ) * δ - delayA δ j ((l : ℝ) * δ) = (((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * δ := by
  refine ⟨⟨by omega, by omega⟩, ?_⟩; simp only [delayA_apply, Int.cast_sub, Int.cast_natCast]; ring

/-- The constant-delay family $(\tau_{j, A})_{j=1}^R$ satisfies `IsGridAlignedDelay`. -/
theorem isGridAlignedDelay_delayA (R L : ℕ) (δ : ℝ) :
    IsGridAlignedDelay R L δ (fun j : Fin R ↦ delayA δ ((j : ℕ) + 1)) :=
  isGridAlignedDelay_of_forall fun j l ↦
    ⟨(l : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ), delayA_grid_witness δ (Nat.succ_le_of_lt j.isLt) (l : ℕ)⟩

/-! #### Second Smooth Delay Family $\tau_{j, B}$ -/

/-- Smooth cutoff delay function $\tau_{j, B}(t) = \gamma_{(j-1)\delta, j\delta}(t) \cdot j\delta$
for $j \in \{1, \dots, R\}$, vanishing on $[0, (j - 1)\delta]$ and equal to $j\delta$ on
$[j\delta, \infty)$. -/
noncomputable def delayB (δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  smoothBumpTransition (((j : ℝ) - 1) * δ) ((j : ℝ) * δ) t * ((j : ℝ) * δ)

theorem delayB_def (δ : ℝ) (j : ℕ) (t : ℝ) :
    delayB δ j t = smoothBumpTransition (((j : ℝ) - 1) * δ) ((j : ℝ) * δ) t * ((j : ℝ) * δ) := by
  rfl

/-- $\tau_{j, B} \in C^\infty(\mathbb{R}, \mathbb{R})$. -/
@[fun_prop]
theorem contDiff_delayB {n : ℕ∞} (δ : ℝ) (j : ℕ) : ContDiff ℝ n (delayB δ j) := by
  unfold delayB; exact (contDiff_smoothBumpTransition _ _).mul contDiff_const

theorem contDiff_top_delayB (δ : ℝ) (j : ℕ) : ContDiff ℝ ∞ (delayB δ j) :=
  contDiff_delayB (n := ⊤) δ j

/-- For $\delta \ge 0$ and $j \le R$, $0 \le \tau_{j, B}(t) \le R \delta$ for all $t \in \mathbb{R}$
(and in particular for all $t \in [0, T]$). -/
theorem delayB_mem_Icc {δ : ℝ} {j R : ℕ} (hδ : 0 ≤ δ) (hj : j ≤ R) (t : ℝ) :
    delayB δ j t ∈ Set.Icc (0 : ℝ) ((R : ℝ) * δ) := by
  have hjδ : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ
  refine ⟨mul_nonneg (smoothBumpTransition_nonneg _ _ t) hjδ, ?_⟩
  calc
    delayB δ j t ≤ 1 * ((j : ℝ) * δ) :=
      mul_le_mul_of_nonneg_right (smoothBumpTransition_le_one _ _ t) hjδ
    _ = (j : ℝ) * δ := one_mul _
    _ ≤ (R : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hδ

/-- For $\delta > 0$ and $t \le (j - 1)\delta$ (in particular $t \in [0, (j - 1)\delta]$),
$\tau_{j, B}(t) = 0$. -/
theorem delayB_of_le {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ} (ht : t ≤ ((j : ℝ) - 1) * δ) :
    delayB δ j t = 0 := by
  rw [delayB, smoothBumpTransition_of_le_left (by linarith) ht, zero_mul]

/-- For $\delta > 0$ and $j\delta \le t$ (in particular $t \in [j\delta, T]$),
$\tau_{j, B}(t) = j\delta$. -/
theorem delayB_of_ge {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ} (ht : (j : ℝ) * δ ≤ t) :
    delayB δ j t = (j : ℝ) * δ := by
  rw [delayB, smoothBumpTransition_of_right_le (by linarith) ht, one_mul]

/-- Exact evaluation of $\tau_{j, B}$ at every grid point $t_l = l \delta$ ($l \in \mathbb{N}$)
when $\delta > 0$: $\tau_{j, B}(l \delta) = 0$ if $l < j$, and $\tau_{j, B}(l \delta) = j \delta$
if $j \le l$. -/
@[simp, grind =]
theorem delayB_grid {δ : ℝ} (hδ : 0 < δ) (j l : ℕ) :
    delayB δ j ((l : ℝ) * δ) = if l < j then 0 else (j : ℝ) * δ := by
  split_ifs with hlt
  · apply delayB_of_le hδ
    have hcast : (l : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (hlt : l + 1 ≤ j)
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  · exact delayB_of_ge hδ j (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hlt)) hδ.le)

/-- Grid-index witness for $\tau_{j, B}$ when $\delta > 0$: the grid index equal to $l$ when
$l < j$ and $l - j$ when $j \le l$ always lies in $\{0, \dots, l\}$. -/
theorem delayB_grid_witness {δ : ℝ} (hδ : 0 < δ) (j l : ℕ) :
    (0 ≤ (if l < j then (l : ℤ) else (l : ℤ) - (j : ℤ)) ∧
        (if l < j then (l : ℤ) else (l : ℤ) - (j : ℤ)) ≤ (l : ℤ)) ∧
      (l : ℝ) * δ - delayB δ j ((l : ℝ) * δ) =
        ((if l < j then (l : ℤ) else (l : ℤ) - (j : ℤ) : ℤ) : ℝ) * δ := by
  rw [delayB_grid hδ]; split_ifs with hlt
  · exact ⟨⟨by omega, by omega⟩, by simp⟩
  · refine ⟨⟨by omega, by omega⟩, ?_⟩; simp only [Int.cast_sub, Int.cast_natCast]; ring

/-- The delay family $(\tau_{j, B})_{j=1}^R$ satisfies `IsGridAlignedDelay` for $\delta > 0$. -/
theorem isGridAlignedDelay_delayB (R L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsGridAlignedDelay R L δ (fun j : Fin R ↦ delayB δ ((j : ℕ) + 1)) := by
  refine isGridAlignedDelay_of_forall fun j l ↦ ?_
  obtain ⟨⟨h0, hle⟩, heq⟩ := delayB_grid_witness hδ ((j : ℕ) + 1) (l : ℕ)
  exact ⟨_, ⟨⟨by omega, hle⟩, heq⟩⟩

/-- The delay family $(\tau_{j, B})_{j=1}^R$ satisfies `HasNonnegGridLags` for $\delta > 0$. -/
theorem hasNonnegGridLags_delayB (R L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    HasNonnegGridLags L δ (fun j : Fin R ↦ delayB δ ((j : ℕ) + 1)) := by
  rw [hasNonnegGridLags_iff]; intro j l
  obtain ⟨⟨h0, _⟩, heq⟩ := delayB_grid_witness hδ ((j : ℕ) + 1) (l : ℕ)
  rw [heq]; exact mul_nonneg (by exact_mod_cast h0) hδ.le

/-! #### Third Smooth Delay Family $\tau_{j, C}$ -/

/-- Left smooth branch $\tau_{j, C1}(t) = \gamma_{j\delta, (j+1)\delta}(t) \cdot (t - j\delta)$ of
the layer-anchoring delay $\tau_{j, C}$. -/
noncomputable def delayC1 (δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  smoothBumpTransition ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) t * (t - (j : ℝ) * δ)

/-- Right smooth branch $\tau_{j, C2}(t) = (1 - \gamma_{(j-1)\delta + \tau, j\delta + \tau}(t))
\cdot (t - j\delta - \tau) + \tau$ of $\tau_{j, C}$ with maximal delay $\tau = R \delta$. -/
noncomputable def delayC2 (δ : ℝ) (R j : ℕ) (t : ℝ) : ℝ :=
  let τ := (R : ℝ) * δ
  (1 - smoothBumpTransition (((j : ℝ) - 1) * δ + τ) ((j : ℝ) * δ + τ) t) *
      (t - (j : ℝ) * δ - τ) + τ

/-- Smooth delay function $\tau_{j, C}$ ($j \in \{0, \dots, L - 1\}$, $R \ge 3$, $\tau = R\delta$)
gluing $\tau_{j, C1}$ on $(-\infty, (j + 1)\delta]$ with $\tau_{j, C2}$ on
$[(j + 1)\delta, \infty)$. -/
noncomputable def delayC (δ : ℝ) (R j : ℕ) (t : ℝ) : ℝ :=
  if t ≤ ((j : ℝ) + 1) * δ then delayC1 δ j t else delayC2 δ R j t

theorem delayC1_def (δ : ℝ) (j : ℕ) (t : ℝ) :
    delayC1 δ j t =
      smoothBumpTransition ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) t * (t - (j : ℝ) * δ) := by rfl

theorem delayC2_def (δ : ℝ) (R j : ℕ) (t : ℝ) :
    delayC2 δ R j t =
      (1 - smoothBumpTransition (((j : ℝ) - 1) * δ + (R : ℝ) * δ)
          ((j : ℝ) * δ + (R : ℝ) * δ) t) *
        (t - (j : ℝ) * δ - (R : ℝ) * δ) + (R : ℝ) * δ := by rfl

theorem delayC_def (δ : ℝ) (R j : ℕ) (t : ℝ) :
    delayC δ R j t = if t ≤ ((j : ℝ) + 1) * δ then delayC1 δ j t else delayC2 δ R j t := by rfl

@[fun_prop]
theorem contDiff_delayC1 {n : ℕ∞} (δ : ℝ) (j : ℕ) : ContDiff ℝ n (delayC1 δ j) := by
  unfold delayC1; exact (contDiff_smoothBumpTransition _ _).mul (contDiff_id.sub contDiff_const)

@[fun_prop]
theorem contDiff_delayC2 {n : ℕ∞} (δ : ℝ) (R j : ℕ) : ContDiff ℝ n (delayC2 δ R j) := by
  unfold delayC2
  exact ((contDiff_const.sub (contDiff_smoothBumpTransition _ _)).mul
    ((contDiff_id.sub contDiff_const).sub contDiff_const)).add contDiff_const

/-- Positive length $(R - 2)\delta \ge \delta > 0$ of the overlap interval
$[(j + 1)\delta, (j - 1)\delta + R\delta]$ when $R \ge 3$ and $\delta > 0$. -/
theorem delayC_overlap_length_ge {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j : ℕ) :
    δ ≤ (((j : ℝ) - 1) * δ + (R : ℝ) * δ) - ((j : ℝ) + 1) * δ ∧
      (((j : ℝ) - 1) * δ + (R : ℝ) * δ) - ((j : ℝ) + 1) * δ = ((R : ℝ) - 2) * δ := by
  have hRcast : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have heq : (((j : ℝ) - 1) * δ + (R : ℝ) * δ) - ((j : ℝ) + 1) * δ = ((R : ℝ) - 2) * δ := by ring
  exact ⟨by rw [heq]; nlinarith, heq⟩

/-- On the overlap interval $[(j + 1)\delta, (j - 1)\delta + R\delta]$, both smooth branches
$\tau_{j, C1}$ and $\tau_{j, C2}$ equal $t - j\delta$, hence coincide. -/
theorem delayC1_eq_delayC2_on_overlap {δ : ℝ} (hδ : 0 < δ) (R j : ℕ) {t : ℝ}
    (ht₁ : ((j : ℝ) + 1) * δ ≤ t) (ht₂ : t ≤ ((j : ℝ) - 1) * δ + (R : ℝ) * δ) :
    delayC1 δ j t = t - (j : ℝ) * δ ∧ delayC2 δ R j t = t - (j : ℝ) * δ :=
  ⟨by rw [delayC1, smoothBumpTransition_of_right_le (by linarith) ht₁, one_mul],
   by rw [delayC2_def, smoothBumpTransition_of_le_left (by linarith) ht₂]; ring⟩

theorem delayC_eq_delayC1_of_le (δ : ℝ) (R j : ℕ) {t : ℝ} (ht : t ≤ ((j : ℝ) + 1) * δ) :
    delayC δ R j t = delayC1 δ j t := by simp [delayC, ht]

/-- On $[(j + 1)\delta, \infty)$ (and in particular on $[(j + 1)\delta, T]$), $\tau_{j, C}(t) =
\tau_{j, C2}(t)$ whenever $\delta > 0$ and $R \ge 3$. -/
theorem delayC_eq_delayC2_of_ge {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j : ℕ) {t : ℝ}
    (ht : ((j : ℝ) + 1) * δ ≤ t) : delayC δ R j t = delayC2 δ R j t := by
  rw [delayC]; split_ifs with hle
  · have hover := delayC_overlap_length_ge hδ hR j
    obtain ⟨h1, h2⟩ := delayC1_eq_delayC2_on_overlap hδ R j ht (by linarith [hover.1])
    exact h1.trans h2.symm
  · rfl

/-- For $\delta > 0$ and $R \ge 3$, the glued delay function $\tau_{j, C}$ belongs to
$C^n(\mathbb{R}, \mathbb{R})$ for every $n \in \mathbb{N}_\infty$, and in particular
$\tau_{j, C} \in C^\infty(\mathbb{R}, \mathbb{R})$. -/
@[fun_prop]
theorem contDiff_delayC {n : ℕ∞} {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j : ℕ) :
    ContDiff ℝ n (delayC δ R j) := by
  rw [contDiff_iff_contDiffAt]; intro x
  have hover := (delayC_overlap_length_ge hδ hR j).1
  by_cases hx : x < ((j : ℝ) - 1) * δ + (R : ℝ) * δ
  · refine (contDiff_delayC1 δ j).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with t ht
    by_cases hle : t ≤ ((j : ℝ) + 1) * δ
    · exact delayC_eq_delayC1_of_le δ R j hle
    · obtain ⟨h1, h2⟩ := delayC1_eq_delayC2_on_overlap hδ R j (le_of_not_ge hle) (le_of_lt ht)
      simp [delayC, hle, h1, h2]
  · refine (contDiff_delayC2 δ R j).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show ((j : ℝ) + 1) * δ < x by linarith)] with t ht
    simp [delayC, not_le_of_gt ht]

theorem contDiff_top_delayC {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j : ℕ) :
    ContDiff ℝ ∞ (delayC δ R j) := contDiff_delayC (n := ⊤) hδ hR j

/-- Simplified piecewise value of $\tau_{j, C}$ on $(-\infty, j\delta]$ (hence on $[0, j\delta]$):
$\tau_{j, C}(t) = 0$. -/
theorem delayC_of_le_left {δ : ℝ} (hδ : 0 < δ) (R j : ℕ) {t : ℝ} (ht : t ≤ (j : ℝ) * δ) :
    delayC δ R j t = 0 := by
  rw [delayC_eq_delayC1_of_le δ R j (by linarith), delayC1,
    smoothBumpTransition_of_le_left (by linarith) ht, zero_mul]

/-- Simplified piecewise value of $\tau_{j, C}$ on $[(j + 1)\delta, (j - 1)\delta + R\delta]$ (and
hence on $[(j + 1)\delta, \min((j - 1)\delta + \tau, T)]$): $\tau_{j, C}(t) = t - j\delta$. -/
theorem delayC_of_mem_middle {δ : ℝ} (hδ : 0 < δ) (R j : ℕ) {t : ℝ}
    (ht₁ : ((j : ℝ) + 1) * δ ≤ t) (ht₂ : t ≤ ((j : ℝ) - 1) * δ + (R : ℝ) * δ) :
    delayC δ R j t = t - (j : ℝ) * δ := by
  obtain ⟨h1, h2⟩ := delayC1_eq_delayC2_on_overlap hδ R j ht₁ ht₂
  rw [delayC]; split_ifs <;> assumption

theorem delayC_of_mem_middle_min {δ : ℝ} (hδ : 0 < δ) (R j : ℕ) (T : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (((j : ℝ) + 1) * δ) (min (((j : ℝ) - 1) * δ + (R : ℝ) * δ) T)) :
    delayC δ R j t = t - (j : ℝ) * δ :=
  delayC_of_mem_middle hδ R j ht.1 (ht.2.trans (min_le_left _ _))

/-- Simplified piecewise value of $\tau_{j, C}$ on $[j\delta + R\delta, \infty)$ (hence on
$[j\delta + \tau, T]$): $\tau_{j, C}(t) = R\delta$. -/
theorem delayC_of_right_le {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j : ℕ) {t : ℝ}
    (ht : (j : ℝ) * δ + (R : ℝ) * δ ≤ t) :
    delayC δ R j t = (R : ℝ) * δ := by
  have hover := (delayC_overlap_length_ge hδ hR j).1
  rw [delayC_eq_delayC2_of_ge hδ hR j (by linarith), delayC2_def,
    smoothBumpTransition_of_right_le (by linarith) ht]
  ring

/-- Range bound $0 \le \tau_{j, C}(t) \le R\delta$ for every $t \in \mathbb{R}$ (and in particular
$t \in [0, T]$) when $\delta > 0$ and $R \ge 3$. -/
theorem delayC_mem_Icc {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j : ℕ) (t : ℝ) :
    delayC δ R j t ∈ Set.Icc (0 : ℝ) ((R : ℝ) * δ) := by
  have hRcast : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  by_cases ht_left : t ≤ (j : ℝ) * δ
  · rw [delayC_of_le_left hδ R j ht_left]
    exact ⟨le_rfl, by nlinarith⟩
  by_cases ht_mid1 : t ≤ ((j : ℝ) + 1) * δ
  · rw [delayC_eq_delayC1_of_le δ R j ht_mid1, delayC1]
    have hsub_nn : 0 ≤ t - (j : ℝ) * δ := by linarith
    have hsub_le : t - (j : ℝ) * δ ≤ δ := by linarith
    have hγ0 := smoothBumpTransition_nonneg ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) t
    have hγ1 := smoothBumpTransition_le_one ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) t
    refine ⟨mul_nonneg hγ0 hsub_nn, ?_⟩
    calc
      smoothBumpTransition ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) t * (t - (j : ℝ) * δ) ≤
          1 * δ := mul_le_mul hγ1 hsub_le hsub_nn zero_le_one
      _ ≤ (R : ℝ) * δ := by nlinarith
  by_cases ht_mid2 : t ≤ ((j : ℝ) - 1) * δ + (R : ℝ) * δ
  · rw [delayC_of_mem_middle hδ R j (by linarith) ht_mid2]
    exact ⟨by linarith, by linarith⟩
  by_cases ht_right : t ≤ (j : ℝ) * δ + (R : ℝ) * δ
  · rw [delayC_eq_delayC2_of_ge hδ hR j (by linarith), delayC2_def]
    set γ :=
      smoothBumpTransition (((j : ℝ) - 1) * δ + (R : ℝ) * δ) ((j : ℝ) * δ + (R : ℝ) * δ) t
    have hγ0 : 0 ≤ 1 - γ := sub_nonneg.mpr (smoothBumpTransition_le_one _ _ t)
    have hγ1 : 1 - γ ≤ 1 := sub_le_self 1 (smoothBumpTransition_nonneg _ _ t)
    have hdiff_nonpos : t - (j : ℝ) * δ - (R : ℝ) * δ ≤ 0 := by linarith
    have hdiff_ge : -δ ≤ t - (j : ℝ) * δ - (R : ℝ) * δ := by linarith
    have hprod_nonpos : (1 - γ) * (t - (j : ℝ) * δ - (R : ℝ) * δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ0 hdiff_nonpos
    have hprod_ge : -δ ≤ (1 - γ) * (t - (j : ℝ) * δ - (R : ℝ) * δ) := by
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · rw [delayC_of_right_le hδ hR j (by linarith)]
    exact ⟨by nlinarith, le_rfl⟩

/-- Exact evaluation of $\tau_{j, C}$ at every grid point $t_l = l\delta$ ($l \in \mathbb{N}$) when
$\delta > 0$ and $R \ge 3$: $\tau_{j, C}(l\delta) = 0$ if $l \le j$, $(l - j)\delta$ if
$j < l < j + R$, and $R\delta$ if $j + R \le l$. -/
@[simp, grind =]
theorem delayC_grid {δ : ℝ} (hδ : 0 < δ) {R : ℕ} (hR : 3 ≤ R) (j l : ℕ) :
    delayC δ R j ((l : ℝ) * δ) =
      if l ≤ j then 0
      else if l < j + R then ((l : ℝ) - (j : ℝ)) * δ
      else (R : ℝ) * δ := by
  split_ifs with hle hlt
  · apply delayC_of_le_left hδ R j
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hδ.le
  · have hge1 : j + 1 ≤ l := Nat.succ_le_of_lt (not_le.mp hle)
    have hle2 : l + 1 ≤ j + R := hlt
    have hcast1 : ((j : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast hge1
    have hcast2 : (l : ℝ) ≤ (j : ℝ) - 1 + (R : ℝ) := by
      have hc : (l : ℝ) + 1 ≤ (j : ℝ) + (R : ℝ) := by exact_mod_cast hle2
      linarith
    have ht₁ : ((j : ℝ) + 1) * δ ≤ (l : ℝ) * δ := mul_le_mul_of_nonneg_right hcast1 hδ.le
    have ht₂ : (l : ℝ) * δ ≤ ((j : ℝ) - 1) * δ + (R : ℝ) * δ := by
      calc
        (l : ℝ) * δ ≤ ((j : ℝ) - 1 + (R : ℝ)) * δ := mul_le_mul_of_nonneg_right hcast2 hδ.le
        _ = ((j : ℝ) - 1) * δ + (R : ℝ) * δ := by ring
    rw [delayC_of_mem_middle hδ R j ht₁ ht₂]
    ring
  · apply delayC_of_right_le hδ hR j
    have hge : j + R ≤ l := not_lt.mp hlt
    have hcast : (j : ℝ) + (R : ℝ) ≤ (l : ℝ) := by exact_mod_cast hge
    calc
      (j : ℝ) * δ + (R : ℝ) * δ = ((j : ℝ) + (R : ℝ)) * δ := by ring
      _ ≤ (l : ℝ) * δ := mul_le_mul_of_nonneg_right hcast hδ.le

/-- Grid-index witness for $\tau_{j, C}$ when $\delta > 0$ and $R \ge 3$: at $t_l = l\delta$, the
delayed grid index equals $l$ if $l \le j$, $j$ if $j < l < j + R$, and $l - R$ if $j + R \le l$,
and always lies in $\{0, \dots, l\} \subseteq \{-R, \dots, l\}$. -/
theorem delayC_grid_witness {R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hR : 3 ≤ R) (j l : ℕ) :
    let α : ℤ := if l ≤ j then (l : ℤ) else if l < j + R then (j : ℤ) else (l : ℤ) - (R : ℤ)
    (0 ≤ α ∧ α ≤ (l : ℤ)) ∧ (l : ℝ) * δ - delayC δ R j ((l : ℝ) * δ) = (α : ℝ) * δ := by
  dsimp only; rw [delayC_grid hδ hR j l]; split_ifs with hle hlt
  · exact ⟨⟨by omega, by omega⟩, by simp⟩
  · refine ⟨⟨by omega, by omega⟩, ?_⟩; push_cast; ring
  · refine ⟨⟨by omega, by omega⟩, ?_⟩; simp only [Int.cast_sub, Int.cast_natCast]; ring

/-- For $R \ge 3$ and $\delta > 0$, the delay family $(\tau_{j, C})_{j=0}^{L-1}$ satisfies
`IsGridAlignedDelay`. -/
theorem isGridAlignedDelay_delayC {R : ℕ} (L : ℕ) {δ : ℝ} (hδ : 0 < δ) (hR : 3 ≤ R) :
    IsGridAlignedDelay R L δ (fun j : Fin L ↦ delayC δ R (j : ℕ)) := by
  refine isGridAlignedDelay_of_forall fun j l ↦ ?_
  obtain ⟨⟨h0, hle⟩, heq⟩ := delayC_grid_witness hδ hR (j : ℕ) (l : ℕ)
  exact ⟨_, ⟨⟨by omega, hle⟩, heq⟩⟩

/-- For $R \ge 3$ and $\delta > 0$, the delay family $(\tau_{j, C})_{j=0}^{L-1}$ satisfies
`HasNonnegGridLags`. -/
theorem hasNonnegGridLags_delayC {R : ℕ} (L : ℕ) {δ : ℝ} (hδ : 0 < δ) (hR : 3 ≤ R) :
    HasNonnegGridLags L δ (fun j : Fin L ↦ delayC δ R (j : ℕ)) := by
  rw [hasNonnegGridLags_iff]; intro j l
  obtain ⟨⟨h0, _⟩, heq⟩ := delayC_grid_witness hδ hR (j : ℕ) (l : ℕ)
  rw [heq]; exact mul_nonneg (by exact_mod_cast h0) hδ.le

end SmoothDelays

/-! ### 2. Explicit Three-Delay Discretization ($\tau_{1, A}, \tau_{2, B}, \tau_{1, C}$) -/

section ThreeDelayExample

/-- Three-delay tuple $(\tau_{1, A}, \tau_{2, B}, \tau_{1, C})$ with maximal delay $\tau = 3\delta$
($R = 3$). -/
noncomputable def example23Delays (δ : ℝ) : Fin 3 → ℝ → ℝ :=
  ![delayA δ 1, delayB δ 2, delayC δ 3 1]

@[simp, grind =]
theorem example23Delays_zero (δ : ℝ) : example23Delays δ 0 = delayA δ 1 := by rfl

@[simp, grind =]
theorem example23Delays_one (δ : ℝ) : example23Delays δ 1 = delayB δ 2 := by rfl

@[simp, grind =]
theorem example23Delays_two (δ : ℝ) : example23Delays δ 2 = delayC δ 3 1 := by rfl

/-- Every component of `example23Delays δ` is $C^\infty$ on $\mathbb{R}$ when $\delta > 0$. -/
theorem contDiff_example23Delays {n : ℕ∞} {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    ContDiff ℝ n (example23Delays δ i) := by
  fin_cases i
  · exact contDiff_delayA δ 1
  · exact contDiff_delayB δ 2
  · exact contDiff_delayC hδ (by omega) 1

/-- Every component of `example23Delays δ` maps $\mathbb{R}$ into $[0, 3\delta]$ when $\delta > 0$.
-/
theorem example23Delays_mem_Icc {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (t : ℝ) :
    example23Delays δ i t ∈ Set.Icc (0 : ℝ) (3 * δ) := by
  rw [← (show ((3 : ℕ) : ℝ) * δ = 3 * δ by norm_num)]
  fin_cases i
  · exact delayA_mem_Icc hδ.le (by omega) t
  · exact delayB_mem_Icc hδ.le (by omega) t
  · exact delayC_mem_Icc hδ (by omega) 1 t

/-- For $\delta > 0$ and any depth $L$, `example23Delays δ` satisfies `IsGridAlignedDelay` with
$R = 3$ ($\tau = 3\delta$). -/
theorem isGridAlignedDelay_example23Delays (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsGridAlignedDelay 3 L δ (example23Delays δ) := by
  refine isGridAlignedDelay_of_forall fun i l ↦ ?_
  fin_cases i
  · exact ⟨(l : ℤ) - 1, delayA_grid_witness (R := 3) δ (j := 1) (by omega) (l : ℕ)⟩
  · obtain ⟨⟨h0, hle⟩, heq⟩ := delayB_grid_witness hδ 2 (l : ℕ); exact ⟨_, ⟨⟨by omega, hle⟩, heq⟩⟩
  · obtain ⟨⟨h0, hle⟩, heq⟩ := delayC_grid_witness hδ (R := 3) (by omega) 1 (l : ℕ)
    exact ⟨_, ⟨⟨by omega, hle⟩, heq⟩⟩

/-- When $L > 0$ and $\delta > 0$, `example23Delays δ` does not satisfy `HasNonnegGridLags` because
$0 \cdot \delta - \tau_{1, A}(0) = -\delta < 0$, illustrating why constant initial data $c_{h_0}$
is used. -/
theorem not_hasNonnegGridLags_example23Delays {L : ℕ} {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ¬ HasNonnegGridLags L δ (example23Delays δ) := by
  rw [hasNonnegGridLags_iff]; intro hOne
  have h0 := hOne 0 ⟨0, hL⟩
  simp only [example23Delays_zero, delayA_apply, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
    zero_sub] at h0
  linarith

/-- Trajectory equivalence for `example23Delays δ` under constant initial data $c_{h_0}$: for
$\delta > 0$ and any depth $L$ (in particular $L \ge 3$ with $T = L\delta$), every layer $h_k$ of
the induced `DenseResNet` coincides with the Euler grid state $y_k$. -/
theorem denseResNetLayer_example23_eq_eulerDDESeq {m L p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (θ : ℝ → Fin p → ℝ) (h₀ : Fin m → ℝ) (k : Fin (L + 1)) :
    denseResNetLayer (p := fun _ ↦ p)
        (inducedDenseResNetField δ fDDE (example23Delays δ))
        (fun l : Fin L ↦ θ ((l : ℝ) * δ)) h₀ k =
      eulerDDESeq δ fDDE (example23Delays δ) θ (constInitialData h₀) (k : ℤ) := by
  simpa using denseResNetLayer_eq_eulerDDESeq fDDE (example23Delays δ) θ (constInitialData h₀) hδ
    (isGridAlignedDelay_example23Delays L hδ) (Or.inr (by simp)) k

private theorem clampedGridLayerIndex_example23_0 {δ : ℝ} (hδ : 0 < δ) (l : ℕ) :
    clampedGridLayerIndex δ (example23Delays δ) l 0 = l - 1 := by
  have hw := delayA_grid_witness (R := 3) δ (j := 1) (by omega) l
  have hc := clampedGridLayerIndex_eq_of_grid hδ.ne' (example23Delays δ) l 0 hw.1.2 hw.2
  omega

private theorem clampedGridLayerIndex_example23_1 {δ : ℝ} (hδ : 0 < δ) (l : ℕ) :
    clampedGridLayerIndex δ (example23Delays δ) l 1 = if l < 2 then l else l - 2 := by
  have hw := delayB_grid_witness hδ 2 l
  have hc := clampedGridLayerIndex_eq_of_grid hδ.ne' (example23Delays δ) l 1 hw.1.2 hw.2
  split_ifs at hc ⊢ <;> omega

private theorem clampedGridLayerIndex_example23_2 {δ : ℝ} (hδ : 0 < δ) (l : ℕ) :
    clampedGridLayerIndex δ (example23Delays δ) l 2 =
      if l ≤ 1 then l else if l < 4 then 1 else l - 3 := by
  have hw := delayC_grid_witness (R := 3) hδ (by omega) 1 l
  have hc := clampedGridLayerIndex_eq_of_grid hδ.ne' (example23Delays δ) l 2 hw.1.2 hw.2
  split_ifs at hc ⊢ <;> omega

/-- Explicit `DenseResNet` layer formula at $l = 0$ for `example23Delays δ`:
$f_{\mathrm{Dense}, 0}(h_0, \theta_0) = \delta f_{\mathrm{DDE}}(h_0, h_0, h_0, h_0, \theta_0)$
(where $h_{-1} = y_{-1} = h_0$ under constant initial data $c_{h_0}$). -/
theorem inducedDenseResNetField_example23_zero {m L p : ℕ} (δ : ℝ) (hL : 0 < L)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (hist : Fin 1 → Fin m → ℝ) (θ₀ : Fin p → ℝ) :
    inducedDenseResNetField δ fDDE (example23Delays δ) ⟨0, hL⟩ hist θ₀ =
      δ • fDDE (hist 0) ![hist 0, hist 0, hist 0] θ₀ := by
  rw [inducedDenseResNetField_def, inducedTildeFDDE_def]; congr 2; ext j c; fin_cases j <;> simp

/-- Explicit Euler update at $l = 0$ for `example23Delays δ` in terms of $y_{-1}$ and $y_0$:
$y_1 = y_0 + \delta f_{\mathrm{DDE}}(y_0, y_{-1}, y_0, y_0, \theta(0)) = h_0 + \delta
f_{\mathrm{DDE}}(h_0, h_0, h_0, h_0, \theta(0))$. -/
theorem eulerDDESeq_example23_zero {m p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (θ : ℝ → Fin p → ℝ) (h₀ : Fin m → ℝ) :
    let y := eulerDDESeq δ fDDE (example23Delays δ) θ (constInitialData h₀)
    y 1 = y 0 + δ • fDDE (y 0) ![y (-1), y 0, y 0] (θ 0) ∧
      y 1 = h₀ + δ • fDDE h₀ ![h₀, h₀, h₀] (θ 0) := by
  dsimp only
  have hstep := eulerDDESeq_succ_of_grid hδ.ne' fDDE (example23Delays δ) θ (constInitialData h₀)
    0 ![-1, 0, 0] (fun j ↦ by fin_cases j <;> simp)
    (fun j ↦ by
      fin_cases j
      · simp
      · change ((0 : ℕ) : ℝ) * δ - example23Delays δ 1 (((0 : ℕ) : ℝ) * δ) =
            ((![-1, 0, 0] 1 : ℤ) : ℝ) * δ
        rw [example23Delays_one, delayB_grid hδ]; simp
      · change ((0 : ℕ) : ℝ) * δ - example23Delays δ 2 (((0 : ℕ) : ℝ) * δ) =
            ((![-1, 0, 0] 2 : ℤ) : ℝ) * δ
        rw [example23Delays_two, delayC_grid hδ (by omega)]; simp)
  rw [(show (((0 + 1 : ℕ) : ℤ)) = 1 from rfl)] at hstep
  simp only [Nat.cast_zero, zero_mul] at hstep
  have hvec :
      (fun j : Fin 3 ↦
        eulerDDESeq δ fDDE (example23Delays δ) θ (constInitialData h₀) (![-1, 0, 0] j)) =
      ![eulerDDESeq δ fDDE (example23Delays δ) θ (constInitialData h₀) (-1),
        eulerDDESeq δ fDDE (example23Delays δ) θ (constInitialData h₀) 0,
        eulerDDESeq δ fDDE (example23Delays δ) θ (constInitialData h₀) 0] := by
    ext j c; fin_cases j <;> rfl
  rw [hvec] at hstep
  refine ⟨hstep, ?_⟩
  rw [hstep, eulerDDESeq_zero, constInitialData_apply,
    eulerDDESeq_of_nonpos_constInitialData δ fDDE (example23Delays δ) θ h₀ (by omega)]

/-- Explicit `DenseResNet` layer formula at $l = 1$ for `example23Delays δ` (`hist = ![h₁, h₀]`):
$f_{\mathrm{Dense}, 1}(h_1, h_0, \theta_1) = \delta f_{\mathrm{DDE}}(h_1, h_0, h_1, h_1, \theta_1)$.
-/
theorem inducedDenseResNetField_example23_one {m L p : ℕ} {δ : ℝ} (hδ : 0 < δ) (hL : 1 < L)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (hist : Fin 2 → Fin m → ℝ) (θ₁ : Fin p → ℝ) :
    inducedDenseResNetField δ fDDE (example23Delays δ) ⟨1, hL⟩ hist θ₁ =
      δ • fDDE (hist 0) ![hist 1, hist 0, hist 0] θ₁ := by
  rw [inducedDenseResNetField_def, inducedTildeFDDE_def]; congr 2; ext j c; fin_cases j
  · simp [clampedGridLayerIndex_example23_0 hδ 1]
  · simp [clampedGridLayerIndex_example23_1 hδ 1]
  · simp [clampedGridLayerIndex_example23_2 hδ 1]

/-- Explicit `DenseResNet` layer formula at $l = 2$ for `example23Delays δ`
(`hist = ![h₂, h₁, h₀]`):
$f_{\mathrm{Dense}, 2}(h_2, h_1, h_0, \theta_2) =
\delta f_{\mathrm{DDE}}(h_2, h_1, h_0, h_1, \theta_2)$. -/
theorem inducedDenseResNetField_example23_two {m L p : ℕ} {δ : ℝ} (hδ : 0 < δ) (hL : 2 < L)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (hist : Fin 3 → Fin m → ℝ) (θ₂ : Fin p → ℝ) :
    inducedDenseResNetField δ fDDE (example23Delays δ) ⟨2, hL⟩ hist θ₂ =
      δ • fDDE (hist 0) ![hist 1, hist 2, hist 1] θ₂ := by
  rw [inducedDenseResNetField_def, inducedTildeFDDE_def]; congr 2; ext j c; fin_cases j
  · simp [clampedGridLayerIndex_example23_0 hδ 2]
  · simp [clampedGridLayerIndex_example23_1 hδ 2]
  · simp [clampedGridLayerIndex_example23_2 hδ 2]

/-- Explicit `DenseResNet` layer formula at $l = 3$ for `example23Delays δ`
(`hist = ![h₃, h₂, h₁, h₀]`):
$f_{\mathrm{Dense}, 3}(h_3, h_2, h_1, h_0, \theta_3) =
\delta f_{\mathrm{DDE}}(h_3, h_2, h_1, h_1, \theta_3)$. -/
theorem inducedDenseResNetField_example23_three {m L p : ℕ} {δ : ℝ} (hδ : 0 < δ) (hL : 3 < L)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (hist : Fin 4 → Fin m → ℝ) (θ₃ : Fin p → ℝ) :
    inducedDenseResNetField δ fDDE (example23Delays δ) ⟨3, hL⟩ hist θ₃ =
      δ • fDDE (hist 0) ![hist 1, hist 2, hist 2] θ₃ := by
  rw [inducedDenseResNetField_def, inducedTildeFDDE_def]; congr 2; ext j c; fin_cases j
  · simp [clampedGridLayerIndex_example23_0 hδ 3]
  · simp [clampedGridLayerIndex_example23_1 hδ 3]
  · simp [clampedGridLayerIndex_example23_2 hδ 3]

/-- Explicit `DenseResNet` layer formula for every $l \ge 4$ (`l : Fin L`) for `example23Delays δ`
(`hist` ordered as $(h_l, h_{l-1}, h_{l-2}, h_{l-3}, \dots, h_0)$):
$f_{\mathrm{Dense}, l}(h_l, \dots, h_0, \theta_l) =
\delta f_{\mathrm{DDE}}(h_l, h_{l-1}, h_{l-2}, h_{l-3}, \theta_l)$. -/
theorem inducedDenseResNetField_example23_of_four_le {m L p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (l : Fin L) (hl : 4 ≤ (l : ℕ))
    (hist : Fin ((l : ℕ) + 1) → Fin m → ℝ) (θl : Fin p → ℝ) :
    inducedDenseResNetField δ fDDE (example23Delays δ) l hist θl =
      δ • fDDE (hist 0) ![hist ⟨1, by omega⟩, hist ⟨2, by omega⟩, hist ⟨3, by omega⟩] θl := by
  rw [inducedDenseResNetField_def, inducedTildeFDDE_def]; congr 2; ext j c; fin_cases j
  · have h0 := clampedGridLayerIndex_example23_0 hδ (l : ℕ)
    have hidx : (⟨(l : ℕ) - clampedGridLayerIndex δ (example23Delays δ) (l : ℕ) 0,
        Nat.sub_lt_succ (l : ℕ) _⟩ : Fin ((l : ℕ) + 1)) = ⟨1, by omega⟩ := by
      ext; simp only [h0]; omega
    simpa using congr_fun (congr_arg hist hidx) c
  · have h1 := clampedGridLayerIndex_example23_1 hδ (l : ℕ)
    have hidx : (⟨(l : ℕ) - clampedGridLayerIndex δ (example23Delays δ) (l : ℕ) 1,
        Nat.sub_lt_succ (l : ℕ) _⟩ : Fin ((l : ℕ) + 1)) = ⟨2, by omega⟩ := by
      ext; simp only [h1]; split_ifs <;> omega
    simpa using congr_fun (congr_arg hist hidx) c
  · have h2 := clampedGridLayerIndex_example23_2 hδ (l : ℕ)
    have hidx : (⟨(l : ℕ) - clampedGridLayerIndex δ (example23Delays δ) (l : ℕ) 2,
        Nat.sub_lt_succ (l : ℕ) _⟩ : Fin ((l : ℕ) + 1)) = ⟨3, by omega⟩ := by
      ext; simp only [h2]; split_ifs <;> omega
    simpa using congr_fun (congr_arg hist hidx) c

/-- Explicit trajectory update for $l \ge 4$ (`l : Fin L`) in the induced `DenseResNet` of
`example23Delays δ`:
$h_{l+1} = h_l + \delta f_{\mathrm{DDE}}(h_l, h_{l-1}, h_{l-2}, h_{l-3}, \theta(l\delta))$. -/
theorem denseResNetLayer_example23_succ_of_four_le {m L p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (fDDE : (Fin m → ℝ) → (Fin 3 → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (θ : ℝ → Fin p → ℝ) (h₀ : Fin m → ℝ) (l : Fin L) (hl : 4 ≤ (l : ℕ)) :
    let h := denseResNetLayer (p := fun _ ↦ p)
      (inducedDenseResNetField δ fDDE (example23Delays δ)) (fun l' : Fin L ↦ θ ((l' : ℝ) * δ)) h₀
    h l.succ = h l.castSucc +
      δ • fDDE (h l.castSucc)
        ![h ⟨(l : ℕ) - 1, by omega⟩, h ⟨(l : ℕ) - 2, by omega⟩, h ⟨(l : ℕ) - 3, by omega⟩]
        (θ ((l : ℝ) * δ)) := by
  dsimp only
  rw [denseResNetLayer_succ, inducedDenseResNetField_example23_of_four_le hδ fDDE l hl]
  set h := denseResNetLayer (p := fun _ ↦ p)
    (inducedDenseResNetField δ fDDE (example23Delays δ)) (fun l' : Fin L ↦ θ ((l' : ℝ) * δ)) h₀
  have h0 : h (Fin.castLE (Nat.succ_le_succ l.isLt.le) (0 : Fin ((l : ℕ) + 1)).rev) =
      h l.castSucc := rfl
  have hd :
      ![h (Fin.castLE (Nat.succ_le_succ l.isLt.le) (⟨1, by omega⟩ : Fin ((l : ℕ) + 1)).rev),
        h (Fin.castLE (Nat.succ_le_succ l.isLt.le) (⟨2, by omega⟩ : Fin ((l : ℕ) + 1)).rev),
        h (Fin.castLE (Nat.succ_le_succ l.isLt.le) (⟨3, by omega⟩ : Fin ((l : ℕ) + 1)).rev)] =
      ![h ⟨(l : ℕ) - 1, by omega⟩, h ⟨(l : ℕ) - 2, by omega⟩, h ⟨(l : ℕ) - 3, by omega⟩] := by
    ext j c; fin_cases j <;> simp [Fin.rev]
  rw [h0, hd]

end ThreeDelayExample

end Papers.arxiv_2505_07244

end

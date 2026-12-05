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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Euler Discretization of Differential-Difference Equations

Formalization of the first half of Section 2.1 (*Euler Discretization of Differential-Difference
Equations*) of Christian Kuehn and Sara-Viola Kuntz, *The Influence of the Memory Capacity of
Neural DDEs on the Universal Approximation Property*, `arXiv:2505.07244v2`, proved under standard
Lean axioms.

We formalize densely connected residual neural networks (`DenseResNet`), the forward Euler
discretization of parameterized differential-difference equations on uniform grids of step size
$\delta = T / L$ and maximal discrete delay $\tau = R \delta$, the grid-alignment and initial-data
conditions (`IsGridAlignedDelay`, `HasNonnegGridLags`, `constInitialData`) under which the Euler
scheme coincides layer-by-layer with a `DenseResNet`, variable sub-parameter layer extractions
($p_l \le p$), and concrete intended-domain non-vacuity witnesses. Smooth bump transitions, the
smooth delay families $\tau_{j, A}$, $\tau_{j, B}$, $\tau_{j, C}$, and the explicit three-delay
five-regime layer expansion are formalized in `Papers.arxiv_2505_07244.DelayFunctions`.

## Main declarations

- `Papers.arxiv_2505_07244.denseResNetLayer`, `Papers.arxiv_2505_07244.denseResNetMap`:
  iterative layer states $h_0, \dots, h_L \in \mathbb{R}^m$ and input-output map $h_0 \mapsto h_L$
  of a `DenseResNet`.
- `Papers.arxiv_2505_07244.eulerStepSize`, `Papers.arxiv_2505_07244.eulerGridPoint`,
  `Papers.arxiv_2505_07244.eulerDDESeq`: uniform step size $\delta = T / L$, grid times
  $t_i = i \delta$, and discrete forward Euler sequence $y : \mathbb{Z} \to \mathbb{R}^m$
  initialized on $i \le 0$ by $y_i = u(i \delta)$.
- `Papers.arxiv_2505_07244.IsGridAlignedDelay`, `Papers.arxiv_2505_07244.HasNonnegGridLags`,
  `Papers.arxiv_2505_07244.constInitialData`,
  `Papers.arxiv_2505_07244.discretization_index_unique`: grid-alignment condition
  $t_l - \tau_j(t_l) = \alpha_{j, l} \delta$ with $\alpha_{j, l} \in \{-R, \dots, l\}$,
  non-negative grid-lag condition $t_l - \tau_j(t_l) \ge 0$, and constant initial history
  $c_{h_0}(t) = h_0$.
- `Papers.arxiv_2505_07244.clampedGridLayerIndex`,
  `Papers.arxiv_2505_07244.inducedTildeFDDE`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField`,
  `Papers.arxiv_2505_07244.denseResNetLayer_eq_eulerDDESeq`,
  `Papers.arxiv_2505_07244.denseResNetMap_eq_eulerDDESeq`,
  `Papers.arxiv_2505_07244.denseResNetLayer_subparam_eq_eulerDDESeq`: induced `DenseResNet`
  layer vector field $f_{\mathrm{Dense}, l} = \delta \tilde{f}_{\mathrm{DDE}}$ and exact
  trajectory/output equivalence between the Euler discretization and the induced `DenseResNet`.
- `Papers.arxiv_2505_07244.exists_hasNonnegGridLags_equivalence_witness`,
  `Papers.arxiv_2505_07244.exists_constInitialData_subparam_witness`: non-degenerate
  intended-domain joint-satisfiability witnesses for both initial-data regimes and variable
  sub-parameter extractions.

## Source correspondence

- `\label{eq:DenseResNet}`, `\label{eq:DenseResNet2}`:
  `Papers.arxiv_2505_07244.denseResNetLayer`, `Papers.arxiv_2505_07244.denseResNetLayer_succ`,
  `Papers.arxiv_2505_07244.denseResNetMap`.
- `\label{eq:DDEdifference}`, `\label{eq:DDEdifference1}`:
  `Papers.arxiv_2505_07244.eulerStepSize`, `Papers.arxiv_2505_07244.eulerGridPoint`,
  `Papers.arxiv_2505_07244.eulerDDESeq`, `Papers.arxiv_2505_07244.eulerDDESeq_neg_nat`,
  `Papers.arxiv_2505_07244.eulerDDESeq_succ_of_grid`.
- `\label{ass:discretization}`: `Papers.arxiv_2505_07244.IsGridAlignedDelay`.
- `\label{ass:initialdata}`: `Papers.arxiv_2505_07244.HasNonnegGridLags`,
  `Papers.arxiv_2505_07244.exists_nonneg_grid_indices_of_hasNonnegGridLags`.
- `\label{ass:constantInitialData}`: `Papers.arxiv_2505_07244.constInitialData`.
- `\label{eq:vectorfield}`: `Papers.arxiv_2505_07244.inducedTildeFDDE`,
  `Papers.arxiv_2505_07244.inducedDenseResNetField`,
  `Papers.arxiv_2505_07244.denseResNetLayer_eq_eulerDDESeq`,
  `Papers.arxiv_2505_07244.denseResNetMap_eq_eulerDDESeq`,
  `Papers.arxiv_2505_07244.denseResNetLayer_subparam_eq_eulerDDESeq`.
-/

public section

namespace Papers.arxiv_2505_07244

/-! ### 1. Densely Connected Residual Neural Networks (`DenseResNet`) -/

section DenseResNet

/-- Iterative layer sequence $h_0, h_1, \dots, h_L \in \mathbb{R}^m$ of a densely connected
residual neural network (`DenseResNet`) of width $m$ and depth $L$, updated for each
$l \in \{0, \dots, L - 1\}$ according to
$h_{l+1} = h_l + f_{\mathrm{Dense}, l}(h_l, h_{l-1}, \dots, h_0, \theta_{\mathrm{Dense}, l})$.
Here the history tuple `hist : Fin ((l : ℕ) + 1) → Fin m → ℝ` passed to `fDense l` is ordered by
lag `(h_l, h_{l-1}, ..., h_0)`, so `hist i` represents layer $h_{l - i}$. -/
def denseResNetLayer {m L : ℕ} {p : Fin L → ℕ}
    (fDense : ∀ l : Fin L, (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin L, Fin (p l) → ℝ)
    (h₀ : Fin m → ℝ) : Fin (L + 1) → Fin m → ℝ :=
  match L, p, fDense, θDense with
  | 0, _, _, _ => fun _ ↦ h₀
  | L' + 1, _, fDense, θDense =>
    let prev := denseResNetLayer (fun l : Fin L' ↦ fDense l.castSucc)
      (fun l : Fin L' ↦ θDense l.castSucc) h₀
    Fin.snoc (α := fun _ ↦ Fin m → ℝ) prev
      (prev (Fin.last L') +
        fDense (Fin.last L') (fun i ↦ prev i.rev) (θDense (Fin.last L')))

/-- Input-output map $\Phi_\theta : \mathbb{R}^m \to \mathbb{R}^m$, $h_0 \mapsto h_L$, induced by a
depth-$L$ `DenseResNet`. -/
def denseResNetMap {m L : ℕ} {p : Fin L → ℕ}
    (fDense : ∀ l : Fin L, (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin L, Fin (p l) → ℝ)
    (h₀ : Fin m → ℝ) : Fin m → ℝ :=
  denseResNetLayer fDense θDense h₀ (Fin.last L)

theorem denseResNetMap_def {m L : ℕ} {p : Fin L → ℕ}
    (fDense : ∀ l : Fin L, (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin L, Fin (p l) → ℝ) (h₀ : Fin m → ℝ) :
    denseResNetMap fDense θDense h₀ = denseResNetLayer fDense θDense h₀ (Fin.last L) := by
  rfl

@[simp, grind =]
theorem denseResNetLayer_zero {m L : ℕ} {p : Fin L → ℕ}
    (fDense : ∀ l : Fin L, (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin L, Fin (p l) → ℝ) (h₀ : Fin m → ℝ) :
    denseResNetLayer fDense θDense h₀ 0 = h₀ := by
  induction L with
  | zero => rfl
  | succ L' ih =>
    change Fin.snoc (α := fun _ ↦ Fin m → ℝ) _ _ (0 : Fin (L' + 1)).castSucc = h₀
    rw [Fin.snoc_castSucc]
    exact ih _ _

theorem denseResNetLayer_castSucc {m L : ℕ} {p : Fin (L + 1) → ℕ}
    (fDense : ∀ l : Fin (L + 1), (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin (L + 1), Fin (p l) → ℝ) (h₀ : Fin m → ℝ) (k : Fin (L + 1)) :
    denseResNetLayer fDense θDense h₀ k.castSucc =
      denseResNetLayer (fun l : Fin L ↦ fDense l.castSucc)
        (fun l : Fin L ↦ θDense l.castSucc) h₀ k := by
  simp [denseResNetLayer]

/-- Layer-by-layer `DenseResNet` update rule
$h_{l+1} = h_l + f_{\mathrm{Dense}, l}(h_l, h_{l-1}, \dots, h_0, \theta_{\mathrm{Dense}, l})$
for every $l \in \{0, \dots, L - 1\}$. -/
@[simp, grind =]
theorem denseResNetLayer_succ {m L : ℕ} {p : Fin L → ℕ}
    (fDense : ∀ l : Fin L, (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin L, Fin (p l) → ℝ) (h₀ : Fin m → ℝ) (l : Fin L) :
    denseResNetLayer fDense θDense h₀ l.succ =
      denseResNetLayer fDense θDense h₀ l.castSucc +
        fDense l
          (fun i : Fin ((l : ℕ) + 1) ↦
            denseResNetLayer fDense θDense h₀
              (Fin.castLE (Nat.succ_le_succ l.isLt.le) i.rev))
          (θDense l) := by
  induction L with
  | zero => exact l.elim0
  | succ L' ih =>
    refine Fin.lastCases ?_ ?_ l
    · change Fin.snoc (α := fun _ ↦ Fin m → ℝ) _ _ (Fin.last (L' + 1)) =
        Fin.snoc (α := fun _ ↦ Fin m → ℝ) _ _ (Fin.last L').castSucc + _
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      congr 2
      ext i
      have hcast :
          Fin.castLE (Nat.succ_le_succ (Fin.last L').isLt.le) i.rev = i.rev.castSucc := by
        ext
        rfl
      rw [hcast, denseResNetLayer_castSucc]
    · intro l'
      rw [Fin.succ_castSucc, denseResNetLayer_castSucc, denseResNetLayer_castSucc, ih]
      congr 2
      ext i
      have hcast :
          Fin.castLE (Nat.succ_le_succ l'.castSucc.isLt.le) i.rev =
            (Fin.castLE (Nat.succ_le_succ l'.isLt.le) i.rev).castSucc := by
        ext
        rfl
      rw [hcast, denseResNetLayer_castSucc]

@[simp, grind =]
theorem denseResNetMap_zero_depth {m : ℕ} {p : Fin 0 → ℕ}
    (fDense : ∀ l : Fin 0, (Fin ((l : ℕ) + 1) → Fin m → ℝ) → (Fin (p l) → ℝ) → Fin m → ℝ)
    (θDense : ∀ l : Fin 0, Fin (p l) → ℝ) (h₀ : Fin m → ℝ) :
    denseResNetMap fDense θDense h₀ = h₀ := by
  rfl

end DenseResNet

/-! ### 2. Euler Discretization of Differential-Difference Equations -/

section EulerDiscretization

/-- Uniform forward Euler step size $\delta = T / L$ on $[0, T]$ with $L$ layers. -/
noncomputable def eulerStepSize (T : ℝ) (L : ℕ) : ℝ := T / (L : ℝ)

theorem eulerStepSize_def (T : ℝ) (L : ℕ) : eulerStepSize T L = T / (L : ℝ) := by rfl

@[simp]
theorem eulerStepSize_pos {T : ℝ} {L : ℕ} (hT : 0 < T) (hL : 0 < L) : 0 < eulerStepSize T L :=
  div_pos hT (Nat.cast_pos.mpr hL)

@[simp, grind =]
theorem eulerStepSize_mul_length (T : ℝ) {L : ℕ} (hL : L ≠ 0) :
    (L : ℝ) * eulerStepSize T L = T := by
  rw [eulerStepSize, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hL)]

@[simp, grind =]
theorem eulerStepSize_of_mul_step (δ : ℝ) {L : ℕ} (hL : L ≠ 0) :
    eulerStepSize ((L : ℝ) * δ) L = δ := by
  rw [eulerStepSize, mul_div_cancel_left₀ δ (Nat.cast_ne_zero.mpr hL)]

/-- Uniform grid time $t_i = i \delta$ for $i \in \mathbb{Z}$. -/
def eulerGridPoint (δ : ℝ) (i : ℤ) : ℝ := (i : ℝ) * δ

theorem eulerGridPoint_def (δ : ℝ) (i : ℤ) : eulerGridPoint δ i = (i : ℝ) * δ := by rfl

@[simp, grind =]
theorem eulerGridPoint_zero (δ : ℝ) : eulerGridPoint δ 0 = 0 := by simp [eulerGridPoint]

@[simp, grind =]
theorem eulerGridPoint_natCast (δ : ℝ) (l : ℕ) : eulerGridPoint δ (l : ℤ) = (l : ℝ) * δ := by
  simp [eulerGridPoint]

@[simp, grind =]
theorem eulerGridPoint_neg_natCast (δ : ℝ) (r : ℕ) :
    eulerGridPoint δ (-(r : ℤ)) = -(r : ℝ) * δ := by simp [eulerGridPoint]

/-- Auxiliary non-negative-index forward Euler iteration $k \mapsto y_k$ ($k \in \mathbb{N}$)
for a differential-difference equation with initial history $u$ on $(-\infty, 0]$. -/
private noncomputable def eulerDDESeqNat {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => u 0
  | k + 1 =>
    let yk := eulerDDESeqNat δ fDDE τf θ u k
    let delayed : Fin J → Fin m → ℝ := fun j ↦
      let idx : ℤ := ⌊((k : ℝ) * δ - τf j ((k : ℝ) * δ)) / δ⌋
      if idx ≤ 0 then
        u ((idx : ℝ) * δ)
      else
        eulerDDESeqNat δ fDDE τf θ u (min k idx.toNat)
    yk + δ • fDDE yk delayed (θ ((k : ℝ) * δ))
termination_by k => k
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

/-- Discrete forward Euler sequence $y : \mathbb{Z} \to \mathbb{R}^m$ for the
differential-difference equation
$\dot{y}(t) = f_{\mathrm{DDE}}(y(t), y(t - \tau_1(t)), \dots, y(t - \tau_J(t)), \theta(t))$
with step size $\delta$ and initial history $u$:
for $i \le 0$ (in particular $i = -r$, $r \in \{0, \dots, R\}$), $y_i = u(i \delta)$, and for
$l \ge 0$, $y_{l+1} = y_l + \delta f_{\mathrm{DDE}}(y_l, (y_{\alpha_{j, l}})_j, \theta(l \delta))$
whenever $l \delta - \tau_j(l \delta) = \alpha_{j, l} \delta$ with $\alpha_{j, l} \le l$. -/
noncomputable def eulerDDESeq {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ) (i : ℤ) :
    Fin m → ℝ :=
  if i ≤ 0 then
    u ((i : ℝ) * δ)
  else
    eulerDDESeqNat δ fDDE τf θ u i.toNat

@[simp, grind =]
theorem eulerDDESeq_of_nonpos {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ) {i : ℤ} (hi : i ≤ 0) :
    eulerDDESeq δ fDDE τf θ u i = u ((i : ℝ) * δ) := by
  simp [eulerDDESeq, hi]

@[grind =]
theorem eulerDDESeq_zero {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ) :
    eulerDDESeq δ fDDE τf θ u 0 = u 0 := by
  simp [eulerDDESeq]

/-- Initial condition of the forward Euler discretization on negative grid indices:
$y_{-r} = u(-r \delta)$ for every $r \in \mathbb{N}$ (in particular $r \in \{0, \dots, R\}$). -/
@[grind =]
theorem eulerDDESeq_neg_nat {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ) (r : ℕ) :
    eulerDDESeq δ fDDE τf θ u (-(r : ℤ)) = u (-(r : ℝ) * δ) := by
  rw [eulerDDESeq_of_nonpos _ _ _ _ _ (by omega)]
  simp

private theorem eulerDDESeq_natCast_eq_nat {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ) (k : ℕ) :
    eulerDDESeq δ fDDE τf θ u (k : ℤ) = eulerDDESeqNat δ fDDE τf θ u k := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, eulerDDESeq_zero]
    rw [eulerDDESeqNat]
  | succ k' =>
    simp [eulerDDESeq]

/-- Forward Euler step recurrence $y_{l+1} = y_l + \delta f_{\mathrm{DDE}}(y_l,
(y_{\alpha_j})_{j}, \theta(l \delta))$ whenever $\delta \ne 0$ and each delayed time
$l \delta - \tau_j(l \delta)$ equals $\alpha_j \delta$ for an integer $\alpha_j \le l$. -/
theorem eulerDDESeq_succ_of_grid {m J p : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ)
    (l : ℕ) (α : Fin J → ℤ)
    (hle_grid : ∀ j, α j ≤ (l : ℤ))
    (heq_grid : ∀ j, (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (α j : ℝ) * δ) :
    eulerDDESeq δ fDDE τf θ u (((l + 1 : ℕ) : ℤ)) =
      eulerDDESeq δ fDDE τf θ u (l : ℤ) +
        δ • fDDE (eulerDDESeq δ fDDE τf θ u (l : ℤ))
          (fun j ↦ eulerDDESeq δ fDDE τf θ u (α j))
          (θ ((l : ℝ) * δ)) := by
  rw [eulerDDESeq_natCast_eq_nat, eulerDDESeq_natCast_eq_nat]
  conv_lhs => rw [eulerDDESeqNat]
  congr 1
  congr 1
  congr 2
  ext j c
  have hfloor : ⌊((l : ℝ) * δ - τf j ((l : ℝ) * δ)) / δ⌋ = α j := by
    rw [heq_grid j, mul_div_cancel_right₀ (α j : ℝ) hδ, Int.floor_intCast]
  rw [hfloor]
  split_ifs with hle
  · rw [eulerDDESeq_of_nonpos _ _ _ _ _ hle]
  · have hpos : 0 < α j := not_le.mp hle
    have htoNat_le : (α j).toNat ≤ l := by
      have hl := hle_grid j
      omega
    have hcast : (((α j).toNat : ℕ) : ℤ) = α j := Int.toNat_of_nonneg hpos.le
    rw [Nat.min_eq_right htoNat_le, ← eulerDDESeq_natCast_eq_nat, hcast]

end EulerDiscretization

/-! ### 3. Grid-Alignment & Initial-Data Conditions and `DenseResNet` Equivalence -/

section Equivalence

/-- Grid-alignment condition on a family of delay functions $\tau_0, \dots, \tau_{J-1}$ for uniform
step size $\delta$, depth $L$, and maximal discrete delay $R$ ($\tau = R \delta$): for every
$j \in \{0, \dots, J - 1\}$ and $l \in \{0, \dots, L - 1\}$, there exists an integer grid index
$\alpha_{j, l} \in \{-R, \dots, l\}$ such that $l \delta - \tau_j(l \delta) = \alpha_{j, l} \delta$.
-/
def IsGridAlignedDelay {J : ℕ} (R L : ℕ) (δ : ℝ) (τf : Fin J → ℝ → ℝ) : Prop :=
  ∃ α : Fin J → Fin L → ℤ, ∀ (j : Fin J) (l : Fin L),
    (-(R : ℤ) ≤ α j l ∧ α j l ≤ (l : ℤ)) ∧ (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (α j l : ℝ) * δ

theorem isGridAlignedDelay_def {J : ℕ} (R L : ℕ) (δ : ℝ) (τf : Fin J → ℝ → ℝ) :
    IsGridAlignedDelay R L δ τf =
      ∃ α : Fin J → Fin L → ℤ, ∀ (j : Fin J) (l : Fin L),
        (-(R : ℤ) ≤ α j l ∧ α j l ≤ (l : ℤ)) ∧
          (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (α j l : ℝ) * δ := by rfl

@[simp, grind =]
theorem isGridAlignedDelay_iff {J : ℕ} (R L : ℕ) (δ : ℝ) (τf : Fin J → ℝ → ℝ) :
    IsGridAlignedDelay R L δ τf ↔
      ∃ α : Fin J → Fin L → ℤ, ∀ (j : Fin J) (l : Fin L),
        (-(R : ℤ) ≤ α j l ∧ α j l ≤ (l : ℤ)) ∧
          (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (α j l : ℝ) * δ := by rfl

/-- Pointwise assembly criterion: if each delay $\tau_j$ admits a grid index at every step $l$,
then the family $\tau$ satisfies `IsGridAlignedDelay`. -/
theorem isGridAlignedDelay_of_forall {J R L : ℕ} {δ : ℝ} {τf : Fin J → ℝ → ℝ}
    (h : ∀ (j : Fin J) (l : Fin L), ∃ a : ℤ,
      (-(R : ℤ) ≤ a ∧ a ≤ (l : ℤ)) ∧ (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (a : ℝ) * δ) :
    IsGridAlignedDelay R L δ τf := by
  choose α hα using h; exact ⟨α, hα⟩

/-- Uniqueness of the discretization grid index $\alpha_{j, l}$ whenever $\delta \ne 0$. -/
theorem discretization_index_unique {δ : ℝ} (hδ : δ ≠ 0) {t τval : ℝ} {a₁ a₂ : ℤ}
    (h₁ : t - τval = (a₁ : ℝ) * δ) (h₂ : t - τval = (a₂ : ℝ) * δ) : a₁ = a₂ := by
  have hmul : (a₁ : ℝ) * δ = (a₂ : ℝ) * δ := h₁.symm.trans h₂
  exact_mod_cast mul_right_cancel₀ hδ hmul

/-- Non-negative grid-lag (one-point initial-data) condition: every delayed grid evaluation
$l \delta - \tau_j(l \delta)$ remains in $[0, \infty)$, so no grid points with negative indices are
accessed. -/
def HasNonnegGridLags {J : ℕ} (L : ℕ) (δ : ℝ) (τf : Fin J → ℝ → ℝ) : Prop :=
  ∀ (j : Fin J) (l : Fin L), 0 ≤ (l : ℝ) * δ - τf j ((l : ℝ) * δ)

theorem hasNonnegGridLags_def {J : ℕ} (L : ℕ) (δ : ℝ) (τf : Fin J → ℝ → ℝ) :
    HasNonnegGridLags L δ τf = ∀ (j : Fin J) (l : Fin L), 0 ≤ (l : ℝ) * δ - τf j ((l : ℝ) * δ) :=
  by rfl

@[simp, grind =]
theorem hasNonnegGridLags_iff {J : ℕ} (L : ℕ) (δ : ℝ) (τf : Fin J → ℝ → ℝ) :
    HasNonnegGridLags L δ τf ↔ ∀ (j : Fin J) (l : Fin L), 0 ≤ (l : ℝ) * δ - τf j ((l : ℝ) * δ) :=
  by rfl

/-- Under `IsGridAlignedDelay`, `HasNonnegGridLags`, and $\delta > 0$, every grid index
$\alpha_{j, l}$ satisfies $0 \le \alpha_{j, l} \le l$. -/
theorem nonneg_of_isGridAlignedDelay_of_hasNonnegGridLags {J R L : ℕ} {δ : ℝ}
    {τf : Fin J → ℝ → ℝ} {α : Fin J → Fin L → ℤ} (hδ : 0 < δ)
    (hα : ∀ (j : Fin J) (l : Fin L),
      (-(R : ℤ) ≤ α j l ∧ α j l ≤ (l : ℤ)) ∧
        (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (α j l : ℝ) * δ)
    (hOne : HasNonnegGridLags L δ τf) (j : Fin J) (l : Fin L) :
    0 ≤ α j l ∧ α j l ≤ (l : ℤ) := by
  obtain ⟨⟨_, hle⟩, heq⟩ := hα j l
  have ha : (0 : ℝ) ≤ (α j l : ℝ) := nonneg_of_mul_nonneg_left (heq ▸ hOne j l) hδ
  exact ⟨by exact_mod_cast ha, hle⟩

/-- Combined consequence of `IsGridAlignedDelay` and `HasNonnegGridLags` for $\delta > 0$: there
exist grid indices $\alpha_{j, l} \in \{0, \dots, l\}$ witnessing
$l \delta - \tau_j(l \delta) = \alpha_{j, l} \delta$. -/
theorem exists_nonneg_grid_indices_of_hasNonnegGridLags {J R L : ℕ} {δ : ℝ}
    {τf : Fin J → ℝ → ℝ} (hδ : 0 < δ) (hDisc : IsGridAlignedDelay R L δ τf)
    (hOne : HasNonnegGridLags L δ τf) :
    ∃ α : Fin J → Fin L → ℤ, ∀ (j : Fin J) (l : Fin L),
      (0 ≤ α j l ∧ α j l ≤ (l : ℤ)) ∧ (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (α j l : ℝ) * δ := by
  rcases hDisc with ⟨α, hα⟩
  exact ⟨α, fun j l ↦
    ⟨nonneg_of_isGridAlignedDelay_of_hasNonnegGridLags hδ hα hOne j l, (hα j l).2⟩⟩

/-- Constant initial-data function $c_{h_0}(t) = h_0$ on $\mathbb{R}$ (restricting to $[-\tau, 0]$
as constant history). -/
def constInitialData {m : ℕ} (h₀ : Fin m → ℝ) : ℝ → Fin m → ℝ := fun _ ↦ h₀

theorem constInitialData_def {m : ℕ} (h₀ : Fin m → ℝ) : constInitialData h₀ = fun _ ↦ h₀ := by rfl

@[simp, grind =]
theorem constInitialData_apply {m : ℕ} (h₀ : Fin m → ℝ) (t : ℝ) : constInitialData h₀ t = h₀ := by
  rfl

@[grind =]
theorem eulerDDESeq_of_nonpos_constInitialData {m J p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (h₀ : Fin m → ℝ) {i : ℤ} (hi : i ≤ 0) :
    eulerDDESeq δ fDDE τf θ (constInitialData h₀) i = h₀ := by simp [hi]

/-- Clamped non-negative layer index $\tilde{\alpha}_{j, l} = \min(l, \max(0, \lfloor (l\delta -
\tau_j(l\delta)) / \delta \rfloor))$ in $\{0, \dots, l\}$ used to map delayed grid evaluations onto
layers $(h_l, h_{l-1}, \dots, h_0)$. -/
noncomputable def clampedGridLayerIndex {J : ℕ} (δ : ℝ) (τf : Fin J → ℝ → ℝ)
    (l : ℕ) (j : Fin J) : ℕ :=
  min l (max 0 ⌊((l : ℝ) * δ - τf j ((l : ℝ) * δ)) / δ⌋).toNat

theorem clampedGridLayerIndex_le {J : ℕ} (δ : ℝ) (τf : Fin J → ℝ → ℝ) (l : ℕ) (j : Fin J) :
    clampedGridLayerIndex δ τf l j ≤ l := Nat.min_le_left l _

theorem clampedGridLayerIndex_eq_of_grid {J : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (τf : Fin J → ℝ → ℝ) (l : ℕ) (j : Fin J) {a : ℤ}
    (ha_le : a ≤ (l : ℤ)) (ha_eq : (l : ℝ) * δ - τf j ((l : ℝ) * δ) = (a : ℝ) * δ) :
    (clampedGridLayerIndex δ τf l j : ℤ) = max 0 a := by
  rw [clampedGridLayerIndex, ha_eq, mul_div_cancel_right₀ (a : ℝ) hδ, Int.floor_intCast]; omega

/-- Reordered/merged layer vector field $\tilde{f}_{\mathrm{DDE}, l}(h_l, h_{l-1}, \dots, h_0,
\theta_l)$ induced by $f_{\mathrm{DDE}}$ and the delay family $\tau$. -/
noncomputable def inducedTildeFDDE {m J L p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (l : Fin L)
    (hist : Fin ((l : ℕ) + 1) → Fin m → ℝ) (θl : Fin p → ℝ) : Fin m → ℝ :=
  fDDE (hist 0)
    (fun j ↦ hist ⟨(l : ℕ) - clampedGridLayerIndex δ τf (l : ℕ) j, Nat.sub_lt_succ (l : ℕ) _⟩) θl

theorem inducedTildeFDDE_def {m J L p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (l : Fin L)
    (hist : Fin ((l : ℕ) + 1) → Fin m → ℝ) (θl : Fin p → ℝ) :
    inducedTildeFDDE δ fDDE τf l hist θl =
      fDDE (hist 0)
        (fun j ↦ hist ⟨(l : ℕ) - clampedGridLayerIndex δ τf (l : ℕ) j, Nat.sub_lt_succ (l : ℕ) _⟩)
        θl := by rfl

/-- Induced `DenseResNet` layer activation
$f_{\mathrm{Dense}, l}(h_l, \dots, h_0, \theta_l) = \delta \tilde{f}_{\mathrm{DDE}, l}(h_l,
\dots, h_0, \theta_l)$. -/
noncomputable def inducedDenseResNetField {m J L p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (l : Fin L)
    (hist : Fin ((l : ℕ) + 1) → Fin m → ℝ) (θl : Fin p → ℝ) : Fin m → ℝ :=
  δ • inducedTildeFDDE δ fDDE τf l hist θl

theorem inducedDenseResNetField_def {m J L p : ℕ} (δ : ℝ)
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (l : Fin L)
    (hist : Fin ((l : ℕ) + 1) → Fin m → ℝ) (θl : Fin p → ℝ) :
    inducedDenseResNetField δ fDDE τf l hist θl =
      δ • inducedTildeFDDE δ fDDE τf l hist θl := by rfl

/-- Exact trajectory equivalence between the forward Euler discretization of a
differential-difference equation and the induced `DenseResNet`: under `IsGridAlignedDelay`,
$\delta > 0$, and either `HasNonnegGridLags` or constant initial data $u = c_{u(0)}$, every layer
$h_k$ ($k \in \{0, \dots, L\}$) of the induced `DenseResNet` equals the Euler grid state $y_k$. -/
theorem denseResNetLayer_eq_eulerDDESeq {m J R L p : ℕ} {δ : ℝ}
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ)
    (hδ : 0 < δ)
    (hDisc : IsGridAlignedDelay R L δ τf)
    (hInit : HasNonnegGridLags L δ τf ∨ u = constInitialData (u 0))
    (k : Fin (L + 1)) :
    denseResNetLayer (p := fun _ ↦ p)
        (inducedDenseResNetField δ fDDE τf) (fun l : Fin L ↦ θ ((l : ℝ) * δ)) (u 0) k =
      eulerDDESeq δ fDDE τf θ u (k : ℤ) := by
  rcases hDisc with ⟨α, hα⟩
  obtain ⟨kval, hkval⟩ := k
  induction kval using Nat.strong_induction_on with
  | ind kval ih =>
    cases kval with
    | zero =>
      change denseResNetLayer _ _ (u 0) 0 = eulerDDESeq δ fDDE τf θ u 0
      simp
    | succ l =>
      let lFin : Fin L := ⟨l, Nat.lt_of_succ_lt_succ hkval⟩
      have hk_eq : (⟨l + 1, hkval⟩ : Fin (L + 1)) = lFin.succ := rfl
      rw [hk_eq, denseResNetLayer_succ]
      have hprev_all : ∀ q : Fin (l + 1),
          denseResNetLayer (p := fun _ ↦ p)
            (inducedDenseResNetField δ fDDE τf) (fun l' : Fin L ↦ θ ((l' : ℝ) * δ)) (u 0)
              (Fin.castLE (Nat.succ_le_succ lFin.isLt.le) q) =
            eulerDDESeq δ fDDE τf θ u (q : ℤ) := by
        intro q
        exact ih q.val q.isLt (Nat.lt_trans q.isLt hkval)
      have hl_eq :
          denseResNetLayer (p := fun _ ↦ p)
            (inducedDenseResNetField δ fDDE τf) (fun l' : Fin L ↦ θ ((l' : ℝ) * δ)) (u 0)
              lFin.castSucc =
            eulerDDESeq δ fDDE τf θ u (l : ℤ) :=
        ih l (Nat.lt_succ_self l) (Nat.lt_of_succ_lt hkval)
      rw [hl_eq]
      have heuler := eulerDDESeq_succ_of_grid hδ.ne' fDDE τf θ u l (fun j ↦ α j lFin)
        (fun j ↦ (hα j lFin).1.2) (fun j ↦ (hα j lFin).2)
      change _ = eulerDDESeq δ fDDE τf θ u (((l + 1 : ℕ) : ℤ))
      rw [heuler]
      congr 1
      rw [inducedDenseResNetField, inducedTildeFDDE]
      congr 1
      have h0 :
          denseResNetLayer (p := fun _ ↦ p)
            (inducedDenseResNetField δ fDDE τf) (fun l' : Fin L ↦ θ ((l' : ℝ) * δ)) (u 0)
              (Fin.castLE (Nat.succ_le_succ lFin.isLt.le) (0 : Fin (l + 1)).rev) =
            eulerDDESeq δ fDDE τf θ u (l : ℤ) := by
        have hrev0 : ((0 : Fin (l + 1)).rev : ℕ) = l := by simp [Fin.rev]
        simpa [hrev0] using hprev_all (0 : Fin (l + 1)).rev
      rw [h0]
      congr 2
      ext j c
      have hclamp := clampedGridLayerIndex_eq_of_grid hδ.ne' τf l j
        (hα j lFin).1.2 (hα j lFin).2
      let q : Fin (l + 1) :=
        (⟨l - clampedGridLayerIndex δ τf l j, Nat.sub_lt_succ l _⟩ : Fin (l + 1)).rev
      have hq_val : ((q : ℕ) : ℤ) = max 0 (α j lFin) := by
        have hle := clampedGridLayerIndex_le δ τf l j
        simp only [q, Fin.val_rev]
        omega
      have hhist_eq := hprev_all q
      have hrev_q :
          (⟨l - clampedGridLayerIndex δ τf l j, Nat.sub_lt_succ l _⟩ : Fin (l + 1)).rev = q :=
        rfl
      rw [hrev_q, hhist_eq, hq_val]
      rcases hInit with hOne | hConst
      · have hnn := (nonneg_of_isGridAlignedDelay_of_hasNonnegGridLags hδ hα hOne j lFin).1
        rw [max_eq_right hnn]
      · by_cases hnn : 0 ≤ α j lFin
        · rw [max_eq_right hnn]
        · have hneg : α j lFin ≤ 0 := by omega
          rw [max_eq_left hneg, eulerDDESeq_zero, eulerDDESeq_of_nonpos _ _ _ _ _ hneg]
          have hu_neg := congr_fun hConst ((α j lFin : ℝ) * δ)
          simp only [constInitialData_apply] at hu_neg
          exact congr_fun hu_neg.symm c

/-- Output-layer equivalence: under `IsGridAlignedDelay`, $\delta > 0$, and either
`HasNonnegGridLags` or constant initial history $u = c_{u(0)}$, the `DenseResNet` input-output map
evaluates to the terminal Euler state $y_L$. -/
theorem denseResNetMap_eq_eulerDDESeq {m J R L p : ℕ} {δ : ℝ}
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ)
    (hδ : 0 < δ)
    (hDisc : IsGridAlignedDelay R L δ τf)
    (hInit : HasNonnegGridLags L δ τf ∨ u = constInitialData (u 0)) :
    denseResNetMap (p := fun _ ↦ p)
        (inducedDenseResNetField δ fDDE τf) (fun l : Fin L ↦ θ ((l : ℝ) * δ)) (u 0) =
      eulerDDESeq δ fDDE τf θ u (L : ℤ) := by
  simpa [denseResNetMap] using
    denseResNetLayer_eq_eulerDDESeq fDDE τf θ u hδ hDisc hInit (Fin.last L)

/-- Sub-parameter specialization ($p_l \le p$): when at each layer $l \in \{0, \dots, L - 1\}$ the
active parameter vector $\theta_{\mathrm{Dense}, l} \in \mathbb{R}^{p_l}$ is extracted from
$\theta(l \delta)$ and lifted back to $\mathbb{R}^p$ without altering $f_{\mathrm{DDE}}$ at step
$l$, the resulting variable-parameter `DenseResNet` trajectory coincides with the Euler
discretization. -/
theorem denseResNetLayer_subparam_eq_eulerDDESeq {m J R L p : ℕ} {pDense : Fin L → ℕ} {δ : ℝ}
    (fDDE : (Fin m → ℝ) → (Fin J → Fin m → ℝ) → (Fin p → ℝ) → Fin m → ℝ)
    (τf : Fin J → ℝ → ℝ) (θ : ℝ → Fin p → ℝ) (u : ℝ → Fin m → ℝ)
    (extractParam : ∀ l : Fin L, (Fin p → ℝ) → (Fin (pDense l) → ℝ))
    (liftParam : ∀ l : Fin L, (Fin (pDense l) → ℝ) → (Fin p → ℝ))
    (hlift : ∀ (l : Fin L) (y₀ : Fin m → ℝ) (d : Fin J → Fin m → ℝ),
      fDDE y₀ d (liftParam l (extractParam l (θ ((l : ℝ) * δ)))) =
        fDDE y₀ d (θ ((l : ℝ) * δ)))
    (hδ : 0 < δ)
    (hDisc : IsGridAlignedDelay R L δ τf)
    (hInit : HasNonnegGridLags L δ τf ∨ u = constInitialData (u 0))
    (k : Fin (L + 1)) :
    denseResNetLayer
        (fun l hist θSub ↦ inducedDenseResNetField δ fDDE τf l hist (liftParam l θSub))
        (fun l ↦ extractParam l (θ ((l : ℝ) * δ))) (u 0) k =
      eulerDDESeq δ fDDE τf θ u (k : ℤ) := by
  suffices hsame :
      ∀ q : Fin (L + 1),
        denseResNetLayer
          (fun l hist θSub ↦ inducedDenseResNetField δ fDDE τf l hist (liftParam l θSub))
          (fun l ↦ extractParam l (θ ((l : ℝ) * δ))) (u 0) q =
        denseResNetLayer (p := fun _ ↦ p)
          (inducedDenseResNetField δ fDDE τf) (fun l ↦ θ ((l : ℝ) * δ)) (u 0) q by
    rw [hsame k, denseResNetLayer_eq_eulerDDESeq fDDE τf θ u hδ hDisc hInit k]
  intro ⟨q, hq⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    cases q with
    | zero =>
      change denseResNetLayer _ _ (u 0) 0 = denseResNetLayer _ _ (u 0) 0
      simp
    | succ l =>
      let lFin : Fin L := ⟨l, Nat.lt_of_succ_lt_succ hq⟩
      have hq_eq : (⟨l + 1, hq⟩ : Fin (L + 1)) = lFin.succ := rfl
      have hcs_eq : lFin.castSucc = ⟨l, Nat.lt_of_succ_lt hq⟩ := rfl
      rw [hq_eq, denseResNetLayer_succ, denseResNetLayer_succ, hcs_eq,
        ih l (Nat.lt_succ_self l) (Nat.lt_of_succ_lt hq)]
      congr 1
      have hhist :
          (fun i : Fin (l + 1) ↦
            denseResNetLayer
              (fun l' hist θSub ↦ inducedDenseResNetField δ fDDE τf l' hist (liftParam l' θSub))
              (fun l' ↦ extractParam l' (θ ((l' : ℝ) * δ))) (u 0)
              (Fin.castLE (Nat.succ_le_succ lFin.isLt.le) i.rev)) =
          (fun i : Fin (l + 1) ↦
            denseResNetLayer (p := fun _ ↦ p)
              (inducedDenseResNetField δ fDDE τf) (fun l' ↦ θ ((l' : ℝ) * δ)) (u 0)
              (Fin.castLE (Nat.succ_le_succ lFin.isLt.le) i.rev)) := by
        ext i c
        exact congr_fun (ih i.rev.val i.rev.isLt (Nat.lt_trans i.rev.isLt hq)) c
      rw [hhist, inducedDenseResNetField, inducedDenseResNetField,
        inducedTildeFDDE, inducedTildeFDDE, hlift lFin]

end Equivalence

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-degenerate intended-domain witness for `denseResNetMap_eq_eulerDDESeq` under
`HasNonnegGridLags`: a width-$2$, depth-$2$, two-delay system with step size $\delta = 1$ whose
second delay accesses an earlier layer ($l = 1 \mapsto \alpha = 0$) while avoiding negative grid
indices, and whose terminal state differs from $u(0)$. -/
theorem exists_hasNonnegGridLags_equivalence_witness :
    ∃ (fDDE : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (τf : Fin 2 → ℝ → ℝ) (θ : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 2 → ℝ),
      IsGridAlignedDelay 1 2 1 τf ∧ HasNonnegGridLags 2 1 τf ∧
        denseResNetMap (p := fun _ ↦ 1)
            (inducedDenseResNetField 1 fDDE τf) (fun l : Fin 2 ↦ θ ((l : ℝ) * 1)) (u 0) =
          eulerDDESeq 1 fDDE τf θ u 2 ∧
        denseResNetMap (p := fun _ ↦ 1)
            (inducedDenseResNetField 1 fDDE τf) (fun l : Fin 2 ↦ θ ((l : ℝ) * 1)) (u 0) ≠ u 0 := by
  let fDDE : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ :=
    fun y d θl ↦ ![y 0 + d 1 1 + θl 0, 1]
  let τf : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun t ↦ if t ≤ 0 then 0 else 1]
  let θ : ℝ → Fin 1 → ℝ := fun _ ↦ ![1]
  let u : ℝ → Fin 2 → ℝ := fun t ↦ ![t + 1, 2]
  have hDisc : IsGridAlignedDelay 1 2 1 τf :=
    ⟨![![0, 1], ![0, 0]], fun j l ↦ by fin_cases j <;> fin_cases l <;> simp [τf]; norm_num⟩
  have hLag : HasNonnegGridLags 2 1 τf := fun j l ↦ by
    fin_cases j <;> fin_cases l <;> simp [τf]; norm_num
  refine ⟨fDDE, τf, θ, u, hDisc, hLag,
    denseResNetMap_eq_eulerDDESeq fDDE τf θ u zero_lt_one hDisc (Or.inl hLag), fun hEq ↦ ?_⟩
  let layer := denseResNetLayer (p := fun _ ↦ 1)
    (inducedDenseResNetField 1 fDDE τf) (fun l : Fin 2 ↦ θ ((l : ℝ) * 1)) (u 0)
  have h0 : layer 0 1 = 2 := by simp [layer, u]
  have h1 : layer 1 1 = 3 := by
    have hs := congr_fun (denseResNetLayer_succ (p := fun _ ↦ 1)
      (inducedDenseResNetField 1 fDDE τf) (fun l : Fin 2 ↦ θ ((l : ℝ) * 1)) (u 0) 0) 1
    change layer 1 1 = layer 0 1 + _ at hs
    rw [hs, h0]; simp [inducedDenseResNetField, inducedTildeFDDE, fDDE]; norm_num
  have h2 : layer (Fin.last 2) 1 = 4 := by
    have hs := congr_fun (denseResNetLayer_succ (p := fun _ ↦ 1)
      (inducedDenseResNetField 1 fDDE τf) (fun l : Fin 2 ↦ θ ((l : ℝ) * 1)) (u 0) 1) 1
    change layer (Fin.last 2) 1 = layer 1 1 + _ at hs
    rw [hs, h1]; simp [inducedDenseResNetField, inducedTildeFDDE, fDDE]; norm_num
  have hEq1 : layer (Fin.last 2) 1 = u 0 1 := congr_fun hEq 1
  rw [h2] at hEq1; simp [u] at hEq1

/-- Non-degenerate intended-domain witness for `denseResNetLayer_subparam_eq_eulerDDESeq` under
`constInitialData` when `HasNonnegGridLags` fails ($p_0 = 1 < p = 2$, $p_1 = 2$, constant delay
$\tau_0(t) = 1$ accessing negative grid index $\alpha_{0, 0} = -1$, non-constant evolution). -/
theorem exists_constInitialData_subparam_witness :
    let pDense : Fin 2 → ℕ := fun l ↦ (l : ℕ) + 1
    ∃ (fDDE : (Fin 2 → ℝ) → (Fin 1 → Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (τf : Fin 1 → ℝ → ℝ) (θ : ℝ → Fin 2 → ℝ) (h₀ : Fin 2 → ℝ)
      (extractParam : ∀ l : Fin 2, (Fin 2 → ℝ) → (Fin (pDense l) → ℝ))
      (liftParam : ∀ l : Fin 2, (Fin (pDense l) → ℝ) → (Fin 2 → ℝ)),
      IsGridAlignedDelay 1 2 1 τf ∧ ¬ HasNonnegGridLags 2 1 τf ∧
        (∀ (l : Fin 2) (y₀ : Fin 2 → ℝ) (d : Fin 1 → Fin 2 → ℝ),
          fDDE y₀ d (liftParam l (extractParam l (θ ((l : ℝ) * 1)))) =
            fDDE y₀ d (θ ((l : ℝ) * 1))) ∧
        denseResNetLayer
            (fun l hist θSub ↦ inducedDenseResNetField 1 fDDE τf l hist (liftParam l θSub))
            (fun l ↦ extractParam l (θ ((l : ℝ) * 1))) h₀ (Fin.last 2) =
          eulerDDESeq 1 fDDE τf θ (constInitialData h₀) 2 ∧
        eulerDDESeq 1 fDDE τf θ (constInitialData h₀) 2 ≠ h₀ := by
  intro pDense
  let fDDE : (Fin 2 → ℝ) → (Fin 1 → Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun _ d θl ↦ ![d 0 0 + θl 0 + θl 1, 1]
  let τf : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
  let θ : ℝ → Fin 2 → ℝ := fun t ↦ if t ≤ 0 then ![3, 0] else ![1, 2]
  let h₀ : Fin 2 → ℝ := ![2, 0]
  let extractParam : ∀ l : Fin 2, (Fin 2 → ℝ) → (Fin (pDense l) → ℝ) :=
    fun l θl i ↦ θl (Fin.castLE (Nat.succ_le_of_lt l.isLt) i)
  let liftParam : ∀ l : Fin 2, (Fin (pDense l) → ℝ) → (Fin 2 → ℝ) :=
    fun l θSub j ↦ if hj : (j : ℕ) < pDense l then θSub ⟨j, hj⟩ else 0
  have hDisc : IsGridAlignedDelay 1 2 1 τf :=
    ⟨![![-1, 0]], fun j l ↦ by fin_cases j; fin_cases l <;> simp [τf]⟩
  have hNotLag : ¬ HasNonnegGridLags 2 1 τf := fun hLag ↦ by
    have h0 := hLag 0 0; simp [τf] at h0; linarith
  have hlift : ∀ (l : Fin 2) (y₀ : Fin 2 → ℝ) (d : Fin 1 → Fin 2 → ℝ),
      fDDE y₀ d (liftParam l (extractParam l (θ ((l : ℝ) * 1)))) =
        fDDE y₀ d (θ ((l : ℝ) * 1)) := fun l y₀ d ↦ by
    ext c; fin_cases c <;> fin_cases l <;> simp [fDDE, liftParam, extractParam, pDense, θ]
  have hEq :
      denseResNetLayer
          (fun l hist θSub ↦ inducedDenseResNetField 1 fDDE τf l hist (liftParam l θSub))
          (fun l ↦ extractParam l (θ ((l : ℝ) * 1))) h₀ (Fin.last 2) =
        eulerDDESeq 1 fDDE τf θ (constInitialData h₀) 2 := by
    simpa using denseResNetLayer_subparam_eq_eulerDDESeq fDDE τf θ (constInitialData h₀)
      extractParam liftParam hlift zero_lt_one hDisc (Or.inr rfl) (Fin.last 2)
  refine ⟨fDDE, τf, θ, h₀, extractParam, liftParam, hDisc, hNotLag, hlift, hEq, ?_⟩
  rw [← hEq]; intro hZero
  let layer := denseResNetLayer
    (fun l hist θSub ↦ inducedDenseResNetField 1 fDDE τf l hist (liftParam l θSub))
    (fun l ↦ extractParam l (θ ((l : ℝ) * 1))) h₀
  have h0 : layer 0 1 = 0 := by simp [layer, h₀]
  have h1 : layer 1 1 = 1 := by
    have hs := congr_fun (denseResNetLayer_succ
      (fun l hist θSub ↦ inducedDenseResNetField 1 fDDE τf l hist (liftParam l θSub))
      (fun l ↦ extractParam l (θ ((l : ℝ) * 1))) h₀ 0) 1
    change layer 1 1 = layer 0 1 + _ at hs
    rw [hs, h0]; simp [inducedDenseResNetField, inducedTildeFDDE, fDDE]
  have h2 : layer (Fin.last 2) 1 = 2 := by
    have hs := congr_fun (denseResNetLayer_succ
      (fun l hist θSub ↦ inducedDenseResNetField 1 fDDE τf l hist (liftParam l θSub))
      (fun l ↦ extractParam l (θ ((l : ℝ) * 1))) h₀ 1) 1
    change layer (Fin.last 2) 1 = layer 1 1 + _ at hs
    rw [hs, h1]; simp [inducedDenseResNetField, inducedTildeFDDE, fDDE]; norm_num
  have hEq1 : layer (Fin.last 2) 1 = h₀ 1 := congr_fun hZero 1
  rw [h2] at hEq1; simp [h₀] at hEq1

end NonVacuity

end Papers.arxiv_2505_07244

end

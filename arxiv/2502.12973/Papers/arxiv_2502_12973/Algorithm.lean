module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marino Kühne, Panagiotis D. Grontas, Giulia
   De Pasquale, Giuseppe Belgioioso, Florian Dörfler, John Lygeros, "Optimizing Social Network
   Interventions via Hypergradient-Based Recommender System Design", arXiv:2502.12973 (v1),
   https://arxiv.org/abs/2502.12973. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Papers.arxiv_2502_12973.Sensitivity

/-!
# Euclidean Projection and the BeeRS Algorithm

This module formalizes the Euclidean projection operator $\Pi_{\mathcal{W}}$ (Section 1 Notation)
and Algorithm 1 (`BeeRS`, Section 3.2, Equations (7)–(9)) of Kühne et al., *Optimizing Social
Network Interventions via Hypergradient-Based Recommender System Design* (`arXiv:2502.12973v1`).

## Main definitions and results

* `Papers.«arxiv-2502.12973».euclidProj`: Euclidean projection $\Pi_{\mathcal{W}}[w]$ onto a
  nonempty closed convex constraint set $\mathcal{W} \subseteq \mathbb{R}^m$.
* `Papers.«arxiv-2502.12973».euclidProj_mem`,
  `Papers.«arxiv-2502.12973».euclidProj_inner_le_zero`,
  `Papers.«arxiv-2502.12973».eq_euclidProj_iff`,
  `Papers.«arxiv-2502.12973».euclidProj_sq_dist_le`,
  `Papers.«arxiv-2502.12973».euclidProj_eq_self_iff`,
  `Papers.«arxiv-2502.12973».euclidProj_nonexpansive`: existence, uniqueness, variational
  characterization, minimum-distance optimality, fixed-point property, and nonexpansiveness of
  $\Pi_{\mathcal{W}}$.
* `Papers.«arxiv-2502.12973».beersStep`, `Papers.«arxiv-2502.12973».beersOrbit`,
  `Papers.«arxiv-2502.12973».beersRelTol`: projected gradient descent with momentum (`BeeRS`,
  Algorithm 1, Equation (7)) and its relative objective stopping criterion
  $\zeta^{(k)} \le \varepsilon$.
* `Papers.«arxiv-2502.12973».beersOrbit_weight_mem`,
  `Papers.«arxiv-2502.12973».beersOrbit_momentum_succ`,
  `Papers.«arxiv-2502.12973».beersOrbit_stationary_of_fixed`: feasibility invariance of iterates
  $w^{(k)} \in \mathcal{W} \subseteq \mathcal{B}$, closed-form momentum accumulation, and
  first-order variational stationarity at fixed points.
-/

namespace Papers.arxiv_2502_12973

public section

open Finset
open scoped BigOperators RealInnerProductSpace

section EuclideanProjection

private def l2Set {n : ℕ} (W : Set (OffDiag n → ℝ)) : Set (EuclideanSpace ℝ (OffDiag n)) :=
  WithLp.ofLp ⁻¹' W

private lemma l2Set_nonempty {n : ℕ} {W : Set (OffDiag n → ℝ)} (hW : W.Nonempty) :
    (l2Set W).Nonempty :=
  hW.preimage (WithLp.equiv 2 (OffDiag n → ℝ)).surjective

private lemma l2Set_isClosed {n : ℕ} {W : Set (OffDiag n → ℝ)} (hW : IsClosed W) :
    IsClosed (l2Set W) :=
  hW.preimage (PiLp.continuous_ofLp 2 (fun _ : OffDiag n => ℝ))

private lemma l2Set_convex {n : ℕ} {W : Set (OffDiag n → ℝ)} (hW : Convex ℝ W) :
    Convex ℝ (l2Set W) :=
  hW.linear_preimage (WithLp.linearEquiv 2 ℝ (OffDiag n → ℝ)).toLinearMap

/-- Euclidean projection
$\Pi_{\mathcal{W}}[w] = \arg\min_{z \in \mathcal{W}} \lVert z - w\rVert_2^2$ onto a nonempty closed
convex set $\mathcal{W} \subseteq \mathbb{R}^m$ (returning $w$ otherwise). -/
noncomputable def euclidProj {n : ℕ} (W : Set (OffDiag n → ℝ)) (w : OffDiag n → ℝ) :
    OffDiag n → ℝ := by
  classical
  exact if h : W.Nonempty ∧ IsClosed W ∧ Convex ℝ W then
    WithLp.ofLp
      (exists_norm_eq_iInf_of_complete_convex
        (l2Set_nonempty h.1) (l2Set_isClosed h.2.1).isComplete (l2Set_convex h.2.2)
        (WithLp.toLp 2 w)).choose
  else w

private lemma euclidProj_eq_choose {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W) (w : OffDiag n → ℝ) :
    euclidProj W w =
      WithLp.ofLp
        (exists_norm_eq_iInf_of_complete_convex
          (l2Set_nonempty hne) (l2Set_isClosed hclosed).isComplete (l2Set_convex hconv)
          (WithLp.toLp 2 w)).choose := by
  have h : W.Nonempty ∧ IsClosed W ∧ Convex ℝ W := ⟨hne, hclosed, hconv⟩
  unfold euclidProj
  split_ifs
  rfl

theorem euclidProj_mem_of_closed_convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W) (w : OffDiag n → ℝ) :
    euclidProj W w ∈ W := by
  rw [euclidProj_eq_choose hne hclosed hconv w]
  exact (exists_norm_eq_iInf_of_complete_convex
    (l2Set_nonempty hne) (l2Set_isClosed hclosed).isComplete (l2Set_convex hconv)
    (WithLp.toLp 2 w)).choose_spec.1

theorem euclidProj_mem {n : ℕ} {W : Set (OffDiag n → ℝ)} (hW : IsAdmissibleConstraintSet n W)
    (w : OffDiag n → ℝ) :
    euclidProj W w ∈ W :=
  euclidProj_mem_of_closed_convex hW.nonempty hW.isClosed hW.convex w

/-- Variational inequality characterizing the Euclidean projection $\Pi_{\mathcal{W}}[w]$:
$\langle w - \Pi_{\mathcal{W}}[w],\, z - \Pi_{\mathcal{W}}[w] \rangle \le 0$ for all
$z \in \mathcal{W}$. -/
theorem euclidProj_inner_le_zero_of_closed_convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W) (w : OffDiag n → ℝ)
    {z : OffDiag n → ℝ} (hz : z ∈ W) :
    ∑ e : OffDiag n, (w e - euclidProj W w e) * (z e - euclidProj W w e) ≤ 0 := by
  let hex := exists_norm_eq_iInf_of_complete_convex
    (l2Set_nonempty hne) (l2Set_isClosed hclosed).isComplete (l2Set_convex hconv)
    (WithLp.toLp 2 w)
  have hinner :=
    (norm_eq_iInf_iff_real_inner_le_zero (l2Set_convex hconv) hex.choose_spec.1).mp
      hex.choose_spec.2 (WithLp.toLp 2 z) hz
  rw [euclidProj_eq_choose hne hclosed hconv w]
  simpa [PiLp.inner_apply, mul_comm] using hinner

theorem euclidProj_inner_le_zero {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (w : OffDiag n → ℝ)
    {z : OffDiag n → ℝ} (hz : z ∈ W) :
    ∑ e : OffDiag n, (w e - euclidProj W w e) * (z e - euclidProj W w e) ≤ 0 :=
  euclidProj_inner_le_zero_of_closed_convex hW.nonempty hW.isClosed hW.convex w hz

/-- Uniqueness and variational characterization of $\Pi_{\mathcal{W}}[w]$. -/
theorem eq_euclidProj_iff_of_closed_convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W)
    {w p : OffDiag n → ℝ} :
    p = euclidProj W w ↔
      p ∈ W ∧ ∀ z ∈ W, ∑ e : OffDiag n, (w e - p e) * (z e - p e) ≤ 0 := by
  refine ⟨fun hp => hp ▸ ⟨euclidProj_mem_of_closed_convex hne hclosed hconv w,
    fun _ hz => euclidProj_inner_le_zero_of_closed_convex hne hclosed hconv w hz⟩, ?_⟩
  rintro ⟨hpW, hpVI⟩
  set q := euclidProj W w
  have hqW : q ∈ W := euclidProj_mem_of_closed_convex hne hclosed hconv w
  have h1 := hpVI q hqW
  have h2 := euclidProj_inner_le_zero_of_closed_convex hne hclosed hconv w hpW
  have hsum_nonpos : ∑ e : OffDiag n, (p e - q e) ^ 2 ≤ 0 := by
    have hid : ∑ e : OffDiag n, (p e - q e) ^ 2 =
        (∑ e : OffDiag n, (w e - p e) * (q e - p e)) +
          (∑ e : OffDiag n, (w e - q e) * (p e - q e)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hsum_nonneg : 0 ≤ ∑ e : OffDiag n, (p e - q e) ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  have hzero : ∀ e ∈ (Finset.univ : Finset (OffDiag n)), (p e - q e) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg _).mp
      (le_antisymm hsum_nonpos hsum_nonneg)
  ext e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero e (Finset.mem_univ e)))

theorem eq_euclidProj_iff {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) {w p : OffDiag n → ℝ} :
    p = euclidProj W w ↔
      p ∈ W ∧ ∀ z ∈ W, ∑ e : OffDiag n, (w e - p e) * (z e - p e) ≤ 0 :=
  eq_euclidProj_iff_of_closed_convex hW.nonempty hW.isClosed hW.convex

/-- Minimum squared Euclidean distance property:
$\lVert \Pi_{\mathcal{W}}[w] - w \rVert_2^2 \le \lVert z - w \rVert_2^2$ for every
$z \in \mathcal{W}$. -/
theorem euclidProj_sq_dist_le_of_closed_convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W) (w : OffDiag n → ℝ)
    {z : OffDiag n → ℝ} (hz : z ∈ W) :
    ∑ e : OffDiag n, (euclidProj W w e - w e) ^ 2 ≤ ∑ e : OffDiag n, (z e - w e) ^ 2 := by
  set p := euclidProj W w
  have hvi := euclidProj_inner_le_zero_of_closed_convex hne hclosed hconv w hz
  have hsq_nonneg : 0 ≤ ∑ e : OffDiag n, (z e - p e) ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  have hid : ∑ e : OffDiag n, (z e - w e) ^ 2 =
      (∑ e : OffDiag n, (p e - w e) ^ 2) + (∑ e : OffDiag n, (z e - p e) ^ 2) -
        2 * ∑ e : OffDiag n, (w e - p e) * (z e - p e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  linarith

theorem euclidProj_sq_dist_le {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (w : OffDiag n → ℝ)
    {z : OffDiag n → ℝ} (hz : z ∈ W) :
    ∑ e : OffDiag n, (euclidProj W w e - w e) ^ 2 ≤ ∑ e : OffDiag n, (z e - w e) ^ 2 :=
  euclidProj_sq_dist_le_of_closed_convex hW.nonempty hW.isClosed hW.convex w hz

/-- Fixed-point characterization: $\Pi_{\mathcal{W}}[w] = w \iff w \in \mathcal{W}$. -/
theorem euclidProj_eq_self_iff_of_closed_convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W) (w : OffDiag n → ℝ) :
    euclidProj W w = w ↔ w ∈ W := by
  constructor
  · intro h
    rw [← h]
    exact euclidProj_mem_of_closed_convex hne hclosed hconv w
  · intro hw
    symm
    rw [eq_euclidProj_iff_of_closed_convex hne hclosed hconv]
    refine ⟨hw, fun z _ => ?_⟩
    simp

theorem euclidProj_eq_self_iff {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (w : OffDiag n → ℝ) :
    euclidProj W w = w ↔ w ∈ W :=
  euclidProj_eq_self_iff_of_closed_convex hW.nonempty hW.isClosed hW.convex w

/-- Nonexpansiveness of the Euclidean projection onto a closed convex set $\mathcal{W}$. -/
theorem euclidProj_nonexpansive_of_closed_convex {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hne : W.Nonempty) (hclosed : IsClosed W) (hconv : Convex ℝ W)
    (w₁ w₂ : OffDiag n → ℝ) :
    ∑ e : OffDiag n, (euclidProj W w₁ e - euclidProj W w₂ e) ^ 2 ≤
      ∑ e : OffDiag n, (w₁ e - w₂ e) ^ 2 := by
  set p₁ := euclidProj W w₁
  set p₂ := euclidProj W w₂
  have h1 := euclidProj_inner_le_zero_of_closed_convex hne hclosed hconv w₁
    (euclidProj_mem_of_closed_convex hne hclosed hconv w₂)
  have h2 := euclidProj_inner_le_zero_of_closed_convex hne hclosed hconv w₂
    (euclidProj_mem_of_closed_convex hne hclosed hconv w₁)
  have hdot : ∑ e : OffDiag n, (p₁ e - p₂ e) ^ 2 ≤
      ∑ e : OffDiag n, (w₁ e - w₂ e) * (p₁ e - p₂ e) := by
    have hid : ∑ e : OffDiag n, (p₁ e - p₂ e) ^ 2 =
        (∑ e : OffDiag n, (w₁ e - w₂ e) * (p₁ e - p₂ e)) +
          (∑ e : OffDiag n, (w₁ e - p₁ e) * (p₂ e - p₁ e)) +
          (∑ e : OffDiag n, (w₂ e - p₂ e) * (p₁ e - p₂ e)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hcs : 0 ≤ ∑ e : OffDiag n, ((w₁ e - w₂ e) - (p₁ e - p₂ e)) ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  have hid2 : ∑ e : OffDiag n, ((w₁ e - w₂ e) - (p₁ e - p₂ e)) ^ 2 =
      (∑ e : OffDiag n, (w₁ e - w₂ e) ^ 2) + (∑ e : OffDiag n, (p₁ e - p₂ e) ^ 2) -
        2 * ∑ e : OffDiag n, (w₁ e - w₂ e) * (p₁ e - p₂ e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  linarith

theorem euclidProj_nonexpansive {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (w₁ w₂ : OffDiag n → ℝ) :
    ∑ e : OffDiag n, (euclidProj W w₁ e - euclidProj W w₂ e) ^ 2 ≤
      ∑ e : OffDiag n, (w₁ e - w₂ e) ^ 2 :=
  euclidProj_nonexpansive_of_closed_convex hW.nonempty hW.isClosed hW.convex w₁ w₂

end EuclideanProjection

section BeeRSAlgorithm

/-- Single iteration of projected gradient descent with momentum (`BeeRS`, Algorithm 1,
Equation (7)):
$$m^{(k+1)} = \gamma m^{(k)} + \nabla_w \varphi(w^{(k)}, y^\star(w^{(k)})), \qquad
w^{(k+1)} = \Pi_{\mathcal{W}}[w^{(k)} - \alpha m^{(k+1)}].$$ -/
@[expose] noncomputable def beersStep {n : ℕ} (W : Set (OffDiag n → ℝ))
    (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) (α γ : ℝ)
    (state : (OffDiag n → ℝ) × (OffDiag n → ℝ)) :
    (OffDiag n → ℝ) × (OffDiag n → ℝ) :=
  let mNext := γ • state.2 + hypergrad φ s state.1
  let wNext := euclidProj W (state.1 - α • mNext)
  (wNext, mNext)

theorem beersStep_def {n : ℕ} (W : Set (OffDiag n → ℝ))
    (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) (α γ : ℝ)
    (state : (OffDiag n → ℝ) × (OffDiag n → ℝ)) :
    beersStep W φ s α γ state =
      (euclidProj W (state.1 - α • (γ • state.2 + hypergrad φ s state.1)),
        γ • state.2 + hypergrad φ s state.1) :=
  rfl

/-- Sequence of weight-momentum iterates `(w^{(k)}, m^{(k)})` generated by `BeeRS` (Algorithm 1)
starting from `(w^{(0)}, 0)` with step-size schedule $\alpha^{(k)}$ and momentum parameter
$\gamma$. -/
@[expose] noncomputable def beersOrbit {n : ℕ} (W : Set (OffDiag n → ℝ))
    (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) (α : ℕ → ℝ) (γ : ℝ)
    (w₀ : OffDiag n → ℝ) :
    ℕ → (OffDiag n → ℝ) × (OffDiag n → ℝ)
  | 0 => (w₀, 0)
  | k + 1 => beersStep W φ s (α k) γ (beersOrbit W φ s α γ w₀ k)

@[simp]
theorem beersOrbit_zero {n : ℕ} (W : Set (OffDiag n → ℝ))
    (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) (α : ℕ → ℝ) (γ : ℝ)
    (w₀ : OffDiag n → ℝ) :
    beersOrbit W φ s α γ w₀ 0 = (w₀, 0) :=
  rfl

@[simp]
theorem beersOrbit_succ {n : ℕ} (W : Set (OffDiag n → ℝ))
    (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) (α : ℕ → ℝ) (γ : ℝ)
    (w₀ : OffDiag n → ℝ) (k : ℕ) :
    beersOrbit W φ s α γ w₀ (k + 1) =
      beersStep W φ s (α k) γ (beersOrbit W φ s α γ w₀ k) :=
  rfl

/-- Relative objective termination ratio $\zeta^{(k)}$ from Section 3.2 (Algorithm 1, line 6). -/
@[expose] noncomputable def beersRelTol {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (wPrev wCurr : OffDiag n → ℝ) : ℝ :=
  |reducedObjective φ s wPrev - reducedObjective φ s wCurr| / |reducedObjective φ s wPrev|

theorem beersRelTol_def {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ)
    (wPrev wCurr : OffDiag n → ℝ) :
    beersRelTol φ s wPrev wCurr =
      |reducedObjective φ s wPrev - reducedObjective φ s wCurr| / |reducedObjective φ s wPrev| :=
  rfl

theorem beersRelTol_nonneg {n : ℕ} (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ)
    (wPrev wCurr : OffDiag n → ℝ) :
    0 ≤ beersRelTol φ s wPrev wCurr :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- **Feasibility Invariance**: under Assumption 2.3, every iterate $w^{(k)}$ of `BeeRS` initialized
at $w^{(0)} \in \mathcal{W}$ remains in $\mathcal{W} \subseteq \mathcal{B}_{\mathrm{red}}$. -/
theorem beersOrbit_weight_mem {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ)
    (α : ℕ → ℝ) (γ : ℝ) {w₀ : OffDiag n → ℝ} (hw₀ : w₀ ∈ W) (k : ℕ) :
    (beersOrbit W φ s α γ w₀ k).1 ∈ W := by
  induction k with
  | zero => exact hw₀
  | succ k _ =>
    rw [beersOrbit_succ, beersStep_def]
    exact euclidProj_mem hW _

theorem beersOrbit_weight_mem_reducedWeightDomain {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ)
    (α : ℕ → ℝ) (γ : ℝ) {w₀ : OffDiag n → ℝ} (hw₀ : w₀ ∈ W) (k : ℕ) :
    (beersOrbit W φ s α γ w₀ k).1 ∈ reducedWeightDomain n :=
  hW.subset_reducedWeightDomain (beersOrbit_weight_mem hW φ s α γ hw₀ k)

/-- Closed-form expansion of the momentum accumulator $m^{(k+1)} = \sum_{j=0}^k \gamma^{k-j}
\nabla_w \varphi(w^{(j)}, y^\star(w^{(j)}))$. -/
theorem beersOrbit_momentum_succ {n : ℕ} (W : Set (OffDiag n → ℝ))
    (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ) (α : ℕ → ℝ) (γ : ℝ)
    (w₀ : OffDiag n → ℝ) (k : ℕ) :
    (beersOrbit W φ s α γ w₀ (k + 1)).2 =
      ∑ j ∈ Finset.range (k + 1), γ ^ (k - j) • hypergrad φ s (beersOrbit W φ s α γ w₀ j).1 := by
  induction k with
  | zero =>
    simp [beersStep_def]
  | succ k ih =>
    rw [beersOrbit_succ, beersStep_def, ih]
    dsimp only
    rw [Finset.sum_range_succ (n := k + 1), Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hpow : k + 1 - j = (k - j) + 1 := by omega
    rw [hpow, pow_succ', mul_smul]

/-- **First-Order Variational Stationarity**: if a `BeeRS` step with step size $\alpha^{(k)} > 0$
and zero prior momentum $m^{(k)} = 0$ leaves $w^{(k)}$ unchanged, then $w^{(k)}$ satisfies the
constrained first-order stationarity inequality $\langle \nabla_w \tilde{\varphi}(w^{(k)}),\,
z - w^{(k)} \rangle \ge 0$ for all $z \in \mathcal{W}$. -/
theorem beersOrbit_stationary_of_fixed {n : ℕ} {W : Set (OffDiag n → ℝ)}
    (hW : IsAdmissibleConstraintSet n W) (φ : (OffDiag n → ℝ) → (Fin n → ℝ) → ℝ) (s : Fin n → ℝ)
    (α : ℕ → ℝ) (γ : ℝ) (w₀ : OffDiag n → ℝ) (k : ℕ) (hα : 0 < α k)
    (hm : (beersOrbit W φ s α γ w₀ k).2 = 0)
    (hfix : (beersOrbit W φ s α γ w₀ (k + 1)).1 = (beersOrbit W φ s α γ w₀ k).1) :
    ∀ z ∈ W, 0 ≤ ∑ e : OffDiag n,
      hypergrad φ s (beersOrbit W φ s α γ w₀ k).1 e *
        (z e - (beersOrbit W φ s α γ w₀ k).1 e) := by
  intro z hz
  set wk := (beersOrbit W φ s α γ w₀ k).1
  have hproj : euclidProj W (wk - α k • hypergrad φ s wk) = wk := by
    have h1 := hfix
    rw [beersOrbit_succ, beersStep_def, hm, smul_zero, zero_add] at h1
    exact h1
  have hvi := euclidProj_inner_le_zero hW (wk - α k • hypergrad φ s wk) hz
  rw [hproj] at hvi
  have hrew : ∑ e : OffDiag n,
      ((wk - α k • hypergrad φ s wk) e - wk e) * (z e - wk e) =
      -(α k * ∑ e : OffDiag n, hypergrad φ s wk e * (z e - wk e)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrew] at hvi
  have hmul : 0 ≤ α k * ∑ e : OffDiag n, hypergrad φ s wk e * (z e - wk e) := by linarith
  exact nonneg_of_mul_nonneg_right hmul hα

end BeeRSAlgorithm

end

end Papers.arxiv_2502_12973

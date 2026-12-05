module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.BDF2Scheme
public import Papers.arxiv_2509_10180.SemiImplicitSSI1

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-! # Second-Order Linearly Implicit (2LI) Scheme and Remark 4.1

This module formalizes Section 4.2 and Remark 4.1 of Zhang and Wang (`arXiv:2509.10180v1`),
covering the second-order linearly implicit (2LI) scheme Eq. (4.16) and its matrix form Eq. (4.19),
discrete mass conservation, unconditional unique solvability, modified discrete energy dissipation
Eq. (4.18) and monotonicity Eq. (4.17) (Theorem 4.4), semi-algebraicity and explicit Step-3
Łojasiewicz inequality preservation for the product modified energy, whole-sequence convergence to
equilibrium with modified-energy recovery (repaired Theorem 4.5), and the explicit $\tau$-dependence
and $\tau \to 0^+$ divergence of both second-order modified energies (Remark 4.1).

## Main declarations

- `IsTwoLIStep`, `IsTwoLISeq`, `IsTwoLIMatrixStep`, `isTwoLIMatrixStep_iff_step`: 2LI scheme
  Eq. (4.16) (`\label{e1}`) and matrix form Eq. (4.19) (`\label{2LI1}`).
- `IsTwoLIStep.mass_conservation`, `IsTwoLISeq.mass_conservation`, `existsUnique_twoLIStep`,
  `exists_twoLISeq`: discrete mass conservation, unconditional unique solvability, and
  infinite-trajectory existence producer.
- `twoLIModifiedEnergy`, `twoLIReducedModifiedEnergy`, `IsTwoLIStep.energy_dissipation_sharp`,
  `IsTwoLIStep.energy_dissipation`, `IsTwoLISeq.modifiedEnergy_antitone`: Theorem 4.4
  (`\label{Th4}`, Eq. (4.17) and Eq. (4.18)).
- `contDiff_twoLIReducedModifiedEnergy`, `hasGradientAt_twoLIReducedModifiedEnergy`,
  `isSemialgebraicMap_twoLIReducedModifiedEnergy`,
  `satisfiesLojasiewiczAt_twoLIReducedModifiedEnergy_zero`: regularity, exact gradient Eq. (4.22),
  semi-algebraicity, and explicit Step-3 Łojasiewicz inequality on $\mathbb{R}^{2(N^2 - 1)}$.
- `twoLISeq_tendsto_truncSteadyState`, `twoLISeq_tendsto_steadyState_of_abs_le`: repaired Theorem
  4.5 converging to `IsTruncSteadyState` (with $F_K'$) plus modified-energy recovery, and
  untruncated `IsSteadyState` corollary when $|u_h^n| \le K$.
- `bdf2ModifiedEnergy_strictAnti_tau`, `twoLIModifiedEnergy_strictAnti_tau`: Remark 4.1
  (`NCHV3.tex`, lines 1018–1020), establishing strict $\tau$-monotonicity and $+\infty$ blow-up as
  $\tau \to 0^+$ of both second-order modified energies for every nonzero $v_h \in \mathcal{M}_h^0$.

## Source correspondence

- Section 4.2, Eq. (4.16)–(4.22), Theorem 4.4 (`\label{Th4}`), Theorem 4.5, Remark 4.1
  (`NCHV3.tex`, lines 923–1020).

## Formalization notes

- Section 4.2, Theorem 4.4 (`NCHV3.tex`, line 945): minor unary/binary notation typo
  $E_{K,h}(u_h, v_h)$ corrected to $E_{K,h}(u_h)$ in `twoLIModifiedEnergy`.
- Section 4.2, Theorem 4.5 (`NCHV3.tex`, lines 972–974): cites Eq. (3.8) ($F'$ instead of
  $F_K'$); repaired here in `twoLISeq_tendsto_truncSteadyState` (`IsTruncSteadyState`), with the
  compiling zero-mean disproof of the literal Eq. (3.8) statement proved in
  `Papers/arxiv_2509_10180/SteadyStateErrata.lean`.
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators Gradient Matrix
open Filter Topology

/-! ### 2LI Scheme Definition, Mass Conservation, and Unconditional Solvability -/

/-- Single step of the second-order linearly implicit (2LI) scheme Eq. (4.16) (`\label{e1}`). -/
def IsTwoLIStep (L τ ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) = laplacianH L ω_next ∧
  ω_next = fun p ↦ 2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p) +
    ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p

@[simp]
theorem isTwoLIStep_iff (L τ ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) :
    IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next ↔
      (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) = laplacianH L ω_next ∧
      ω_next = fun p ↦ 2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p) +
        ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p := by
  delta IsTwoLIStep; exact Iff.rfl

theorem IsTwoLIStep.lap_eq {L τ ε K : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next) :
    (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) = laplacianH L ω_next :=
  hstep.1

theorem IsTwoLIStep.pot_eq {L τ ε K : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next) :
    ω_next = fun p ↦ 2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p) +
      ε ^ 2 * convOne L J * u_next p - ε ^ 2 * gridConv L J u_next p :=
  hstep.2

/-- Sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ generated by the 2LI scheme Eq. (4.16). -/
def IsTwoLISeq (L τ ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) : Prop :=
  ∀ n : ℕ, IsTwoLIStep L τ ε K J (u n) (u (n + 1)) (u (n + 2)) (ω (n + 2))

@[simp]
theorem isTwoLISeq_iff (L τ ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) :
    IsTwoLISeq L τ ε K J u ω ↔
      ∀ n : ℕ, IsTwoLIStep L τ ε K J (u n) (u (n + 1)) (u (n + 2)) (ω (n + 2)) := by
  delta IsTwoLISeq; exact Iff.rfl

theorem IsTwoLISeq.step {L τ ε K : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u ω : ℕ → CellGrid N} (hseq : IsTwoLISeq L τ ε K J u ω) (n : ℕ) :
    IsTwoLIStep L τ ε K J (u n) (u (n + 1)) (u (n + 2)) (ω (n + 2)) :=
  hseq n

/-- Matrix-form 2LI step Eq. (4.19) (`\label{2LI1}`). -/
def IsTwoLIMatrixStep (L τ ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) =
    -(negLaplacianMatrix L N *ᵥ ω_next) ∧
  ω_next = (fun p ↦ 2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p)) +
    ε ^ 2 • (nonlocalMatrix L J *ᵥ u_next)

theorem isTwoLIMatrixStep_iff_step (L τ ε K : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) :
    IsTwoLIMatrixStep L τ ε K J u_prev u_curr u_next ω_next ↔
      IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next := by
  unfold IsTwoLIMatrixStep IsTwoLIStep
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq]
    ring
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq]
    ring

/-- Mass conservation for a single 2LI step under `(u^n ‖ 1) = (u^{n-1} ‖ 1)`
(`NCHV3.tex`, line 933). -/
theorem IsTwoLIStep.mass_conservation {L τ ε K : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next)
    (hmass_prev : cellInner u_curr (oneCellGrid N) = cellInner u_prev (oneCellGrid N)) :
    cellInner (u_next - u_curr) (oneCellGrid N) = 0 ∧
    cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by
  set u_ref : CellGrid N := fun p ↦ (4 / 3 : ℝ) * u_curr p - (1 / 3 : ℝ) * u_prev p
  let μ : CellGrid N → CellGrid N := fun z p ↦
    2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p) +
      ε ^ 2 * convOne L J * z p - ε ^ 2 * gridConv L J z p
  have hlap_ref :
      (fun p ↦ (3 / (2 * τ)) * (u_next p - u_ref p) - (0 : CellGrid N) p) =
        laplacianH L ω_next := by
    rw [← hstep.lap_eq]
    funext p
    simp only [Pi.zero_apply, sub_zero, u_ref]
    field_simp [hτ.ne']; ring
  have hequiv := (laplacianH_shifted_grad_eq_zero_iff hL (by positivity : 0 < 3 / (2 * τ))
    (Submodule.zero_mem (zeroMeanSubspace N)) μ u_next ω_next).mp ⟨hlap_ref, hstep.pot_eq⟩
  have href_eq : u_ref = (4 / 3 : ℝ) • u_curr - (1 / 3 : ℝ) • u_prev := rfl
  have hm_ref : cellInner u_ref (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by
    rw [href_eq, cellInner_sub_left, cellInner_smul_left, cellInner_smul_left, ← hmass_prev]
    ring
  have hm_eq : cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) :=
    hequiv.1.trans hm_ref
  exact ⟨by rw [cellInner_sub_left, hm_eq, sub_self], hm_eq⟩

theorem IsTwoLISeq.mass_conservation {L τ ε K : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u ω : ℕ → CellGrid N}
    (hseq : IsTwoLISeq L τ ε K J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N)) :
    ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
  have hpair : ∀ k : ℕ,
      cellInner (u k) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) ∧
      cellInner (u (k + 1)) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hmass_init⟩
    | succ m ih =>
      have hm_step := ((hseq m).mass_conservation hL hτ (ih.2.trans ih.1.symm)).2
      exact ⟨ih.2, hm_step.trans ih.2⟩
  exact fun n ↦ (hpair n).1

/-- Unconditional unique solvability of the linear second-order 2LI scheme Eq. (4.16)
(`NCHV3.tex`, line 933) for every $\tau > 0$ and nonnegative even periodic kernel $J$. -/
theorem existsUnique_twoLIStep {L τ ε K : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (u_prev u_curr : CellGrid N) :
    ∃ (u_next ω_next : CellGrid N),
      IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next ∧
      (∀ u' ω' : CellGrid N,
        IsTwoLIStep L τ ε K J u_prev u_curr u' ω' → u' = u_next ∧ ω' = ω_next) := by
  set τ_eff : ℝ := (2 / 3 : ℝ) * τ
  set u_ref : CellGrid N := fun p ↦ (4 / 3 : ℝ) * u_curr p - (1 / 3 : ℝ) * u_prev p
  set rhs_pot : CellGrid N :=
    fun p ↦ 2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p)
  have hstencil : ∀ z : CellGrid N,
      (fun p ↦ (3 * z p - 4 * u_curr p + u_prev p) / (2 * τ)) =
        fun p ↦ (z p - u_ref p) / τ_eff := fun z ↦ by
    funext p; dsimp only [τ_eff, u_ref]; field_simp [hτ.ne']; ring
  obtain ⟨u_next, ω_next, ⟨hlap, hpot⟩, huniq⟩ :=
    existsUnique_linearNonlocalStep (τ := τ_eff) (ε := ε) hL (by positivity) (le_refl (0 : ℝ))
      hJ_nn hJ_even u_ref rhs_pot
  have hpot_simp : ∀ z : CellGrid N,
      (fun p ↦ rhs_pot p + 0 * (z p - u_ref p) +
          ε ^ 2 * convOne L J * z p - ε ^ 2 * gridConv L J z p) =
      (fun p ↦ 2 * truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p) +
          ε ^ 2 * convOne L J * z p - ε ^ 2 * gridConv L J z p) := fun z ↦ by
    funext p; dsimp only [rhs_pot]; ring
  refine ⟨u_next, ω_next, ⟨(hstencil u_next).trans hlap, hpot.trans (hpot_simp u_next)⟩,
    fun u' ω' h' ↦ huniq u' ω' ⟨(hstencil u').symm.trans h'.lap_eq,
      h'.pot_eq.trans (hpot_simp u').symm⟩⟩

/-- Infinite-trajectory existence producer for `IsTwoLISeq`. -/
theorem exists_twoLISeq {L τ ε K : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (u₀ u₁ : CellGrid N) :
    ∃ (u ω : ℕ → CellGrid N), u 0 = u₀ ∧ u 1 = u₁ ∧ IsTwoLISeq L τ ε K J u ω := by
  have hex : ∀ p : CellGrid N × CellGrid N, ∃ (u_next ω_next : CellGrid N),
      IsTwoLIStep L τ ε K J p.1 p.2 u_next ω_next := fun p ↦ by
    obtain ⟨u_next, ω_next, hstep, _⟩ := existsUnique_twoLIStep hL hτ hJ_nn hJ_even p.1 p.2
    exact ⟨u_next, ω_next, hstep⟩
  choose nextU nextW hnext using hex
  let state : ℕ → CellGrid N × CellGrid N :=
    fun n ↦ Nat.rec (u₀, u₁) (fun _ st ↦ (st.2, nextU st)) n
  let u : ℕ → CellGrid N := fun n ↦ (state n).1
  let ω : ℕ → CellGrid N := fun n ↦
    match n with
    | 0 => truncChemPotential L ε K J u₀
    | 1 => truncChemPotential L ε K J u₁
    | k + 2 => nextW (state k)
  have hu1 : u 1 = u₁ := rfl
  have hst2 : ∀ k : ℕ, (state k).2 = u (k + 1) := fun _ ↦ rfl
  have hst_next : ∀ k : ℕ, u (k + 2) = nextU (state k) := fun _ ↦ rfl
  refine ⟨u, ω, rfl, hu1, fun k ↦ ?_⟩
  change IsTwoLIStep L τ ε K J (state k).1 (u (k + 1)) (u (k + 2)) (nextW (state k))
  rw [← hst2 k, hst_next k]
  exact hnext (state k)

/-! ### Modified Energy Stability (Theorem 4.4) -/

/-- Modified discrete energy
$\widetilde{E}_{K,h}(u_h, v_h) = E_{K,h}(u_h) + \frac{\beta}{2}\|v_h\|_2^2 +
\frac{1}{4\tau}\|v_h\|_{-1}^2$ of the 2LI scheme (`NCHV3.tex`, line 945, correcting the minor
unary/binary typo $E_{K,h}(u_h, v_h) \mapsto E_{K,h}(u_h)$). -/
def twoLIModifiedEnergy (L : ℝ) (hL : 0 < L) (τ ε K β : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u v : CellGrid N) : ℝ :=
  truncDiscreteEnergy L ε K J u + (β / 2) * l2Norm L v ^ 2 + (1 / (4 * τ)) * hMinus1Norm L hL v ^ 2

@[simp]
theorem twoLIModifiedEnergy_def (L : ℝ) (hL : 0 < L) (τ ε K β : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u v : CellGrid N) :
    twoLIModifiedEnergy L hL τ ε K β J u v =
      truncDiscreteEnergy L ε K J u + (β / 2) * l2Norm L v ^ 2 +
        (1 / (4 * τ)) * hMinus1Norm L hL v ^ 2 := by
  delta twoLIModifiedEnergy; rfl

/-- Reduced modified discrete energy
$\widetilde{\Phi}_K(U, V) = \Phi_K(U) + \frac{\beta}{2}\|V\|^2 + \frac{1}{4\tau} V^T A_h^{-1} V$
(`NCHV3.tex`, line 987) on $\mathbb{R}^{2(N^2 - 1)}$. -/
def twoLIReducedModifiedEnergy (L : ℝ) (hL : 0 < L) (τ ε K β : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u₀ : CellGrid N)
    (w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N))) : ℝ :=
  truncReducedEnergy L ε K J u₀ (fstProdLinear (reducedDim N) w) +
    (β / 2) * ‖sndProdLinear (reducedDim N) w‖ ^ 2 +
    (1 / (4 * τ)) * inner ℝ (sndProdLinear (reducedDim N) w)
      (invNegLaplacianReduced L hL N (sndProdLinear (reducedDim N) w))

theorem twoLIModifiedEnergy_eq_gridStep_sq_mul_reduced {L : ℝ} (hL : 0 < L) (τ ε K β : ℝ)
    {N : ℕ} [NeZero N] (J : VertexGrid N) {u₀ u v : CellGrid N}
    (hm : cellInner u (oneCellGrid N) = cellInner u₀ (oneCellGrid N))
    (hv : v ∈ zeroMeanSubspace N) :
    twoLIModifiedEnergy L hL τ ε K β J u v =
      gridStep L N ^ 2 * twoLIReducedModifiedEnergy L hL τ ε K β J u₀
        (pairProdEuclid (toReduced u) (toReduced v)) := by
  rw [twoLIModifiedEnergy_def, twoLIReducedModifiedEnergy,
    fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid,
    truncDiscreteEnergy_eq_gridStep_sq_mul_truncReducedEnergy L ε K J hm,
    hMinus1Norm_sq_eq_inner_invNegLaplacianReduced hL hv, l2Norm_sq,
    norm_sq_toReduced_of_mem_zeroMeanSubspace hv]
  ring

/-- Sharp 2LI modified-energy dissipation inequality Eq. (4.18) (`\label{energy1}`,
`NCHV3.tex`, line 966). -/
theorem IsTwoLIStep.energy_dissipation_sharp {L τ ε K β C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next)
    (hmass_prev : cellInner u_curr (oneCellGrid N) = cellInner u_prev (oneCellGrid N)) :
    (3 / (4 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 +
      ((nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4) *
        l2Norm L (u_next - u_curr) ^ 2 +
      (1 / (4 * τ)) * hMinus1Norm L hL ((u_next - u_curr) - (u_curr - u_prev)) ^ 2 +
      twoLIModifiedEnergy L hL τ ε K β J u_next (u_next - u_curr) ≤
        twoLIModifiedEnergy L hL τ ε K β J u_curr (u_curr - u_prev) := by
  have hβ_pos : 0 < β := hβ.pos
  set δ₁ := u_next - u_curr
  set δ₀ := u_curr - u_prev
  have hm_step := hstep.mass_conservation hL hτ hmass_prev
  have hδ₁_mem : δ₁ ∈ zeroMeanSubspace N := mem_zeroMeanSubspace_iff.mpr hm_step.1
  have hδ₀_mem : δ₀ ∈ zeroMeanSubspace N := sub_mem_zeroMeanSubspace_of_mass_eq hmass_prev
  have htest_lap :
      gridStep L N ^ 2 * cellInner (laplacianH L ω_next) (invNegLaplacian L hL δ₁) =
        (1 / τ) * hMinus1Norm L hL δ₁ ^ 2 +
          (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 -
          (1 / (4 * τ)) * hMinus1Norm L hL δ₀ ^ 2 +
          (1 / (4 * τ)) * hMinus1Norm L hL (δ₁ - δ₀) ^ 2 := by
    have hlhs_eq : laplacianH L ω_next = (1 / (2 * τ)) • ((2 : ℝ) • δ₁ + (δ₁ - δ₀)) := by
      rw [← hstep.lap_eq]
      funext p
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, δ₁, δ₀]
      field_simp [hτ.ne']; ring
    rw [hlhs_eq, cellInner_smul_left, cellInner_add_left, cellInner_smul_left]
    have h1 : gridStep L N ^ 2 * cellInner δ₁ (invNegLaplacian L hL δ₁) =
        hMinus1Norm L hL δ₁ ^ 2 := by
      rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hδ₁_mem, cellInner_comm]
    have h2 : 2 * (gridStep L N ^ 2 * cellInner (δ₁ - δ₀) (invNegLaplacian L hL δ₁)) =
        hMinus1Norm L hL δ₁ ^ 2 - hMinus1Norm L hL δ₀ ^ 2 + hMinus1Norm L hL (δ₁ - δ₀) ^ 2 := by
      rw [← hMinus1Norm_sq_polarization hL hδ₁_mem hδ₀_mem,
        cellInner_invNegLaplacian_symm L hL (Submodule.sub_mem _ hδ₁_mem hδ₀_mem) hδ₁_mem]
    have hrew :
        gridStep L N ^ 2 * ((1 / (2 * τ)) *
          (2 * cellInner δ₁ (invNegLaplacian L hL δ₁) +
            cellInner (δ₁ - δ₀) (invNegLaplacian L hL δ₁))) =
        (1 / τ) * (gridStep L N ^ 2 * cellInner δ₁ (invNegLaplacian L hL δ₁)) +
          (1 / (4 * τ)) * (2 * (gridStep L N ^ 2 *
            cellInner (δ₁ - δ₀) (invNegLaplacian L hL δ₁))) := by ring
    rw [hrew, h1, h2]; ring
  have hsum_zero :
      (1 / τ) * hMinus1Norm L hL δ₁ ^ 2 +
        (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 -
        (1 / (4 * τ)) * hMinus1Norm L hL δ₀ ^ 2 +
        (1 / (4 * τ)) * hMinus1Norm L hL (δ₁ - δ₀) ^ 2 +
        gridStep L N ^ 2 * cellInner ω_next δ₁ = 0 := by
    have hc := cellInner_laplacianH_invNegLaplacian hL ω_next hδ₁_mem
    linarith [htest_lap]
  have htaylor :
      gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u_next p)) (oneCellGrid N) -
        gridStep L N ^ 2 * cellInner (fun p ↦ truncPotential K (u_curr p)) (oneCellGrid N) -
        (β / 2) * l2Norm L δ₁ ^ 2 ≤
        gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, truncPotentialDeriv K (u_curr p) * δ₁ p := by
    rw [l2Norm_sq]
    have hpt :
        cellInner (fun p ↦ truncPotential K (u_next p)) (oneCellGrid N) -
          cellInner (fun p ↦ truncPotential K (u_curr p)) (oneCellGrid N) -
          (β / 2) * cellInner δ₁ δ₁ ≤
          ∑ p, truncPotentialDeriv K (u_curr p) * δ₁ p := by
      simp only [cellInner_def, oneCellGrid_apply, mul_one, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hrem := hβ.abs_taylor_rem_le (u_next p) (u_curr p)
      rw [deriv_truncPotential hK] at hrem
      have hle := le_of_abs_le hrem
      dsimp only [δ₁, Pi.sub_apply]
      have hsq_eq : (u_next p - u_curr p) ^ 2 =
          (u_next p - u_curr p) * (u_next p - u_curr p) := sq _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (gridStep L N))
    linarith
  have hmvt :
      -((β / 2) * l2Norm L δ₀ ^ 2 + (β / 2) * l2Norm L δ₁ ^ 2) ≤
        gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N,
          (truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p)) * δ₁ p := by
    rw [l2Norm_sq, l2Norm_sq]
    have hpt :
        -((β / 2) * cellInner δ₀ δ₀ + (β / 2) * cellInner δ₁ δ₁) ≤
          ∑ p, (truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p)) * δ₁ p := by
      simp only [cellInner_def, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hlip := hβ.abs_deriv_sub_le (u_curr p) (u_prev p)
      rw [deriv_truncPotential hK, deriv_truncPotential hK] at hlip
      have hprod_abs :
          |(truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p)) * δ₁ p| ≤
            (β / 2) * (δ₀ p * δ₀ p) + (β / 2) * (δ₁ p * δ₁ p) := by
        rw [abs_mul]
        have hm := mul_le_mul_of_nonneg_right hlip (abs_nonneg (δ₁ p))
        have hyoung : β * |δ₀ p| * |δ₁ p| ≤
            (β / 2) * (δ₀ p * δ₀ p) + (β / 2) * (δ₁ p * δ₁ p) := by
          have hsq : 0 ≤ (β / 2) * (|δ₀ p| - |δ₁ p|) ^ 2 := by positivity
          have hid : (β / 2) * |δ₀ p| ^ 2 + (β / 2) * |δ₁ p| ^ 2 - β * |δ₀ p| * |δ₁ p| =
              (β / 2) * (|δ₀ p| - |δ₁ p|) ^ 2 := by ring
          rw [sq_abs, sq, sq_abs, sq] at hid
          linarith
        exact le_trans hm hyoung
      dsimp only [δ₀, Pi.sub_apply] at hprod_abs ⊢
      linarith [neg_le_of_abs_le hprod_abs]
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (gridStep L N))
    linarith
  have hpol_l2 := cellInner_sub_polarization u_next u_curr
  have hpol_conv := cellInner_gridConv_polarization L hJ_even u_next u_curr
  have hconv_est :
      (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner δ₁ (gridConv L J δ₁) ≤
        (ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 + (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 := by
    have hc := gridStep_sq_cellInner_gridConv_le hL hτ hε hCJ hδ₁_mem
    rw [cellInner_comm] at hc
    have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ ε ^ 2 / 2 by positivity)
    have hrhs : (ε ^ 2 / 2) * ((C_J * τ * ε ^ 2 / 2) * l2Norm L δ₁ ^ 2 +
        (1 / (2 * τ * ε ^ 2)) * hMinus1Norm L hL δ₁ ^ 2) =
        (ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 + (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 := by
      field_simp [hτ.ne', hε.ne']; ring
    rwa [← mul_assoc, hrhs] at hm
  have hω_expand :
      gridStep L N ^ 2 * cellInner ω_next δ₁ =
        gridStep L N ^ 2 * (∑ p, truncPotentialDeriv K (u_curr p) * δ₁ p) +
          gridStep L N ^ 2 *
            (∑ p, (truncPotentialDeriv K (u_curr p) - truncPotentialDeriv K (u_prev p)) * δ₁ p) +
          ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner u_next δ₁) -
          ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_next) δ₁ := by
    rw [hstep.pot_eq]
    simp only [cellInner_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have halg_nl :
      ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner u_next δ₁) -
        ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_next) δ₁ =
      ((ε ^ 2 * convOne L J / 2) * l2Norm L u_next ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_next (gridConv L J u_next)) -
      ((ε ^ 2 * convOne L J / 2) * l2Norm L u_curr ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_curr (gridConv L J u_curr)) +
      (ε ^ 2 * convOne L J / 2) * l2Norm L δ₁ ^ 2 -
      (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner δ₁ (gridConv L J δ₁) := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq]
    dsimp only [δ₁] at hpol_l2 hpol_conv ⊢
    linear_combination ((ε ^ 2 * convOne L J / 2) * gridStep L N ^ 2) * hpol_l2 -
      ((ε ^ 2 / 2) * gridStep L N ^ 2) * hpol_conv
  have hgap_exp :
      ((nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 =
        (ε ^ 2 * convOne L J / 2) * l2Norm L δ₁ ^ 2 - (3 * β / 2) * l2Norm L δ₁ ^ 2 -
          (ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 := by
    rw [nonlocalGap_def]; ring
  have hh1_split :
      (1 / τ) * hMinus1Norm L hL δ₁ ^ 2 - (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 =
        (3 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 := by ring
  rw [twoLIModifiedEnergy_def, twoLIModifiedEnergy_def, truncDiscreteEnergy_def,
    truncDiscreteEnergy_def, hgap_exp]
  linarith

/-- Theorem 4.4 (`\label{Th4}`, Eq. (4.17)): when $\beta \le \frac{\gamma_0 + 1}{3}$,
$\tau \le \frac{2(\gamma_0 + 1 - 3\beta)}{C_J \varepsilon^4}$, and
$(u_h^n \| \mathbf{1}) = (u_h^{n-1} \| \mathbf{1})$, the 2LI modified energy is nonincreasing:
$\widetilde{E}_{K,h}(u_h^{n+1}, \delta u_h^{n+1}) \le \widetilde{E}_{K,h}(u_h^n, \delta u_h^n)$. -/
theorem IsTwoLIStep.energy_dissipation {L τ ε K β C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hβ_le : β ≤ (nonlocalGap L ε J + 1) / 3)
    (hτ_le : τ ≤ 2 * (nonlocalGap L ε J + 1 - 3 * β) / (C_J * ε ^ 4))
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsTwoLIStep L τ ε K J u_prev u_curr u_next ω_next)
    (hmass_prev : cellInner u_curr (oneCellGrid N) = cellInner u_prev (oneCellGrid N)) :
    twoLIModifiedEnergy L hL τ ε K β J u_next (u_next - u_curr) ≤
      twoLIModifiedEnergy L hL τ ε K β J u_curr (u_curr - u_prev) := by
  have _ := hβ_le
  have hsharp := hstep.energy_dissipation_sharp hL hτ hε hK hβ hJ_even hCJ hmass_prev
  have hpos_den : 0 < C_J * ε ^ 4 := by positivity
  have hmul := (le_div_iff₀ hpos_den).mp hτ_le
  have hc_nn : 0 ≤ (nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4 := by linarith
  have hnn1 : 0 ≤ (3 / (4 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 := by positivity
  have hnn2 : 0 ≤ ((nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4) *
      l2Norm L (u_next - u_curr) ^ 2 := mul_nonneg hc_nn (sq_nonneg _)
  have hnn3 : 0 ≤ (1 / (4 * τ)) *
      hMinus1Norm L hL ((u_next - u_curr) - (u_curr - u_prev)) ^ 2 := by positivity
  linarith

theorem IsTwoLISeq.modifiedEnergy_antitone {L τ ε K β C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hβ_le : β ≤ (nonlocalGap L ε J + 1) / 3)
    (hτ_le : τ ≤ 2 * (nonlocalGap L ε J + 1 - 3 * β) / (C_J * ε ^ 4))
    {u ω : ℕ → CellGrid N} (hseq : IsTwoLISeq L τ ε K J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N)) :
    Antitone (fun n : ℕ ↦ twoLIModifiedEnergy L hL τ ε K β J (u (n + 1)) (u (n + 1) - u n)) := by
  have hmass := hseq.mass_conservation hL hτ hmass_init
  exact antitone_nat_of_succ_le fun n ↦
    (hseq n).energy_dissipation hL hτ hε hK hβ hCJ_pos hJ_even hCJ hβ_le hτ_le
      ((hmass (n + 1)).trans (hmass n).symm)

/-! ### Regularity, Gradient, Semi-Algebraicity, and Explicit Step-3 Łojasiewicz Inequality -/

theorem contDiff_twoLIReducedModifiedEnergy {L : ℝ} (hL : 0 < L) (τ ε : ℝ) {K : ℝ} (hK : 1 < K)
    (β : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N) (u₀ : CellGrid N) :
    ContDiff ℝ 2 (twoLIReducedModifiedEnergy L hL τ ε K β J u₀) := by
  unfold twoLIReducedModifiedEnergy
  have h1 : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) ↦
        truncReducedEnergy L ε K J u₀ (fstProdLinear (reducedDim N) w)) :=
    (contDiff_truncReducedEnergy L ε hK J u₀).comp (fstProdLinear (reducedDim N)).contDiff
  have h2 : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) ↦
        (β / 2) * ‖sndProdLinear (reducedDim N) w‖ ^ 2) := by
    have heq : (fun w ↦ (β / 2) * ‖sndProdLinear (reducedDim N) w‖ ^ 2) =
        fun w ↦ (β / 2) * inner ℝ (sndProdLinear (reducedDim N) w)
          (sndProdLinear (reducedDim N) w) := by
      funext w; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_const.mul
      ((analyticOnNhd_inner_clm (sndProdLinear (reducedDim N))
        (sndProdLinear (reducedDim N))).contDiff.of_le le_top)
  have h3 : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) ↦
        (1 / (4 * τ)) * inner ℝ (sndProdLinear (reducedDim N) w)
          ((invNegLaplacianReduced L hL N |>.comp (sndProdLinear (reducedDim N))) w)) :=
    contDiff_const.mul
      ((analyticOnNhd_inner_clm (sndProdLinear (reducedDim N))
        ((invNegLaplacianReduced L hL N).comp (sndProdLinear (reducedDim N)))).contDiff.of_le
        le_top)
  exact (h1.add h2).add h3

/-- Exact Euclidean gradient Eq. (4.22) (`\label{2LI5}`, `NCHV3.tex`, line 1011) of
`twoLIReducedModifiedEnergy` on $\mathbb{R}^{2(N^2 - 1)}$. -/
theorem hasGradientAt_twoLIReducedModifiedEnergy {L : ℝ} (hL : 0 < L) (τ ε : ℝ) {K : ℝ}
    (hK : 1 < K) (β : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J)
    (u₀ : CellGrid N) (w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N))) :
    HasGradientAt (twoLIReducedModifiedEnergy L hL τ ε K β J u₀)
      (pairProdEuclid
        (toReduced (truncChemPotential L ε K J (fromReduced u₀ (fstProdLinear (reducedDim N) w))))
        (((1 / (2 * τ)) • invNegLaplacianReduced L hL N +
          β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (reducedDim N))))
            (sndProdLinear (reducedDim N) w))) w := by
  let Q := (1 / (2 * τ)) • invNegLaplacianReduced L hL N +
    β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (reducedDim N)))
  have hQ_symm : ∀ u v, inner ℝ (Q u) v = inner ℝ u (Q v) := fun u v ↦ by
    simp only [Q, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_invNegLaplacianReduced_symm]
  have hfn : twoLIReducedModifiedEnergy L hL τ ε K β J u₀ =
      fun z ↦ truncReducedEnergy L ε K J u₀ (fstProdLinear (reducedDim N) z) +
        (1 / 2 : ℝ) * inner ℝ (sndProdLinear (reducedDim N) z)
          (Q (sndProdLinear (reducedDim N) z)) := by
    funext z
    simp only [twoLIReducedModifiedEnergy, Q, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [hfn]
  exact hasGradientAt_separable_prod
    (hasGradientAt_truncReducedEnergy L ε hK hJ_even u₀ (fstProdLinear (reducedDim N) w))
    (hasGradientAt_half_symm_quad Q hQ_symm (sndProdLinear (reducedDim N) w))

theorem inner_clm_eq_eval_mvPolynomial {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Fin (d + d) → ℝ) :
    inner ℝ (sndProdLinear d (WithLp.toLp 2 x)) (T (sndProdLinear d (WithLp.toLp 2 x))) =
      MvPolynomial.eval x
        (∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.C ((T (EuclideanSpace.single j 1)).ofLp i) *
            MvPolynomial.X (Fin.natAdd d i) * MvPolynomial.X (Fin.natAdd d j)) := by
  have hv_eq : sndProdLinear d (WithLp.toLp 2 x) =
      ∑ j : Fin d, x (Fin.natAdd d j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [sndProdLinear_ofLp, Finset.sum_apply, Pi.single_apply]
  have hTv : ∀ i : Fin d, (T (sndProdLinear d (WithLp.toLp 2 x))).ofLp i =
      ∑ j : Fin d, x (Fin.natAdd d j) * (T (EuclideanSpace.single j 1)).ofLp i := fun i ↦ by
    rw [hv_eq, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [PiLp.inner_apply]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsnd_i : (sndProdLinear d (WithLp.toLp 2 x)).ofLp i = x (Fin.natAdd d i) := by
    simp [sndProdLinear_ofLp]
  rw [hsnd_i, hTv i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Semi-algebraicity of `twoLIReducedModifiedEnergy` on $\mathbb{R}^{2(N^2 - 1)}$. -/
theorem isSemialgebraicMap_twoLIReducedModifiedEnergy {L : ℝ} (hL : 0 < L) (τ ε K β : ℝ)
    {N : ℕ} [NeZero N] (J : VertexGrid N) (u₀ : CellGrid N) :
    TauCeti.IsSemialgebraicMap
      (fun (x : Fin (reducedDim N + reducedDim N) → ℝ) (_ : Unit) ↦
        twoLIReducedModifiedEnergy L hL τ ε K β J u₀ (WithLp.toLp 2 x)) := by
  let Q := (1 / (2 * τ)) • invNegLaplacianReduced L hL N +
    β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (reducedDim N)))
  let P_snd : MvPolynomial (Fin (reducedDim N + reducedDim N)) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
      ∑ i : Fin (reducedDim N), ∑ j : Fin (reducedDim N),
        MvPolynomial.C ((Q (EuclideanSpace.single j 1)).ofLp i) *
          MvPolynomial.X (Fin.natAdd (reducedDim N) i) *
          MvPolynomial.X (Fin.natAdd (reducedDim N) j)
  have hfst_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (reducedDim N + reducedDim N) → ℝ ↦
        (truncReducedEnergy L ε K J u₀
          (WithLp.toLp 2 (fun i ↦ x (Fin.castAdd (reducedDim N) i))) : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_preimage_coord
      (isSemialgebraicEReal_truncReducedEnergy L ε K J u₀) (Fin.castAdd (reducedDim N))
  have hsnd_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (reducedDim N + reducedDim N) → ℝ ↦ (MvPolynomial.eval x P_snd : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P_snd
  refine isSemialgebraicMap_of_isSemialgebraicEReal ?_
  have hsum := VariationalAnalysis.isSemialgebraicEReal_add hfst_sa hsnd_sa
  have heq :
      (fun x : Fin (reducedDim N + reducedDim N) → ℝ ↦
        (truncReducedEnergy L ε K J u₀
          (WithLp.toLp 2 (fun i ↦ x (Fin.castAdd (reducedDim N) i))) : EReal) +
          (MvPolynomial.eval x P_snd : EReal)) =
      fun x : Fin (reducedDim N + reducedDim N) → ℝ ↦
        (twoLIReducedModifiedEnergy L hL τ ε K β J u₀ (WithLp.toLp 2 x) : EReal) := by
    ext x
    rw [← EReal.coe_add]
    congr 1
    have hfst_eq : WithLp.toLp 2 (fun i ↦ x (Fin.castAdd (reducedDim N) i)) =
        fstProdLinear (reducedDim N) (WithLp.toLp 2 x) := by
      ext i; simp [fstProdLinear_ofLp]
    have hsnd_quad :
        MvPolynomial.eval x P_snd =
          (β / 2) * ‖sndProdLinear (reducedDim N) (WithLp.toLp 2 x)‖ ^ 2 +
            (1 / (4 * τ)) * inner ℝ (sndProdLinear (reducedDim N) (WithLp.toLp 2 x))
              (invNegLaplacianReduced L hL N
                (sndProdLinear (reducedDim N) (WithLp.toLp 2 x))) := by
      dsimp only [P_snd]
      rw [map_mul, MvPolynomial.eval_C, ← inner_clm_eq_eval_mvPolynomial Q x]
      simp only [Q, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [hfst_eq, hsnd_quad]
    unfold twoLIReducedModifiedEnergy
    ring
  rwa [heq] at hsum

/-- Explicit Step-3 Łojasiewicz inequality (`NCHV3.tex`, line 1016) for
`twoLIReducedModifiedEnergy` at `(y_star, 0)` proved directly via
`satisfiesLojasiewiczAt_pair_zero_of_posDef_quad`. -/
theorem satisfiesLojasiewiczAt_twoLIReducedModifiedEnergy_zero {L τ K β : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (ε : ℝ) (hK : 1 < K) (hβ_nn : 0 ≤ β) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J) (u₀ : CellGrid N)
    (y_star : EuclideanSpace ℝ (Fin (reducedDim N))) :
    SatisfiesLojasiewiczAt (twoLIReducedModifiedEnergy L hL τ ε K β J u₀)
      (pairProdEuclid y_star 0) := by
  obtain ⟨μ_min, _, hμ_min, _, hQ_bnds⟩ := exists_invNegLaplacianReduced_bounds hL N
  let Q := (1 / (2 * τ)) • invNegLaplacianReduced L hL N +
    β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (reducedDim N)))
  have hQ_symm : ∀ u v, inner ℝ (Q u) v = inner ℝ u (Q v) := fun u v ↦ by
    simp only [Q, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_invNegLaplacianReduced_symm]
  have hQ_pos : ∀ v, (μ_min / (2 * τ)) * ‖v‖ ^ 2 ≤ inner ℝ v (Q v) := fun v ↦ by
    simp only [Q, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h := mul_le_mul_of_nonneg_left (hQ_bnds v).1 (show 0 ≤ 1 / (2 * τ) by positivity)
    have hβv : 0 ≤ β * ‖v‖ ^ 2 := mul_nonneg hβ_nn (sq_nonneg _)
    linarith [show (1 / (2 * τ)) * (μ_min * ‖v‖ ^ 2) = (μ_min / (2 * τ)) * ‖v‖ ^ 2 by ring]
  have hΦ_grad : ∀ y, HasGradientAt (truncReducedEnergy L ε K J u₀)
      (gradient (truncReducedEnergy L ε K J u₀) y) y := fun y ↦ by
    rw [gradient_truncReducedEnergy L ε hK hJ_even u₀ y]
    exact hasGradientAt_truncReducedEnergy L ε hK hJ_even u₀ y
  have hcd1 : ContDiff ℝ 1 (truncReducedEnergy L ε K J u₀) :=
    (contDiff_truncReducedEnergy L ε hK J u₀).of_le (by decide)
  have hfn : twoLIReducedModifiedEnergy L hL τ ε K β J u₀ =
      fun w ↦ truncReducedEnergy L ε K J u₀ (fstProdLinear (reducedDim N) w) +
        (1 / 2 : ℝ) * inner ℝ (sndProdLinear (reducedDim N) w)
          (Q (sndProdLinear (reducedDim N) w)) := by
    funext w
    simp only [twoLIReducedModifiedEnergy, Q, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [hfn]
  exact satisfiesLojasiewiczAt_pair_zero_of_posDef_quad hΦ_grad
    (satisfiesLojasiewiczAt_of_isSemialgebraicMap hcd1
      (isSemialgebraicMap_truncReducedEnergy L ε K J u₀) y_star)
    Q hQ_symm (by positivity) hQ_pos

/-! ### Repaired Theorem 4.5: Whole-Sequence Convergence to Truncated Steady State -/

/-- Repaired Theorem 4.5 (`NCHV3.tex`, lines 972–1017): under Assumption 3.1, $K > 1$,
$\beta < \frac{\gamma_0 + 1}{3}$, $\tau < \frac{2(\gamma_0 + 1 - 3\beta)}{C_J \varepsilon^4}$, and
$(u_h^1 \| \mathbf{1}) = (u_h^0 \| \mathbf{1})$, every sequence $(u_h^n, \omega_h^n)_{n \ge 0}$
generated by the 2LI scheme Eq. (4.16) converges to a truncated steady state
$(u_h^\infty, \omega_h^\infty)$ solving `IsTruncSteadyState` (with $F_K'$ and
$\Delta_h \omega_h^\infty = 0$), and the modified discrete energy recovers $E_{K,h}(u_h^\infty)$:
$\lim_{n\to\infty} \widetilde{E}_{K,h}(u_h^{n+1}, u_h^{n+1} - u_h^n) =
\lim_{n\to\infty} E_{K,h}(u_h^n) = E_{K,h}(u_h^\infty)$. -/
theorem twoLISeq_tendsto_truncSteadyState {L τ ε K β C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hβ_lt : β < (nonlocalGap L ε J + 1) / 3)
    (hτ_lt : τ < 2 * (nonlocalGap L ε J + 1 - 3 * β) / (C_J * ε ^ 4))
    {u ω : ℕ → CellGrid N} (hseq : IsTwoLISeq L τ ε K J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N)) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsTruncSteadyState L ε K J (u 0) u_inf ω_inf ∧
      laplacianH L ω_inf = 0 ∧
      Tendsto (fun n ↦ twoLIModifiedEnergy L hL τ ε K β J (u (n + 1)) (u (n + 1) - u n))
        atTop (𝓝 (truncDiscreteEnergy L ε K J u_inf)) ∧
      Tendsto (fun n ↦ truncDiscreteEnergy L ε K J (u n))
        atTop (𝓝 (truncDiscreteEnergy L ε K J u_inf)) := by
  have hβ_pos : 0 < β := hβ.pos
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hmass : ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) :=
    hseq.mass_conservation hL hτ hmass_init
  have hδ_mem : ∀ n : ℕ, u (n + 1) - u n ∈ zeroMeanSubspace N := fun n ↦
    sub_mem_zeroMeanSubspace_of_mass_eq ((hmass (n + 1)).trans (hmass n).symm)
  have hgap_pos : 0 < (nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4 := by
    have hden : 0 < C_J * ε ^ 4 := by positivity
    have hmul := (lt_div_iff₀ hden).mp hτ_lt
    linarith
  have hdiss : ∀ n : ℕ,
      (3 / (4 * τ)) * hMinus1Norm L hL (u (n + 2) - u (n + 1)) ^ 2 +
        ((nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4) *
          l2Norm L (u (n + 2) - u (n + 1)) ^ 2 +
        (1 / (4 * τ)) *
          hMinus1Norm L hL ((u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) ^ 2 +
        twoLIModifiedEnergy L hL τ ε K β J (u (n + 2)) (u (n + 2) - u (n + 1)) ≤
          twoLIModifiedEnergy L hL τ ε K β J (u (n + 1)) (u (n + 1) - u n) := fun n ↦
    (hseq n).energy_dissipation_sharp hL hτ hε hK hβ hJ_even hCJ
      ((hmass (n + 1)).trans (hmass n).symm)
  have hanti := hseq.modifiedEnergy_antitone hL hτ hε hK hβ hCJ_pos hJ_even hCJ
    hβ_lt.le hτ_lt.le hmass_init
  set E₀ := twoLIModifiedEnergy L hL τ ε K β J (u 1) (u 1 - u 0)
  obtain ⟨c_K, hc_K⟩ := truncDiscreteEnergy_ge_half_l2Norm_sq L ε hK hJ_nn
  have hl2_succ_bdd : ∀ n : ℕ, l2Norm L (u (n + 1)) ^ 2 ≤ 2 * (E₀ + c_K * L ^ 2) := fun n ↦ by
    have he_le : truncDiscreteEnergy L ε K J (u (n + 1)) ≤ E₀ := by
      have hmod := hanti (Nat.zero_le n)
      dsimp only at hmod
      rw [twoLIModifiedEnergy_def] at hmod
      have hnn1 : 0 ≤ (β / 2) * l2Norm L (u (n + 1) - u n) ^ 2 := by positivity
      have hnn2 : 0 ≤ (1 / (4 * τ)) * hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by positivity
      linarith
    linarith [hc_K (u (n + 1))]
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun n ↦ toReduced (u n)
  set Z : ℕ → EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) :=
    fun n ↦ pairProdEuclid (Y (n + 1)) (Y (n + 1) - Y n)
  have hY_bdd : Bornology.IsBounded (Set.range Y) := by
    have hb : ∀ n : ℕ, l2Norm L (u n) ^ 2 ≤
        max (l2Norm L (u 0) ^ 2) (2 * (E₀ + c_K * L ^ 2)) := fun n ↦ by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_trans (hl2_succ_bdd k) (le_max_right _ _)
    exact isBounded_range_toReduced_of_l2Norm_sq_le hL hb
  have hZ_bdd : Bornology.IsBounded (Set.range Z) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hY_bdd
    have hR_nn : 0 ≤ R := by
      have h0 := hR (Set.mem_range_self 0)
      rw [Metric.mem_closedBall, dist_zero_right] at h0
      exact le_trans (norm_nonneg _) h0
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨3 * R, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖Y (n + 1)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self (n + 1))
    have h0 : ‖Y n‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self n)
    have hdiff : ‖Y (n + 1) - Y n‖ ≤ 2 * R := by linarith [norm_sub_le (Y (n + 1)) (Y n)]
    have hsq : ‖Z n‖ ^ 2 ≤ (3 * R) ^ 2 := by
      dsimp only [Z]; rw [norm_sq_pairProdEuclid]
      nlinarith [norm_nonneg (Y (n + 1)), norm_nonneg (Y (n + 1) - Y n)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  set G := twoLIReducedModifiedEnergy L hL τ ε K β J (u 0)
  have hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ, G (Z n) - G (Z (n + 1)) ≥ c₂ * ‖Z (n + 1) - Z n‖ ^ 2 := by
    set c_step := min (3 * c_min / (4 * τ * gridStep L N ^ 2))
      (c_min / (4 * τ * gridStep L N ^ 2))
    have hc_pos : 0 < c_step := lt_min (by positivity) (by positivity)
    refine ⟨c_step, hc_pos, fun n ↦ ?_⟩
    have hd := hdiss n
    rw [twoLIModifiedEnergy_eq_gridStep_sq_mul_reduced hL τ ε K β J (hmass (n + 2))
          (hδ_mem (n + 1)),
      twoLIModifiedEnergy_eq_gridStep_sq_mul_reduced hL τ ε K β J (hmass (n + 1)) (hδ_mem n)] at hd
    have hnn_l2 : 0 ≤ ((nonlocalGap L ε J + 1 - 3 * β) / 2 - ε ^ 4 * C_J * τ / 4) *
        l2Norm L (u (n + 2) - u (n + 1)) ^ 2 := mul_nonneg hgap_pos.le (sq_nonneg _)
    have hsp1 : c_min * ‖Y (n + 2) - Y (n + 1)‖ ^ 2 ≤
        hMinus1Norm L hL (u (n + 2) - u (n + 1)) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec _ (hδ_mem (n + 1))).1
    have hdd_mem : (u (n + 2) - u (n + 1)) - (u (n + 1) - u n) ∈ zeroMeanSubspace N :=
      Submodule.sub_mem _ (hδ_mem (n + 1)) (hδ_mem n)
    have hsp2 : c_min * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2 ≤
        hMinus1Norm L hL ((u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec _ hdd_mem).1
    have hZ_norm : ‖Z (n + 1) - Z n‖ ^ 2 =
        ‖Y (n + 2) - Y (n + 1)‖ ^ 2 + ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2 := by
      dsimp only [Z]; rw [pairProdEuclid_sub, norm_sq_pairProdEuclid]
    have hm1 := mul_le_mul_of_nonneg_left hsp1 (show 0 ≤ 3 / (4 * τ) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hsp2 (show 0 ≤ 1 / (4 * τ) by positivity)
    have hm1_eq : (3 / (4 * τ)) * (c_min * ‖Y (n + 2) - Y (n + 1)‖ ^ 2) =
        (3 * c_min / (4 * τ)) * ‖Y (n + 2) - Y (n + 1)‖ ^ 2 := by ring
    have hm2_eq : (1 / (4 * τ)) * (c_min * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2) =
        (c_min / (4 * τ)) * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2 := by ring
    rw [hm1_eq] at hm1; rw [hm2_eq] at hm2
    have hc_le1 : c_step * gridStep L N ^ 2 ≤ 3 * c_min / (4 * τ) := by
      have := mul_le_mul_of_nonneg_right (min_le_left
        (3 * c_min / (4 * τ * gridStep L N ^ 2)) (c_min / (4 * τ * gridStep L N ^ 2))) hh_sq_pos.le
      have heq : (3 * c_min / (4 * τ * gridStep L N ^ 2)) * gridStep L N ^ 2 =
          3 * c_min / (4 * τ) := by field_simp [hτ.ne', (gridStep_pos hL N).ne']
      rwa [heq] at this
    have hc_le2 : c_step * gridStep L N ^ 2 ≤ c_min / (4 * τ) := by
      have := mul_le_mul_of_nonneg_right (min_le_right
        (3 * c_min / (4 * τ * gridStep L N ^ 2)) (c_min / (4 * τ * gridStep L N ^ 2))) hh_sq_pos.le
      have heq : (c_min / (4 * τ * gridStep L N ^ 2)) * gridStep L N ^ 2 =
          c_min / (4 * τ) := by field_simp [hτ.ne', (gridStep_pos hL N).ne']
      rwa [heq] at this
    have hprod_le : (c_step * ‖Z (n + 1) - Z n‖ ^ 2) * gridStep L N ^ 2 ≤
        (G (Z n) - G (Z (n + 1))) * gridStep L N ^ 2 := by
      rw [hZ_norm]
      have hsub1 := mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg ‖Y (n + 2) - Y (n + 1)‖)
      have hsub2 := mul_le_mul_of_nonneg_right hc_le2
        (sq_nonneg ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖)
      simp only [toReduced_sub] at hd
      dsimp only [G, Z, Y] at hd ⊢
      linarith
    exact le_of_mul_le_mul_right hprod_le hh_sq_pos
  have hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ, ‖gradient G (Z (n + 1))‖ ≤ c₃ * ‖Z (n + 1) - Z n‖ := by
    set c₃ := 2 * C_inv / τ + 5 * β
    refine ⟨c₃, by positivity, fun n ↦ ?_⟩
    set δ₁ := u (n + 2) - u (n + 1)
    set δ₀ := u (n + 1) - u n
    have hδ₁ := hδ_mem (n + 1)
    have hδ₀ := hδ_mem n
    have hdd := Submodule.sub_mem _ hδ₁ hδ₀
    let Q := (1 / (2 * τ)) • invNegLaplacianReduced L hL N +
      β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (reducedDim N)))
    have hgrad_Z : gradient G (Z (n + 1)) =
        pairProdEuclid
          (toReduced (truncChemPotential L ε K J (u (n + 2))))
          (Q (Y (n + 2) - Y (n + 1))) := by
      have hg :=
        (hasGradientAt_twoLIReducedModifiedEnergy hL τ ε hK β hJ_even (u 0) (Z (n + 1))).gradient
      dsimp only [G, Z] at hg ⊢
      rw [hg, fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid,
        fromReduced_toReduced_of_mass_eq (hmass (n + 2))]
    rw [hgrad_Z]
    have hproj_ω : (zeroMeanProj N (ω (n + 2))).1 =
        -(1 / τ) • invNegLaplacian L hL δ₁ -
          (1 / (2 * τ)) • invNegLaplacian L hL (δ₁ - δ₀) := by
      have hlap_eq : (fun p ↦ -laplacianH L (zeroMeanProj N (ω (n + 2))).1 p) =
          -(1 / τ) • δ₁ - (1 / (2 * τ)) • (δ₁ - δ₀) := by
        rw [laplacianH_zeroMeanProj, ← (hseq n).lap_eq]
        funext p
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, δ₁, δ₀]
        field_simp [hτ.ne']; ring
      rw [← invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace L hL
          (zeroMeanProj N (ω (n + 2))).2, hlap_eq,
        invNegLaplacian_sub_of_mem hL (Submodule.smul_mem _ _ hδ₁) (Submodule.smul_mem _ _ hdd),
        invNegLaplacian_smul_of_mem hL _ hδ₁, invNegLaplacian_smul_of_mem hL _ hdd]
    have hb_ω : ‖toReduced (ω (n + 2))‖ ≤
        (C_inv / τ) * ‖Y (n + 2) - Y (n + 1)‖ +
          (C_inv / (2 * τ)) * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by
      rw [← toReduced_zeroMeanProj (ω (n + 2)), hproj_ω, toReduced_sub, toReduced_smul,
        toReduced_smul]
      have htri := norm_sub_le ((-(1 / τ)) • toReduced (invNegLaplacian L hL δ₁))
        ((1 / (2 * τ)) • toReduced (invNegLaplacian L hL (δ₁ - δ₀)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (one_div_pos.mpr hτ), abs_of_pos (by positivity)] at htri
      have hb1 := (hspec δ₁ hδ₁).2.2
      have hb2 := (hspec (δ₁ - δ₀) hdd).2.2
      have hy1 : toReduced δ₁ = Y (n + 2) - Y (n + 1) := toReduced_sub _ _
      have hy2 : toReduced (δ₁ - δ₀) = (Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n) := by
        rw [toReduced_sub, toReduced_sub, toReduced_sub]
      rw [hy1] at hb1; rw [hy2] at hb2
      have hm1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 1 / τ by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 1 / (2 * τ) by positivity)
      have he1 : (1 / τ) * (C_inv * ‖Y (n + 2) - Y (n + 1)‖) =
          (C_inv / τ) * ‖Y (n + 2) - Y (n + 1)‖ := by ring
      have he2 : (1 / (2 * τ)) * (C_inv * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖) =
          (C_inv / (2 * τ)) * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by ring
      linarith
    set dF₁ : CellGrid N := fun p ↦ truncPotentialDeriv K (u (n + 2) p) -
      truncPotentialDeriv K (u (n + 1) p)
    set dF₀ : CellGrid N := fun p ↦ truncPotentialDeriv K (u (n + 1) p) -
      truncPotentialDeriv K (u n p)
    have hchem_eq : truncChemPotential L ε K J (u (n + 2)) = ω (n + 2) + dF₁ - dF₀ := by
      rw [(hseq n).pot_eq]
      funext p
      simp only [truncChemPotential_apply, Pi.add_apply, Pi.sub_apply, dF₁, dF₀]
      ring
    have hb_dF₁ : ‖toReduced dF₁‖ ≤ β * ‖Y (n + 2) - Y (n + 1)‖ := by
      have hsq : ‖toReduced dF₁‖ ^ 2 ≤ (β * ‖Y (n + 2) - Y (n + 1)‖) ^ 2 := by
        calc ‖toReduced dF₁‖ ^ 2 ≤ cellInner dF₁ dF₁ := norm_sq_toReduced_le_cellInner dF₁
          _ = ∑ p, (dF₁ p) ^ 2 := by simp [cellInner_def, sq]
          _ ≤ ∑ p, (β * |δ₁ p|) ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hlip := hβ.abs_deriv_sub_le (u (n + 2) p) (u (n + 1) p)
              rw [deriv_truncPotential hK, deriv_truncPotential hK] at hlip
              rw [← sq_abs (dF₁ p)]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlip
          _ = β ^ 2 * cellInner δ₁ δ₁ := by
              rw [cellInner_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [mul_pow, sq_abs]; ring
          _ = (β * ‖Y (n + 2) - Y (n + 1)‖) ^ 2 := by
              rw [← norm_sq_toReduced_of_mem_zeroMeanSubspace hδ₁, toReduced_sub]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ_pos.le (norm_nonneg _))).mp hsq
    have hb_dF₀ : ‖toReduced dF₀‖ ≤
        β * ‖Y (n + 2) - Y (n + 1)‖ + β * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by
      have hb0 : ‖toReduced dF₀‖ ≤ β * ‖Y (n + 1) - Y n‖ := by
        have hsq : ‖toReduced dF₀‖ ^ 2 ≤ (β * ‖Y (n + 1) - Y n‖) ^ 2 := by
          calc ‖toReduced dF₀‖ ^ 2 ≤ cellInner dF₀ dF₀ := norm_sq_toReduced_le_cellInner dF₀
            _ = ∑ p, (dF₀ p) ^ 2 := by simp [cellInner_def, sq]
            _ ≤ ∑ p, (β * |δ₀ p|) ^ 2 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                have hlip := hβ.abs_deriv_sub_le (u (n + 1) p) (u n p)
                rw [deriv_truncPotential hK, deriv_truncPotential hK] at hlip
                rw [← sq_abs (dF₀ p)]
                exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlip
            _ = β ^ 2 * cellInner δ₀ δ₀ := by
                rw [cellInner_def, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [mul_pow, sq_abs]; ring
            _ = (β * ‖Y (n + 1) - Y n‖) ^ 2 := by
                rw [← norm_sq_toReduced_of_mem_zeroMeanSubspace hδ₀, toReduced_sub]; ring
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ_pos.le (norm_nonneg _))).mp hsq
      have htri_y : ‖Y (n + 1) - Y n‖ ≤
          ‖Y (n + 2) - Y (n + 1)‖ + ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by
        have h := norm_sub_le (Y (n + 2) - Y (n + 1)) ((Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n))
        have heq_y : (Y (n + 2) - Y (n + 1)) -
            ((Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)) = Y (n + 1) - Y n := by abel
        rwa [heq_y] at h
      calc ‖toReduced dF₀‖ ≤ β * ‖Y (n + 1) - Y n‖ := hb0
        _ ≤ β * (‖Y (n + 2) - Y (n + 1)‖ +
              ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖) :=
            mul_le_mul_of_nonneg_left htri_y hβ_pos.le
        _ = β * ‖Y (n + 2) - Y (n + 1)‖ +
              β * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by ring
    have hZ_sub : Z (n + 1) - Z n =
        pairProdEuclid (Y (n + 2) - Y (n + 1)) ((Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)) := by
      dsimp only [Z]; exact pairProdEuclid_sub _ _ _ _
    have hn_fst : ‖Y (n + 2) - Y (n + 1)‖ ≤ ‖Z (n + 1) - Z n‖ := by
      rw [hZ_sub]; exact norm_fst_le_pairProdEuclid _ _
    have hn_snd : ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ≤ ‖Z (n + 1) - Z n‖ := by
      rw [hZ_sub]; exact norm_snd_le_pairProdEuclid _ _
    have hf1 : ‖toReduced (truncChemPotential L ε K J (u (n + 2)))‖ ≤
        (3 * C_inv / (2 * τ) + 3 * β) * ‖Z (n + 1) - Z n‖ := by
      rw [hchem_eq, toReduced_sub, toReduced_add]
      have htri1 := norm_sub_le (toReduced (ω (n + 2)) + toReduced dF₁) (toReduced dF₀)
      have htri2 := norm_add_le (toReduced (ω (n + 2))) (toReduced dF₁)
      have hm1a := mul_le_mul_of_nonneg_left hn_fst (show 0 ≤ C_inv / τ by positivity)
      have hm1b := mul_le_mul_of_nonneg_left hn_fst hβ_pos.le
      have hm2a := mul_le_mul_of_nonneg_left hn_snd (show 0 ≤ C_inv / (2 * τ) by positivity)
      have hm2b := mul_le_mul_of_nonneg_left hn_snd hβ_pos.le
      have hsum_c : (C_inv / τ) * ‖Z (n + 1) - Z n‖ + 2 * (β * ‖Z (n + 1) - Z n‖) +
          (C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖ + β * ‖Z (n + 1) - Z n‖ =
          (3 * C_inv / (2 * τ) + 3 * β) * ‖Z (n + 1) - Z n‖ := by ring
      linarith
    have hf2 : ‖Q (Y (n + 2) - Y (n + 1))‖ ≤
        (C_inv / (2 * τ) + β) * ‖Z (n + 1) - Z n‖ := by
      have hy1 : Y (n + 2) - Y (n + 1) = toReduced δ₁ := (toReduced_sub _ _).symm
      have hQ_tri : ‖Q (Y (n + 2) - Y (n + 1))‖ ≤
          (1 / (2 * τ)) * ‖toReduced (invNegLaplacian L hL δ₁)‖ +
            β * ‖Y (n + 2) - Y (n + 1)‖ := by
        dsimp only [Q]
        rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
        have ht := norm_add_le
          ((1 / (2 * τ)) • invNegLaplacianReduced L hL N (Y (n + 2) - Y (n + 1)))
          (β • (Y (n + 2) - Y (n + 1)))
        have hs1 : ‖(1 / (2 * τ)) • invNegLaplacianReduced L hL N (Y (n + 2) - Y (n + 1))‖ =
            (1 / (2 * τ)) * ‖toReduced (invNegLaplacian L hL δ₁)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hy1,
            invNegLaplacianReduced_toReduced hL hδ₁]
        have hs2 : ‖β • (Y (n + 2) - Y (n + 1))‖ = β * ‖Y (n + 2) - Y (n + 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos]
        rw [hs1, hs2] at ht; exact ht
      have hb1 := (hspec δ₁ hδ₁).2.2
      rw [← hy1] at hb1
      have hm1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 1 / (2 * τ) by positivity)
      have hm2a := mul_le_mul_of_nonneg_left hn_fst (show 0 ≤ C_inv / (2 * τ) by positivity)
      have hm2b := mul_le_mul_of_nonneg_left hn_fst hβ_pos.le
      have he1 : (1 / (2 * τ)) * (C_inv * ‖Y (n + 2) - Y (n + 1)‖) =
          (C_inv / (2 * τ)) * ‖Y (n + 2) - Y (n + 1)‖ := by ring
      have he2 : (C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖ + β * ‖Z (n + 1) - Z n‖ =
          (C_inv / (2 * τ) + β) * ‖Z (n + 1) - Z n‖ := by ring
      linarith
    have hsq :
        ‖pairProdEuclid (toReduced (truncChemPotential L ε K J (u (n + 2))))
          (Q (Y (n + 2) - Y (n + 1)))‖ ^ 2 ≤ (c₃ * ‖Z (n + 1) - Z n‖) ^ 2 := by
      rw [norm_sq_pairProdEuclid]
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) hf1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) hf2 2
      have hcoef : ((3 * C_inv / (2 * τ) + 3 * β) * ‖Z (n + 1) - Z n‖) ^ 2 +
          ((C_inv / (2 * τ) + β) * ‖Z (n + 1) - Z n‖) ^ 2 ≤
          ((2 * C_inv / τ + 5 * β) * ‖Z (n + 1) - Z n‖) ^ 2 := by
        have hid : ((2 * C_inv / τ + 5 * β) * ‖Z (n + 1) - Z n‖) ^ 2 -
            (((3 * C_inv / (2 * τ) + 3 * β) * ‖Z (n + 1) - Z n‖) ^ 2 +
              ((C_inv / (2 * τ) + β) * ‖Z (n + 1) - Z n‖) ^ 2) =
            ((3 / 2 : ℝ) * (C_inv / τ) ^ 2 + 10 * (C_inv / τ) * β + 15 * β ^ 2) *
              ‖Z (n + 1) - Z n‖ ^ 2 := by ring
        have hnn : 0 ≤ ((3 / 2 : ℝ) * (C_inv / τ) ^ 2 + 10 * (C_inv / τ) * β + 15 * β ^ 2) *
            ‖Z (n + 1) - Z n‖ ^ 2 := by positivity
        linarith
      dsimp only [c₃]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hcd1 : ContDiff ℝ 1 G :=
    (contDiff_twoLIReducedModifiedEnergy hL τ ε hK β J (u 0)).of_le (by decide)
  obtain ⟨z_star, hz_lim⟩ := tendsto_of_semialgebraic_gradient_descent hcd1
    (isSemialgebraicMap_twoLIReducedModifiedEnergy hL τ ε K β J (u 0)) hZ_bdd hH1 hH2
  set y_star := fstProdLinear (reducedDim N) z_star
  have hy_succ : Tendsto (fun n ↦ Y (n + 1)) atTop (𝓝 y_star) := by
    have hc := (fstProdLinear (reducedDim N)).continuous.tendsto z_star |>.comp hz_lim
    have heq : (fstProdLinear (reducedDim N) ∘ Z) = fun n ↦ Y (n + 1) :=
      funext fun n ↦ fstProdLinear_pairProdEuclid _ _
    rwa [heq] at hc
  have hy_lim : Tendsto Y atTop (𝓝 y_star) := (tendsto_add_atTop_iff_nat 1).mp hy_succ
  set u_inf := fromReduced (u 0) y_star
  set ω_inf := truncChemPotential L ε K J u_inf
  have hu_lim : Tendsto u atTop (𝓝 u_inf) := by
    have hc := (continuous_fromReduced (u 0)).tendsto y_star |>.comp hy_lim
    have heq : (fromReduced (u 0) ∘ Y) = u := funext fun n ↦
      fromReduced_toReduced_of_mass_eq (hmass n)
    rwa [heq] at hc
  have htrd_cont : Continuous (truncPotentialDeriv K) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_truncPotentialDeriv hK x).continuousAt
  have hω_succ2 : Tendsto (fun n ↦ ω (n + 2)) atTop (𝓝 ω_inf) := by
    rw [tendsto_pi_nhds]
    intro p
    have heq : (fun n ↦ ω (n + 2) p) = fun n ↦
        2 * truncPotentialDeriv K (u (n + 1) p) - truncPotentialDeriv K (u n p) +
          ε ^ 2 * convOne L J * u (n + 2) p - ε ^ 2 * gridConv L J (u (n + 2)) p :=
      funext fun n ↦ congrFun (hseq n).pot_eq p
    rw [heq]
    have hu_succ2 := hu_lim.comp (tendsto_add_atTop_nat 2)
    have hu_succ1 := hu_lim.comp (tendsto_add_atTop_nat 1)
    have h2 := tendsto_pi_nhds.mp hu_succ2 p
    have h1 := tendsto_pi_nhds.mp hu_succ1 p
    have h0 := tendsto_pi_nhds.mp hu_lim p
    have hconv_cont : Continuous (fun v : CellGrid N ↦ gridConv L J v p) := by
      simp only [gridConv_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        continuous_const.mul (continuous_apply _))
    have hconv_lim := (hconv_cont.tendsto u_inf).comp hu_succ2
    have htot := (((((htrd_cont.tendsto (u_inf p) |>.comp h1).const_mul 2).sub
      (htrd_cont.tendsto (u_inf p) |>.comp h0)).add
      (h2.const_mul (ε ^ 2 * convOne L J))).sub (hconv_lim.const_mul (ε ^ 2)))
    have hval : 2 * truncPotentialDeriv K (u_inf p) - truncPotentialDeriv K (u_inf p) +
        ε ^ 2 * convOne L J * u_inf p - ε ^ 2 * gridConv L J u_inf p = ω_inf p := by
      simp only [ω_inf, truncChemPotential_apply]; ring
    rwa [hval] at htot
  have hω_lim : Tendsto ω atTop (𝓝 ω_inf) := (tendsto_add_atTop_iff_nat 2).mp hω_succ2
  have hlap_cont : Continuous (laplacianH L (N := N)) := by
    rw [continuous_pi_iff]
    intro p
    simp only [laplacianH_apply, diffX_apply, diffY_apply, gradX_apply, gradY_apply]
    fun_prop
  have hlap_zero : laplacianH L ω_inf = 0 := by
    have hlhs : Tendsto (fun n ↦
        (fun p ↦ (3 * u (n + 2) p - 4 * u (n + 1) p + u n p) / (2 * τ))) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro p
      have h2 := tendsto_pi_nhds.mp (hu_lim.comp (tendsto_add_atTop_nat 2)) p
      have h1 := tendsto_pi_nhds.mp (hu_lim.comp (tendsto_add_atTop_nat 1)) p
      have h0 := tendsto_pi_nhds.mp hu_lim p
      have hlin := (((h2.const_mul 3).sub (h1.const_mul 4)).add h0).div_const (2 * τ)
      have hval : (3 * u_inf p - 4 * u_inf p + u_inf p) / (2 * τ) = 0 := by ring
      rwa [hval] at hlin
    have hrhs : Tendsto (fun n ↦ laplacianH L (ω (n + 2))) atTop (𝓝 (laplacianH L ω_inf)) :=
      (hlap_cont.tendsto ω_inf).comp hω_succ2
    have heq : (fun n ↦ laplacianH L (ω (n + 2))) =
        fun n ↦ (fun p ↦ (3 * u (n + 2) p - 4 * u (n + 1) p + u n p) / (2 * τ)) :=
      funext fun n ↦ ((hseq n).lap_eq).symm
    rw [heq] at hrhs
    exact tendsto_nhds_unique hrhs hlhs
  have htr_cont : Continuous (truncPotential K) := (contDiff_truncPotential hK).continuous
  have he_cont : Continuous (truncDiscreteEnergy L ε K J (N := N)) := by
    have heq : truncDiscreteEnergy L ε K J = fun v : CellGrid N ↦
        gridStep L N ^ 2 * (∑ p, truncPotential K (v p)) +
          (ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * ∑ p, v p * v p) -
          (ε ^ 2 / 2) * gridStep L N ^ 2 *
            ∑ p, v p * (gridStep L N ^ 2 * ∑ q, J q * v (p.1 - q.1, p.2 - q.2)) := by
      funext v; simp [truncDiscreteEnergy_def, l2Norm_sq, cellInner_def, gridConv_apply]
    rw [heq]
    exact ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        htr_cont.comp (continuous_apply p))).add
      (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        (continuous_apply p).mul (continuous_apply p))))).sub
      (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        (continuous_apply p).mul (continuous_const.mul (continuous_finsetSum _ fun q _ ↦
          continuous_const.mul (continuous_apply _)))))
  have he_lim : Tendsto (fun n ↦ truncDiscreteEnergy L ε K J (u n))
      atTop (𝓝 (truncDiscreteEnergy L ε K J u_inf)) :=
    (he_cont.tendsto u_inf).comp hu_lim
  have hmod_lim : Tendsto
      (fun n ↦ twoLIModifiedEnergy L hL τ ε K β J (u (n + 1)) (u (n + 1) - u n))
      atTop (𝓝 (truncDiscreteEnergy L ε K J u_inf)) := by
    have hl2_zero : Tendsto (fun n ↦ l2Norm L (u (n + 1) - u n) ^ 2) atTop (𝓝 0) := by
      have hc_l2 : Continuous (fun v : CellGrid N ↦ l2Norm L v ^ 2) := by
        have heq : (fun v : CellGrid N ↦ l2Norm L v ^ 2) =
            fun v ↦ gridStep L N ^ 2 * ∑ p, v p * v p :=
          funext fun v ↦ by simp [l2Norm_sq, cellInner_def]
        rw [heq]
        exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
          (continuous_apply p).mul (continuous_apply p))
      have hdiff_u : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) := by
        simpa [sub_self] using (hu_lim.comp (tendsto_add_atTop_nat 1)).sub hu_lim
      have hcomp := (hc_l2.tendsto 0).comp hdiff_u
      have h0 : l2Norm L (0 : CellGrid N) ^ 2 = 0 := by simp [l2Norm_sq, cellInner_def]
      rwa [h0] at hcomp
    have hh1_zero : Tendsto (fun n ↦ hMinus1Norm L hL (u (n + 1) - u n) ^ 2) atTop (𝓝 0) := by
      have hc := continuous_hMinus1Norm_sq_fromReduced hL (0 : CellGrid N) |>.tendsto 0
      have hdiff_y : Tendsto (fun n ↦ Y (n + 1) - Y n) atTop (𝓝 0) := by
        simpa [sub_self] using hy_succ.sub hy_lim
      have hcomp := hc.comp hdiff_y
      have h0 : hMinus1Norm L hL (fromReduced 0 0 - (0 : CellGrid N)) ^ 2 = 0 := by
        rw [fromReduced_zero_zero, sub_self, hMinus1Norm_def, invNegLaplacian_zero hL]
        simp [cellInner_def]
      rw [h0] at hcomp
      refine hcomp.congr fun n ↦ ?_
      have heq_u : fromReduced 0 (Y (n + 1) - Y n) - 0 = u (n + 1) - u n := by
        rw [sub_zero, ← toReduced_sub]
        have hm0 : cellInner (u (n + 1) - u n) (oneCellGrid N) =
            cellInner (0 : CellGrid N) (oneCellGrid N) := by
          rw [mem_zeroMeanSubspace_iff.mp (hδ_mem n)]; simp [cellInner_def]
        exact fromReduced_toReduced_of_mass_eq hm0
      dsimp only [Function.comp_apply]
      rw [heq_u]
    have he_succ := he_lim.comp (tendsto_add_atTop_nat 1)
    have hsum := (he_succ.add (hl2_zero.const_mul (β / 2))).add (hh1_zero.const_mul (1 / (4 * τ)))
    simpa [twoLIModifiedEnergy_def] using hsum
  exact ⟨u_inf, ω_inf, hu_lim, hω_lim,
    (isTruncSteadyState_iff L ε K J (u 0) u_inf ω_inf).mpr
      ⟨cellInner_fromReduced_oneCellGrid (u 0) y_star, hlap_zero, rfl⟩,
    hlap_zero, hmod_lim, he_lim⟩

/-- Untruncated steady-state corollary for the 2LI scheme whenever the trajectory remains inside
the untruncated box $|u_h^n(p)| \le K$. -/
theorem twoLISeq_tendsto_steadyState_of_abs_le {L τ ε K β C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hK : 1 < K) (hβ : HasBoundedSecondDeriv (truncPotential K) β)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hβ_lt : β < (nonlocalGap L ε J + 1) / 3)
    (hτ_lt : τ < 2 * (nonlocalGap L ε J + 1 - 3 * β) / (C_J * ε ^ 4))
    {u ω : ℕ → CellGrid N} (hseq : IsTwoLISeq L τ ε K J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N))
    (hbound : ∀ (n : ℕ) (p : ZMod N × ZMod N), |u n p| ≤ K) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsSteadyState L ε J (u 0) u_inf ω_inf ∧
      laplacianH L ω_inf = 0 := by
  obtain ⟨u_inf, ω_inf, hu_lim, hω_lim, htr, hlap_zero, _, _⟩ :=
    twoLISeq_tendsto_truncSteadyState hL hτ hε hK hβ hCJ_pos hJ_nn hJ_even hCJ hβ_lt hτ_lt hseq
      hmass_init
  have hlim_abs : ∀ p, |u_inf p| ≤ K := fun p ↦
    le_of_tendsto' ((continuous_abs.tendsto (u_inf p)).comp (tendsto_pi_nhds.mp hu_lim p))
      fun n ↦ hbound n p
  exact ⟨u_inf, ω_inf, hu_lim, hω_lim, htr.isSteadyState_of_abs_le hK hlim_abs, hlap_zero⟩

/-! ### Remark 4.1: Explicit $\tau$-Dependence and $\tau \to 0^+$ Divergence of Modified Energies -/

/-- Remark 4.1 (`NCHV3.tex`, lines 1018–1020) for BDF2: for any nonzero zero-mean increment
$v_h \in \mathcal{M}_h^0$, the BDF2 modified energy $\widetilde{E}_h(u_h, v_h)$ depends strictly
decreasingly on $\tau > 0$ and diverges to $+\infty$ as $\tau \to 0^+$. -/
theorem bdf2ModifiedEnergy_strictAnti_tau {L : ℝ} (hL : 0 < L) (ε : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u : CellGrid N) {v : CellGrid N}
    (hv : v ∈ zeroMeanSubspace N) (hv_ne : v ≠ 0) :
    (∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ < τ₂ →
      bdf2ModifiedEnergy L hL τ₂ ε J u v < bdf2ModifiedEnergy L hL τ₁ ε J u v) ∧
    (∀ B : ℝ, ∃ τ₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      B < bdf2ModifiedEnergy L hL τ ε J u v) := by
  obtain ⟨c_min, _, _, hc_min, _, _, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hto_ne : toReduced v ≠ 0 := ne_zero_toReduced_of_mem_zeroMeanSubspace hv hv_ne
  have hh1_pos : 0 < hMinus1Norm L hL v ^ 2 :=
    lt_of_lt_of_le (mul_pos hc_min (sq_pos_of_pos (norm_pos_iff.mpr hto_ne))) (hspec v hv).1
  refine ⟨fun {τ₁ τ₂} hτ₁ hlt ↦ ?_, fun B ↦ ?_⟩
  · have hdiv : 1 / (4 * τ₂) < 1 / (4 * τ₁) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hmul := mul_lt_mul_of_pos_right hdiv hh1_pos
    rw [bdf2ModifiedEnergy_def, bdf2ModifiedEnergy_def]
    linarith
  · set M := max 1 (B - discreteEnergy L ε J u + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hB_lt : B - discreteEnergy L ε J u < M :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨hMinus1Norm L hL v ^ 2 / (4 * M), by positivity, fun τ hτ hτ_lt ↦ ?_⟩
    have hmul_lt : 4 * τ * M < hMinus1Norm L hL v ^ 2 := by
      have h1 := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hM_pos)).mp hτ_lt
      linarith
    have hdiv_gt : M < (1 / (4 * τ)) * hMinus1Norm L hL v ^ 2 := by
      have h2 : M < hMinus1Norm L hL v ^ 2 / (4 * τ) :=
        (lt_div_iff₀ (show 0 < 4 * τ by positivity)).mpr (by linarith)
      simpa [div_eq_inv_mul, mul_comm] using h2
    rw [bdf2ModifiedEnergy_def]
    linarith

/-- Remark 4.1 (`NCHV3.tex`, lines 1018–1020) for 2LI: for any nonzero zero-mean increment
$v_h \in \mathcal{M}_h^0$, the 2LI modified energy $\widetilde{E}_{K,h}(u_h, v_h)$ depends strictly
decreasingly on $\tau > 0$ and diverges to $+\infty$ as $\tau \to 0^+$. -/
theorem twoLIModifiedEnergy_strictAnti_tau {L : ℝ} (hL : 0 < L) (ε K β : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u : CellGrid N) {v : CellGrid N}
    (hv : v ∈ zeroMeanSubspace N) (hv_ne : v ≠ 0) :
    (∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ < τ₂ →
      twoLIModifiedEnergy L hL τ₂ ε K β J u v < twoLIModifiedEnergy L hL τ₁ ε K β J u v) ∧
    (∀ B : ℝ, ∃ τ₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      B < twoLIModifiedEnergy L hL τ ε K β J u v) := by
  obtain ⟨c_min, _, _, hc_min, _, _, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  have hto_ne : toReduced v ≠ 0 := ne_zero_toReduced_of_mem_zeroMeanSubspace hv hv_ne
  have hh1_pos : 0 < hMinus1Norm L hL v ^ 2 :=
    lt_of_lt_of_le (mul_pos hc_min (sq_pos_of_pos (norm_pos_iff.mpr hto_ne))) (hspec v hv).1
  refine ⟨fun {τ₁ τ₂} hτ₁ hlt ↦ ?_, fun B ↦ ?_⟩
  · have hdiv : 1 / (4 * τ₂) < 1 / (4 * τ₁) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hmul := mul_lt_mul_of_pos_right hdiv hh1_pos
    rw [twoLIModifiedEnergy_def, twoLIModifiedEnergy_def]
    linarith
  · set base := truncDiscreteEnergy L ε K J u + (β / 2) * l2Norm L v ^ 2
    set M := max 1 (B - base + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hB_lt : B - base < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨hMinus1Norm L hL v ^ 2 / (4 * M), by positivity, fun τ hτ hτ_lt ↦ ?_⟩
    have hmul_lt : 4 * τ * M < hMinus1Norm L hL v ^ 2 := by
      have h1 := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hM_pos)).mp hτ_lt
      linarith
    have hdiv_gt : M < (1 / (4 * τ)) * hMinus1Norm L hL v ^ 2 := by
      have h2 : M < hMinus1Norm L hL v ^ 2 / (4 * τ) :=
        (lt_div_iff₀ (show 0 < 4 * τ by positivity)).mpr (by linarith)
      simpa [div_eq_inv_mul, mul_comm] using h2
    rw [twoLIModifiedEnergy_def]
    dsimp only [base] at hB_lt
    linarith

end

end Papers.arxiv_2509_10180

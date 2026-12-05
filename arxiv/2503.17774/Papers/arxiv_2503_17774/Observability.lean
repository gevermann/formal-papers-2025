module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.PolynomialControl.Basic
public import PaperLib.Optimization.Control.PolynomialControl.Observability
public import Papers.arxiv_2503_17774.PreliminariesHTD

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nonlinear Local Weak Observability and Full-Tensor Rank Criterion for HPDSs

This module formalizes the nonlinear local weak observability foundations and full-tensor
observability rank criterion for homogeneous polynomial dynamical systems (HPDSs) with linear
output $\dot{x}(t) = \mathscr{A} x(t)^{k-1}$, $y(t) = C x(t)$, proved under standard Lean axioms.
Low-rank tensor-train (TTD) and hierarchical Tucker (HTD) recursive observability matrices and
complexity bounds live in `Papers/arxiv_2503_17774/TensorObservability.lean`.

1. **Completeness, $U$-distinguishability, local weak observability, and Definition 4.8 note**:
   bridges `hpdsDrift 𝒜` to `Dynamics.polyHomogDrift`, `Dynamics.IsCompleteAutonomousOn`,
   `Dynamics.IsUDistinguishable`, `Dynamics.IsUIndistinguishable`, and
   `Dynamics.IsLocallyWeaklyObservableAt`, constructs the planar fourth-order (`n = 2, k = 4`)
   almost symmetric cubic rotational dynamic tensor `cubicRotationalTensor`, and proves in
   `erratum_def_4_8_vacuous_counterexample` (both for general dimension $n \ge 1$ and on the
   nonlinear planar cubic rotational HPDS) that the literal "$V$-distinguishable" phrasing in
   Definition 4.8 is `False` at every state by irreflexivity of distinguishability, whereas
   Hermann–Krener "$V$-indistinguishable" local weak observability holds as intended.
2. **Kronecker-sum Jacobians and full-tensor observability criterion**:
   defines the Kronecker-power exponents `obsKronExp`, the Kronecker-power Jacobian matrix
   `kronPowJacobian`, the recursive Kronecker-sum drift matrices `obsMatrixF` and `obsChainMat`,
   and the state-dependent tensor observability matrix `obsMatrixTensor`; proves the exact Fréchet
   derivative of `kroneckerVecPow`, the exact matrix identity
   `Dynamics.nonlinearObsMatrix (hpdsDrift 𝒜) C x = obsMatrixTensor 𝒜 hd C x`, the open-dense
   full-rank observability equivalence (`prop_4_9_observability`), and the linear ($k = 2$, $d = 1$)
   reduction to classical Kalman observability (`prop_4_9_linear_iff_isObservable`).

## Main declarations

* `Papers.arxiv_2503_17774.contDiff_hpdsDrift`,
  `Papers.arxiv_2503_17774.IsCompleteHPDSOn`,
  `Papers.arxiv_2503_17774.IsHPDSUDistinguishable`,
  `Papers.arxiv_2503_17774.IsHPDSUIndistinguishable`,
  `Papers.arxiv_2503_17774.IsHPDSLocallyWeaklyObservableAt`,
  `Papers.arxiv_2503_17774.paperLiteralLocallyWeaklyObservableAt`,
  `Papers.arxiv_2503_17774.not_paperLiteralLocallyWeaklyObservableAt`,
  `Papers.arxiv_2503_17774.cubicRotationalTensor`,
  `Papers.arxiv_2503_17774.erratum_def_4_8_vacuous_counterexample`.
* `Papers.arxiv_2503_17774.obsKroneckerMatPow`,
  `Papers.arxiv_2503_17774.obsKronExp`,
  `Papers.arxiv_2503_17774.kronPowJacobian`,
  `Papers.arxiv_2503_17774.obsMatrixF`,
  `Papers.arxiv_2503_17774.obsChainMat`,
  `Papers.arxiv_2503_17774.obsMatrixTensor`,
  `Papers.arxiv_2503_17774.fderiv_kroneckerVecPow_apply`,
  `Papers.arxiv_2503_17774.nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor`,
  `Papers.arxiv_2503_17774.prop_4_9_observability`,
  `Papers.arxiv_2503_17774.obsMatrixTensor_one_eq_observabilityMatrix`,
  `Papers.arxiv_2503_17774.prop_4_9_linear_iff_isObservable`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`),
Section 4.2 (`\label{sec: observability}`, lines 573–637):
* Definition 4.7 (`manuscript.tex:582-584`): `IsHPDSUDistinguishable`,
  `not_isHPDSUDistinguishable_self`.
* Definition 4.8 (`manuscript.tex:586-588`): `IsHPDSUIndistinguishable`,
  `IsHPDSLocallyWeaklyObservableAt`, `isHPDSLocallyWeaklyObservableAt_iff`,
  `paperLiteralLocallyWeaklyObservableAt`, `erratum_def_4_8_vacuous_counterexample`.
* Proposition 4.9 (`\label{prop:observability}`, `manuscript.tex:608-634`) and $k = 2$ Kalman
  reduction (`manuscript.tex:636`): `obsMatrixF`, `obsChainMat`, `obsMatrixTensor`,
  `nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor`, `prop_4_9_observability`,
  `obsMatrixTensor_one_eq_observabilityMatrix`, `prop_4_9_linear_iff_isObservable`.

## Formalization Notes

In `arXiv:2503.17774v1`, Definition 4.8 (`manuscript.tex:586-588`) states local weak observability
at $x_0 \in M$ by requiring that for every open neighborhood $V \subseteq U$ of $x_0$, "the set of
$V$-distinguishable points from $x_0$ consists only of $x_0$ itself." Because $V$-distinguishability
(Definition 4.7) requires distinct outputs $C x_0(t) \neq C x_1(t)$ along trajectories starting at
$x_0$ and $x_1$, and $C^1$ autonomous ODEs have unique local trajectories, $x_0$ is never
$V$-distinguishable from itself (`Dynamics.not_isUDistinguishable_self`). Hence the set of
$V$-distinguishable points from $x_0$ never equals $\{x_0\}$, as shown for every dimension $n \ge 1$
and on the complete fourth-order planar rotational HPDS in `erratum_def_4_8_vacuous_counterexample`.
Following Hermann and Krener (1977), the intended condition replaces "$V$-distinguishable" with
"$V$-indistinguishable" (`Dynamics.IsLocallyWeaklyObservableAt`).
-/

@[expose] public section

namespace Papers.arxiv_2503_17774

open PaperLib
open scoped ContDiff Kronecker Matrix Topology

/-! ### 1. Completeness, Distinguishability, Local Weak Observability, and Definition 4.8 Note -/

private lemma obs_isAlmostSymmetric_eq {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    IsAlmostSymmetric 𝒜 = Dynamics.IsInputSymmetricTensor 𝒜 := rfl

private lemma obs_hpdsMultilinear_eq {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    hpdsMultilinear 𝒜 = Dynamics.polyMultilinearEval 𝒜 := rfl

private lemma obs_hpdsDrift_eq {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) :
    hpdsDrift 𝒜 = Dynamics.polyHomogDrift 𝒜 := rfl

/-- Smoothness (`ContDiff ℝ m`) of the tensor-based HPDS drift `hpdsDrift 𝒜`. -/
theorem contDiff_hpdsDrift {d n : ℕ} {m : ℕ∞ω} (𝒜 : CubicOrderTensor (d + 1) n) :
    ContDiff ℝ m (hpdsDrift 𝒜) :=
  Dynamics.contDiff_polyHomogDrift 𝒜

/-- Completeness of the tensor-based HPDS $\dot{x} = \mathscr{A} x^d$ on $M \subseteq \mathbb{R}^n$,
bridged directly to `Dynamics.IsCompleteAutonomousOn (hpdsDrift 𝒜) M`. -/
abbrev IsCompleteHPDSOn {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (M : Set (Fin n → ℝ)) : Prop :=
  Dynamics.IsCompleteAutonomousOn (hpdsDrift 𝒜) M

/-- $U$-distinguishability of initial states $x_0, x_1$ for the tensor-based HPDS
$\dot{x} = \mathscr{A} x^d$, $y = C x$, bridged to `Dynamics.IsUDistinguishable`. -/
abbrev IsHPDSUDistinguishable {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ x₁ : Fin n → ℝ) : Prop :=
  Dynamics.IsUDistinguishable (hpdsDrift 𝒜) C U x₀ x₁

/-- $U$-indistinguishability of initial states $x_0, x_1$ for the tensor-based HPDS
$\dot{x} = \mathscr{A} x^d$, $y = C x$, bridged to `Dynamics.IsUIndistinguishable`. -/
abbrev IsHPDSUIndistinguishable {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ x₁ : Fin n → ℝ) : Prop :=
  Dynamics.IsUIndistinguishable (hpdsDrift 𝒜) C U x₀ x₁

/-- Irreflexivity of $U$-distinguishability for every tensor-based HPDS: no state $x_0$ is
$U$-distinguishable from itself. -/
theorem not_isHPDSUDistinguishable_self {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    ¬ IsHPDSUDistinguishable 𝒜 C U x₀ x₀ :=
  Dynamics.not_isUDistinguishable_self (contDiff_hpdsDrift (m := 1) 𝒜) C U x₀

/-- Hermann–Krener local weak observability at $x_0 \in M$ for the tensor-based HPDS
$\dot{x} = \mathscr{A} x^d$, $y = C x$, bridged to `Dynamics.IsLocallyWeaklyObservableAt`. -/
abbrev IsHPDSLocallyWeaklyObservableAt {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (C : Matrix (Fin l) (Fin n) ℝ) (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) : Prop :=
  Dynamics.IsLocallyWeaklyObservableAt (hpdsDrift 𝒜) C M x₀

/-- Characterization of `IsHPDSLocallyWeaklyObservableAt` in terms of $V$-distinguishability of
every distinct state $x_1 \in V \setminus \{x_0\}$. -/
theorem isHPDSLocallyWeaklyObservableAt_iff {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    {C : Matrix (Fin l) (Fin n) ℝ} {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} :
    IsHPDSLocallyWeaklyObservableAt 𝒜 C M x₀ ↔
      ∃ U ⊆ M, IsOpen U ∧ x₀ ∈ U ∧
        ∀ V ⊆ U, IsOpen V → x₀ ∈ V →
          ∀ x₁ ∈ V, x₁ ≠ x₀ → IsHPDSUDistinguishable 𝒜 C V x₀ x₁ :=
  Dynamics.isLocallyWeaklyObservableAt_iff (contDiff_hpdsDrift (m := 1) 𝒜)

/-- Literal transcription of the wording in the source local weak observability definition, which
replaces "$V$-indistinguishable" by "$V$-distinguishable":
`{x₁ ∈ V | IsUDistinguishable f C V x₀ x₁} = {x₀}`. -/
def paperLiteralLocallyWeaklyObservableAt {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) : Prop :=
  ∃ U ⊆ M, IsOpen U ∧ x₀ ∈ U ∧
    ∀ V ⊆ U, IsOpen V → x₀ ∈ V → {x₁ ∈ V | Dynamics.IsUDistinguishable f C V x₀ x₁} = {x₀}

/-- Definitional unfolding of `paperLiteralLocallyWeaklyObservableAt`. -/
theorem paperLiteralLocallyWeaklyObservableAt_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    paperLiteralLocallyWeaklyObservableAt f C M x₀ =
      (∃ U ⊆ M, IsOpen U ∧ x₀ ∈ U ∧
        ∀ V ⊆ U, IsOpen V → x₀ ∈ V →
          {x₁ ∈ V | Dynamics.IsUDistinguishable f C V x₀ x₁} = {x₀}) := rfl

/-- For every $C^1$ drift vector field `f`, `paperLiteralLocallyWeaklyObservableAt f C M x₀` is
false because `x₀` is never $U$-distinguishable from itself by local Lipschitz ODE uniqueness. -/
theorem not_paperLiteralLocallyWeaklyObservableAt {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 1 f) (C : Matrix (Fin l) (Fin n) ℝ)
    (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    ¬ paperLiteralLocallyWeaklyObservableAt f C M x₀ := by
  rintro ⟨U, _, hUopen, hx₀U, hV⟩
  have heq := hV U Set.Subset.rfl hUopen hx₀U
  have hmem : x₀ ∈ ({x₀} : Set (Fin n → ℝ)) := Set.mem_singleton x₀
  rw [← heq] at hmem
  exact Dynamics.not_isUDistinguishable_self hf C U x₀ hmem.2

/-- Planar fourth-order (`n = 2, k = 4`, degree `d = 3`) dynamic tensor realizing the complete
cubic rotational oscillator $\dot{x}_0 = -(x_0^2 + x_1^2) x_1$, $\dot{x}_1 = (x_0^2 + x_1^2) x_0$
via symmetric input weights on the first three modes. -/
noncomputable def cubicRotationalTensor : CubicOrderTensor 4 2 := fun j ↦
  let s : ℕ := (j 0).1 + (j 1).1 + (j 2).1
  if j 3 = 0 then
    if s = 1 then -(1 / 3 : ℝ) else if s = 3 then -1 else 0
  else
    if s = 0 then 1 else if s = 2 then (1 / 3 : ℝ) else 0

/-- Definitional evaluation of `cubicRotationalTensor`. -/
theorem cubicRotationalTensor_apply (j : Fin 4 → Fin 2) :
    cubicRotationalTensor j =
      let s : ℕ := (j 0).1 + (j 1).1 + (j 2).1
      if j 3 = 0 then
        if s = 1 then -(1 / 3 : ℝ) else if s = 3 then -1 else 0
      else
        if s = 0 then 1 else if s = 2 then (1 / 3 : ℝ) else 0 := rfl

/-- `cubicRotationalTensor` is almost symmetric (`IsAlmostSymmetric`) across its three input modes
yet not fully symmetric (`¬ IsSymmetricTensor`) across all four modes. -/
theorem isAlmostSymmetric_and_not_symm_cubicRotationalTensor :
    IsAlmostSymmetric cubicRotationalTensor ∧ ¬ IsSymmetricTensor cubicRotationalTensor := by
  refine ⟨fun σ idx i ↦ ?_, fun hsym ↦ ?_⟩
  · have hsum : (∑ p : Fin 3, (idx (σ p)).1) = ∑ p : Fin 3, (idx p).1 :=
      Equiv.sum_comp σ (fun p : Fin 3 ↦ (idx p).1)
    have hsum' : (idx (σ 0)).1 + (idx (σ 1)).1 + (idx (σ 2)).1 =
        (idx 0).1 + (idx 1).1 + (idx 2).1 := by
      simpa only [Fin.sum_univ_three] using hsum
    have hsnoc : ∀ (f : Fin 3 → Fin 2),
        Fin.snoc (α := fun _ ↦ Fin 2) f i 0 = f 0 ∧
        Fin.snoc (α := fun _ ↦ Fin 2) f i 1 = f 1 ∧
        Fin.snoc (α := fun _ ↦ Fin 2) f i 2 = f 2 ∧
        Fin.snoc (α := fun _ ↦ Fin 2) f i 3 = i := fun _ ↦
      ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨h0L, h1L, h2L, h3L⟩ := hsnoc (idx ∘ σ)
    obtain ⟨h0R, h1R, h2R, h3R⟩ := hsnoc idx
    rw [cubicRotationalTensor_apply, cubicRotationalTensor_apply]
    dsimp only [Function.comp_apply] at h0L h1L h2L ⊢
    rw [h3L, h3R, h0L, h1L, h2L, h0R, h1R, h2R, hsum']
  · have h := hsym (Equiv.swap (0 : Fin 4) 3) ![0, 0, 0, 1]
    have hw : (![0, 0, 0, 1] ∘ ⇑(Equiv.swap (0 : Fin 4) 3)) = (![1, 0, 0, 0] : Fin 4 → Fin 2) := by
      funext q
      fin_cases q <;> decide
    have hL : cubicRotationalTensor (![0, 0, 0, 1] ∘ ⇑(Equiv.swap (0 : Fin 4) 3)) = -(1 / 3) := by
      rw [hw, cubicRotationalTensor_apply]
      norm_num
    have hR : cubicRotationalTensor ![0, 0, 0, 1] = 1 := by
      rw [cubicRotationalTensor_apply]
      norm_num
    linarith

/-- Exact drift identity `hpdsDrift cubicRotationalTensor = Dynamics.cubicRotationalOscillator`. -/
theorem hpdsDrift_cubicRotationalTensor :
    hpdsDrift cubicRotationalTensor = Dynamics.cubicRotationalOscillator := by
  ext x i
  rw [hpdsDrift_apply]
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ ↦ ![a, b, c]
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨a, b, c⟩ ↦ rfl
      right_inv := fun f ↦ by funext p; fin_cases p <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.prod_univ_three, e]
  fin_cases i
  · change _ = -(x 0 ^ 2 + x 1 ^ 2) * x 1
    simp only [cubicRotationalTensor_apply, Fin.isValue, Fin.zero_eta]
    norm_num
    ring
  · change _ = (x 0 ^ 2 + x 1 ^ 2) * x 0
    simp only [cubicRotationalTensor_apply, Fin.isValue, Fin.mk_one]
    norm_num
    ring

/-- **Counterexamples to the literal "$V$-distinguishable" phrasing in local weak observability**:
(1) for every state dimension $n \ge 1$, the complete linear HPDS $\dot{x} = 0$, $y = x$
(`𝒜 = 0 : CubicOrderTensor 2 n`, `C = 1 : Matrix (Fin n) (Fin n) ℝ`) is locally weakly observable
at every state `x₀` under the Hermann–Krener "$V$-indistinguishable" definition while
`paperLiteralLocallyWeaklyObservableAt` is `False` at every state; and (2) for the nonlinear
planar fourth-order (`n = 2, k = 4`) complete HPDS `cubicRotationalTensor` with readout
`Dynamics.cubicRotationalReadout`, Hermann–Krener local weak observability holds on the open dense
set $\mathbb{R}^2 \setminus \{0\}$ while `paperLiteralLocallyWeaklyObservableAt` is `False`
everywhere on $\mathbb{R}^2$. -/
theorem erratum_def_4_8_vacuous_counterexample :
    (∀ n : ℕ, 1 ≤ n →
      let 𝒜 : CubicOrderTensor 2 n := 0
      let C : Matrix (Fin n) (Fin n) ℝ := 1
      IsAlmostSymmetric 𝒜 ∧
        IsCompleteHPDSOn 𝒜 Set.univ ∧
        (∀ x₀ : Fin n → ℝ, IsHPDSLocallyWeaklyObservableAt 𝒜 C Set.univ x₀) ∧
        (∀ x₀ : Fin n → ℝ, ¬ paperLiteralLocallyWeaklyObservableAt (hpdsDrift 𝒜) C Set.univ x₀)) ∧
    (let 𝒜 := cubicRotationalTensor
      let C := Dynamics.cubicRotationalReadout
      IsAlmostSymmetric 𝒜 ∧
        IsCompleteHPDSOn 𝒜 Set.univ ∧
        Dynamics.IsOpenDenseIn ({0}ᶜ : Set (Fin 2 → ℝ)) Set.univ ∧
        (∀ x₀ ∈ ({0}ᶜ : Set (Fin 2 → ℝ)), IsHPDSLocallyWeaklyObservableAt 𝒜 C Set.univ x₀) ∧
        (∀ x₀ : Fin 2 → ℝ,
          ¬ paperLiteralLocallyWeaklyObservableAt (hpdsDrift 𝒜) C Set.univ x₀)) := by
  constructor
  · intro n _
    dsimp only
    have hdrift : hpdsDrift (0 : CubicOrderTensor 2 n) =
        fun x : Fin n → ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := by
      ext x i
      rw [hpdsDrift_apply, Matrix.zero_mulVec]
      simp
    have hobs : Matrix.IsObservable (0 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.isObservable_iff, Submodule.eq_bot_iff]
      intro v hv
      have h0 := (Matrix.mem_unobservableSubmodule_iff.mp hv) 0
      simpa using h0
    refine ⟨fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩
    · rw [IsCompleteHPDSOn, hdrift]
      exact Dynamics.isCompleteAutonomousOn_mulVec 0
    · intro x₀
      rw [IsHPDSLocallyWeaklyObservableAt, hdrift]
      have hrank : (Dynamics.nonlinearObsMatrix
          (fun y : Fin n → ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)
          (1 : Matrix (Fin n) (Fin n) ℝ) x₀).rank = n :=
        (Dynamics.rank_nonlinearObsMatrix_mulVec_eq_iff_isObservable 0 1 x₀).mpr hobs
      exact Dynamics.isLocallyWeaklyObservableAt_of_rank_eq isOpen_univ
        (Dynamics.contDiff_mulVec 0) (Dynamics.isCompleteAutonomousOn_mulVec 0) trivial hrank
    · intro x₀
      exact not_paperLiteralLocallyWeaklyObservableAt (contDiff_hpdsDrift (m := 1) 0) 1 Set.univ x₀
  · dsimp only
    refine ⟨isAlmostSymmetric_and_not_symm_cubicRotationalTensor.1, ?_, ?_, ?_, ?_⟩
    · rw [IsCompleteHPDSOn, hpdsDrift_cubicRotationalTensor]
      exact Dynamics.isCompleteAutonomousOn_cubicRotationalOscillator
    · exact ⟨isOpen_compl_singleton, fun _ _ ↦ trivial,
        by rw [(dense_compl_singleton (0 : Fin 2 → ℝ)).closure_eq]⟩
    · intro x₀ hx₀
      rw [IsHPDSLocallyWeaklyObservableAt, hpdsDrift_cubicRotationalTensor]
      exact Dynamics.isLocallyWeaklyObservableAt_cubicRotationalOscillator
        (Set.mem_compl_singleton_iff.mp hx₀)
    · intro x₀
      exact not_paperLiteralLocallyWeaklyObservableAt
        (contDiff_hpdsDrift (m := 1) cubicRotationalTensor) Dynamics.cubicRotationalReadout
        Set.univ x₀

/-! ### 2. Kronecker-Sum Jacobians `F_j` and Full-Tensor Observability Criterion -/

/-- Iterated square Kronecker matrix power $A^{[p]} = A \otimes \cdots \otimes A \in
\mathbb{R}^{n^p \times n^p}$. -/
def obsKroneckerMatPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (p : ℕ) → Matrix (Fin (n ^ p)) (Fin (n ^ p)) ℝ
  | 0 => 1
  | p + 1 =>
      (kroneckerMat A (obsKroneckerMatPow A p)).submatrix
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)))
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)))

/-- Base case $A^{[0]} = I_1$ for `obsKroneckerMatPow`. -/
@[simp, grind =]
theorem obsKroneckerMatPow_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    obsKroneckerMatPow A 0 = 1 := rfl

/-- Step recurrence $A^{[p + 1]} = A \otimes A^{[p]}$ for `obsKroneckerMatPow`. -/
@[simp, grind =]
theorem obsKroneckerMatPow_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    obsKroneckerMatPow A (p + 1) =
      (kroneckerMat A (obsKroneckerMatPow A p)).submatrix
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n)))
        (finCongr ((Nat.pow_succ n p).trans (Nat.mul_comm (n ^ p) n))) := rfl

/-- Every Kronecker matrix power of the identity matrix is the identity matrix:
$I_n^{[p]} = I_{n^p}$. -/
@[simp, grind =]
theorem obsKroneckerMatPow_one (n p : ℕ) :
    obsKroneckerMatPow (1 : Matrix (Fin n) (Fin n) ℝ) p = 1 := by
  induction p with
  | zero => rw [obsKroneckerMatPow_zero]
  | succ p ih =>
    rw [obsKroneckerMatPow_succ, ih, kroneckerMat_one]
    ext u v
    simp [Matrix.one_apply]

/-- Ternary Kronecker matrix product $(A \otimes B) \otimes C$. -/
def kronMat3 {r₁ c₁ r₂ c₂ r₃ c₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₂) (Fin c₂) ℝ)
    (C : Matrix (Fin r₃) (Fin c₃) ℝ) :
    Matrix (Fin (r₁ * r₂ * r₃)) (Fin (c₁ * c₂ * c₃)) ℝ :=
  kroneckerMat (kroneckerMat A B) C

/-- Definitional unfolding of `kronMat3`. -/
theorem kronMat3_def {r₁ c₁ r₂ c₂ r₃ c₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₂) (Fin c₂) ℝ)
    (C : Matrix (Fin r₃) (Fin c₃) ℝ) :
    kronMat3 A B C = kroneckerMat (kroneckerMat A B) C := rfl

/-- Ternary Kronecker vector product $(u \otimes v) \otimes w$. -/
def kronVec3 {n₁ n₂ n₃ : ℕ} (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (w : Fin n₃ → ℝ) :
    Fin (n₁ * n₂ * n₃) → ℝ :=
  kroneckerVec (kroneckerVec u v) w

/-- Definitional unfolding of `kronVec3`. -/
theorem kronVec3_def {n₁ n₂ n₃ : ℕ} (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (w : Fin n₃ → ℝ) :
    kronVec3 u v w = kroneckerVec (kroneckerVec u v) w := rfl

/-- Mixed matrix-vector product formula for `kronMat3` and `kronVec3`. -/
theorem kronMat3_mulVec_kronVec3 {r₁ c₁ r₂ c₂ r₃ c₃ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) ℝ) (B : Matrix (Fin r₂) (Fin c₂) ℝ)
    (C : Matrix (Fin r₃) (Fin c₃) ℝ)
    (u : Fin c₁ → ℝ) (v : Fin c₂ → ℝ) (w : Fin c₃ → ℝ) :
    kronMat3 A B C *ᵥ kronVec3 u v w = kronVec3 (A *ᵥ u) (B *ᵥ v) (C *ᵥ w) := by
  rw [kronMat3_def, kronVec3_def, kroneckerMat_mulVec_kroneckerVec,
    kroneckerMat_mulVec_kroneckerVec]
  rfl

/-- Exponent-cast invariance for `kroneckerVecPow`. -/
theorem kroneckerVecPow_cast_exp {n p₁ p₂ : ℕ} (hp : p₁ = p₂) (x : Fin n → ℝ)
    (hnp : n ^ p₁ = n ^ p₂) (u : Fin (n ^ p₁)) :
    kroneckerVecPow x p₂ (Fin.cast hnp u) = kroneckerVecPow x p₁ u := by
  subst hp
  rfl

/-- Multiplicative splitting of Kronecker vector powers: $x^{[a + b]} = x^{[a]} \otimes x^{[b]}$. -/
theorem kroneckerVecPow_add {n : ℕ} (x : Fin n → ℝ) (a b : ℕ) (u : Fin (n ^ (a + b))) :
    kroneckerVecPow x (a + b) u =
      kroneckerVec (kroneckerVecPow x a) (kroneckerVecPow x b)
        (Fin.cast (Nat.pow_add n a b) u) := by
  induction a with
  | zero =>
    rw [← kroneckerVecPow_cast_exp (Nat.zero_add b) x (congr_arg (n ^ ·) (Nat.zero_add b)) u]
    have hcast : Fin.cast (Nat.pow_add n 0 b) u =
        finMulEquiv (n ^ 0) (n ^ b)
          (⟨0, by simp⟩, Fin.cast (congr_arg (n ^ ·) (Nat.zero_add b)) u) := by
      apply Fin.ext
      rw [val_finMulEquiv]
      change (u : ℕ) = 0 * n ^ b + (u : ℕ)
      simp
    rw [hcast, kroneckerVec_finMulEquiv, kroneckerVecPow_zero, one_mul]
  | succ a ih =>
    have hstep : kroneckerVecPow x (a + 1 + b) u =
        kroneckerVec x (kroneckerVecPow x (a + b))
          (Fin.cast (by rw [Nat.add_right_comm a 1 b, Nat.pow_succ, Nat.mul_comm]) u) := by
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [← kroneckerVecPow_cast_exp heq x (congr_arg (n ^ ·) heq) u, kroneckerVecPow_succ]
      congr 1
    rw [hstep]
    set w := Fin.cast (by rw [Nat.add_right_comm a 1 b, Nat.pow_succ, Nat.mul_comm]) u
    obtain ⟨⟨i, v⟩, hw⟩ := (finMulEquiv n (n ^ (a + b))).surjective w
    have hu_val : (u : ℕ) = i.1 * n ^ (a + b) + v.1 := by
      have := congr_arg Fin.val hw.symm
      simpa [w] using this
    obtain ⟨⟨va, vb⟩, hv⟩ := (finMulEquiv (n ^ a) (n ^ b)).surjective
      (Fin.cast (Nat.pow_add n a b) v)
    have hv_val : (v : ℕ) = va.1 * n ^ b + vb.1 := by
      have := congr_arg Fin.val hv.symm
      simpa using this
    have h1 : kroneckerVecPow x (a + b) v =
        kroneckerVecPow x a va * kroneckerVecPow x b vb := by
      rw [ih v, ← hv, kroneckerVec_finMulEquiv]
    have hcast_rhs : Fin.cast (Nat.pow_add n (a + 1) b) u =
        finMulEquiv (n ^ (a + 1)) (n ^ b)
          (Fin.cast ((Nat.pow_succ n a).trans (Nat.mul_comm (n ^ a) n)).symm
            (finMulEquiv n (n ^ a) (i, va)), vb) := by
      apply Fin.ext
      simp [hu_val, hv_val, Nat.pow_add]
      ring
    rw [← hw, kroneckerVec_finMulEquiv, h1, hcast_rhs, kroneckerVec_finMulEquiv,
      kroneckerVecPow_succ]
    have hinner : Fin.cast ((Nat.pow_succ n a).trans (Nat.mul_comm (n ^ a) n))
        (Fin.cast ((Nat.pow_succ n a).trans (Nat.mul_comm (n ^ a) n)).symm
          (finMulEquiv n (n ^ a) (i, va))) = finMulEquiv n (n ^ a) (i, va) := by
      apply Fin.ext
      rfl
    rw [hinner, kroneckerVec_finMulEquiv, mul_assoc]

/-- First Kronecker power $x^{[1]}$ agrees with $x$ up to `n ^ 1 = n`. -/
theorem kroneckerVecPow_one {n : ℕ} (x : Fin n → ℝ) (u : Fin (n ^ 1)) :
    kroneckerVecPow x 1 u = x (Fin.cast (Nat.pow_one n) u) := by
  rw [kroneckerVecPow_succ]
  have hcast : Fin.cast ((Nat.pow_succ n 0).trans (Nat.mul_comm (n ^ 0) n)) u =
      finMulEquiv n (n ^ 0) (Fin.cast (Nat.pow_one n) u, ⟨0, by simp⟩) := by
    apply Fin.ext
    rw [val_finMulEquiv]
    change (u : ℕ) = (u : ℕ) * n ^ 0 + 0
    simp
  rw [hcast, kroneckerVec_finMulEquiv, kroneckerVecPow_zero, mul_one]

private lemma kroneckerVecPow_add3 {n : ℕ} (x : Fin n → ℝ) (a b c : ℕ)
    (u : Fin (n ^ (a + b + c))) :
    kroneckerVecPow x (a + b + c) u =
      kronVec3 (kroneckerVecPow x a) (kroneckerVecPow x b) (kroneckerVecPow x c)
        (Fin.cast (by rw [Nat.pow_add, Nat.pow_add]) u) := by
  rw [kroneckerVecPow_add x (a + b) c u]
  obtain ⟨⟨ab, wc⟩, habc⟩ :=
    (finMulEquiv (n ^ (a + b)) (n ^ c)).surjective (Fin.cast (Nat.pow_add n (a + b) c) u)
  obtain ⟨⟨wa, wb⟩, hab⟩ :=
    (finMulEquiv (n ^ a) (n ^ b)).surjective (Fin.cast (Nat.pow_add n a b) ab)
  have hcast : Fin.cast (by rw [Nat.pow_add, Nat.pow_add]) u =
      finMulEquiv (n ^ a * n ^ b) (n ^ c) (finMulEquiv (n ^ a) (n ^ b) (wa, wb), wc) := by
    have h1 := congr_arg Fin.val habc
    have h2 := congr_arg Fin.val hab
    apply Fin.ext
    simp only [Fin.val_cast, val_finMulEquiv] at h1 h2 ⊢
    rw [← h1, ← h2]
  rw [← habc, kroneckerVec_finMulEquiv, kroneckerVecPow_add x a b ab, ← hab,
    kroneckerVec_finMulEquiv, hcast, kronVec3_def, kroneckerVec_finMulEquiv,
    kroneckerVec_finMulEquiv]

/-- Kronecker-power exponent $L(r) = (d - 1) r + 1$ appearing at Lie-derivative order $r$, equal to
$(j - 1) k - 2 j + 3$ when $k = d + 1$ and $j = r + 1$. -/
abbrev obsKronExp (d r : ℕ) : ℕ :=
  (d - 1) * r + 1

/-- Definitional unfolding of `obsKronExp`. -/
theorem obsKronExp_def (d r : ℕ) : obsKronExp d r = (d - 1) * r + 1 := rfl

/-- Zeroth Lie-derivative Kronecker-power exponent `obsKronExp d 0 = 1`. -/
theorem obsKronExp_zero (d : ℕ) : obsKronExp d 0 = 1 := rfl

/-- First Lie-derivative Kronecker-power exponent `obsKronExp d 1 = d` for `1 ≤ d`. -/
@[simp, grind =]
theorem obsKronExp_one {d : ℕ} (hd : 1 ≤ d) : obsKronExp d 1 = d := by
  simp [obsKronExp]
  omega

/-- Step recurrence `obsKronExp d (r + 1) = obsKronExp d r + (d - 1)`. -/
theorem obsKronExp_succ (d r : ℕ) : obsKronExp d (r + 1) = obsKronExp d r + (d - 1) := by
  simp [obsKronExp, Nat.mul_succ]
  omega

/-- Strict positivity `1 ≤ obsKronExp d r` for all `d, r : ℕ`. -/
theorem obsKronExp_pos (d r : ℕ) : 1 ≤ obsKronExp d r := by
  simp [obsKronExp]

/-- Dimension identity $n^M = n^q \cdot n \cdot n^{M - 1 - q}$ for $q < M$. -/
theorem kronPowJacobian_dim_eq (n M : ℕ) (q : Fin M) :
    n ^ M = n ^ q.1 * n * n ^ (M - 1 - q.1) := by
  have hq : q.1 + 1 + (M - 1 - q.1) = M := by omega
  calc n ^ M = n ^ (q.1 + 1 + (M - 1 - q.1)) := by rw [hq]
    _ = n ^ q.1 * n * n ^ (M - 1 - q.1) := by simp [pow_add, pow_one]

/-- Single summand $x^{[q]} \otimes I_n \otimes x^{[M - 1 - q]} \in \mathbb{R}^{n^M \times n}$ of
the Kronecker-power Jacobian. -/
def kronPowJacobianTerm {n : ℕ} (M : ℕ) (x : Fin n → ℝ) (q : Fin M) :
    Matrix (Fin (n ^ M)) (Fin n) ℝ :=
  (kronMat3 (Matrix.replicateCol (Fin 1) (kroneckerVecPow x q.1))
    (1 : Matrix (Fin n) (Fin n) ℝ)
    (Matrix.replicateCol (Fin 1) (kroneckerVecPow x (M - 1 - q.1)))).submatrix
    (finCongr (kronPowJacobian_dim_eq n M q))
    (finCongr (by omega : n = 1 * n * 1))

/-- Kronecker-power Jacobian $\sum_{q=0}^{M-1} x^{[q]} \otimes I_n \otimes x^{[M - 1 - q]} \in
\mathbb{R}^{n^M \times n}$ representing $\frac{\partial}{\partial x} x^{[M]}$. -/
def kronPowJacobian {n : ℕ} (M : ℕ) (x : Fin n → ℝ) : Matrix (Fin (n ^ M)) (Fin n) ℝ :=
  ∑ q : Fin M, kronPowJacobianTerm M x q

/-- Definitional unfolding of `kronPowJacobian`. -/
theorem kronPowJacobian_def {n : ℕ} (M : ℕ) (x : Fin n → ℝ) :
    kronPowJacobian M x = ∑ q : Fin M, kronPowJacobianTerm M x q := rfl

/-- Action of `kronPowJacobianTerm M x q` on any direction vector `v : Fin n → ℝ`: inserts `v` at
factor `q` in $(x^{[q]} \otimes v) \otimes x^{[M - 1 - q]}$. -/
theorem kronPowJacobianTerm_mulVec {n : ℕ} (M : ℕ) (x v : Fin n → ℝ) (q : Fin M)
    (u : Fin (n ^ M)) :
    (kronPowJacobianTerm M x q *ᵥ v) u =
      kronVec3 (kroneckerVecPow x q.1) v (kroneckerVecPow x (M - 1 - q.1))
        (Fin.cast (kronPowJacobian_dim_eq n M q) u) := by
  let ec : Fin n ≃ Fin (1 * n * 1) := finCongr (by omega)
  have hsub : (kronPowJacobianTerm M x q *ᵥ v) u =
      (kronMat3 (Matrix.replicateCol (Fin 1) (kroneckerVecPow x q.1))
        (1 : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.replicateCol (Fin 1) (kroneckerVecPow x (M - 1 - q.1))) *ᵥ (v ∘ ec.symm))
        (Fin.cast (kronPowJacobian_dim_eq n M q) u) := by
    simp only [kronPowJacobianTerm, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      finCongr_apply]
    rw [← ec.sum_comp]
    simp [ec]
  have hv_eq : v ∘ ec.symm = kronVec3 (fun _ : Fin 1 ↦ 1) v (fun _ : Fin 1 ↦ 1) := by
    ext w
    obtain ⟨⟨ab, c⟩, rfl⟩ := (finMulEquiv (1 * n) 1).surjective w
    obtain ⟨⟨a, k⟩, rfl⟩ := (finMulEquiv 1 n).surjective ab
    have ha : a = 0 := Subsingleton.elim a 0
    have hc : c = 0 := Subsingleton.elim c 0
    subst ha hc
    have hrhs : kronVec3 (fun _ : Fin 1 ↦ 1) v (fun _ : Fin 1 ↦ 1)
        ((finMulEquiv (1 * n) 1) ((finMulEquiv 1 n) (0, k), 0)) = v k := by
      rw [kronVec3_def, kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv, one_mul, mul_one]
    rw [hrhs, Function.comp_apply]
    congr 1
    apply Fin.ext
    change (((finMulEquiv (1 * n) 1) ((finMulEquiv 1 n) (0, k), 0)) : ℕ) = k.1
    rw [val_finMulEquiv, val_finMulEquiv]
    simp
  have hcol : ∀ {m : ℕ} (y : Fin m → ℝ),
      Matrix.replicateCol (Fin 1) y *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = y := by
    intro m y
    ext i
    simp [Matrix.replicateCol, Matrix.mulVec, dotProduct]
  rw [hsub, hv_eq, kronMat3_mulVec_kronVec3, hcol, Matrix.one_mulVec, hcol]

/-- At exponent $M = 1$, `kronPowJacobian 1 x` reduces to the identity matrix $I_n$ (up to
`n ^ 1 = n`). -/
@[simp]
theorem kronPowJacobian_one {n : ℕ} (x : Fin n → ℝ) :
    kronPowJacobian 1 x =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (finCongr (Nat.pow_one n)) id := by
  ext u j
  have hcol : kronPowJacobian 1 x u j = (kronPowJacobian 1 x *ᵥ Pi.single j 1) u := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol, kronPowJacobian_def, Matrix.sum_mulVec, Finset.sum_apply, Fin.sum_univ_one,
    kronPowJacobianTerm_mulVec]
  have hu : Fin.cast (kronPowJacobian_dim_eq n 1 0) u =
      finMulEquiv (n ^ 0 * n) (n ^ 0)
        (finMulEquiv (n ^ 0) n (⟨0, by simp⟩, Fin.cast (Nat.pow_one n) u), ⟨0, by simp⟩) := by
    apply Fin.ext
    rw [val_finMulEquiv, val_finMulEquiv]
    change (u : ℕ) = (0 * n + (u : ℕ)) * n ^ 0 + 0
    simp
  change kronVec3 (kroneckerVecPow x 0) (Pi.single j 1) (kroneckerVecPow x 0)
      (Fin.cast (kronPowJacobian_dim_eq n 1 0) u) = _
  rw [hu, kronVec3_def, kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv, kroneckerVecPow_zero,
    one_mul, mul_one]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- Smoothness (`ContDiff ℝ ⊤`) of `x ↦ kroneckerVecPow x M`. -/
theorem contDiff_kroneckerVecPow {n : ℕ} (M : ℕ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ kroneckerVecPow x M) := by
  rw [contDiff_pi]
  intro u
  obtain ⟨idx, rfl⟩ := (cubicPsiEquiv M n).surjective u
  have hfun : (fun x : Fin n → ℝ ↦ kroneckerVecPow x M (cubicPsiEquiv M n idx)) =
      fun x ↦ ∏ p : Fin M, x (idx p) := by
    ext x
    exact kroneckerVecPow_cubicPsiEquiv x idx
  rw [hfun]
  exact contDiff_prod fun p _ ↦ contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (idx p)

/-- **Exact Fréchet derivative of Kronecker vector powers**: for every $M \in \mathbb{N}$ and
$x, v \in \mathbb{R}^n$, $D(y \mapsto y^{[M]})(x)[v] = (\sum_{q=0}^{M-1} x^{[q]} \otimes I_n
\otimes x^{[M - 1 - q]}) v$. -/
theorem hasFDerivAt_kroneckerVecPow {n : ℕ} (M : ℕ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ kroneckerVecPow y M)
      (LinearMap.toContinuousLinearMap (kronPowJacobian M x).mulVecLin) x := by
  induction M with
  | zero =>
    have hconst : (fun y : Fin n → ℝ ↦ kroneckerVecPow y 0) = fun _ ↦ fun _ ↦ 1 := rfl
    have hzero : LinearMap.toContinuousLinearMap (kronPowJacobian 0 x).mulVecLin = 0 := by
      ext v u
      change (kronPowJacobian 0 x *ᵥ v) u = 0
      simp [kronPowJacobian, Matrix.mulVec, dotProduct]
    rw [hconst, hzero]
    exact hasFDerivAt_const _ x
  | succ M ih =>
    have hcoord : ∀ u : Fin (n ^ (M + 1)),
        HasFDerivAt (fun y : Fin n → ℝ ↦ kroneckerVecPow y (M + 1) u)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n ^ (M + 1)) ↦ ℝ) u).comp
            (LinearMap.toContinuousLinearMap (kronPowJacobian (M + 1) x).mulVecLin)) x := by
      intro u
      let w := Fin.cast ((Nat.pow_succ n M).trans (Nat.mul_comm (n ^ M) n)) u
      obtain ⟨⟨i, r⟩, hw⟩ := (finMulEquiv n (n ^ M)).surjective w
      have hfun : (fun y : Fin n → ℝ ↦ kroneckerVecPow y (M + 1) u) =
          fun y ↦ y i * kroneckerVecPow y M r := by
        ext y
        change kroneckerVec y (kroneckerVecPow y M) w = _
        rw [← hw, kroneckerVec_finMulEquiv]
      rw [hfun]
      have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ kroneckerVecPow y M r)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n ^ M) ↦ ℝ) r).comp
            (LinearMap.toContinuousLinearMap (kronPowJacobian M x).mulVecLin)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n ^ M) ↦ ℝ) r).hasFDerivAt.comp x ih
      refine (h1.mul h2).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, smul_eq_mul]
      rw [add_comm]
      conv_rhs => rw [kronPowJacobian_def, Matrix.sum_mulVec, Finset.sum_apply, Fin.sum_univ_succ]
      have hu_val : (u : ℕ) = i.1 * n ^ M + r.1 := by
        have := congr_arg Fin.val hw.symm
        simpa [w] using this
      congr 1
      · rw [kronPowJacobianTerm_mulVec]
        have hcast0 : Fin.cast (kronPowJacobian_dim_eq n (M + 1) 0) u =
            finMulEquiv (n ^ (0 : Fin (M + 1)).1 * n) (n ^ (M + 1 - 1 - (0 : Fin (M + 1)).1))
              (finMulEquiv (n ^ (0 : Fin (M + 1)).1) n (⟨0, by simp⟩, i),
               Fin.cast (by simp) r) := by
          apply Fin.ext
          rw [val_finMulEquiv, val_finMulEquiv]
          change (u : ℕ) = (0 * n + i.1) * n ^ (M + 1 - 1 - 0) + r.1
          simp [hu_val]
        rw [hcast0, kronVec3_def, kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv]
        have hr_eq : kroneckerVecPow x (M + 1 - 1 - (0 : Fin (M + 1)).1) (Fin.cast (by simp) r) =
            kroneckerVecPow x M r :=
          kroneckerVecPow_cast_exp (by simp) x (by simp) r
        have hpow0 : kroneckerVecPow x (0 : Fin (M + 1)).1 ⟨0, by simp⟩ = 1 :=
          kroneckerVecPow_zero x _
        rw [hr_eq, hpow0, one_mul, mul_comm]
      · rw [kronPowJacobian_def, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [kronPowJacobianTerm_mulVec, kronPowJacobianTerm_mulVec]
        set rq := Fin.cast (kronPowJacobian_dim_eq n M q) r
        obtain ⟨⟨ab, wc⟩, hrq⟩ :=
          (finMulEquiv (n ^ q.1 * n) (n ^ (M - 1 - q.1))).surjective rq
        obtain ⟨⟨wa, wb⟩, hab⟩ := (finMulEquiv (n ^ q.1) n).surjective ab
        have hr_val : (r : ℕ) = (wa.1 * n + wb.1) * n ^ (M - 1 - q.1) + wc.1 := by
          have h_rq := congr_arg Fin.val hrq.symm
          have h_ab := congr_arg Fin.val hab.symm
          simp only [rq, Fin.val_cast, val_finMulEquiv] at h_rq h_ab
          rw [h_rq, h_ab]
        have hpowM : n ^ M = n ^ q.1 * n * n ^ (M - 1 - q.1) :=
          kronPowJacobian_dim_eq n M q
        have hsub_eq : M + 1 - 1 - q.succ.1 = M - 1 - q.1 := by
          simp [Fin.val_succ]
          omega
        let wa_succ : Fin (n ^ q.succ.1) :=
          Fin.cast ((Nat.pow_succ n q.1).trans (Nat.mul_comm (n ^ q.1) n)).symm
            (finMulEquiv n (n ^ q.1) (i, wa))
        have hwa_val : (wa_succ : ℕ) = i.1 * n ^ q.1 + wa.1 := by
          change ((finMulEquiv n (n ^ q.1) (i, wa)) : ℕ) = _
          rw [val_finMulEquiv]
        have hcast_succ : Fin.cast (kronPowJacobian_dim_eq n (M + 1) q.succ) u =
            finMulEquiv (n ^ q.succ.1 * n) (n ^ (M + 1 - 1 - q.succ.1))
              (finMulEquiv (n ^ q.succ.1) n (wa_succ, wb),
               Fin.cast (congr_arg (n ^ ·) hsub_eq.symm) wc) := by
          apply Fin.ext
          rw [val_finMulEquiv, val_finMulEquiv]
          change (u : ℕ) = (wa_succ.1 * n + wb.1) * n ^ (M + 1 - 1 - q.succ.1) + wc.1
          rw [hsub_eq, hu_val, hr_val, hpowM, hwa_val]
          ring
        rw [← hrq, ← hab, kronVec3_def, kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv,
          hcast_succ, kronVec3_def, kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv]
        have hwa : kroneckerVecPow x q.succ.1 wa_succ = x i * kroneckerVecPow x q.1 wa := by
          change kroneckerVecPow x (q.1 + 1) wa_succ = _
          rw [kroneckerVecPow_succ]
          have hwa_inner : Fin.cast ((Nat.pow_succ n q.1).trans (Nat.mul_comm (n ^ q.1) n))
              wa_succ = finMulEquiv n (n ^ q.1) (i, wa) := by
            apply Fin.ext
            rfl
          rw [hwa_inner, kroneckerVec_finMulEquiv]
        have hwc : kroneckerVecPow x (M + 1 - 1 - q.succ.1)
            (Fin.cast (congr_arg (n ^ ·) hsub_eq.symm) wc) =
            kroneckerVecPow x (M - 1 - q.1) wc :=
          kroneckerVecPow_cast_exp hsub_eq.symm x (congr_arg (n ^ ·) hsub_eq.symm) wc
        rw [hwa, hwc]
        ring
    refine (hasFDerivAt_pi.2 hcoord).congr_fderiv ?_
    ext v u
    rfl

/-- Pointwise evaluation of `fderiv ℝ (fun y ↦ kroneckerVecPow y M) x v`. -/
theorem fderiv_kroneckerVecPow_apply {n : ℕ} (M : ℕ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y ↦ kroneckerVecPow y M) x v = kronPowJacobian M x *ᵥ v := by
  rw [(hasFDerivAt_kroneckerVecPow M x).fderiv]
  rfl

/-- Column dimension identity $n^{M + (d - 1)} = n^i \cdot n^d \cdot n^{M - 1 - i}$ for $1 \le d$
and $i < M$. -/
theorem obsStepMatTerm_col_eq {d : ℕ} (hd : 1 ≤ d) (n M : ℕ) (i : Fin M) :
    n ^ (M + (d - 1)) = n ^ i.1 * n ^ d * n ^ (M - 1 - i.1) := by
  have hi : i.1 + d + (M - 1 - i.1) = M + (d - 1) := by omega
  calc n ^ (M + (d - 1)) = n ^ (i.1 + d + (M - 1 - i.1)) := by rw [hi]
    _ = n ^ i.1 * n ^ d * n ^ (M - 1 - i.1) := by simp [pow_add]

/-- Single summand $I_n^{[i]} \otimes A_{(k)} \otimes I_n^{[M - 1 - i]}$ of the Kronecker-sum
drift matrix. -/
def obsStepMatTerm {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d)
    (M : ℕ) (i : Fin M) :
    Matrix (Fin (n ^ M)) (Fin (n ^ (M + (d - 1)))) ℝ :=
  (kronMat3 (obsKroneckerMatPow (1 : Matrix (Fin n) (Fin n) ℝ) i.1)
    (lastModeMatricize 𝒜)
    (obsKroneckerMatPow (1 : Matrix (Fin n) (Fin n) ℝ) (M - 1 - i.1))).submatrix
    (finCongr (kronPowJacobian_dim_eq n M i))
    (finCongr (obsStepMatTerm_col_eq hd n M i))

/-- Definitional unfolding of `obsStepMatTerm`. -/
theorem obsStepMatTerm_def {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d)
    (M : ℕ) (i : Fin M) :
    obsStepMatTerm 𝒜 hd M i =
      (kronMat3 (obsKroneckerMatPow (1 : Matrix (Fin n) (Fin n) ℝ) i.1)
        (lastModeMatricize 𝒜)
        (obsKroneckerMatPow (1 : Matrix (Fin n) (Fin n) ℝ) (M - 1 - i.1))).submatrix
        (finCongr (kronPowJacobian_dim_eq n M i))
        (finCongr (obsStepMatTerm_col_eq hd n M i)) := rfl

/-- Kronecker-sum matrix $\mathbf{F}_{r+1} = \sum_{i=0}^{L(r)-1} I_n^{[i]} \otimes A_{(k)}
\otimes I_n^{[L(r)-1-i]}$ advancing Lie-derivative order $r$ to $r + 1$ (`r = 1, …, n - 2`
correspond to $\mathbf{F}_2, \dots, \mathbf{F}_{n-1}$). -/
def obsMatrixF {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) (r : ℕ) :
    Matrix (Fin (n ^ obsKronExp d r)) (Fin (n ^ obsKronExp d (r + 1))) ℝ :=
  (∑ i : Fin (obsKronExp d r), obsStepMatTerm 𝒜 hd (obsKronExp d r) i).submatrix
    id (finCongr (congr_arg (n ^ ·) (obsKronExp_succ d r)))

/-- Definitional unfolding of `obsMatrixF`. -/
theorem obsMatrixF_def {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) (r : ℕ) :
    obsMatrixF 𝒜 hd r =
      (∑ i : Fin (obsKronExp d r), obsStepMatTerm 𝒜 hd (obsKronExp d r) i).submatrix
        id (finCongr (congr_arg (n ^ ·) (obsKronExp_succ d r))) := rfl

/-- Entrywise evaluation of `obsMatrixF`. -/
@[simp, grind =]
theorem obsMatrixF_apply {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) (r : ℕ)
    (u : Fin (n ^ obsKronExp d r)) (c : Fin (n ^ obsKronExp d (r + 1))) :
    obsMatrixF 𝒜 hd r u c =
      ∑ i : Fin (obsKronExp d r),
        obsStepMatTerm 𝒜 hd (obsKronExp d r) i u
          (Fin.cast (congr_arg (n ^ ·) (obsKronExp_succ d r)) c) := by
  simp [obsMatrixF, Matrix.sum_apply]

/-- Cumulative matrix factor $A_{(k)} \mathbf{F}_2 \cdots \mathbf{F}_r \in
\mathbb{R}^{n \times n^{L(r)}}$ for $r \ge 1$, with base `obsChainMat 𝒜 hd 0 = I_n` (up to
`n ^ 1 = n`). -/
def obsChainMat {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) :
    (r : ℕ) → Matrix (Fin n) (Fin (n ^ obsKronExp d r)) ℝ
  | 0 => (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.pow_one n))
  | r + 1 => obsChainMat 𝒜 hd r * obsMatrixF 𝒜 hd r

/-- Base case `obsChainMat 𝒜 hd 0 = I_n` (up to `n ^ 1 = n`). -/
@[simp, grind =]
theorem obsChainMat_zero {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) :
    obsChainMat 𝒜 hd 0 = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.pow_one n)) :=
  rfl

/-- Step recurrence `obsChainMat 𝒜 hd (r + 1) = obsChainMat 𝒜 hd r * obsMatrixF 𝒜 hd r`. -/
@[simp, grind =]
theorem obsChainMat_succ {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) (r : ℕ) :
    obsChainMat 𝒜 hd (r + 1) = obsChainMat 𝒜 hd r * obsMatrixF 𝒜 hd r := rfl

/-- At order $r = 1$, `obsChainMat 𝒜 hd 1` equals
$A_{(k)} = \mathrm{lastModeMatricize}(\mathcal{A})$ (up to `obsKronExp d 1 = d`). -/
theorem obsChainMat_one {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) :
    obsChainMat 𝒜 hd 1 =
      (lastModeMatricize 𝒜).submatrix id (finCongr (congr_arg (n ^ ·) (obsKronExp_one hd))) := by
  ext i col
  rw [obsChainMat_succ, obsChainMat_zero, Matrix.mul_apply]
  rw [← (finCongr (Nat.pow_one n)).symm.sum_comp, Finset.sum_eq_single i]
  · have hleft : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.pow_one n))) i
        ((finCongr (Nat.pow_one n)).symm i) = 1 := by
      change (1 : Matrix (Fin n) (Fin n) ℝ) i i = 1
      exact Matrix.one_apply_eq i
    rw [hleft, one_mul, obsMatrixF_apply]
    change (∑ q : Fin 1, obsStepMatTerm 𝒜 hd 1 q ((finCongr (Nat.pow_one n)).symm i)
      (Fin.cast (congr_arg (n ^ ·) (obsKronExp_succ d 0)) col)) = _
    rw [Fin.sum_univ_one]
    simp only [obsStepMatTerm, kronMat3_def, obsKroneckerMatPow_one, Matrix.submatrix_apply,
      finCongr_apply]
    have hrow : Fin.cast (kronPowJacobian_dim_eq n 1 0) ((finCongr (Nat.pow_one n)).symm i) =
        finMulEquiv (n ^ 0 * n) (n ^ 0)
          (finMulEquiv (n ^ 0) n (⟨0, by simp⟩, i), ⟨0, by simp⟩) := by
      apply Fin.ext
      rw [val_finMulEquiv, val_finMulEquiv]
      change i.1 = (0 * n + i.1) * n ^ 0 + 0
      simp
    have hcol : Fin.cast (obsStepMatTerm_col_eq hd n 1 0)
        (Fin.cast (congr_arg (n ^ ·) (obsKronExp_succ d 0)) col) =
        finMulEquiv (n ^ 0 * n ^ d) (n ^ 0)
          (finMulEquiv (n ^ 0) (n ^ d)
            (⟨0, by simp⟩, Fin.cast (congr_arg (n ^ ·) (obsKronExp_one hd)) col),
           ⟨0, by simp⟩) := by
      apply Fin.ext
      rw [val_finMulEquiv, val_finMulEquiv]
      change col.1 = (0 * n ^ d + col.1) * n ^ 0 + 0
      simp
    change kroneckerMat
        (kroneckerMat (1 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) ℝ) (lastModeMatricize 𝒜))
        (1 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) ℝ)
        (Fin.cast (kronPowJacobian_dim_eq n 1 0) ((finCongr (Nat.pow_one n)).symm i))
        (Fin.cast (obsStepMatTerm_col_eq hd n 1 0)
          (Fin.cast (congr_arg (n ^ ·) (obsKronExp_succ d 0)) col)) = _
    rw [hrow, hcol, kroneckerMat_finMulEquiv, kroneckerMat_finMulEquiv]
    simp
  · intro j _ hji
    have hzero : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.pow_one n))) i
        ((finCongr (Nat.pow_one n)).symm j) = 0 := by
      change (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0
      exact Matrix.one_apply_ne (Ne.symm hji)
    rw [hzero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Full-tensor state-dependent observability matrix $\mathbf{O}(x) \in
\mathbb{R}^{(n \times l) \times n}$ whose $r$-th block ($0 \le r < n$) is
$C A_{(k)} \mathbf{F}_2 \cdots \mathbf{F}_r \sum_{q=1}^{L(r)} x^{[q-1]} \otimes I_n \otimes
x^{[L(r)-q]}$ (and $C$ at $r = 0$). -/
def obsMatrixTensor {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n × Fin l) (Fin n) ℝ :=
  Matrix.of fun p j ↦
    (C * obsChainMat 𝒜 hd p.1.1 * kronPowJacobian (obsKronExp d p.1.1) x) p.2 j

/-- Definitional unfolding of `obsMatrixTensor`. -/
theorem obsMatrixTensor_def {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrixTensor 𝒜 hd C x =
      Matrix.of fun p j ↦
        (C * obsChainMat 𝒜 hd p.1.1 * kronPowJacobian (obsKronExp d p.1.1) x) p.2 j := rfl

/-- Entrywise evaluation of `obsMatrixTensor`. -/
@[simp, grind =]
theorem obsMatrixTensor_apply {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) (p : Fin n × Fin l) (j : Fin n) :
    obsMatrixTensor 𝒜 hd C x p j =
      (C * obsChainMat 𝒜 hd p.1.1 * kronPowJacobian (obsKronExp d p.1.1) x) p.2 j := rfl

/-- Zeroth row block ($r = 0$) of `obsMatrixTensor` equals $C$. -/
theorem obsMatrixTensor_zero_block {d n l : ℕ} (hn : 0 < n) (𝒜 : CubicOrderTensor (d + 1) n)
    (hd : 1 ≤ d) (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin l) (j : Fin n) :
    obsMatrixTensor 𝒜 hd C x (⟨0, hn⟩, i) j = C i j := by
  have hmul : obsChainMat 𝒜 hd 0 * kronPowJacobian (obsKronExp d 0) x = 1 := by
    change (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.pow_one n)) *
        kronPowJacobian 1 x = 1
    rw [kronPowJacobian_one]
    ext a b
    rw [Matrix.mul_apply, ← (finCongr (Nat.pow_one n)).symm.sum_comp]
    change ∑ c : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a c *
        (1 : Matrix (Fin n) (Fin n) ℝ) c b = _
    simp [Matrix.one_apply]
  change (C * obsChainMat 𝒜 hd 0 * kronPowJacobian (obsKronExp d 0) x) i j = C i j
  rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Key Kronecker-sum chain rule: multiplying `kronPowJacobian (obsKronExp d r) x` by the HPDS
drift `hpdsDrift 𝒜 x = A_{(k)} x^{[d]}` equals `obsMatrixF 𝒜 hd r *ᵥ x^{[obsKronExp d (r+1)]}`.
-/
theorem kronPowJacobian_mulVec_hpdsDrift {d n : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (hd : 1 ≤ d) (r : ℕ) (x : Fin n → ℝ) :
    kronPowJacobian (obsKronExp d r) x *ᵥ hpdsDrift 𝒜 x =
      obsMatrixF 𝒜 hd r *ᵥ kroneckerVecPow x (obsKronExp d (r + 1)) := by
  let M := obsKronExp d r
  rw [← lastModeMatricize_mulVec_kroneckerVecPow 𝒜 x,
    kronPowJacobian_def, Matrix.sum_mulVec]
  have hrhs : obsMatrixF 𝒜 hd r *ᵥ kroneckerVecPow x (obsKronExp d (r + 1)) =
      ∑ q : Fin M, obsStepMatTerm 𝒜 hd M q *ᵥ kroneckerVecPow x (M + (d - 1)) := by
    ext u
    simp only [obsMatrixF_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let ec : Fin (n ^ obsKronExp d (r + 1)) ≃ Fin (n ^ (M + (d - 1))) :=
      finCongr (congr_arg (n ^ ·) (obsKronExp_succ d r))
    rw [← ec.symm.sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_col : Fin.cast (congr_arg (n ^ ·) (obsKronExp_succ d r)) (ec.symm c) = c :=
      ec.apply_symm_apply c
    have hc_vec : kroneckerVecPow x (obsKronExp d (r + 1)) (ec.symm c) =
        kroneckerVecPow x (M + (d - 1)) c :=
      kroneckerVecPow_cast_exp (obsKronExp_succ d r).symm x
        (congr_arg (n ^ ·) (obsKronExp_succ d r).symm) c
    rw [hc_col, hc_vec]
  rw [hrhs]
  ext u
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [kronPowJacobianTerm_mulVec]
  let ec : Fin (n ^ (M + (d - 1))) ≃ Fin (n ^ q.1 * n ^ d * n ^ (M - 1 - q.1)) :=
    finCongr (obsStepMatTerm_col_eq hd n M q)
  have hsub : (obsStepMatTerm 𝒜 hd M q *ᵥ kroneckerVecPow x (M + (d - 1))) u =
      (kronMat3 (1 : Matrix (Fin (n ^ q.1)) (Fin (n ^ q.1)) ℝ) (lastModeMatricize 𝒜)
        (1 : Matrix (Fin (n ^ (M - 1 - q.1))) (Fin (n ^ (M - 1 - q.1))) ℝ) *ᵥ
        (kroneckerVecPow x (M + (d - 1)) ∘ ec.symm))
        (Fin.cast (kronPowJacobian_dim_eq n M q) u) := by
    simp only [obsStepMatTerm, obsKroneckerMatPow_one, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, finCongr_apply]
    rw [← ec.sum_comp]
    simp [ec]
  have hsplit : kroneckerVecPow x (M + (d - 1)) ∘ ec.symm =
      kronVec3 (kroneckerVecPow x q.1) (kroneckerVecPow x d)
        (kroneckerVecPow x (M - 1 - q.1)) := by
    ext w
    have hq : M + (d - 1) = q.1 + d + (M - 1 - q.1) := by omega
    have hstep1 : kroneckerVecPow x (M + (d - 1)) (ec.symm w) =
        kroneckerVecPow x (q.1 + d + (M - 1 - q.1))
          (Fin.cast (congr_arg (n ^ ·) hq) (ec.symm w)) :=
      (kroneckerVecPow_cast_exp hq x (congr_arg (n ^ ·) hq) (ec.symm w)).symm
    rw [Function.comp_apply, hstep1, kroneckerVecPow_add3]
    rfl
  rw [hsub, hsplit, kronMat3_mulVec_kronVec3, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Exact formula for the $r$-th iterated Lie derivative of the linear output $(C x)_i$ along the
HPDS drift `hpdsDrift 𝒜`: $L_{\mathscr{A} x^d}^r (C x)_i = (C \cdot \mathrm{obsChainMat}_r \,
x^{[L(r)]})_i$. -/
theorem iteratedLieDeriv_hpdsDrift_mulVec {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n)
    (hd : 1 ≤ d) (C : Matrix (Fin l) (Fin n) ℝ) (r : ℕ) (i : Fin l) (x : Fin n → ℝ) :
    Dynamics.iteratedLieDeriv (hpdsDrift 𝒜) r (fun z ↦ (C *ᵥ z) i) x =
      ((C * obsChainMat 𝒜 hd r) *ᵥ kroneckerVecPow x (obsKronExp d r)) i := by
  induction r generalizing x with
  | zero =>
    rw [Dynamics.iteratedLieDeriv_zero]
    change (C *ᵥ x) i =
      ((C * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.pow_one n))) *ᵥ
        kroneckerVecPow x 1) i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
      kroneckerVecPow_one]
    rw [← (finCongr (Nat.pow_one n)).symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change C i b * x b =
      (∑ c : Fin n, C i c * (1 : Matrix (Fin n) (Fin n) ℝ) c b) * x b
    simp [Matrix.one_apply]
  | succ r ih =>
    have hfun : Dynamics.iteratedLieDeriv (hpdsDrift 𝒜) r (fun z ↦ (C *ᵥ z) i) =
        fun y ↦ ((C * obsChainMat 𝒜 hd r) *ᵥ kroneckerVecPow y (obsKronExp d r)) i :=
      funext ih
    rw [Dynamics.iteratedLieDeriv_succ, hfun, Dynamics.lieDeriv_def]
    let L : (Fin (n ^ obsKronExp d r) → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (C * obsChainMat 𝒜 hd r).mulVecLin)
    have hcomp : (fun y : Fin n → ℝ ↦
        ((C * obsChainMat 𝒜 hd r) *ᵥ kroneckerVecPow y (obsKronExp d r)) i) =
        L ∘ (fun y ↦ kroneckerVecPow y (obsKronExp d r)) := rfl
    have hfd : HasFDerivAt (L ∘ fun y ↦ kroneckerVecPow y (obsKronExp d r))
        (L.comp (LinearMap.toContinuousLinearMap
          (kronPowJacobian (obsKronExp d r) x).mulVecLin)) x :=
      L.hasFDerivAt.comp x (hasFDerivAt_kroneckerVecPow (obsKronExp d r) x)
    rw [hcomp, hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, L, ContinuousLinearMap.proj_apply,
      kronPowJacobian_mulVec_hpdsDrift 𝒜 hd r x, Matrix.mulVec_mulVec, obsChainMat_succ,
      Matrix.mul_assoc]

/-- **Exact Matrix Equality**: for every cubical tensor $\mathscr{A}$ of order $k = d + 1 \ge 2$
(`1 ≤ d`), output matrix $C$, and state $x \in \mathbb{R}^n$, the Hermann–Krener nonlinear
observability matrix of `hpdsDrift 𝒜` equals `obsMatrixTensor 𝒜 hd C x`. -/
theorem nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor {d n l : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) (C : Matrix (Fin l) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    Dynamics.nonlinearObsMatrix (hpdsDrift 𝒜) C x = obsMatrixTensor 𝒜 hd C x := by
  ext p j
  rw [Dynamics.nonlinearObsMatrix_apply, obsMatrixTensor_apply]
  have hfun : (fun y ↦ Dynamics.iteratedLieDeriv (hpdsDrift 𝒜) p.1.1 (fun z ↦ (C *ᵥ z) p.2) y) =
      fun y ↦ ((C * obsChainMat 𝒜 hd p.1.1) *ᵥ kroneckerVecPow y (obsKronExp d p.1.1)) p.2 :=
    funext (iteratedLieDeriv_hpdsDrift_mulVec 𝒜 hd C p.1.1 p.2)
  rw [hfun]
  let L : (Fin (n ^ obsKronExp d p.1.1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) p.2).comp
      (LinearMap.toContinuousLinearMap (C * obsChainMat 𝒜 hd p.1.1).mulVecLin)
  have hfd : HasFDerivAt
      (L ∘ fun y : Fin n → ℝ ↦ kroneckerVecPow y (obsKronExp d p.1.1))
      (L.comp (LinearMap.toContinuousLinearMap
        (kronPowJacobian (obsKronExp d p.1.1) x).mulVecLin)) x :=
    L.hasFDerivAt.comp x (hasFDerivAt_kroneckerVecPow (obsKronExp d p.1.1) x)
  change fderiv ℝ (L ∘ fun y : Fin n → ℝ ↦ kroneckerVecPow y (obsKronExp d p.1.1)) x
      (Pi.single j 1) = _
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, L, ContinuousLinearMap.proj_apply, Matrix.mulVec_single_one]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Tensor-Based HPDS Observability Criterion**:
for a complete tensor-based HPDS $\dot{x} = \mathscr{A} x^{k-1}$ (`k = d + 1 ≥ 2`, so `1 ≤ d`)
with linear output $y = C x$ on an open state set $M \subseteq \mathbb{R}^n$, local weak
observability holds on an open dense subset of $M$ if and only if the full-rank locus
$\{x \in M \mid \mathrm{rank}(\mathbf{O}(x)) = n\}$ is open and dense in $M$. -/
theorem prop_4_9_observability {d n l : ℕ} (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hcomp : IsCompleteHPDSOn 𝒜 M) :
    (∃ D, Dynamics.IsOpenDenseIn D M ∧ ∀ x ∈ D, IsHPDSLocallyWeaklyObservableAt 𝒜 C M x) ↔
      Dynamics.IsOpenDenseIn {x ∈ M | (obsMatrixTensor 𝒜 hd C x).rank = n} M := by
  rw [Dynamics.isLocallyWeaklyObservable_open_dense_iff_rank hM (contDiff_hpdsDrift 𝒜) hcomp]
  simp only [nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor 𝒜 hd C]

/-- Pointwise sufficiency corollary of `nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor`: if
$x_0 \in M$ satisfies `(obsMatrixTensor 𝒜 hd C x₀).rank = n`, then the HPDS is locally weakly
observable at $x_0$ on $M$. -/
theorem isHPDSLocallyWeaklyObservableAt_of_obsMatrixTensor_rank {d n l : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) (hd : 1 ≤ d) (C : Matrix (Fin l) (Fin n) ℝ)
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hM : IsOpen M) (hcomp : IsCompleteHPDSOn 𝒜 M) (hx₀ : x₀ ∈ M)
    (hrank : (obsMatrixTensor 𝒜 hd C x₀).rank = n) :
    IsHPDSLocallyWeaklyObservableAt 𝒜 C M x₀ := by
  rw [← nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor 𝒜 hd C x₀] at hrank
  exact Dynamics.isLocallyWeaklyObservableAt_of_rank_eq hM (contDiff_hpdsDrift 𝒜) hcomp hx₀ hrank

/-- **Kalman $k = 2$ ($d = 1$) matrix specialization**: for a second-order tensor
`𝒜 : CubicOrderTensor 2 n`, `obsMatrixTensor 𝒜 le_rfl C x` is independent of $x$ and coincides
with the Kalman observability matrix `Matrix.observabilityMatrix (Dynamics.polyLinMatrix 𝒜) C`. -/
theorem obsMatrixTensor_one_eq_observabilityMatrix {n l : ℕ} (𝒜 : CubicOrderTensor 2 n)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrixTensor (d := 1) 𝒜 le_rfl C x =
      (Matrix.observabilityMatrix (Dynamics.polyLinMatrix 𝒜) C).submatrix
        (fun p : Fin n × Fin l ↦ (Fin.cast (Fintype.card_fin n).symm p.1, p.2)) id := by
  rw [← nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor 𝒜 le_rfl C x]
  have hlin : hpdsDrift (d := 1) 𝒜 = fun y ↦ Dynamics.polyLinMatrix 𝒜 *ᵥ y := by
    ext y i
    rw [obs_hpdsDrift_eq, Dynamics.polyHomogDrift_one_eq_mulVec]
  rw [hlin, Dynamics.nonlinearObsMatrix_mulVec]

/-- **Kalman $k = 2$ ($d = 1$) observability reduction**: for a second-order dynamic tensor
`𝒜 : CubicOrderTensor 2 n` on $\mathbb{R}^n$, the tensor-based HPDS observability criterion
reduces to classical Kalman observability `Matrix.IsObservable (Dynamics.polyLinMatrix 𝒜) C`. -/
theorem prop_4_9_linear_iff_isObservable {n l : ℕ} (𝒜 : CubicOrderTensor 2 n)
    (C : Matrix (Fin l) (Fin n) ℝ) :
    (∃ D, Dynamics.IsOpenDenseIn D Set.univ ∧
        ∀ x ∈ D, IsHPDSLocallyWeaklyObservableAt (d := 1) 𝒜 C Set.univ x) ↔
      Matrix.IsObservable (Dynamics.polyLinMatrix 𝒜) C := by
  have hlin : hpdsDrift (d := 1) 𝒜 = fun y ↦ Dynamics.polyLinMatrix 𝒜 *ᵥ y := by
    ext y i
    rw [obs_hpdsDrift_eq, Dynamics.polyHomogDrift_one_eq_mulVec]
  simp only [IsHPDSLocallyWeaklyObservableAt, hlin]
  exact Dynamics.isLocallyWeaklyObservable_mulVec_iff_isObservable (Dynamics.polyLinMatrix 𝒜) C

end Papers.arxiv_2503_17774

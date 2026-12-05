module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Order.IntermediateValue

/-!
# Markov-Rényi Maps and Fast Lyapunov Spectrum Definitions

Core definitions and basic structural properties for Markov-Rényi maps and their fast, upper fast,
and lower fast Lyapunov spectra.

## Main declarations

* `MarkovRenyiMap`: piecewise $C^1$ countable-branch interval map satisfying Definition 1.1
  (conditions (1)–(5) of `arXiv:2506.16291v1`, Section 1.2).
* `MarkovRenyiMap.IsFullInterval`: full-interval coverage condition $(0, 1) \subseteq I^*$,
  shown equivalent to $\sum_{n=1}^{\infty} |I_n| = 1$ and $\overline{I^*} = [0, 1]$.
* `MarkovRenyiMap.interval`, `MarkovRenyiMap.domain`, `MarkovRenyiMap.boundarySet`,
  `MarkovRenyiMap.repeller`, `MarkovRenyiMap.coding`, `MarkovRenyiMap.codingProd`,
  `MarkovRenyiMap.logCodingSum`, `MarkovRenyiMap.cylinder`.
* `MarkovRenyiMap.codingBox`, `MarkovRenyiMap.lambdaInfty`, `MarkovRenyiMap.lyapunovLevelSet`,
  `MarkovRenyiMap.lyapunovSpectrum`, `MarkovRenyiMap.fastLyapunovLevelSet`,
  `MarkovRenyiMap.fastLyapunovSpectrum`, `MarkovRenyiMap.upperFastLyapunovLevelSet`,
  `MarkovRenyiMap.lowerFastLyapunovLevelSet`, `MarkovRenyiMap.upperFastLyapunovSpectrum`,
  `MarkovRenyiMap.lowerFastLyapunovSpectrum`.
* `IsScalingFunction`, `IsScalingEquiv`, `betaPsi`, `bigBPsi`, `smallBPsi`, `spectrumVal`.
* Structural lemmas: `MarkovRenyiMap.leftToRight_or_rightToLeft`,
  `MarkovRenyiMap.countable_boundarySet`, `MarkovRenyiMap.repeller_eq_domain_sdiff_boundarySet`,
  `MarkovRenyiMap.branchExt_strictMonoOn_or_strictAntiOn`,
  `MarkovRenyiMap.image_interval_eq_Ioo`, `MarkovRenyiMap.isFullInterval_iff_tsum_len_eq_one`.

## Source correspondence

* Definition 1.1 (`MR_FMWZ.tex`, Section 1.2): `MarkovRenyiMap`.
* Section 1.1 & 1.3 definitions (Equations (1)–(3), (6), and Section 1.3 displays): Lyapunov and
  fast Lyapunov level sets, spectra, and growth constants `betaPsi`, `bigBPsi`, `smallBPsi`.
* Section 2.1–2.3 & 3.1–3.2 definitions (Equations (7), (9), (10), (22), (27), (31)): symbolic
  codings, cylinders, coding boxes, and coding level sets.

## Formalization notes

Definition 1.1 states $\overline{T(I_n)} = [0, 1]$ without requiring
$\sum_{n=1}^{\infty} |I_n| = 1$. The invariant repeller
$\Lambda = \bigcap_{k=0}^{\infty} T^{-k}(\bigcup_n I_n)$ agrees with $I^* \setminus \mathcal{Q}$
under `IsFullInterval` (see `Papers/arxiv_2506_16291/README.md` and `tenthMap_refutes_case0` in
`Examples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-- A Markov-Rényi map associated with a countable collection of disjoint open subintervals
`I_n = (l n, r n) ⊆ [0, 1]` indexed by `n : ℕ+`, satisfying conditions (1)–(5) of
Definition 1.1. -/
structure MarkovRenyiMap where
  /-- Left endpoints of the branch intervals `I_n = (l n, r n)`. -/
  l : ℕ+ → ℝ
  /-- Right endpoints of the branch intervals `I_n = (l n, r n)`. -/
  r : ℕ+ → ℝ
  /-- Each `I_n` is a nonempty open subinterval of `[0, 1]`. -/
  hbounds : ∀ n : ℕ+, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1
  /-- The open intervals `I_n` are pairwise disjoint. -/
  hdisj : Pairwise fun m n : ℕ+ ↦ Disjoint (Ioo (l m) (r m)) (Ioo (l n) (r n))
  /-- Underlying interval map `T : ℝ → ℝ` (acting on `I^* = ⋃ n, [l n, r n]`). -/
  toFun : ℝ → ℝ
  /-- `T` maps `I^* = ⋃ n, [l n, r n]` into `[0, 1]`. -/
  hmaps : MapsTo toFun (⋃ n : ℕ+, Icc (l n) (r n)) (Icc 0 1)
  /-- Condition (1): consecutive intervals `I_n` and `I_{n+1}` share a unique endpoint. -/
  hadj : ∀ n : ℕ+, ∃! x : ℝ,
    x ∈ frontier (Ioo (l n) (r n)) ∩ frontier (Ioo (l (n + 1)) (r (n + 1)))
  /-- Condition (2): `C¹` extension `T_n` of `T|_{I_n}` on an open neighborhood of `[l n, r n]`. -/
  branchExt : ℕ+ → ℝ → ℝ
  /-- Open neighborhood of `overline{I}_n = [l n, r n]` on which `branchExt n` is a `C¹`
  diffeomorphism. -/
  branchNbhd : ℕ+ → Set ℝ
  /-- Each `branchNbhd n` is open. -/
  hnbhd_open : ∀ n : ℕ+, IsOpen (branchNbhd n)
  /-- Each `branchNbhd n` contains `[l n, r n]`. -/
  hnbhd_sub : ∀ n : ℕ+, Icc (l n) (r n) ⊆ branchNbhd n
  /-- `T` agrees with `branchExt n` on `I_n`. -/
  hext_eq : ∀ n : ℕ+, EqOn toFun (branchExt n) (Ioo (l n) (r n))
  /-- `branchExt n` is `C¹` on `branchNbhd n`. -/
  hext_c1 : ∀ n : ℕ+, ContDiffOn ℝ 1 (branchExt n) (branchNbhd n)
  /-- `branchExt n` is injective on `branchNbhd n`. -/
  hext_inj : ∀ n : ℕ+, InjOn (branchExt n) (branchNbhd n)
  /-- `branchExt n` has nonvanishing derivative on `branchNbhd n` (hence is a `C¹` diffeo onto
  its open image). -/
  hext_deriv_ne : ∀ n : ℕ+, ∀ x ∈ branchNbhd n, deriv (branchExt n) x ≠ 0
  /-- Condition (3): there exist a fixed point `p ∈ I^*` with `T_n(p) = p` and `|T_n'(p)| ≥ 1`
  for some branch `n` containing `p` in its closure, and `m ≥ 1` such that `|(T^m)'(x)| > 1` on
  the `m`-step open branch domain away from `p`. -/
  hexp : ∃ (p : ℝ) (m : ℕ), 1 ≤ m ∧
    p ∈ (⋃ n : ℕ+, Icc (l n) (r n)) ∧
    toFun p = p ∧
    (∃ n : ℕ+, p ∈ Icc (l n) (r n) ∧ branchExt n p = p ∧ 1 ≤ |deriv (branchExt n) p|) ∧
    ∀ x : ℝ, (∀ k < m, (toFun^[k]) x ∈ ⋃ n : ℕ+, Ioo (l n) (r n)) →
      x ≠ p → 1 < |deriv (toFun^[m]) x|
  /-- Condition (4): full branch property `overline{T(I_n)} = [0, 1]`. -/
  hfull : ∀ n : ℕ+, closure (toFun '' Ioo (l n) (r n)) = Icc 0 1
  /-- Polynomial growth exponent `γ > 1` in Condition (5). -/
  γ : ℝ
  /-- `γ > 1`. -/
  hγ : 1 < γ
  /-- Uniform comparability constant `C > 1` in Condition (5). -/
  C : ℝ
  /-- `C > 1`. -/
  hC : 1 < C
  /-- Condition (5): `C⁻¹ n^γ ≤ |T_n'(x)| ≤ C n^γ` for all `n ∈ ℕ+` and `x ∈ [l n, r n]`. -/
  hderiv : ∀ (n : ℕ+) (x : ℝ), x ∈ Icc (l n) (r n) →
    C⁻¹ * ((n : ℕ) : ℝ) ^ γ ≤ |deriv (branchExt n) x| ∧
    |deriv (branchExt n) x| ≤ C * ((n : ℕ) : ℝ) ^ γ

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-- The `n`-th open branch interval `I_n = (l n, r n)`. -/
def interval (n : ℕ+) : Set ℝ := Ioo (M.l n) (M.r n)

lemma interval_def (n : ℕ+) : M.interval n = Ioo (M.l n) (M.r n) := rfl

@[simp]
lemma mem_interval_iff {n : ℕ+} {x : ℝ} : x ∈ M.interval n ↔ M.l n < x ∧ x < M.r n := Iff.rfl

/-- The union of all open branch intervals `⋃_{n ≥ 1} I_n`. -/
def openUnion : Set ℝ := ⋃ n : ℕ+, M.interval n

lemma openUnion_def : M.openUnion = ⋃ n : ℕ+, M.interval n := rfl

@[simp]
lemma mem_openUnion_iff {x : ℝ} : x ∈ M.openUnion ↔ ∃ n : ℕ+, x ∈ M.interval n :=
  mem_iUnion

/-- The closed domain `I^* = ⋃_{n ≥ 1} overline{I}_n`. -/
def domain : Set ℝ := ⋃ n : ℕ+, closure (M.interval n)

lemma domain_def : M.domain = ⋃ n : ℕ+, closure (M.interval n) := rfl

/-- The full-interval condition `(0, 1) ⊆ I^*` (equivalently `∑' n, |I_n| = 1`). -/
def IsFullInterval : Prop := Ioo (0 : ℝ) 1 ⊆ M.domain

lemma isFullInterval_def : M.IsFullInterval = (Ioo (0 : ℝ) 1 ⊆ M.domain) := rfl

/-- Uniform expansivity of `M` on its open branch domain. -/
def IsUniformlyExpanding : Prop :=
  ∃ (m : ℕ) (c : ℝ), 1 ≤ m ∧ 1 < c ∧
    ∀ x : ℝ, (∀ k < m, (M.toFun^[k]) x ∈ M.openUnion) → c ≤ |deriv (M.toFun^[m]) x|

/-- A point `p ∈ I^*` is a parabolic fixed point of `M` if `T(p) = p` and some branch `n` with
`p ∈ overline{I}_n` fixes `p` (`T_n(p) = p`) with `|T_n'(p)| = 1`. -/
def IsParabolicFixedPt (p : ℝ) : Prop :=
  p ∈ M.domain ∧ M.toFun p = p ∧
    ∃ n : ℕ+, p ∈ closure (M.interval n) ∧ M.branchExt n p = p ∧
      |deriv (M.branchExt n) p| = 1

/-- The countable boundary preimage set of points in `I^*` whose forward orbit hits
`{0, 1} ∪ ⋃_{n ≥ 1} ∂I_n` after staying in `⋃_{n ≥ 1} I_n` at all strictly earlier steps.
Under `IsFullInterval`, this equals `I^* \ Λ`. -/
def boundarySet : Set ℝ :=
  M.domain ∩ ⋃ k : ℕ,
    (⋂ j : ℕ, ⋂ (_ : j < k), (M.toFun^[j]) ⁻¹' M.openUnion) ∩
    (M.toFun^[k]) ⁻¹' ({0, 1} ∪ ⋃ n : ℕ+, frontier (M.interval n))

lemma boundarySet_def :
    M.boundarySet =
      M.domain ∩ ⋃ k : ℕ,
        (⋂ j : ℕ, ⋂ (_ : j < k), (M.toFun^[j]) ⁻¹' M.openUnion) ∩
        (M.toFun^[k]) ⁻¹' ({0, 1} ∪ ⋃ n : ℕ+, frontier (M.interval n)) := rfl

/-- The invariant repeller `Λ = ⋂_{k ≥ 0} T^{-k}(⋃_{n ≥ 1} I_n)` of all points whose forward
orbit stays in the open branch intervals. Under `IsFullInterval`, `Λ = I^* \ Q`. -/
def repeller : Set ℝ := ⋂ k : ℕ, (M.toFun^[k]) ⁻¹' M.openUnion

lemma repeller_def : M.repeller = ⋂ k : ℕ, (M.toFun^[k]) ⁻¹' M.openUnion := rfl

@[simp]
lemma mem_repeller_iff {x : ℝ} : x ∈ M.repeller ↔ ∀ k : ℕ, (M.toFun^[k]) x ∈ M.openUnion :=
  mem_iInter

/-- Symbolic coding `a_{k+1}(x) ∈ ℕ+` of `x ∈ Λ` at time step `k : ℕ` (0-indexed so that
`(M.toFun^[k]) x ∈ M.interval (M.coding x k)`). Defaults to `1` off `M.repeller`. -/
noncomputable def coding (x : ℝ) (k : ℕ) : ℕ+ := by
  classical
  exact if h : ∃ n : ℕ+, (M.toFun^[k]) x ∈ M.interval n then h.choose else 1

/-- Product `Π_n(x) = ∏_{k < n} a_{k+1}(x)` of the first `n` coding digits. -/
noncomputable def codingProd (x : ℝ) (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, (M.coding x k : ℕ)

/-- Sum `∑_{k < n} log a_{k+1}(x)` of logarithms of the first `n` coding digits. -/
noncomputable def logCodingSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.log ((M.coding x k : ℕ) : ℝ)

/-- Order-`n` cylinder set `I_n(w_0, ..., w_{n-1}) = ⋂_{j < n} T^{-j}(I_{w_j})`. -/
def cylinder {n : ℕ} (w : Fin n → ℕ+) : Set ℝ :=
  ⋂ j : Fin n, (M.toFun^[j.1]) ⁻¹' M.interval (w j)

lemma cylinder_def {n : ℕ} (w : Fin n → ℕ+) :
    M.cylinder w = ⋂ j : Fin n, (M.toFun^[j.1]) ⁻¹' M.interval (w j) := rfl

@[simp]
lemma mem_cylinder_iff {n : ℕ} {w : Fin n → ℕ+} {x : ℝ} :
    x ∈ M.cylinder w ↔ ∀ j : Fin n, (M.toFun^[j.1]) x ∈ M.interval (w j) :=
  mem_iInter

/-- Coding box `E({s_k}, {t_k}) = {x ∈ Λ : ∀ k, s_k < a_{k+1}(x) ≤ s_k + t_k}`. -/
def codingBox (s t : ℕ → ℝ) : Set ℝ :=
  {x ∈ M.repeller | ∀ k : ℕ, s k < ((M.coding x k : ℕ) : ℝ) ∧
    ((M.coding x k : ℕ) : ℝ) ≤ s k + t k}

lemma codingBox_def (s t : ℕ → ℝ) :
    M.codingBox s t =
      {x ∈ M.repeller | ∀ k : ℕ, s k < ((M.coding x k : ℕ) : ℝ) ∧
        ((M.coding x k : ℕ) : ℝ) ≤ s k + t k} := rfl

/-- The set `Λ_∞ = {x ∈ Λ : limsup_{n → ∞} (1/n) ∑_{k=1}^n log a_k(x) = ∞}`. -/
def lambdaInfty : Set ℝ :=
  {x ∈ M.repeller |
    limsup (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop = ⊤}

lemma lambdaInfty_def :
    M.lambdaInfty =
      {x ∈ M.repeller |
        limsup (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop = ⊤} := rfl

/-- Classical Lyapunov level set `J(α) = {x ∈ Λ : lim_{n → ∞} (1/n) log |(T^n)'(x)| = α}`
for `α ∈ [0, ∞]`. -/
def lyapunovLevelSet (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    Tendsto (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (α : EReal))}

/-- Classical Lyapunov spectrum `L(α) = dim_H J(α)`. -/
noncomputable def lyapunovSpectrum (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.lyapunovLevelSet α)

/-- Fast Lyapunov level set `J_ψ(α) = {x ∈ Λ : lim_{n → ∞} log |(T^n)'(x)| / ψ(n) = α}`. -/
def fastLyapunovLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    Tendsto (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / ψ n : ℝ) : EReal))
      atTop (𝓝 (α : EReal))}

/-- Fast Lyapunov spectrum `F_ψ(α) = dim_H J_ψ(α)`. -/
noncomputable def fastLyapunovSpectrum (ψ : ℕ → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.fastLyapunovLevelSet ψ α)

/-- Upper fast Lyapunov level set
`overline{J}_ψ(α) = {x ∈ Λ : limsup_{n → ∞} log |(T^n)'(x)| / ψ(n) = α}`. -/
def upperFastLyapunovLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    limsup (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / ψ n : ℝ) : EReal)) atTop =
      (α : EReal)}

/-- Lower fast Lyapunov level set
`underline{J}_ψ(α) = {x ∈ Λ : liminf_{n → ∞} log |(T^n)'(x)| / ψ(n) = α}`. -/
def lowerFastLyapunovLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    liminf (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / ψ n : ℝ) : EReal)) atTop =
      (α : EReal)}

/-- Upper fast Lyapunov spectrum `overline{F}_ψ(α) = dim_H overline{J}_ψ(α)`. -/
noncomputable def upperFastLyapunovSpectrum (ψ : ℕ → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.upperFastLyapunovLevelSet ψ α)

/-- Lower fast Lyapunov spectrum `underline{F}_ψ(α) = dim_H underline{J}_ψ(α)`. -/
noncomputable def lowerFastLyapunovSpectrum (ψ : ℕ → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  dimH (M.lowerFastLyapunovLevelSet ψ α)

/-- Symbolic fast coding level set
`E_ψ(α) = {x ∈ Λ : lim_{n → ∞} (∑_{k<n} log a_{k+1}(x))/ψ(n) = α}`. -/
def fastCodingLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    Tendsto (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop (𝓝 (α : EReal))}

/-- Symbolic upper fast coding level set
`overline{E}_ψ(α) = {x ∈ Λ : limsup_{n → ∞} (∑_{k<n} log a_{k+1}(x))/ψ(n) = α}`. -/
def upperFastCodingLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    limsup (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop = (α : EReal)}

/-- Symbolic lower fast coding level set
`underline{E}_ψ(α) = {x ∈ Λ : liminf_{n → ∞} (∑_{k<n} log a_{k+1}(x))/ψ(n) = α}`. -/
def lowerFastCodingLevelSet (ψ : ℕ → ℝ) (α : ℝ≥0∞) : Set ℝ :=
  {x ∈ M.repeller |
    liminf (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop = (α : EReal)}

end MarkovRenyiMap

/-- A scaling function `ψ : ℕ → ℝ` is positive on `n ≥ 1` and satisfies `ψ(n)/n → ∞`. -/
def IsScalingFunction (ψ : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < ψ n) ∧ Tendsto (fun n : ℕ ↦ ψ n / (n : ℝ)) atTop atTop

lemma isScalingFunction_def (ψ : ℕ → ℝ) :
    IsScalingFunction ψ =
      ((∀ n : ℕ, 1 ≤ n → 0 < ψ n) ∧ Tendsto (fun n : ℕ ↦ ψ n / (n : ℝ)) atTop atTop) := rfl

/-- Two positive functions `f, g : ℕ → ℝ` (for `n ≥ 1`) are equivalent if `f(n)/g(n) → 1`. -/
def IsScalingEquiv (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ f n / g n) atTop (𝓝 1)

lemma isScalingEquiv_def (f g : ℕ → ℝ) :
    IsScalingEquiv f g = Tendsto (fun n : ℕ ↦ f n / g n) atTop (𝓝 1) := rfl

/-- Growth ratio constant `β_ψ = limsup_{n → ∞} ψ(n + 1) / ψ(n) ∈ [0, ∞]`. -/
noncomputable def betaPsi (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop

lemma betaPsi_def (ψ : ℕ → ℝ) :
    betaPsi ψ = limsup (fun n : ℕ ↦ ENNReal.ofReal (ψ (n + 1) / ψ n)) atTop := rfl

/-- Upper root growth constant `B_ψ = limsup_{n → ∞} ψ(n)^{1/n} ∈ [0, ∞]`. -/
noncomputable def bigBPsi (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹))) atTop

lemma bigBPsi_def (ψ : ℕ → ℝ) :
    bigBPsi ψ = limsup (fun n : ℕ ↦ ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹))) atTop := rfl

/-- Lower root growth constant `b_ψ = liminf_{n → ∞} ψ(n)^{1/n} ∈ [0, ∞]`. -/
noncomputable def smallBPsi (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹))) atTop

lemma smallBPsi_def (ψ : ℕ → ℝ) :
    smallBPsi ψ = liminf (fun n : ℕ ↦ ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹))) atTop := rfl

/-- Uniform fast Lyapunov spectrum value `1 / ((γ - 1) c + 1)` in `ℝ≥0∞` (giving `0` when `c = ⊤`
and `1 / γ` when `c = 1`). -/
noncomputable def spectrumVal (γ : ℝ) (c : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (γ - 1) * c + 1)⁻¹

lemma spectrumVal_def (γ : ℝ) (c : ℝ≥0∞) :
    spectrumVal γ c = (ENNReal.ofReal (γ - 1) * c + 1)⁻¹ := rfl

lemma spectrumVal_one {γ : ℝ} (hγ : 1 < γ) :
    spectrumVal γ 1 = ENNReal.ofReal (1 / γ) := by
  rw [spectrumVal_def, mul_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by linarith) zero_le_one]
  rw [sub_add_cancel, one_div, ENNReal.ofReal_inv_of_pos (by linarith)]

lemma spectrumVal_top {γ : ℝ} (hγ : 1 < γ) : spectrumVal γ ⊤ = 0 := by
  rw [spectrumVal_def, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne', top_add,
    ENNReal.inv_top]

lemma spectrumVal_ofReal {γ c : ℝ} (hγ : 1 < γ) (hc : 0 ≤ c) :
    spectrumVal γ (ENNReal.ofReal c) = ENNReal.ofReal (1 / ((γ - 1) * c + 1)) := by
  rw [spectrumVal_def, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) hc) zero_le_one, one_div,
    ENNReal.ofReal_inv_of_pos (by nlinarith)]

lemma spectrumVal_antitone {γ : ℝ} : Antitone (spectrumVal γ) := by
  intro a b hab
  rw [spectrumVal_def, spectrumVal_def]
  gcongr

lemma smallBPsi_le_bigBPsi (ψ : ℕ → ℝ) : smallBPsi ψ ≤ bigBPsi ψ :=
  liminf_le_limsup

lemma one_le_smallBPsi {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) : 1 ≤ smallBPsi ψ := by
  rw [smallBPsi_def]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ψ n / (n : ℝ) :=
    hψ.2.eventually (Ici_mem_atTop 1)
  filter_upwards [hge1, eventually_ge_atTop 1] with n hn h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1le : (1 : ℝ) ≤ ψ n := by
    have hmul : (n : ℝ) ≤ ψ n := by
      have := (le_div_iff₀ hn_pos).mp hn
      linarith
    exact le_trans (by exact_mod_cast h1) hmul
  have hrpow : (1 : ℝ) ≤ (ψ n) ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow h1le (inv_nonneg.mpr hn_pos.le)
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrpow

lemma one_le_bigBPsi {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) : 1 ≤ bigBPsi ψ :=
  (one_le_smallBPsi hψ).trans (smallBPsi_le_bigBPsi ψ)

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

lemma l_nonneg (n : ℕ+) : 0 ≤ M.l n := (M.hbounds n).1

lemma l_lt_r (n : ℕ+) : M.l n < M.r n := (M.hbounds n).2.1

lemma r_le_one (n : ℕ+) : M.r n ≤ 1 := (M.hbounds n).2.2

lemma closure_interval_eq_Icc (n : ℕ+) : closure (M.interval n) = Icc (M.l n) (M.r n) :=
  closure_Ioo (M.l_lt_r n).ne

lemma frontier_interval_eq_pair (n : ℕ+) : frontier (M.interval n) = {M.l n, M.r n} :=
  frontier_Ioo (M.l_lt_r n)

lemma isOpen_interval (n : ℕ+) : IsOpen (M.interval n) := isOpen_Ioo

lemma isOpen_openUnion : IsOpen M.openUnion := isOpen_iUnion M.isOpen_interval

lemma interval_subset_Ioo_zero_one (n : ℕ+) : M.interval n ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (M.l_nonneg n) hx.1, lt_of_lt_of_le hx.2 (M.r_le_one n)⟩

lemma openUnion_subset_Ioo_zero_one : M.openUnion ⊆ Ioo (0 : ℝ) 1 :=
  iUnion_subset M.interval_subset_Ioo_zero_one

lemma domain_eq_iUnion_Icc : M.domain = ⋃ n : ℕ+, Icc (M.l n) (M.r n) := by
  simp only [domain, closure_interval_eq_Icc]

lemma domain_subset_Icc_zero_one : M.domain ⊆ Icc (0 : ℝ) 1 := by
  rw [domain_eq_iUnion_Icc]
  exact iUnion_subset fun n _ hx ↦ ⟨(M.l_nonneg n).trans hx.1, hx.2.trans (M.r_le_one n)⟩

lemma openUnion_subset_domain : M.openUnion ⊆ M.domain := by
  rw [openUnion_def, domain_eq_iUnion_Icc]
  exact iUnion_mono fun n ↦ Ioo_subset_Icc_self

lemma repeller_subset_openUnion : M.repeller ⊆ M.openUnion := fun x hx ↦ by
  simpa using (mem_repeller_iff M).mp hx 0

lemma repeller_subset_domain : M.repeller ⊆ M.domain :=
  M.repeller_subset_openUnion.trans M.openUnion_subset_domain

lemma mem_interval_coding {x : ℝ} (hx : x ∈ M.repeller) (k : ℕ) :
    (M.toFun^[k]) x ∈ M.interval (M.coding x k) := by
  have hex : ∃ n : ℕ+, (M.toFun^[k]) x ∈ M.interval n :=
    (mem_openUnion_iff M).mp ((mem_repeller_iff M).mp hx k)
  classical
  simp only [coding, hex, ↓reduceDIte]
  exact hex.choose_spec

lemma coding_eq_of_mem_interval {x : ℝ} {k : ℕ} {n : ℕ+}
    (hx : (M.toFun^[k]) x ∈ M.interval n) : M.coding x k = n := by
  have hex : ∃ m : ℕ+, (M.toFun^[k]) x ∈ M.interval m := ⟨n, hx⟩
  classical
  have hch : (M.toFun^[k]) x ∈ M.interval hex.choose := hex.choose_spec
  have heq : hex.choose = n := by
    by_contra hne
    exact Set.disjoint_left.mp (M.hdisj hne) hch hx
  simp only [coding, hex, ↓reduceDIte, heq]

lemma coding_iterate {x : ℝ} (hx : x ∈ M.repeller) (j k : ℕ) :
    M.coding ((M.toFun^[j]) x) k = M.coding x (k + j) := by
  apply M.coding_eq_of_mem_interval
  rw [← Function.iterate_add_apply]
  exact M.mem_interval_coding hx (k + j)

lemma repeller_iterate {x : ℝ} (hx : x ∈ M.repeller) (j : ℕ) :
    (M.toFun^[j]) x ∈ M.repeller := by
  rw [mem_repeller_iff]
  intro k
  rw [← Function.iterate_add_apply]
  exact (mem_repeller_iff M).mp hx (k + j)

lemma codingProd_pos (x : ℝ) (n : ℕ) : 0 < M.codingProd x n :=
  Finset.prod_pos fun k _ ↦ (M.coding x k).pos

lemma logCodingSum_eq_log_codingProd (x : ℝ) (n : ℕ) :
    M.logCodingSum x n = Real.log (M.codingProd x n : ℝ) := by
  rw [logCodingSum, codingProd, Nat.cast_prod, Real.log_prod]
  intro k _
  exact Nat.cast_ne_zero.mpr (M.coding x k).ne_zero

lemma logCodingSum_nonneg (x : ℝ) (n : ℕ) : 0 ≤ M.logCodingSum x n :=
  Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (by exact_mod_cast (M.coding x k).pos)

lemma logCodingSum_mono (x : ℝ) : Monotone (M.logCodingSum x) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun k _ _ ↦ Real.log_nonneg (by exact_mod_cast (M.coding x k).pos)

/-! ### Branch ordering dichotomy from Condition (1) -/

private lemma disjoint_Ioo_cases {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hdisj : Disjoint (Ioo a b) (Ioo c d)) : b ≤ c ∨ d ≤ a := by
  by_contra h
  push Not at h
  have hlt : max a c < min b d := lt_min (max_lt hab h.1) (max_lt h.2 hcd)
  let m := (max a c + min b d) / 2
  have hma : a < m := lt_of_le_of_lt (le_max_left a c) (by dsimp [m]; linarith)
  have hmb : m < b := lt_of_lt_of_le (by dsimp [m]; linarith) (min_le_left b d)
  have hmc : c < m := lt_of_le_of_lt (le_max_right a c) (by dsimp [m]; linarith)
  have hmd : m < d := lt_of_lt_of_le (by dsimp [m]; linarith) (min_le_right b d)
  exact Set.disjoint_left.mp hdisj ⟨hma, hmb⟩ ⟨hmc, hmd⟩

lemma adj_eq_cases (n : ℕ+) : M.r n = M.l (n + 1) ∨ M.l n = M.r (n + 1) := by
  have hne : n ≠ n + 1 := by
    intro h
    have := congrArg PNat.val h
    simp at this
  have hdisj := disjoint_Ioo_cases (M.l_lt_r n) (M.l_lt_r (n + 1)) (M.hdisj hne)
  obtain ⟨x, hx, _⟩ := M.hadj n
  rw [frontier_Ioo (M.l_lt_r n), frontier_Ioo (M.l_lt_r (n + 1))] at hx
  rcases hx with ⟨hx1, hx2⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx1 hx2
  rcases hdisj with hle | hle
  · left
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> linarith [M.l_lt_r n, M.l_lt_r (n + 1)]
  · right
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> linarith [M.l_lt_r n, M.l_lt_r (n + 1)]

/-- Condition (1) forces the intervals `I_n` to be arranged strictly left-to-right
(`r n = l (n + 1)` for all `n`) or strictly right-to-left (`l n = r (n + 1)` for all `n`). -/
theorem leftToRight_or_rightToLeft :
    (∀ n : ℕ+, M.r n = M.l (n + 1)) ∨ (∀ n : ℕ+, M.l n = M.r (n + 1)) := by
  have hstep_lr : ∀ n : ℕ+, M.r n = M.l (n + 1) → M.r (n + 1) = M.l (n + 2) := by
    intro n hr
    rcases M.adj_eq_cases (n + 1) with h | h
    · exact h
    · exfalso
      have hne : n ≠ n + 2 := by
        intro heq; have := congrArg PNat.val heq; simp at this
      have hdisj := disjoint_Ioo_cases (M.l_lt_r n) (M.l_lt_r (n + 2)) (M.hdisj hne)
      have hreq : M.r n = M.r (n + 2) := hr.trans h
      rcases hdisj with h1 | h2 <;> linarith [M.l_lt_r n, M.l_lt_r (n + 2)]
  have hstep_rl : ∀ n : ℕ+, M.l n = M.r (n + 1) → M.l (n + 1) = M.r (n + 2) := by
    intro n hl
    rcases M.adj_eq_cases (n + 1) with h | h
    · exfalso
      have hne : n ≠ n + 2 := by
        intro heq; have := congrArg PNat.val heq; simp at this
      have hdisj := disjoint_Ioo_cases (M.l_lt_r n) (M.l_lt_r (n + 2)) (M.hdisj hne)
      have hleq : M.l n = M.l (n + 2) := hl.trans h
      rcases hdisj with h1 | h2 <;> linarith [M.l_lt_r n, M.l_lt_r (n + 2)]
    · exact h
  rcases M.adj_eq_cases 1 with h1 | h1
  · left
    intro n
    induction n using PNat.recOn with
    | one => exact h1
    | succ k ih => exact hstep_lr k ih
  · right
    intro n
    induction n using PNat.recOn with
    | one => exact h1
    | succ k ih => exact hstep_rl k ih

private lemma strictMono_pnat_of_step {f : ℕ+ → ℝ} (hstep : ∀ k : ℕ+, f k < f (k + 1)) :
    StrictMono f := by
  intro m n hmn
  have hm_pos : 0 < (m : ℕ) := m.pos
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℕ) = (m : ℕ) + (d + 1) :=
    ⟨(n : ℕ) - (m : ℕ) - 1, by have : (m : ℕ) < (n : ℕ) := hmn; omega⟩
  induction d generalizing n with
  | zero =>
    have hn : n = m + 1 := PNat.eq (by simpa using hd)
    rw [hn]; exact hstep m
  | succ d ih =>
    let n' : ℕ+ := ⟨(m : ℕ) + (d + 1), by omega⟩
    have hn : n = n' + 1 := PNat.eq (by change (n : ℕ) = ((m : ℕ) + (d + 1)) + 1; omega)
    have hmn' : m < n' := by change (m : ℕ) < (m : ℕ) + (d + 1); omega
    rw [hn]
    exact (ih hmn' rfl).trans (hstep n')

private lemma strictAnti_pnat_of_step {f : ℕ+ → ℝ} (hstep : ∀ k : ℕ+, f (k + 1) < f k) :
    StrictAnti f := by
  intro m n hmn
  have hm_pos : 0 < (m : ℕ) := m.pos
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℕ) = (m : ℕ) + (d + 1) :=
    ⟨(n : ℕ) - (m : ℕ) - 1, by have : (m : ℕ) < (n : ℕ) := hmn; omega⟩
  induction d generalizing n with
  | zero =>
    have hn : n = m + 1 := PNat.eq (by simpa using hd)
    rw [hn]; exact hstep m
  | succ d ih =>
    let n' : ℕ+ := ⟨(m : ℕ) + (d + 1), by omega⟩
    have hn : n = n' + 1 := PNat.eq (by change (n : ℕ) = ((m : ℕ) + (d + 1)) + 1; omega)
    have hmn' : m < n' := by change (m : ℕ) < (m : ℕ) + (d + 1); omega
    rw [hn]
    exact (hstep n').trans (ih hmn' rfl)

lemma l_r_strictMono_of_leftToRight (h : ∀ n : ℕ+, M.r n = M.l (n + 1)) :
    StrictMono M.l ∧ StrictMono M.r ∧ ∀ {m n : ℕ+}, m < n → M.r m ≤ M.l n := by
  have hml : StrictMono M.l :=
    strictMono_pnat_of_step fun k ↦ by rw [← h k]; exact M.l_lt_r k
  have hmr : StrictMono M.r :=
    strictMono_pnat_of_step fun k ↦ by rw [h k]; exact M.l_lt_r (k + 1)
  refine ⟨hml, hmr, fun {m n} hmn ↦ ?_⟩
  rw [h m]
  exact hml.monotone (show m + 1 ≤ n from Nat.succ_le_of_lt hmn)

lemma l_r_strictAnti_of_rightToLeft (h : ∀ n : ℕ+, M.l n = M.r (n + 1)) :
    StrictAnti M.l ∧ StrictAnti M.r ∧ ∀ {m n : ℕ+}, m < n → M.r n ≤ M.l m := by
  have hml : StrictAnti M.l :=
    strictAnti_pnat_of_step fun k ↦ by rw [h k]; exact M.l_lt_r (k + 1)
  have hmr : StrictAnti M.r :=
    strictAnti_pnat_of_step fun k ↦ by rw [← h k]; exact M.l_lt_r k
  refine ⟨hml, hmr, fun {m n} hmn ↦ ?_⟩
  rw [h m]
  exact hmr.antitone (show m + 1 ≤ n from Nat.succ_le_of_lt hmn)

/-! ### Branch monotonicity and full-image properties from Conditions (2) and (4) -/

lemma deriv_branchExt_continuousOn (n : ℕ+) :
    ContinuousOn (deriv (M.branchExt n)) (Icc (M.l n) (M.r n)) :=
  ((M.hext_c1 n).continuousOn_deriv_of_isOpen (M.hnbhd_open n) le_rfl).mono (M.hnbhd_sub n)

lemma branchExt_continuousOn (n : ℕ+) :
    ContinuousOn (M.branchExt n) (Icc (M.l n) (M.r n)) :=
  (M.hext_c1 n).continuousOn.mono (M.hnbhd_sub n)

lemma branchExt_differentiableAt (n : ℕ+) {x : ℝ} (hx : x ∈ M.branchNbhd n) :
    DifferentiableAt ℝ (M.branchExt n) x :=
  ((M.hext_c1 n).differentiableOn one_ne_zero).differentiableAt ((M.hnbhd_open n).mem_nhds hx)

/-- On each closed branch interval `[l n, r n]`, the derivative of `branchExt n` has constant
strict sign, so `branchExt n` is either strictly increasing or strictly decreasing on `[l n, r n]`.
-/
theorem branchExt_strictMonoOn_or_strictAntiOn (n : ℕ+) :
    (∀ x ∈ Icc (M.l n) (M.r n), 0 < deriv (M.branchExt n) x) ∧
      StrictMonoOn (M.branchExt n) (Icc (M.l n) (M.r n)) ∨
    (∀ x ∈ Icc (M.l n) (M.r n), deriv (M.branchExt n) x < 0) ∧
      StrictAntiOn (M.branchExt n) (Icc (M.l n) (M.r n)) := by
  have hcont := M.deriv_branchExt_continuousOn n
  have hne : ∀ x ∈ Icc (M.l n) (M.r n), deriv (M.branchExt n) x ≠ 0 :=
    fun x hx ↦ M.hext_deriv_ne n x (M.hnbhd_sub n hx)
  have hdiff : ∀ x ∈ Icc (M.l n) (M.r n), DifferentiableAt ℝ (M.branchExt n) x :=
    fun x hx ↦ M.branchExt_differentiableAt n (M.hnbhd_sub n hx)
  have h0ne := hne (M.l n) (left_mem_Icc.mpr (M.l_lt_r n).le)
  rcases lt_or_gt_of_ne h0ne with hneg | hpos
  · right
    have hall : ∀ x ∈ Icc (M.l n) (M.r n), deriv (M.branchExt n) x < 0 := by
      intro x hx
      by_contra hge
      push Not at hge
      have hlt : 0 < deriv (M.branchExt n) x := lt_of_le_of_ne hge (hne x hx).symm
      have h0mem : (0 : ℝ) ∈ Icc (deriv (M.branchExt n) (M.l n)) (deriv (M.branchExt n) x) :=
        ⟨hneg.le, hlt.le⟩
      have hsub : Icc (M.l n) x ⊆ Icc (M.l n) (M.r n) := Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) h0mem
      exact hne c (hsub hc) hc0
    refine ⟨hall, strictAntiOn_of_deriv_neg (convex_Icc _ _) (M.branchExt_continuousOn n)
      fun x hx ↦ ?_⟩
    rw [interior_Icc] at hx
    exact hall x (Ioo_subset_Icc_self hx)
  · left
    have hall : ∀ x ∈ Icc (M.l n) (M.r n), 0 < deriv (M.branchExt n) x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hlt : deriv (M.branchExt n) x < 0 := lt_of_le_of_ne hle (hne x hx)
      have h0mem : (0 : ℝ) ∈ Icc (deriv (M.branchExt n) x) (deriv (M.branchExt n) (M.l n)) :=
        ⟨hlt.le, hpos.le⟩
      have hsub : Icc (M.l n) x ⊆ Icc (M.l n) (M.r n) := Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 (hcont.mono hsub) h0mem
      exact hne c (hsub hc) hc0
    refine ⟨hall, strictMonoOn_of_deriv_pos (convex_Icc _ _) (M.branchExt_continuousOn n)
      fun x hx ↦ ?_⟩
    rw [interior_Icc] at hx
    exact hall x (Ioo_subset_Icc_self hx)

/-- Each open branch interval `I_n` maps bijectively onto `(0, 1)` under `T` (and `branchExt n`),
and `[l n, r n]` maps bijectively onto `[0, 1]` under `branchExt n`. -/
theorem image_interval_eq_Ioo (n : ℕ+) :
    M.toFun '' M.interval n = Ioo (0 : ℝ) 1 ∧
      M.branchExt n '' Ioo (M.l n) (M.r n) = Ioo (0 : ℝ) 1 ∧
      M.branchExt n '' Icc (M.l n) (M.r n) = Icc (0 : ℝ) 1 := by
  have heq_img : M.toFun '' M.interval n = M.branchExt n '' Ioo (M.l n) (M.r n) :=
    Set.EqOn.image_eq (M.hext_eq n)
  have hcl : closure (M.branchExt n '' Ioo (M.l n) (M.r n)) = Icc (0 : ℝ) 1 := by
    rw [← heq_img]; exact M.hfull n
  have hcont := M.branchExt_continuousOn n
  have hlt := M.l_lt_r n
  rcases M.branchExt_strictMonoOn_or_strictAntiOn n with ⟨_, hmono⟩ | ⟨_, hanti⟩
  · have himg_Icc : M.branchExt n '' Icc (M.l n) (M.r n) =
        Icc (M.branchExt n (M.l n)) (M.branchExt n (M.r n)) := by
      refine Subset.antisymm ?_ (intermediate_value_Icc hlt.le hcont)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hlt.le) hx hx.1,
        hmono.monotoneOn hx (right_mem_Icc.mpr hlt.le) hx.2⟩
    have himg_Ioo : M.branchExt n '' Ioo (M.l n) (M.r n) =
        Ioo (M.branchExt n (M.l n)) (M.branchExt n (M.r n)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hmono (left_mem_Icc.mpr hlt.le) (Ioo_subset_Icc_self hx) hx.1,
          hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hlt.le) hx.2⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hlt.le hcont (Ioo_subset_Icc_self hy)
        refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
        · rintro rfl; exact hy.1.ne rfl
        · rintro rfl; exact hy.2.ne rfl
    have hfl_lt_fr : M.branchExt n (M.l n) < M.branchExt n (M.r n) :=
      hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    rw [himg_Ioo, closure_Ioo hfl_lt_fr.ne] at hcl
    have hfl0 : M.branchExt n (M.l n) = 0 := by
      have h1 : M.branchExt n (M.l n) ≤ 0 := by
        have := (Set.ext_iff.mp hcl 0).mpr (left_mem_Icc.mpr zero_le_one); exact this.1
      have h2 : 0 ≤ M.branchExt n (M.l n) := by
        have := (Set.ext_iff.mp hcl (M.branchExt n (M.l n))).mp (left_mem_Icc.mpr hfl_lt_fr.le)
        exact this.1
      linarith
    have hfr1 : M.branchExt n (M.r n) = 1 := by
      have h1 : 1 ≤ M.branchExt n (M.r n) := by
        have := (Set.ext_iff.mp hcl 1).mpr (right_mem_Icc.mpr zero_le_one); exact this.2
      have h2 : M.branchExt n (M.r n) ≤ 1 := by
        have := (Set.ext_iff.mp hcl (M.branchExt n (M.r n))).mp (right_mem_Icc.mpr hfl_lt_fr.le)
        exact this.2
      linarith
    rw [hfl0, hfr1] at himg_Ioo himg_Icc
    exact ⟨heq_img.trans himg_Ioo, himg_Ioo, himg_Icc⟩
  · have himg_Icc : M.branchExt n '' Icc (M.l n) (M.r n) =
        Icc (M.branchExt n (M.r n)) (M.branchExt n (M.l n)) := by
      refine Subset.antisymm ?_ (intermediate_value_Icc' hlt.le hcont)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hanti.antitoneOn hx (right_mem_Icc.mpr hlt.le) hx.2,
        hanti.antitoneOn (left_mem_Icc.mpr hlt.le) hx hx.1⟩
    have himg_Ioo : M.branchExt n '' Ioo (M.l n) (M.r n) =
        Ioo (M.branchExt n (M.r n)) (M.branchExt n (M.l n)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hlt.le) hx.2,
          hanti (left_mem_Icc.mpr hlt.le) (Ioo_subset_Icc_self hx) hx.1⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hlt.le hcont (Ioo_subset_Icc_self hy)
        refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
        · rintro rfl; exact hy.2.ne rfl
        · rintro rfl; exact hy.1.ne rfl
    have hfr_lt_fl : M.branchExt n (M.r n) < M.branchExt n (M.l n) :=
      hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    rw [himg_Ioo, closure_Ioo hfr_lt_fl.ne] at hcl
    have hfr0 : M.branchExt n (M.r n) = 0 := by
      have h1 : M.branchExt n (M.r n) ≤ 0 := by
        have := (Set.ext_iff.mp hcl 0).mpr (left_mem_Icc.mpr zero_le_one); exact this.1
      have h2 : 0 ≤ M.branchExt n (M.r n) := by
        have := (Set.ext_iff.mp hcl (M.branchExt n (M.r n))).mp (left_mem_Icc.mpr hfr_lt_fl.le)
        exact this.1
      linarith
    have hfl1 : M.branchExt n (M.l n) = 1 := by
      have h1 : 1 ≤ M.branchExt n (M.l n) := by
        have := (Set.ext_iff.mp hcl 1).mpr (right_mem_Icc.mpr zero_le_one); exact this.2
      have h2 : M.branchExt n (M.l n) ≤ 1 := by
        have := (Set.ext_iff.mp hcl (M.branchExt n (M.l n))).mp (right_mem_Icc.mpr hfr_lt_fl.le)
        exact this.2
      linarith
    rw [hfr0, hfl1] at himg_Ioo himg_Icc
    exact ⟨heq_img.trans himg_Ioo, himg_Ioo, himg_Icc⟩

/-! ### Countability of `Q`, repeller characterization, and full-interval equivalence -/

lemma countable_openPreimage_step {S : Set ℝ} (hS : S.Countable) :
    (M.openUnion ∩ M.toFun ⁻¹' S).Countable := by
  have heq : M.openUnion ∩ M.toFun ⁻¹' S = ⋃ n : ℕ+, (M.interval n ∩ M.toFun ⁻¹' S) := by
    rw [openUnion_def, iUnion_inter]
  rw [heq]
  refine countable_iUnion fun n ↦ ?_
  have hinj : InjOn M.toFun (M.interval n) :=
    ((M.hext_inj n).mono (Ioo_subset_Icc_self.trans (M.hnbhd_sub n))).congr (M.hext_eq n).symm
  exact countable_of_injective_of_countable_image (hinj.mono inter_subset_left)
    (hS.mono (image_subset_iff.mpr inter_subset_right))

/-- The boundary preimage set `Q` is always countable. -/
theorem countable_boundarySet : M.boundarySet.Countable := by
  set B : Set ℝ := {0, 1} ∪ ⋃ n : ℕ+, frontier (M.interval n)
  have hB : B.Countable :=
    (to_countable _).union (countable_iUnion fun n ↦ by
      rw [frontier_interval_eq_pair]; exact to_countable _)
  have hstep : ∀ k : ℕ,
      ((⋂ j : ℕ, ⋂ (_ : j < k), (M.toFun^[j]) ⁻¹' M.openUnion) ∩
        (M.toFun^[k]) ⁻¹' B).Countable := by
    intro k
    induction k with
    | zero =>
      exact hB.mono inter_subset_right
    | succ k ih =>
      have hsub : (⋂ j : ℕ, ⋂ (_ : j < k + 1), (M.toFun^[j]) ⁻¹' M.openUnion) ∩
            (M.toFun^[k + 1]) ⁻¹' B ⊆
          M.openUnion ∩ M.toFun ⁻¹'
            ((⋂ j : ℕ, ⋂ (_ : j < k), (M.toFun^[j]) ⁻¹' M.openUnion) ∩ (M.toFun^[k]) ⁻¹' B) := by
        intro x hx
        refine ⟨?_, ?_, ?_⟩
        · have h0 := mem_iInter.mp (mem_iInter.mp hx.1 0) (Nat.zero_lt_succ k)
          simpa using h0
        · refine mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ ?_
          have h1 := mem_iInter.mp (mem_iInter.mp hx.1 (j + 1)) (Nat.add_lt_add_right hj 1)
          simpa [Function.iterate_succ_apply] using h1
        · simpa [Function.iterate_succ_apply] using hx.2
      exact (M.countable_openPreimage_step ih).mono hsub
  exact (countable_iUnion hstep).mono inter_subset_right

lemma openUnion_disjoint_boundaryTarget :
    Disjoint M.openUnion ({0, 1} ∪ ⋃ n : ℕ+, frontier (M.interval n)) := by
  rw [Set.disjoint_left]
  intro x hx hbad
  obtain ⟨m, hxm⟩ := (mem_openUnion_iff M).mp hx
  have h01 := M.interval_subset_Ioo_zero_one m hxm
  rcases hbad with (rfl | h1) | hfr
  · exact h01.1.ne rfl
  · rw [mem_singleton_iff] at h1; subst h1; exact h01.2.ne rfl
  · obtain ⟨n, hxn⟩ := mem_iUnion.mp hfr
    rw [frontier_interval_eq_pair] at hxn
    simp only [mem_insert_iff, mem_singleton_iff] at hxn
    by_cases hmn : m = n
    · subst hmn
      rcases hxn with rfl | rfl
      · exact hxm.1.ne rfl
      · exact hxm.2.ne rfl
    · have hdisj := disjoint_Ioo_cases (M.l_lt_r m) (M.l_lt_r n) (M.hdisj hmn)
      rcases hdisj with hle | hle <;> rcases hxn with rfl | rfl <;>
        linarith [hxm.1, hxm.2, M.l_lt_r m, M.l_lt_r n]

lemma repeller_subset_domain_sdiff_boundarySet : M.repeller ⊆ M.domain \ M.boundarySet := by
  intro x hx
  refine ⟨M.repeller_subset_domain hx, ?_⟩
  rintro ⟨_, hQ⟩
  obtain ⟨k, _, hxk⟩ := mem_iUnion.mp hQ
  exact Set.disjoint_left.mp M.openUnion_disjoint_boundaryTarget ((mem_repeller_iff M).mp hx k) hxk

/-- Under `IsFullInterval` (`(0, 1) ⊆ I^*`), the invariant repeller `Λ` coincides with `I^* \ Q`.
-/
theorem repeller_eq_domain_sdiff_boundarySet (hfull : M.IsFullInterval) :
    M.repeller = M.domain \ M.boundarySet := by
  refine Subset.antisymm M.repeller_subset_domain_sdiff_boundarySet ?_
  rintro x ⟨hxdom, hxQ⟩
  rw [mem_repeller_iff]
  by_contra hnot
  push Not at hnot
  classical
  let k := Nat.find hnot
  have hk_not : (M.toFun^[k]) x ∉ M.openUnion := Nat.find_spec hnot
  have hk_prev : ∀ j < k, (M.toFun^[j]) x ∈ M.openUnion := fun j hj ↦
    by_contra fun h ↦ Nat.find_min hnot hj h
  have hk_dom : (M.toFun^[k]) x ∈ M.domain := by
    cases hk : k with
    | zero => simpa using hxdom
    | succ k' =>
      obtain ⟨m, hm⟩ := (mem_openUnion_iff M).mp (hk_prev k' (by omega))
      have himg : (M.toFun^[k' + 1]) x ∈ M.toFun '' M.interval m := by
        rw [Function.iterate_succ_apply']
        exact ⟨(M.toFun^[k']) x, hm, rfl⟩
      rw [(M.image_interval_eq_Ioo m).1] at himg
      exact hfull himg
  have hk_fr : (M.toFun^[k]) x ∈ ⋃ n : ℕ+, frontier (M.interval n) := by
    rw [domain_eq_iUnion_Icc, mem_iUnion] at hk_dom
    obtain ⟨n, hxn⟩ := hk_dom
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [frontier_interval_eq_pair]
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra hne
    push Not at hne
    have hmem : (M.toFun^[k]) x ∈ M.interval n :=
      ⟨lt_of_le_of_ne hxn.1 (Ne.symm hne.1), lt_of_le_of_ne hxn.2 hne.2⟩
    exact hk_not ((mem_openUnion_iff M).mpr ⟨n, hmem⟩)
  refine hxQ ⟨hxdom, mem_iUnion.mpr ⟨k, ?_, Or.inr hk_fr⟩⟩
  exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun hj ↦ hk_prev j hj

/-- The domain `I^* = ⋃_{n ≥ 1} [l n, r n]` is convex (a subinterval of `[0, 1]`). -/
theorem convex_domain : Convex ℝ M.domain := by
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rw [domain_eq_iUnion_Icc, mem_iUnion] at hx hy ⊢
  obtain ⟨m, hxm⟩ := hx
  obtain ⟨n, hyn⟩ := hy
  rcases M.leftToRight_or_rightToLeft with hlr | hrl
  · obtain ⟨hml, hmr, _⟩ := M.l_r_strictMono_of_leftToRight hlr
    have hcov : ∀ a b : ℕ+, a ≤ b → Icc (M.l a) (M.r b) ⊆ ⋃ k : ℕ+, Icc (M.l k) (M.r k) := by
      intro a b hab
      have ha_pos : 0 < (a : ℕ) := a.pos
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (b : ℕ) = (a : ℕ) + d := Nat.exists_eq_add_of_le hab
      induction d generalizing b with
      | zero =>
        have hba : b = a := PNat.eq (by omega)
        rw [hba]
        exact subset_iUnion (fun k : ℕ+ ↦ Icc (M.l k) (M.r k)) a
      | succ d ih =>
        let b' : ℕ+ := ⟨(a : ℕ) + d, by omega⟩
        have hb : b = b' + 1 := PNat.eq (by change (b : ℕ) = ((a : ℕ) + d) + 1; omega)
        have hb'_ge : a ≤ b' := by change (a : ℕ) ≤ (a : ℕ) + d; omega
        have hstep : Icc (M.l a) (M.r (b' + 1)) ⊆
            Icc (M.l a) (M.r b') ∪ Icc (M.l (b' + 1)) (M.r (b' + 1)) := by
          intro w hw
          by_cases hwb : w ≤ M.r b'
          · exact Or.inl ⟨hw.1, hwb⟩
          · push Not at hwb
            exact Or.inr ⟨(hlr b').symm ▸ hwb.le, hw.2⟩
        rw [hb]
        exact hstep.trans (union_subset (ih b' hb'_ge rfl)
          (subset_iUnion (fun k : ℕ+ ↦ Icc (M.l k) (M.r k)) (b' + 1)))
    have hmn : m ≤ max m n := le_max_left m n
    have hsub := hcov m (max m n) hmn
    have hz' : z ∈ Icc (M.l m) (M.r (max m n)) :=
      ⟨hxm.1.trans hz.1, hz.2.trans (hyn.2.trans (hmr.monotone (le_max_right m n)))⟩
    exact mem_iUnion.mp (hsub hz')
  · obtain ⟨hml, hmr, _⟩ := M.l_r_strictAnti_of_rightToLeft hrl
    have hcov : ∀ a b : ℕ+, a ≤ b → Icc (M.l b) (M.r a) ⊆ ⋃ k : ℕ+, Icc (M.l k) (M.r k) := by
      intro a b hab
      have ha_pos : 0 < (a : ℕ) := a.pos
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (b : ℕ) = (a : ℕ) + d := Nat.exists_eq_add_of_le hab
      induction d generalizing b with
      | zero =>
        have hba : b = a := PNat.eq (by omega)
        rw [hba]
        exact subset_iUnion (fun k : ℕ+ ↦ Icc (M.l k) (M.r k)) a
      | succ d ih =>
        let b' : ℕ+ := ⟨(a : ℕ) + d, by omega⟩
        have hb : b = b' + 1 := PNat.eq (by change (b : ℕ) = ((a : ℕ) + d) + 1; omega)
        have hb'_ge : a ≤ b' := by change (a : ℕ) ≤ (a : ℕ) + d; omega
        have hstep : Icc (M.l (b' + 1)) (M.r a) ⊆
            Icc (M.l (b' + 1)) (M.r (b' + 1)) ∪ Icc (M.l b') (M.r a) := by
          intro w hw
          by_cases hwb : w ≤ M.l b'
          · exact Or.inl ⟨hw.1, (hrl b').symm ▸ hwb⟩
          · push Not at hwb
            exact Or.inr ⟨hwb.le, hw.2⟩
        rw [hb]
        exact hstep.trans (union_subset
          (subset_iUnion (fun k : ℕ+ ↦ Icc (M.l k) (M.r k)) (b' + 1))
          (ih b' hb'_ge rfl))
    have hsub := hcov (min m n) (max m n) (min_le_max)
    have hz' : z ∈ Icc (M.l (max m n)) (M.r (min m n)) :=
      ⟨(hml.antitone (le_max_left m n)).trans (hxm.1.trans hz.1),
        hz.2.trans (hyn.2.trans (hmr.antitone (min_le_right m n)))⟩
    exact mem_iUnion.mp (hsub hz')

/-- The Lebesgue measure of `openUnion` equals `∑' n : ℕ+, ENNReal.ofReal (r n - l n)`. -/
theorem volume_openUnion_eq_tsum :
    volume M.openUnion = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) := by
  simp only [openUnion_def, interval_def]
  rw [measure_iUnion M.hdisj (fun _ ↦ measurableSet_Ioo)]
  simp only [Real.volume_Ioo]

/-- The Lebesgue measure of `domain` equals `∑' n : ℕ+, ENNReal.ofReal (r n - l n)`. -/
theorem volume_domain_eq_tsum :
    volume M.domain = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) := by
  have hdiff : M.domain \ M.openUnion ⊆ ⋃ n : ℕ+, {M.l n, M.r n} := by
    rintro x ⟨hxdom, hxnot⟩
    rw [domain_eq_iUnion_Icc, mem_iUnion] at hxdom
    obtain ⟨n, hxn⟩ := hxdom
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra hne
    push Not at hne
    exact hxnot ((mem_openUnion_iff M).mpr
      ⟨n, lt_of_le_of_ne hxn.1 (Ne.symm hne.1), lt_of_le_of_ne hxn.2 hne.2⟩)
  have hcnt : (M.domain \ M.openUnion).Countable :=
    (countable_iUnion fun _ ↦ to_countable _).mono hdiff
  have hzero : volume (M.domain \ M.openUnion) = 0 := hcnt.measure_zero volume
  have hunion : M.domain = M.openUnion ∪ (M.domain \ M.openUnion) :=
    (union_sdiff_cancel M.openUnion_subset_domain).symm
  have hle1 : volume M.openUnion ≤ volume M.domain := measure_mono M.openUnion_subset_domain
  have hle2 : volume M.domain ≤ volume M.openUnion := by
    calc volume M.domain = volume (M.openUnion ∪ (M.domain \ M.openUnion)) := by rw [← hunion]
      _ ≤ volume M.openUnion + volume (M.domain \ M.openUnion) := measure_union_le _ _
      _ = volume M.openUnion := by rw [hzero, add_zero]
  rw [le_antisymm hle2 hle1, M.volume_openUnion_eq_tsum]

/-- Under `IsFullInterval`, the Lebesgue measure of the repeller `Λ` equals
`∑' n : ℕ+, ENNReal.ofReal (r n - l n)`. -/
theorem volume_repeller_eq_tsum_of_isFullInterval (hfull : M.IsFullInterval) :
    volume M.repeller = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) := by
  rw [M.repeller_eq_domain_sdiff_boundarySet hfull,
    measure_sdiff_null (M.countable_boundarySet.measure_zero volume), M.volume_domain_eq_tsum]

/-- `IsFullInterval` (`(0, 1) ⊆ I^*`) holds if and only if the total branch length equals `1`. -/
theorem isFullInterval_iff_volume_domain_eq_one :
    M.IsFullInterval ↔ volume M.domain = 1 := by
  constructor
  · intro hfull
    have h1 : (1 : ℝ≥0∞) ≤ volume M.domain := by
      have hm := measure_mono (μ := volume) hfull
      simpa [Real.volume_Ioo] using hm
    have h2 : volume M.domain ≤ 1 := by
      have hm := measure_mono (μ := volume) M.domain_subset_Icc_zero_one
      simpa [Real.volume_Icc] using hm
    exact le_antisymm h2 h1
  · intro hvol x hx
    by_contra hxnot
    have hconv := M.convex_domain
    have hside : (∀ y ∈ M.domain, y < x) ∨ (∀ y ∈ M.domain, x < y) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨y₁, hy₁, hxy₁⟩, ⟨y₂, hy₂, hy₂x⟩⟩ := hboth
      have hxmem : x ∈ Icc y₂ y₁ := ⟨hy₂x, hxy₁⟩
      exact hxnot (hconv.ordConnected.out hy₂ hy₁ hxmem)
    rcases hside with hlt | hgt
    · have hsub : M.domain ⊆ Icc (0 : ℝ) x := fun y hy ↦
        ⟨(M.domain_subset_Icc_zero_one hy).1, (hlt y hy).le⟩
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal x := by
        have hm := measure_mono (μ := volume) hsub
        rw [hvol, Real.volume_Icc, sub_zero] at hm
        exact hm
      have h1x : (1 : ℝ) ≤ x := by
        rw [← ENNReal.ofReal_one] at hle
        exact (ENNReal.ofReal_le_ofReal_iff hx.1.le).mp hle
      linarith [hx.2]
    · have hsub : M.domain ⊆ Icc x 1 := fun y hy ↦
        ⟨(hgt y hy).le, (M.domain_subset_Icc_zero_one hy).2⟩
      have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - x) := by
        have hm := measure_mono (μ := volume) hsub
        rw [hvol, Real.volume_Icc] at hm
        exact hm
      have h1x : (1 : ℝ) ≤ 1 - x := by
        rw [← ENNReal.ofReal_one] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hx.2])).mp hle
      linarith [hx.1]

lemma isFullInterval_iff_tsum_len_eq_one :
    M.IsFullInterval ↔ (∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n)) = 1 := by
  rw [M.isFullInterval_iff_volume_domain_eq_one, M.volume_domain_eq_tsum]

end MarkovRenyiMap

end Papers.arxiv_2506_16291


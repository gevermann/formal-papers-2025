module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Dynamics.DiscreteStability.SontagLemma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.LiminfLimsup

/-!
# Definitions for Discrete-Time Peak Computation Problems (`arXiv:2509.24689`)

Foundational definitions, sequence-maximization carriers, comparison-function and local Lyapunov
interfaces, and the planar nonlinear running example for Assalé Adjé, *"$\mathcal{KL}$ and
Lyapunov Approaches for Discrete-time Peak Computation Problems"* (`arXiv:2509.24689`), formalized
under standard Lean axioms.

## Main declarations

1. **Discrete-time peak computation problem (Section 2)**:
   - `stateSupOn`, `stateSupEReal`: supremum $\overline{f_X} = \sup_{x \in X} f(x)$.
   - `finSet`: functions $f : \mathbb{R}^d \to \mathbb{R}$ bounded from above on $X^{\mathrm{in}}$.
   - `dpcpStepVal`: static step-$k$ value $\nu_k = \sup_{x \in X^{\mathrm{in}}} \varphi(T^{[k]} x)$.
   - `dpcpOptVal`, `dpcpDirectValEReal`: peak optimal value $\nu_{\mathrm{opt}} = \sup_k \nu_k$.
   - `IsDPCPOptSol`: optimal pair $(\bar{x}, \bar{k}) \in X^{\mathrm{in}} \times \mathbb{N}$.
   - `IsStoppingInteger`: stopping integer $K \in \mathbb{N}$.
   - `HoldsMainAssum`: finiteness of all $\nu_k$.
   - `HoldsPositivityAssum`: existence of $k, x \in X^{\mathrm{in}}$ with $\varphi(T^{[k]} x) > 0$.
2. **Supremum of real sequences via strictly increasing envelopes (Section 3.1)**:
   - `bddAboveSeqSet`: $\Lambda = \{u \in \mathbb{R}^{\mathbb{N}} \mid \sup_n u_n < +\infty\}$.
   - `seqSup`, `seqSupEReal`, `seqLimsup`, `prefixMax`, `tailSupEReal`: sequence extrema.
   - `argmaxSeq`: $\mathrm{Argmax}(u) = \{k \in \mathbb{N} \mid u_k = \sup_n u_n\}$.
   - `strictLimsupRanks`: $\mathrm{R}_u^s = \{k \in \mathbb{N} \mid u_k > \limsup_{n} u_n\}$.
   - `strictTailDomRanks`:
     $\Delta_u^s = \{k \in \mathbb{N} \mid \max_{j \le k} u_j > \sup_{j > k} u_j\}$.
   - `lastMaximizerRank`: $\mathbf{K}_u^s = \inf \Delta_u^s \in \mathbb{N}_\infty$.
   - `omegaUnitSet`, `omegaInv`: $\Omega([0,1])$ and inverse $h^{-1}$ on $[h(0), h(1)]$.
   - `gammaPairs`, `gammaFuns`, `gammaScales`: $\Gamma(u)$, $\Gamma_{\mathrm{fun}}(u)$, and
     $\Gamma_{\mathrm{sc}}(u, h)$.
   - `residualRanks`, `IsUsefulFun`, `IsUsefulPair`: $\mathcal{S}(u, h)$ and usefulness.
   - `stoppingBoundFu`, `stoppingBoundFuReal`: $\mathfrak{F}_u(k, h, \beta)$.
   - `AlgoState`, `algoStep`, `algoRunSteps`: iterative peak-search state machine.
3. **Paper-specific comparison classes and local Lyapunov operators (Sections 3.2, 5.1)** (reusing
   canonical `ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassKOn`, `Dynamics.invClassKOn`,
   `Dynamics.invClassKInf`, `Dynamics.IsPosDefOn`, `Dynamics.posDefLowerEnvelope`, and
   `Dynamics.posDefUpperEnvelope` from `PaperLib`):
   - `IsPaperClassL`, `IsPaperClassKL`: paper-specific nonincreasing $\mathcal{L}$ and
     $t$-continuous $\mathcal{KL}$ predicates.
   - `stableSets`, `IsLocalLyapunov`, `posDefRatioOp`.
4. **Planar nonlinear running example (Sections 2.3, 4.2, 5.1, 5.3)**:
   - `runningH`, `runningAuxF`, `runningAuxG`, `runningRhoBar`, `runningRhoUnder`, `runningV`,
     `coordProj1`, `coordProj2`, `runningOmega1`, `runningOmega2`, `runningHKLFun`,
     `runningHLyapFun`, `runningSrSet`, `runningInitA`, `runningInitB`, `runningInitC`,
     `runningInitD`.

## Source correspondence

- `lyapunovworkarxiv.tex` (`arXiv:2509.24689`), Sections 2–5:
  `\label{pcpprob}`, `\label{eq:hlyaprun}`.

## Formalization notes

See `README.md#formalization-notes` for documented source-statement notes.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Discrete-Time Peak Computation Problem (Section 2) -/

/-- Extended-real supremum $\overline{f_X} = \sup \{f(x) \mid x \in X\}$ of $f : \mathbb{R}^d \to
\mathbb{R}$ over $X \subseteq \mathbb{R}^d$, valued in `EReal` so unbounded or empty sets are
represented faithfully without junk-value collapse. -/
noncomputable def stateSupEReal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  sSup ((fun x ↦ (f x : EReal)) '' X)

theorem stateSupEReal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    stateSupEReal f X = sSup ((fun x ↦ (f x : EReal)) '' X) := by
  rfl

/-- Real-valued supremum $\overline{f_X} = \sup_{x \in X} f(x)$ over $X \subseteq \mathbb{R}^d$. -/
noncomputable def stateSupOn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (f '' X)

theorem stateSupOn_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    stateSupOn f X = sSup (f '' X) := by
  rfl

@[simp, grind =]
theorem stateSupOn_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    stateSupOn f X = sSup (f '' X) := by
  rfl

/-- The class $\mathrm{Fin}(X^{\mathrm{in}})$ of functions $f : \mathbb{R}^d \to \mathbb{R}$
bounded from above on $X^{\mathrm{in}}$. -/
def finSet {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | BddAbove (f '' X_in)}

theorem finSet_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d))) :
    finSet X_in = {f | BddAbove (f '' X_in)} := by
  rfl

@[simp, grind =]
theorem mem_finSet_iff {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ finSet X_in ↔ BddAbove (f '' X_in) := by
  rfl

/-- Static optimization value $\nu_k = \sup \{\varphi(T^{[k]}(x)) \mid x \in X^{\mathrm{in}}\}$ at
step $k \in \mathbb{N}$. -/
noncomputable def dpcpStepVal {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) : ℝ :=
  stateSupOn (φ ∘ T^[k]) X_in

theorem dpcpStepVal_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dpcpStepVal X_in T φ = fun k ↦ stateSupOn (φ ∘ T^[k]) X_in := by
  rfl

@[simp, grind =]
theorem dpcpStepVal_apply {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    dpcpStepVal X_in T φ k = sSup ((φ ∘ T^[k]) '' X_in) := by
  rfl

/-- Extended-real optimal value of $\mathrm{DPCP}(X^{\mathrm{in}}, T, \varphi)$ directly over
$X^{\mathrm{in}} \times \mathbb{N}$. -/
noncomputable def dpcpDirectValEReal {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  ⨆ k : ℕ, stateSupEReal (φ ∘ T^[k]) X_in

theorem dpcpDirectValEReal_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dpcpDirectValEReal X_in T φ = ⨆ k : ℕ, stateSupEReal (φ ∘ T^[k]) X_in := by
  rfl

/-- Optimal value $\nu_{\mathrm{opt}} = \sup \{\nu_k \mid k \in \mathbb{N}\}$ of the sequence of
static step values. -/
noncomputable def dpcpOptVal {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range (dpcpStepVal X_in T φ))

theorem dpcpOptVal_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dpcpOptVal X_in T φ = sSup (Set.range (dpcpStepVal X_in T φ)) := by
  rfl

/-- Optimal solution $(\bar{x}, \bar{k}) \in X^{\mathrm{in}} \times \mathbb{N}$ attaining the
discrete-time peak optimal value. -/
def IsDPCPOptSol {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Prop :=
  x ∈ X_in ∧ (φ (T^[k] x) : EReal) = dpcpDirectValEReal X_in T φ

theorem isDPCPOptSol_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsDPCPOptSol X_in T φ x k =
      (x ∈ X_in ∧ (φ (T^[k] x) : EReal) = dpcpDirectValEReal X_in T φ) := by
  rfl

@[simp, grind =]
theorem isDPCPOptSol_iff {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    IsDPCPOptSol X_in T φ x k ↔
      x ∈ X_in ∧ (φ (T^[k] x) : EReal) = dpcpDirectValEReal X_in T φ := by
  rfl

/-- Finite prefix maximum $\max_{0 \le j \le K} u_j$ of a real sequence $u : \mathbb{N} \to
\mathbb{R}$. -/
def prefixMax (u : ℕ → ℝ) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ u

theorem prefixMax_def (u : ℕ → ℝ) (K : ℕ) :
    prefixMax u K =
      (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ u := by
  rfl

/-- A stopping integer $K \in \mathbb{N}$ for a sequence $u : \mathbb{N} \to \mathbb{R}$: $u$ is
bounded from above and its global supremum equals $\max \{u_k \mid k = 0, \dots, K\}$. -/
def IsSeqStoppingInteger (u : ℕ → ℝ) (K : ℕ) : Prop :=
  BddAbove (Set.range u) ∧ sSup (Set.range u) = prefixMax u K

theorem isSeqStoppingInteger_def (u : ℕ → ℝ) (K : ℕ) :
    IsSeqStoppingInteger u K = (BddAbove (Set.range u) ∧ sSup (Set.range u) = prefixMax u K) := by
  rfl

@[simp, grind =]
theorem isSeqStoppingInteger_iff {u : ℕ → ℝ} {K : ℕ} :
    IsSeqStoppingInteger u K ↔ BddAbove (Set.range u) ∧ sSup (Set.range u) = prefixMax u K := by
  rfl

/-- Stopping integer $K \in \mathbb{N}$ for $\mathrm{DPCP}(X^{\mathrm{in}}, T, \varphi)$. -/
def IsStoppingInteger {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℕ) : Prop :=
  IsSeqStoppingInteger (dpcpStepVal X_in T φ) K

theorem isStoppingInteger_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℕ) :
    IsStoppingInteger X_in T φ K = IsSeqStoppingInteger (dpcpStepVal X_in T φ) K := by
  rfl

@[simp, grind =]
theorem isStoppingInteger_iff {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℕ} :
    IsStoppingInteger X_in T φ K ↔ IsSeqStoppingInteger (dpcpStepVal X_in T φ) K := by
  rfl

/-- Standing finiteness assumption: $X^{\mathrm{in}}$ is nonempty and for
every $k \in \mathbb{N}$, $\{\varphi(T^{[k]}(x)) \mid x \in X^{\mathrm{in}}\}$ is bounded above. -/
def HoldsMainAssum {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  X_in.Nonempty ∧ ∀ k : ℕ, φ ∘ T^[k] ∈ finSet X_in

theorem holdsMainAssum_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HoldsMainAssum X_in T φ = (X_in.Nonempty ∧ ∀ k : ℕ, φ ∘ T^[k] ∈ finSet X_in) := by
  rfl

@[simp, grind =]
theorem holdsMainAssum_iff {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    HoldsMainAssum X_in T φ ↔ X_in.Nonempty ∧ ∀ k : ℕ, BddAbove ((φ ∘ T^[k]) '' X_in) := by
  rfl

/-- Positivity assumption: there exist $k \in \mathbb{N}$ and
$x \in X^{\mathrm{in}}$ such that $\varphi(T^{[k]}(x)) > 0$. -/
def HoldsPositivityAssum {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ k : ℕ, ∃ x ∈ X_in, 0 < φ (T^[k] x)

theorem holdsPositivityAssum_def {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HoldsPositivityAssum X_in T φ = (∃ k : ℕ, ∃ x ∈ X_in, 0 < φ (T^[k] x)) := by
  rfl

@[simp, grind =]
theorem holdsPositivityAssum_iff {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    HoldsPositivityAssum X_in T φ ↔ ∃ k : ℕ, ∃ x ∈ X_in, 0 < φ (T^[k] x) := by
  rfl

/-! ## 2. Real Sequence Supremum and Envelope Formula Carriers (Section 3.1) -/

/-- Set $\Lambda = \{u \in \mathbb{R}^{\mathbb{N}} \mid \sup_{n \in \mathbb{N}} u_n < +\infty\}$ of
real sequences bounded from above. -/
def bddAboveSeqSet : Set (ℕ → ℝ) :=
  {u | BddAbove (Set.range u)}

theorem bddAboveSeqSet_def : bddAboveSeqSet = {u : ℕ → ℝ | BddAbove (Set.range u)} := by
  rfl

@[simp, grind =]
theorem mem_bddAboveSeqSet_iff {u : ℕ → ℝ} : u ∈ bddAboveSeqSet ↔ BddAbove (Set.range u) := by
  rfl

/-- Extended-real supremum $\sup_{n \in \mathbb{N}} u_n \in \overline{\mathbb{R}}$. -/
noncomputable def seqSupEReal (u : ℕ → ℝ) : EReal :=
  ⨆ n : ℕ, (u n : EReal)

theorem seqSupEReal_def (u : ℕ → ℝ) : seqSupEReal u = ⨆ n : ℕ, (u n : EReal) := by
  rfl

/-- Real supremum $\sup_{n \in \mathbb{N}} u_n$ (valid for $u \in \Lambda$). -/
noncomputable def seqSup (u : ℕ → ℝ) : ℝ :=
  sSup (Set.range u)

theorem seqSup_def (u : ℕ → ℝ) : seqSup u = sSup (Set.range u) := by
  rfl

/-- Extended-real limit superior $\limsup_{n \to +\infty} u_n \in \overline{\mathbb{R}}$. -/
noncomputable def seqLimsup (u : ℕ → ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop

theorem seqLimsup_def (u : ℕ → ℝ) :
    seqLimsup u = Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop := by
  rfl

/-- Extended-real tail supremum $\sup_{j > k} u_j \in \overline{\mathbb{R}}$. -/
noncomputable def tailSupEReal (u : ℕ → ℝ) (k : ℕ) : EReal :=
  ⨆ j : {j : ℕ // k < j}, (u j.1 : EReal)

theorem tailSupEReal_def (u : ℕ → ℝ) (k : ℕ) :
    tailSupEReal u k = ⨆ j : {j : ℕ // k < j}, (u j.1 : EReal) := by
  rfl

/-- Set $\mathrm{Argmax}(u) = \{k \in \mathbb{N} \mid u_k = \sup_{n \in \mathbb{N}} u_n\}$ of
maximizer indices of $u \in \Lambda$. -/
def argmaxSeq (u : ℕ → ℝ) : Set ℕ :=
  {k : ℕ | (u k : EReal) = seqSupEReal u}

theorem argmaxSeq_def (u : ℕ → ℝ) :
    argmaxSeq u = {k : ℕ | (u k : EReal) = seqSupEReal u} := by
  rfl

@[simp, grind =]
theorem mem_argmaxSeq_iff {u : ℕ → ℝ} {k : ℕ} :
    k ∈ argmaxSeq u ↔ (u k : EReal) = seqSupEReal u := by
  rfl

/-- Set of ranks $\mathrm{R}_u^s = \{k \in \mathbb{N} \mid u_k > \limsup_{n \to +\infty} u_n\}$
strictly exceeding the limit superior. -/
def strictLimsupRanks (u : ℕ → ℝ) : Set ℕ :=
  {k : ℕ | seqLimsup u < (u k : EReal)}

theorem strictLimsupRanks_def (u : ℕ → ℝ) :
    strictLimsupRanks u = {k : ℕ | seqLimsup u < (u k : EReal)} := by
  rfl

@[simp, grind =]
theorem mem_strictLimsupRanks_iff {u : ℕ → ℝ} {k : ℕ} :
    k ∈ strictLimsupRanks u ↔ seqLimsup u < (u k : EReal) := by
  rfl

/-- Set of tail-dominating ranks $\Delta_u^s = \{k \in \mathbb{N} \mid \max_{0 \le j \le k} u_j >
\sup_{j > k} u_j\}$. -/
def strictTailDomRanks (u : ℕ → ℝ) : Set ℕ :=
  {k : ℕ | tailSupEReal u k < (prefixMax u k : EReal)}

theorem strictTailDomRanks_def (u : ℕ → ℝ) :
    strictTailDomRanks u = {k : ℕ | tailSupEReal u k < (prefixMax u k : EReal)} := by
  rfl

@[simp, grind =]
theorem mem_strictTailDomRanks_iff {u : ℕ → ℝ} {k : ℕ} :
    k ∈ strictTailDomRanks u ↔ tailSupEReal u k < (prefixMax u k : EReal) := by
  rfl

/-- Optimal stopping rank $\mathbf{K}_u^s = \inf \Delta_u^s \in \mathbb{N}_\infty =
\mathrm{WithTop}\ \mathbb{N}$, equal to $\top = +\infty$ when $\Delta_u^s = \emptyset$. -/
noncomputable def lastMaximizerRank (u : ℕ → ℝ) : ℕ∞ :=
  sInf (((↑) : ℕ → ℕ∞) '' strictTailDomRanks u)

theorem lastMaximizerRank_def (u : ℕ → ℝ) :
    lastMaximizerRank u = sInf (((↑) : ℕ → ℕ∞) '' strictTailDomRanks u) := by
  rfl

/-- The class $\Omega([0,1])$ of functions $h : \mathbb{R} \to \mathbb{R}$ that are continuous and
strictly increasing on $[0,1]$. -/
def omegaUnitSet : Set (ℝ → ℝ) :=
  {h | ContinuousOn h (Set.Icc 0 1) ∧ StrictMonoOn h (Set.Icc 0 1)}

theorem omegaUnitSet_def :
    omegaUnitSet = {h : ℝ → ℝ | ContinuousOn h (Set.Icc 0 1) ∧ StrictMonoOn h (Set.Icc 0 1)} := by
  rfl

@[simp, grind =]
theorem mem_omegaUnitSet_iff {h : ℝ → ℝ} :
    h ∈ omegaUnitSet ↔ ContinuousOn h (Set.Icc 0 1) ∧ StrictMonoOn h (Set.Icc 0 1) := by
  rfl

/-- Partial inverse $h^{-1} : \mathbb{R} \to \mathbb{R}$ on $[h(0), h(1)]$ of a function
$h \in \Omega([0,1])$, returning the unique $s \in [0,1]$ with $h(s) = y$ when one exists and $0$
otherwise. -/
noncomputable def omegaInv (h : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if hy : ∃ s ∈ Set.Icc (0 : ℝ) 1, h s = y then Classical.choose hy else 0

theorem omegaInv_def (h : ℝ → ℝ) (y : ℝ) :
    omegaInv h y = by
      classical
      exact if hy : ∃ s ∈ Set.Icc (0 : ℝ) 1, h s = y then Classical.choose hy else 0 := by
  rfl

/-- Admissible upper-envelope pairs $\Gamma(u) = \{(h, \beta) \in \Omega([0,1]) \times (0,1) \mid
\forall k \in \mathbb{N},\; u_k \le h(\beta^k)\}$. -/
def gammaPairs (u : ℕ → ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {p | p.1 ∈ omegaUnitSet ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ k : ℕ, u k ≤ p.1 (p.2 ^ k)}

theorem gammaPairs_def (u : ℕ → ℝ) :
    gammaPairs u =
      {p : (ℝ → ℝ) × ℝ | p.1 ∈ omegaUnitSet ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k : ℕ, u k ≤ p.1 (p.2 ^ k)} := by
  rfl

@[simp, grind =]
theorem mem_gammaPairs_iff {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} :
    (h, β) ∈ gammaPairs u ↔
      h ∈ omegaUnitSet ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ k : ℕ, u k ≤ h (β ^ k) := by
  rfl

/-- Functional projection $\Gamma_{\mathrm{fun}}(u) = \{h \in \Omega([0,1]) \mid \exists \beta \in
(0,1),\; (h, \beta) \in \Gamma(u)\}$. -/
def gammaFuns (u : ℕ → ℝ) : Set (ℝ → ℝ) :=
  {h | ∃ β ∈ Set.Ioo (0 : ℝ) 1, (h, β) ∈ gammaPairs u}

theorem gammaFuns_def (u : ℕ → ℝ) :
    gammaFuns u = {h : ℝ → ℝ | ∃ β ∈ Set.Ioo (0 : ℝ) 1, (h, β) ∈ gammaPairs u} := by
  rfl

@[simp, grind =]
theorem mem_gammaFuns_iff {u : ℕ → ℝ} {h : ℝ → ℝ} :
    h ∈ gammaFuns u ↔ ∃ β ∈ Set.Ioo (0 : ℝ) 1, (h, β) ∈ gammaPairs u := by
  rfl

/-- Scalar geometric-rate section $\Gamma_{\mathrm{sc}}(u, h) = \{\beta \in (0,1) \mid
(h, \beta) \in \Gamma(u)\}$. -/
def gammaScales (u : ℕ → ℝ) (h : ℝ → ℝ) : Set ℝ :=
  {β | (h, β) ∈ gammaPairs u}

theorem gammaScales_def (u : ℕ → ℝ) (h : ℝ → ℝ) :
    gammaScales u h = {β : ℝ | (h, β) ∈ gammaPairs u} := by
  rfl

@[simp, grind =]
theorem mem_gammaScales_iff {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} :
    β ∈ gammaScales u h ↔ (h, β) ∈ gammaPairs u := by
  rfl

/-- Set of residual above-baseline indices $\mathcal{S}(u, h) = \{k \in \mathbb{N} \mid
u_k > h(0)\}$. -/
def residualRanks (u : ℕ → ℝ) (h : ℝ → ℝ) : Set ℕ :=
  {k : ℕ | h 0 < u k}

theorem residualRanks_def (u : ℕ → ℝ) (h : ℝ → ℝ) :
    residualRanks u h = {k : ℕ | h 0 < u k} := by
  rfl

@[simp, grind =]
theorem mem_residualRanks_iff {u : ℕ → ℝ} {h : ℝ → ℝ} {k : ℕ} :
    k ∈ residualRanks u h ↔ h 0 < u k := by
  rfl

/-- A function $h \in \Gamma_{\mathrm{fun}}(u)$ is *useful* for $u$ if $\mathcal{S}(u, h)$ is
nonempty. -/
def IsUsefulFun (u : ℕ → ℝ) (h : ℝ → ℝ) : Prop :=
  h ∈ gammaFuns u ∧ (residualRanks u h).Nonempty

theorem isUsefulFun_def (u : ℕ → ℝ) (h : ℝ → ℝ) :
    IsUsefulFun u h = (h ∈ gammaFuns u ∧ (residualRanks u h).Nonempty) := by
  rfl

@[simp, grind =]
theorem isUsefulFun_iff {u : ℕ → ℝ} {h : ℝ → ℝ} :
    IsUsefulFun u h ↔ h ∈ gammaFuns u ∧ (residualRanks u h).Nonempty := by
  rfl

/-- A pair $(h, \beta) \in \Gamma(u)$ is *useful* for $u$ if $(h, \beta) \in \Gamma(u)$ and
$\mathcal{S}(u, h)$ is nonempty. -/
def IsUsefulPair (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) : Prop :=
  (h, β) ∈ gammaPairs u ∧ (residualRanks u h).Nonempty

theorem isUsefulPair_def (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) :
    IsUsefulPair u h β = ((h, β) ∈ gammaPairs u ∧ (residualRanks u h).Nonempty) := by
  rfl

@[simp, grind =]
theorem isUsefulPair_iff {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} :
    IsUsefulPair u h β ↔ (h, β) ∈ gammaPairs u ∧ (residualRanks u h).Nonempty := by
  rfl

/-- Stopping-bound functional $\mathfrak{F}_u(k, h, \beta) \in \overline{\mathbb{R}}$ defined by
$\ln(h^{-1}(u_k)) / \ln(\beta)$ when $(h, \beta) \in \Gamma(u)$ and $k \in \mathcal{S}(u, h)$, and
$+\infty$ (`⊤ : EReal`) otherwise. -/
noncomputable def stoppingBoundFu (u : ℕ → ℝ) (k : ℕ) (h : ℝ → ℝ) (β : ℝ) : EReal := by
  classical
  exact if (h, β) ∈ gammaPairs u ∧ k ∈ residualRanks u h then
    ((Real.log (omegaInv h (u k)) / Real.log β : ℝ) : EReal)
  else
    ⊤

theorem stoppingBoundFu_def (u : ℕ → ℝ) (k : ℕ) (h : ℝ → ℝ) (β : ℝ) :
    stoppingBoundFu u k h β = by
      classical
      exact if (h, β) ∈ gammaPairs u ∧ k ∈ residualRanks u h then
        ((Real.log (omegaInv h (u k)) / Real.log β : ℝ) : EReal)
      else
        ⊤ := by
  rfl

/-- Real value $\ln(h^{-1}(u_k)) / \ln(\beta)$ of $\mathfrak{F}_u(k, h, \beta)$ on the finite branch
where $(h, \beta) \in \Gamma(u)$ and $k \in \mathcal{S}(u, h)$. -/
noncomputable def stoppingBoundFuReal (u : ℕ → ℝ) (k : ℕ) (h : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.log (omegaInv h (u k)) / Real.log β

theorem stoppingBoundFuReal_def (u : ℕ → ℝ) (k : ℕ) (h : ℝ → ℝ) (β : ℝ) :
    stoppingBoundFuReal u k h β = Real.log (omegaInv h (u k)) / Real.log β := by
  rfl

@[simp, grind =]
theorem stoppingBoundFuReal_apply (u : ℕ → ℝ) (k : ℕ) (h : ℝ → ℝ) (β : ℝ) :
    stoppingBoundFuReal u k h β = Real.log (omegaInv h (u k)) / Real.log β := by
  rfl

/-- Extended-natural floor $\lfloor x \rfloor_{\mathbb{N}_\infty} \in \mathbb{N}_\infty$ of a
nonnegative extended real (`⊤` at `⊤`, `(⌊r⌋₊ : ℕ∞)` at `(r : EReal)`). -/
noncomputable def erealFloorNat (x : EReal) : ℕ∞ :=
  match x with
  | ⊤ => ⊤
  | ⊥ => 0
  | (r : ℝ) => (⌊r⌋₊ : ℕ∞)

theorem erealFloorNat_def (x : EReal) :
    erealFloorNat x =
      match x with
      | ⊤ => ⊤
      | ⊥ => 0
      | (r : ℝ) => (⌊r⌋₊ : ℕ∞) := by
  rfl

@[simp, grind =]
theorem erealFloorNat_top : erealFloorNat ⊤ = ⊤ := by
  rfl

@[simp, grind =]
theorem erealFloorNat_coe (r : ℝ) : erealFloorNat (r : EReal) = (⌊r⌋₊ : ℕ∞) := by
  rfl

/-- State record `(K, uMax, kMax)` updated at each step $k$ of the resolution algorithm. -/
structure AlgoState where
  /-- Current stopping horizon $K \in \mathbb{N}_\infty$ (`⊤` initially). -/
  stopK : ℕ∞
  /-- Current best value $u_{\max} \in \overline{\mathbb{R}}$ (`⊥` initially). -/
  uMax : EReal
  /-- First index $k_{\max} \in \mathbb{N}$ attaining $u_{\max}$. -/
  kMax : ℕ

/-- Single-step state transition of the resolution loop at index $k \in \mathbb{N}$: if $k \le
K$, $k \in \mathcal{S}(u, h)$, and $u_{\max} < u_k$, updates
$(K, u_{\max}, k_{\max}) \leftarrow
(\lfloor \mathfrak{F}_u(k, h, \beta) \rfloor, u_k, k)$. -/
noncomputable def algoStep (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) (st : AlgoState) (k : ℕ) :
    AlgoState := by
  classical
  exact if (k : ℕ∞) ≤ st.stopK then
    if k ∈ residualRanks u h ∧ st.uMax < (u k : EReal) then
      { stopK := erealFloorNat (stoppingBoundFu u k h β)
        uMax := (u k : EReal)
        kMax := k }
    else
      st
  else
    st

theorem algoStep_def (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) (st : AlgoState) (k : ℕ) :
    algoStep u h β st k = by
      classical
      exact if (k : ℕ∞) ≤ st.stopK then
        if k ∈ residualRanks u h ∧ st.uMax < (u k : EReal) then
          { stopK := erealFloorNat (stoppingBoundFu u k h β)
            uMax := (u k : EReal)
            kMax := k }
        else
          st
      else
        st := by
  rfl

/-- State after $n$ iterations ($k = 0, \dots, n - 1$) of the resolution algorithm starting from
$(+\infty, -\infty, 0)$. -/
noncomputable def algoRunSteps (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) : ℕ → AlgoState
  | 0 => { stopK := ⊤, uMax := ⊥, kMax := 0 }
  | n + 1 => algoStep u h β (algoRunSteps u h β n) n

@[simp, grind =]
theorem algoRunSteps_zero (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) :
    algoRunSteps u h β 0 = { stopK := ⊤, uMax := ⊥, kMax := 0 } := by
  rfl

@[simp, grind =]
theorem algoRunSteps_succ (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) (n : ℕ) :
    algoRunSteps u h β (n + 1) = algoStep u h β (algoRunSteps u h β n) n := by
  rfl

/-! ## 3. Comparison Functions and Local Lyapunov Operators -/

/-- Paper class $\mathcal{L}$: continuous, nonincreasing, nonnegative functions on $\mathbb{R}_+$
tending to $0$ at $+\infty$. (Strictly weaker than `ODE.IsClassL`, which requires strict
antitonicity on $[0, \infty)$.) -/
def IsPaperClassL (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Set.Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ σ t) ∧
    AntitoneOn σ (Set.Ici 0) ∧
    Filter.Tendsto σ Filter.atTop (𝓝 0)

theorem isPaperClassL_def (σ : ℝ → ℝ) :
    IsPaperClassL σ =
      (ContinuousOn σ (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ σ t) ∧
        AntitoneOn σ (Set.Ici 0) ∧
        Filter.Tendsto σ Filter.atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem isPaperClassL_iff {σ : ℝ → ℝ} :
    IsPaperClassL σ ↔
      ContinuousOn σ (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ σ t) ∧
        AntitoneOn σ (Set.Ici 0) ∧
        Filter.Tendsto σ Filter.atTop (𝓝 0) := by
  rfl

/-- Paper class $\mathcal{KL}$ on $\mathbb{R}_+ \times \mathbb{R}_+$: $s \mapsto \gamma(s, t)$
belongs to global class $\mathcal{K}$ (`ODE.IsClassK`) for all $t \ge 0$, and
$t \mapsto \gamma(s, t)$ belongs to $\mathcal{L}$ (`IsPaperClassL`) for all $s \ge 0$. -/
def IsPaperClassKL (γ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ODE.IsClassK (fun s ↦ γ s t)) ∧
    (∀ s ≥ 0, IsPaperClassL (fun t ↦ γ s t))

theorem isPaperClassKL_def (γ : ℝ → ℝ → ℝ) :
    IsPaperClassKL γ =
      ((∀ t ≥ 0, ODE.IsClassK (fun s ↦ γ s t)) ∧
        (∀ s ≥ 0, IsPaperClassL (fun t ↦ γ s t))) := by
  rfl

@[simp, grind =]
theorem isPaperClassKL_iff {γ : ℝ → ℝ → ℝ} :
    IsPaperClassKL γ ↔
      (∀ t ≥ 0, ODE.IsClassK (fun s ↦ γ s t)) ∧
        (∀ s ≥ 0, IsPaperClassL (fun t ↦ γ s t)) := by
  rfl

/-- Class $\mathrm{Sta}(F)$ of closed subsets $\mathcal{D} \subseteq \mathbb{R}^d$ containing $0$,
not reduced to $\{0\}$, and forward-invariant under $F$ (`F '' D ⊆ D`). -/
def stableSets {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {D | IsClosed D ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧ D ≠ {0} ∧ Set.MapsTo F D D}

theorem stableSets_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    stableSets F =
      {D | IsClosed D ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧ D ≠ {0} ∧ Set.MapsTo F D D} := by
  rfl

@[simp, grind =]
theorem mem_stableSets_iff {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Set (EuclideanSpace ℝ (Fin d))} :
    D ∈ stableSets F ↔
      IsClosed D ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧ D ≠ {0} ∧ Set.MapsTo F D D := by
  rfl

/-- Classical (local) Lyapunov function $V : \mathbb{R}^d \to \mathbb{R}$ for $F : \mathbb{R}^d \to
\mathbb{R}^d$ on $X \in \mathrm{Sta}(F)$:
(1) there exist bounded/unbounded comparison functions $\alpha_1, \alpha_2$ (`ODE.IsClassKOn`)
whose domains cover $\{\|x\| \mid x \in X\}$ with $\alpha_1(\|x\|) \le V(x) \le \alpha_2(\|x\|)$ on
$X$, and (2) there exists $\lambda \in (0, 1)$ with $V(F(x)) \le \lambda V(x)$ on $X$. -/
def IsLocalLyapunov {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  X ∈ stableSets F ∧
    (∃ a₁ a₂ : EReal, ∃ α₁ α₂ : ℝ → ℝ,
      ODE.IsClassKOn α₁ a₁ ∧ ODE.IsClassKOn α₂ a₂ ∧
      (∀ x ∈ X, (‖x‖ : EReal) < a₁ ∧ (‖x‖ : EReal) < a₂ ∧
        α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)) ∧
    (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x)

theorem isLocalLyapunov_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLocalLyapunov F X V =
      (X ∈ stableSets F ∧
        (∃ a₁ a₂ : EReal, ∃ α₁ α₂ : ℝ → ℝ,
          ODE.IsClassKOn α₁ a₁ ∧ ODE.IsClassKOn α₂ a₂ ∧
          (∀ x ∈ X, (‖x‖ : EReal) < a₁ ∧ (‖x‖ : EReal) < a₂ ∧
            α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)) ∧
        (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x)) := by
  rfl

@[simp, grind =]
theorem isLocalLyapunov_iff {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLocalLyapunov F X V ↔
      X ∈ stableSets F ∧
        (∃ a₁ a₂ : EReal, ∃ α₁ α₂ : ℝ → ℝ,
          ODE.IsClassKOn α₁ a₁ ∧ ODE.IsClassKOn α₂ a₂ ∧
          (∀ x ∈ X, (‖x‖ : EReal) < a₁ ∧ (‖x‖ : EReal) < a₂ ∧
            α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)) ∧
        (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ X, V (F x) ≤ lam * V x) := by
  rfl

/-- Local positive definite ratio operator $N_F^X(W) = \sup_{x \in X \setminus \{0\}} W(F(x)) / W(x)
\in \mathbb{R}_{\ge 0}^\infty$ (`ℝ≥0∞`) so infinite values are handled canonically without junk
division. -/
noncomputable def posDefRatioOp {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ∈ X ∧ x ≠ 0},
    ENNReal.ofReal (W (F x.1)) / ENNReal.ofReal (W x.1)

theorem posDefRatioOp_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) → ℝ) :
    posDefRatioOp F X W =
      ⨆ x : {x : EuclideanSpace ℝ (Fin d) // x ∈ X ∧ x ≠ 0},
        ENNReal.ofReal (W (F x.1)) / ENNReal.ofReal (W x.1) := by
  rfl

/-! ## 4. Planar Nonlinear Running Example Carriers (Sections 2.3, 4.2, 5.1, 5.3) -/

/-- Helper constructor for planar vectors in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x₁, x₂]

theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = !₂[x₁, x₂] := by
  rfl

@[simp, grind =]
theorem vec2_zero_apply (x₁ x₂ : ℝ) : (vec2 x₁ x₂) 0 = x₁ := by
  rfl

@[simp, grind =]
theorem vec2_one_apply (x₁ x₂ : ℝ) : (vec2 x₁ x₂) 1 = x₂ := by
  rfl

/-- First coordinate objective $\pi_1(x_1, x_2) = x_1$ on $\mathbb{R}^2$. -/
def coordProj1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0

theorem coordProj1_def : coordProj1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by
  rfl

@[simp, grind =]
theorem coordProj1_apply (x : EuclideanSpace ℝ (Fin 2)) : coordProj1 x = x 0 := by
  rfl

/-- Second coordinate objective $\pi_2(x_1, x_2) = x_2$ on $\mathbb{R}^2$. -/
def coordProj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1

theorem coordProj2_def : coordProj2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := by
  rfl

@[simp, grind =]
theorem coordProj2_apply (x : EuclideanSpace ℝ (Fin 2)) : coordProj2 x = x 1 := by
  rfl

/-- Planar nonlinear update map $\mathsf{H}(x) = \frac{1}{8} \begin{pmatrix} \|x\|^2 - 1 & -1 \\
1 & \|x\|^2 - 1 \end{pmatrix} x$. -/
noncomputable def runningH (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (((‖x‖ ^ 2 - 1) * x 0 - x 1) / 8) ((x 0 + (‖x‖ ^ 2 - 1) * x 1) / 8)

theorem runningH_def (x : EuclideanSpace ℝ (Fin 2)) :
    runningH x = vec2 (((‖x‖ ^ 2 - 1) * x 0 - x 1) / 8) ((x 0 + (‖x‖ ^ 2 - 1) * x 1) / 8) := by
  rfl

@[simp, grind =]
theorem runningH_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    runningH x 0 = ((‖x‖ ^ 2 - 1) * x 0 - x 1) / 8 := by
  rfl

@[simp, grind =]
theorem runningH_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    runningH x 1 = (x 0 + (‖x‖ ^ 2 - 1) * x 1) / 8 := by
  rfl

/-- Auxiliary cubic norm-square transition function
$\mathfrak{f}(s) = \frac{1}{64} s (1 + (s - 1)^2)$. -/
noncomputable def runningAuxF (s : ℝ) : ℝ :=
  s * (1 + (s - 1) ^ 2) / 64

theorem runningAuxF_def (s : ℝ) : runningAuxF s = s * (1 + (s - 1) ^ 2) / 64 := by
  rfl

@[simp, grind =]
theorem runningAuxF_apply (s : ℝ) : runningAuxF s = s * (1 + (s - 1) ^ 2) / 64 := by
  rfl

/-- Auxiliary contraction-ratio function $\mathfrak{g}(s) = \mathfrak{f}(s) / s$ for $s > 0$ and
$1 / 32$ at $s = 0$, equal everywhere on $\mathbb{R}_+$ to $(1 + (s - 1)^2) / 64$. -/
noncomputable def runningAuxG (s : ℝ) : ℝ :=
  if 0 < s then runningAuxF s / s else 1 / 32

theorem runningAuxG_def (s : ℝ) :
    runningAuxG s = if 0 < s then runningAuxF s / s else 1 / 32 := by
  rfl

/-- Critical squared-norm stability radius $\overline{\rho} = \sqrt{63} + 1$. -/
noncomputable def runningRhoBar : ℝ :=
  Real.sqrt 63 + 1

theorem runningRhoBar_def : runningRhoBar = Real.sqrt 63 + 1 := by
  rfl

/-- Sub-exponential contraction squared-norm radius $\underline{\rho} = \sqrt{64 e^{-1} - 1} +
1$. -/
noncomputable def runningRhoUnder : ℝ :=
  Real.sqrt (64 * Real.exp (-1) - 1) + 1

theorem runningRhoUnder_def : runningRhoUnder = Real.sqrt (64 * Real.exp (-1) - 1) + 1 := by
  rfl

/-- Local Lyapunov function $\mathsf{V}(x) = \max\{\|x\|^2, e \|\mathsf{H}(x)\|^2\}$ on
$\mathbb{R}^2$. -/
noncomputable def runningV (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (‖x‖ ^ 2) (Real.exp 1 * ‖runningH x‖ ^ 2)

theorem runningV_def (x : EuclideanSpace ℝ (Fin 2)) :
    runningV x = max (‖x‖ ^ 2) (Real.exp 1 * ‖runningH x‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem runningV_apply (x : EuclideanSpace ℝ (Fin 2)) :
    runningV x = max (‖x‖ ^ 2) (Real.exp 1 * ‖runningH x‖ ^ 2) := by
  rfl

/-- Running-example step sequence $\omega_{\mathsf{X}}^1$. -/
noncomputable def runningOmega1 (X : Set (EuclideanSpace ℝ (Fin 2))) : ℕ → ℝ :=
  dpcpStepVal X runningH coordProj1

theorem runningOmega1_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    runningOmega1 X = dpcpStepVal X runningH coordProj1 := by
  rfl

/-- Running-example step sequence $\omega_{\mathsf{X}}^2$. -/
noncomputable def runningOmega2 (X : Set (EuclideanSpace ℝ (Fin 2))) : ℕ → ℝ :=
  dpcpStepVal X runningH coordProj2

theorem runningOmega2_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    runningOmega2 X = dpcpStepVal X runningH coordProj2 := by
  rfl

/-- Running-example $\mathcal{KL}$-based envelope
$h_{\mathsf{X}}(s) = \overline{\|\cdot\|_{\mathsf{X}}} \sqrt{s}$. -/
noncomputable def runningHKLFun (X : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : ℝ :=
  if 0 ≤ s then stateSupOn (fun x ↦ ‖x‖) X * Real.sqrt s else stateSupOn (fun x ↦ ‖x‖) X * s

theorem runningHKLFun_def (X : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    runningHKLFun X s =
      if 0 ≤ s then stateSupOn (fun x ↦ ‖x‖) X * Real.sqrt s
      else stateSupOn (fun x ↦ ‖x‖) X * s := by
  rfl

/-- Running-example Lyapunov-based envelope $h_{\mathsf{V}, X}(s) =
\sqrt{s \overline{\mathsf{V}_X}}$. -/
noncomputable def runningHLyapFun (X : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.sqrt (s * stateSupOn runningV X) else s * stateSupOn runningV X

theorem runningHLyapFun_def (X : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    runningHLyapFun X s =
      if 0 ≤ s then Real.sqrt (s * stateSupOn runningV X) else s * stateSupOn runningV X := by
  rfl

/-- Active set $S_r = \{s \in (\underline{\rho}, r] \mid \mathfrak{f}(s) > \underline{\rho}\}$ in
the closed-form evaluation of $N_{\mathsf{H}}^{\overline{B}(0, \sqrt{r})}(\mathsf{V})$. -/
def runningSrSet (r : ℝ) : Set ℝ :=
  {s : ℝ | runningRhoUnder < s ∧ s ≤ r ∧ runningRhoUnder < runningAuxF s}

theorem runningSrSet_def (r : ℝ) :
    runningSrSet r =
      {s : ℝ | runningRhoUnder < s ∧ s ≤ r ∧ runningRhoUnder < runningAuxF s} := by
  rfl

@[simp, grind =]
theorem mem_runningSrSet_iff {r s : ℝ} :
    s ∈ runningSrSet r ↔ runningRhoUnder < s ∧ s ≤ r ∧ runningRhoUnder < runningAuxF s := by
  rfl

/-- Concrete initial condition set $\mathsf{X}_a = \{(-1.3, -0.3), (-1.1, -0.8)\}$
(Section 4.2.2). -/
noncomputable def runningInitA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {vec2 (-13 / 10) (-3 / 10), vec2 (-11 / 10) (-8 / 10)}

theorem runningInitA_def :
    runningInitA = {vec2 (-13 / 10) (-3 / 10), vec2 (-11 / 10) (-8 / 10)} := by
  rfl

/-- Concrete initial condition set $\mathsf{X}_b = \{(-2.3, 0.013), (0.7, -2.29)\}$
(Section 4.2.2). -/
noncomputable def runningInitB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {vec2 (-23 / 10) (13 / 1000), vec2 (7 / 10) (-229 / 100)}

theorem runningInitB_def :
    runningInitB = {vec2 (-23 / 10) (13 / 1000), vec2 (7 / 10) (-229 / 100)} := by
  rfl

/-- Concrete initial condition set $\mathsf{X}_c = \{(2.2, -2)\}$ (Section 5.3.3). -/
noncomputable def runningInitC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {vec2 (22 / 10) (-2)}

theorem runningInitC_def : runningInitC = {vec2 (22 / 10) (-2)} := by
  rfl

/-- Concrete initial condition set $\mathsf{X}_d = \{(-2.3, -1.9), (-2.5, -1.5)\}$
(Section 5.3.3). -/
noncomputable def runningInitD : Set (EuclideanSpace ℝ (Fin 2)) :=
  {vec2 (-23 / 10) (-19 / 10), vec2 (-25 / 10) (-15 / 10)}

theorem runningInitD_def :
    runningInitD = {vec2 (-23 / 10) (-19 / 10), vec2 (-25 / 10) (-15 / 10)} := by
  rfl

end Papers.arxiv_2509_24689

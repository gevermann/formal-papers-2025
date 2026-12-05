module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_16830.Approximation

/-!
# Dual Program, Flow-Balance Functions, and Tightened Dual Formulations

Dual linear program `\eqref{D}`, mass-conservation and flow-balance constraints
`\eqref{constraint_beta}`, flow-imbalance functions `\ell_t(\vbeta)`, horizon-weighted flow
imbalance `\eqref{Wflowimbalance}`, and monotonicity-adjusted flow-imbalance formulations
`\eqref{Dmu}` and `\ell_t^\mu(\vbeta)` from Sections 3.4, 5, and Appendix B.1 of
`arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic Basis
Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».dualStepCoeff`, `restrictedDualObj`, `dualObj`
- `Papers.«arxiv-2502.16830».IsRestrictedDualMassConserved`, `IsDualMassConserved`
- `Papers.«arxiv-2502.16830».expectedNextBasis`, `restrictedFlowImbalance`, `flowImbalance`,
  `literalFlowImbalanceOne`
- `Papers.«arxiv-2502.16830».IsDualFlowBalanced`, `IsDualFeasible`, `IsDualOptimal`,
  `weightedFlowImbalanceObj`, `exists_abs_flowImbalance_pos_of_weightedFlowImbalanceObj_pos`
- `Papers.«arxiv-2502.16830».adjustedFlowImbalance`, `IsTightenedDualFeasible`,
  `tightenedDualObj`, `weightedAdjustedFlowImbalanceObj`,
  `exists_abs_adjustedFlowImbalance_pos_of_weightedAdjustedFlowImbalanceObj_pos`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.4 (`\label{sec:refining}`, `\eqref{D}`, `\eqref{constraint_beta}`, lines 433–464):
  `dualStepCoeff`, `dualObj`, `IsDualMassConserved`, `flowImbalance`, `literalFlowImbalanceOne`,
  `IsDualFlowBalanced`, `IsDualFeasible`, `IsDualOptimal`.
- Section 5 (`\eqref{Wflowimbalance}`, line 632) and Section 5.1 (lines 684, 716):
  `weightedFlowImbalanceObj`, `exists_abs_flowImbalance_pos_of_weightedFlowImbalanceObj_pos`,
  `weightedAdjustedFlowImbalanceObj`,
  `exists_abs_adjustedFlowImbalance_pos_of_weightedAdjustedFlowImbalanceObj_pos`.
- Appendix B.1 (`\eqref{Dmu}`, `\eqref{constraint_beta_mu}`, lines 1280–1309):
  `adjustedFlowImbalance`, `IsTightenedDualFeasible`, `tightenedDualObj`.
  Note: `flowImbalance` and `adjustedFlowImbalance` formalize the subtracted-RHS residual matching
  `\eqref{constraint_beta}` and line 456 (while `literalFlowImbalanceOne` records the literal
  displayed `+ \phi(\vc; \vbeta)` expression), and `tightenedDualObj` includes the monotonicity
  slope term `- ∑_{t, (i,x) ∈ \mathcal{B}_t^\mu} W_{t,i} \mu_{t,i,x}` (reducing to
  `restrictedDualObj` when `W = 0`); see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

section DualAndFlowBalance

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-- Coefficient of `\lambda_{t,(x,u)}` in the dual objective `\eqref{D}`
(`Working_paper_version.tex`, lines 434–435). -/
def dualStepCoeff [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (t : Fin τ) (x : ιRes → ℕ) (u : ιProd → ℕ) : ℝ :=
  N.bellmanRHS (fun s y ↦ ψ s (realVec y)) t x u - ψ t (realVec x)

lemma dualStepCoeff_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (t : Fin τ) (x : ιRes → ℕ) (u : ιProd → ℕ) :
    dualStepCoeff N ψ t x u =
      N.bellmanRHS (fun s y ↦ ψ s (realVec y)) t x u - ψ t (realVec x) := by rfl

/-- Objective function of the dual program `\eqref{D}` (`Working_paper_version.tex`, lines 434–436)
over constraint subsets `B`. -/
def restrictedDualObj [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : ℝ :=
  ∑ t : Fin τ, ∑ p ∈ B t, lam t p * dualStepCoeff N ψ t p.1 p.2

lemma restrictedDualObj_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    restrictedDualObj N B ψ lam =
      ∑ t : Fin τ, ∑ p ∈ B t, lam t p * dualStepCoeff N ψ t p.1 p.2 := by rfl

/-- Objective function of the full dual program `\eqref{D}` over `N.feasiblePairs`. -/
noncomputable def dualObj [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : ℝ :=
  restrictedDualObj N N.feasiblePairs ψ lam

lemma dualObj_def [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    dualObj N ψ lam =
      ∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, lam t p * dualStepCoeff N ψ t p.1 p.2 := by rfl

/-- Dual mass-conservation constraint (`Working_paper_version.tex`, lines 437–441) over row subsets
`B`: total dual weight is `1` at `t = 1` and equals the previous period's weight for `t ≥ 2`. -/
def IsRestrictedDualMassConserved [NeZero τ]
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : Prop :=
  (∑ p ∈ B 0, lam 0 p = 1) ∧
    ∀ (t : Fin τ) (ht : 0 < t.val),
      ∑ p ∈ B t, lam t p = ∑ p ∈ B ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p

lemma isRestrictedDualMassConserved_def [NeZero τ]
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    IsRestrictedDualMassConserved B lam =
      ((∑ p ∈ B 0, lam 0 p = 1) ∧
        ∀ (t : Fin τ) (ht : 0 < t.val),
          ∑ p ∈ B t, lam t p =
            ∑ p ∈ B ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p) := by rfl

lemma IsRestrictedDualMassConserved.sum_eq_one [NeZero τ]
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (h : IsRestrictedDualMassConserved B lam) (t : Fin τ) :
    ∑ p ∈ B t, lam t p = 1 := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => exact h.1
  | succ m ih =>
    have hstep := h.2 ⟨m + 1, hn⟩ (Nat.succ_pos m)
    simpa using hstep.trans (ih (Nat.lt_of_succ_lt hn))

/-- Dual mass-conservation constraint over the full feasible state-action sets `N.feasiblePairs`. -/
def IsDualMassConserved [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : Prop :=
  IsRestrictedDualMassConserved N.feasiblePairs lam

lemma isDualMassConserved_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    IsDualMassConserved N lam = IsRestrictedDualMassConserved N.feasiblePairs lam := by rfl

lemma IsDualMassConserved.sum_eq_one [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (h : IsDualMassConserved N lam) (t : Fin τ) :
    ∑ p ∈ N.feasiblePairs t, lam t p = 1 :=
  IsRestrictedDualMassConserved.sum_eq_one h t

/-- Expected next-period basis evaluation at `(t, x, u)` appearing on the right-hand side of
`\eqref{constraint_beta}` (`Working_paper_version.tex`, lines 446–447). -/
def expectedNextBasis [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (t : Fin τ)
    (x : ιRes → ℕ) (u : ιProd → ℕ) (β : ιRes → ℝ) : ℝ :=
  (∑ j, N.arrivalProb t j * φ (realVec (N.postSaleState x j u)) β) +
    N.noArrivalProb t * φ (realVec x) β

lemma expectedNextBasis_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (t : Fin τ)
    (x : ιRes → ℕ) (u : ιProd → ℕ) (β : ιRes → ℝ) :
    expectedNextBasis N φ t x u β =
      (∑ j, N.arrivalProb t j * φ (realVec (N.postSaleState x j u)) β) +
        N.noArrivalProb t * φ (realVec x) β := by rfl

/-- Flow-imbalance function `\ell_t(\vbeta; \lambda)` over row subsets `B`, obtained by subtracting
the right-hand side of `\eqref{constraint_beta}` (`(D.FB)`, lines 443–448) from the left-hand side
for all `t = 1, ..., τ` (`Working_paper_version.tex`, lines 456–463). -/
def restrictedFlowImbalance [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (t : Fin τ) (β : ιRes → ℝ) : ℝ :=
  if ht : 0 < t.val then
    let tPrev : Fin τ := ⟨t.val - 1, by omega⟩
    (∑ p ∈ B t, φ (realVec p.1) β * lam t p) -
      ∑ p ∈ B tPrev, expectedNextBasis N φ tPrev p.1 p.2 β * lam tPrev p
  else
    (∑ p ∈ B t, φ (realVec p.1) β * lam t p) - φ (realVec N.cap) β

lemma restrictedFlowImbalance_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (t : Fin τ) (β : ιRes → ℝ) :
    restrictedFlowImbalance N B φ lam t β =
      if ht : 0 < t.val then
        (∑ p ∈ B t, φ (realVec p.1) β * lam t p) -
          ∑ p ∈ B ⟨t.val - 1, by omega⟩,
            expectedNextBasis N φ ⟨t.val - 1, by omega⟩ p.1 p.2 β *
              lam ⟨t.val - 1, by omega⟩ p
      else
        (∑ p ∈ B t, φ (realVec p.1) β * lam t p) - φ (realVec N.cap) β := by rfl

/-- Flow-imbalance function `\ell_t(\vbeta; \lambda)` over full feasible state-action sets
`N.feasiblePairs` (`Working_paper_version.tex`, Section 3.4). -/
noncomputable def flowImbalance [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (t : Fin τ) (β : ιRes → ℝ) : ℝ :=
  restrictedFlowImbalance N N.feasiblePairs φ lam t β

lemma flowImbalance_def [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (t : Fin τ) (β : ιRes → ℝ) :
    flowImbalance N φ lam t β = restrictedFlowImbalance N N.feasiblePairs φ lam t β := by rfl

@[simp]
lemma flowImbalance_zero [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (β : ιRes → ℝ) :
    flowImbalance N φ lam 0 β =
      (∑ p ∈ N.feasiblePairs 0, φ (realVec p.1) β * lam 0 p) - φ (realVec N.cap) β := by
  simp [flowImbalance, restrictedFlowImbalance]

@[simp]
lemma flowImbalance_of_pos [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    {t : Fin τ} (ht : 0 < t.val) (β : ιRes → ℝ) :
    flowImbalance N φ lam t β =
      (∑ p ∈ N.feasiblePairs t, φ (realVec p.1) β * lam t p) -
        ∑ p ∈ N.feasiblePairs ⟨t.val - 1, by omega⟩,
          expectedNextBasis N φ ⟨t.val - 1, by omega⟩ p.1 p.2 β *
            lam ⟨t.val - 1, by omega⟩ p := by
  simp [flowImbalance, restrictedFlowImbalance, ht]

/-- Literal `t = 1` formula `∑_{(x,u) ∈ \mathcal{F}_1} φ(x; β) λ_{1,(x,u)} + φ(c; β)` printed on
line 458 of `Working_paper_version.tex`, retained for the `README.md#formalization-notes`
counterexample. -/
noncomputable def literalFlowImbalanceOne [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (β : ιRes → ℝ) : ℝ :=
  (∑ p ∈ N.feasiblePairs 0, φ (realVec p.1) β * lam 0 p) + φ (realVec N.cap) β

lemma literalFlowImbalanceOne_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (β : ιRes → ℝ) :
    literalFlowImbalanceOne N φ lam β =
      (∑ p ∈ N.feasiblePairs 0, φ (realVec p.1) β * lam 0 p) + φ (realVec N.cap) β := by rfl

/-- Flow-balance equality constraints `\eqref{constraint_beta}` (`(D.FB)`, lines 443–448) for basis
directions `β_1, ..., β_K`. -/
def IsDualFlowBalanced [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : Prop :=
  ∀ (t : Fin τ) (k : Fin K), flowImbalance N φ lam t (β k) = 0

lemma isDualFlowBalanced_def [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    IsDualFlowBalanced N φ β lam =
      ∀ (t : Fin τ) (k : Fin K), flowImbalance N φ lam t (β k) = 0 := by rfl

@[simp, grind =]
lemma isDualFlowBalanced_iff [Fintype ιRes] [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} :
    IsDualFlowBalanced N φ β lam ↔
      ∀ (t : Fin τ) (k : Fin K), flowImbalance N φ lam t (β k) = 0 := by rfl

/-- Feasibility of `\lambda` for the dual linear program `\eqref{D}` (`Working_paper_version.tex`,
lines 433–449). -/
def IsDualFeasible [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : Prop :=
  (∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p) ∧
    IsDualMassConserved N lam ∧
    IsDualFlowBalanced N φ β lam

lemma isDualFeasible_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    IsDualFeasible N φ β lam =
      ((∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p) ∧
        IsDualMassConserved N lam ∧
        IsDualFlowBalanced N φ β lam) := by rfl

@[simp, grind =]
lemma isDualFeasible_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {β : Fin K → ιRes → ℝ} {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} :
    IsDualFeasible N φ β lam ↔
      (∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, 0 ≤ lam t p) ∧
        IsDualMassConserved N lam ∧
        IsDualFlowBalanced N φ β lam := by rfl

/-- Optimality of `\lambda` for the dual linear program `\eqref{D}` (`Working_paper_version.tex`,
lines 433–449). -/
def IsDualOptimal [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : Prop :=
  IsDualFeasible N φ β lam ∧
    ∀ lam', IsDualFeasible N φ β lam' → dualObj N ψ lam' ≤ dualObj N ψ lam

lemma isDualOptimal_def [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    IsDualOptimal N ψ φ β lam =
      (IsDualFeasible N φ β lam ∧
        ∀ lam', IsDualFeasible N φ β lam' → dualObj N ψ lam' ≤ dualObj N ψ lam) := by rfl

@[simp, grind =]
lemma isDualOptimal_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ}
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {β : Fin K → ιRes → ℝ} {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} :
    IsDualOptimal N ψ φ β lam ↔
      IsDualFeasible N φ β lam ∧
        ∀ lam', IsDualFeasible N φ β lam' → dualObj N ψ lam' ≤ dualObj N ψ lam := by rfl

/-- Horizon-weighted flow-imbalance objective `∑_{t=1}^τ (τ - t + 1) |\ell_t(\vbeta)|` maximized in
Phase (i) of 2PIAlg (`\eqref{Wflowimbalance}`, `Working_paper_version.tex`, line 632). In `0`-based
indexing `t : Fin τ`, `τ - (t.val + 1) + 1 = τ - t.val`. -/
noncomputable def weightedFlowImbalanceObj [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (β : ιRes → ℝ) : ℝ :=
  ∑ t : Fin τ, ((τ - t.val : ℕ) : ℝ) * |flowImbalance N φ lam t β|

lemma weightedFlowImbalanceObj_def [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (β : ιRes → ℝ) :
    weightedFlowImbalanceObj N φ lam β =
      ∑ t : Fin τ, ((τ - t.val : ℕ) : ℝ) * |flowImbalance N φ lam t β| := by rfl

/-- Adjusted flow-imbalance function `\ell_t^\mu(\vbeta)` accounting for monotonicity dual
multipliers `\mu_{t,i,x}` (`Working_paper_version.tex`, Appendix B.1, lines 1290–1309). -/
noncomputable def adjustedFlowImbalance [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ)
    (t : Fin τ) (β : ιRes → ℝ) : ℝ :=
  restrictedFlowImbalance N B φ lam t β -
    ∑ q ∈ Bmu t, (φ (realVec q.2) β - φ (realVec (unitStep q.1 q.2)) β) * mu t q

lemma adjustedFlowImbalance_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ)
    (t : Fin τ) (β : ιRes → ℝ) :
    adjustedFlowImbalance N B Bmu φ lam mu t β =
      restrictedFlowImbalance N B φ lam t β -
        ∑ q ∈ Bmu t, (φ (realVec q.2) β - φ (realVec (unitStep q.1 q.2)) β) * mu t q := by rfl

/-- Feasibility of `(lam, mu)` for the tightened dual `\eqref{Dmu}` (`Working_paper_version.tex`,
Appendix B.1, lines 1280–1295). -/
def IsTightenedDualFeasible [NeZero τ] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) : Prop :=
  (∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ lam t p) ∧
    (∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ mu t q) ∧
    IsRestrictedDualMassConserved B lam ∧
    ∀ (t : Fin τ) (k : Fin K), adjustedFlowImbalance N B Bmu φ lam mu t (β k) = 0

lemma isTightenedDualFeasible_def [NeZero τ] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) :
    IsTightenedDualFeasible N B Bmu φ β lam mu =
      ((∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ lam t p) ∧
        (∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ mu t q) ∧
        IsRestrictedDualMassConserved B lam ∧
        ∀ (t : Fin τ) (k : Fin K), adjustedFlowImbalance N B Bmu φ lam mu t (β k) = 0) := by rfl

@[simp, grind =]
lemma isTightenedDualFeasible_iff [NeZero τ] [Fintype ιProd] {N : NRMNetwork ιRes ιProd τ}
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    {mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ} :
    IsTightenedDualFeasible N B Bmu φ β lam mu ↔
      (∀ t : Fin τ, ∀ p ∈ B t, 0 ≤ lam t p) ∧
        (∀ t : Fin τ, ∀ q ∈ Bmu t, 0 ≤ mu t q) ∧
        IsRestrictedDualMassConserved B lam ∧
        ∀ (t : Fin τ) (k : Fin K), adjustedFlowImbalance N B Bmu φ lam mu t (β k) = 0 := by rfl

/-- Exact dual objective of the monotonicity-tightened master LP
`\eqref{AP} + \eqref{constraint_extra}`, incorporating
`- ∑_{t, (i,x) ∈ Bmu t} W_{t,i} μ_{t,(i,x)}` (`Working_paper_version.tex`, Section 5.1 &
Appendix B.1; reduces to `restrictedDualObj` when `W = 0`). -/
def tightenedDualObj [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (W : Fin τ → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) : ℝ :=
  restrictedDualObj N B ψ lam - ∑ t : Fin τ, ∑ q ∈ Bmu t, W t q.1 * mu t q

lemma tightenedDualObj_def [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ) (W : Fin τ → ιRes → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) :
    tightenedDualObj N B Bmu ψ W lam mu =
      restrictedDualObj N B ψ lam - ∑ t : Fin τ, ∑ q ∈ Bmu t, W t q.1 * mu t q := by rfl

@[simp]
lemma tightenedDualObj_zero_slope [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) :
    tightenedDualObj N B Bmu ψ 0 lam mu = restrictedDualObj N B ψ lam := by
  simp [tightenedDualObj]

/-- Horizon-weighted adjusted flow-imbalance objective `∑_{t=1}^τ (τ - t + 1) |\ell_t^\mu(\vbeta)|`
maximized in H-2PIAlg when monotonicity constraints are active (`Working_paper_version.tex`,
Section 5.1, line 716). -/
noncomputable def weightedAdjustedFlowImbalanceObj [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) (β : ιRes → ℝ) : ℝ :=
  ∑ t : Fin τ, ((τ - t.val : ℕ) : ℝ) * |adjustedFlowImbalance N B Bmu φ lam mu t β|

lemma weightedAdjustedFlowImbalanceObj_def [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) (β : ιRes → ℝ) :
    weightedAdjustedFlowImbalanceObj N B Bmu φ lam mu β =
      ∑ t : Fin τ, ((τ - t.val : ℕ) : ℝ) * |adjustedFlowImbalance N B Bmu φ lam mu t β| := by rfl

/-- Any direction `β` with strictly positive horizon-weighted flow imbalance
`\eqref{Wflowimbalance}` induces a strictly positive flow-imbalance violation
`|flowImbalance N φ lam t β| > 0` at some period `t` (`Working_paper_version.tex`, Section 5.1,
line 684). -/
theorem exists_abs_flowImbalance_pos_of_weightedFlowImbalanceObj_pos
    [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ} {β : ιRes → ℝ}
    (hpos : 0 < weightedFlowImbalanceObj N φ lam β) :
    ∃ t : Fin τ, |flowImbalance N φ lam t β| > 0 := by
  by_contra hall
  push Not at hall
  have hzero : weightedFlowImbalanceObj N φ lam β = 0 := by
    rw [weightedFlowImbalanceObj_def]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have habs : |flowImbalance N φ lam t β| = 0 := le_antisymm (hall t) (abs_nonneg _)
    rw [habs, mul_zero]
  exact absurd hzero hpos.ne'

/-- Any direction `β` with strictly positive horizon-weighted adjusted flow imbalance induces a
strictly positive adjusted flow-imbalance violation at some period `t`
(`Working_paper_version.tex`, Section 5.1, lines 684 & 716). -/
theorem exists_abs_adjustedFlowImbalance_pos_of_weightedAdjustedFlowImbalanceObj_pos
    [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ}
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    {Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ))}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    {mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ} {β : ιRes → ℝ}
    (hpos : 0 < weightedAdjustedFlowImbalanceObj N B Bmu φ lam mu β) :
    ∃ t : Fin τ, |adjustedFlowImbalance N B Bmu φ lam mu t β| > 0 := by
  by_contra hall
  push Not at hall
  have hzero : weightedAdjustedFlowImbalanceObj N B Bmu φ lam mu β = 0 := by
    rw [weightedAdjustedFlowImbalanceObj_def]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have habs : |adjustedFlowImbalance N B Bmu φ lam mu t β| = 0 :=
      le_antisymm (hall t) (abs_nonneg _)
    rw [habs, mul_zero]
  exact absurd hzero hpos.ne'

end DualAndFlowBalance

end Papers.arxiv_2502_16830

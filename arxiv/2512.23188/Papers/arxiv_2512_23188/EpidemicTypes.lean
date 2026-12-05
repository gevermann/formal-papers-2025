module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Probability.MarkovProcess.RateEvolution

import Mathlib.Tactic.FinCases

/-!
# Population Groups, Compartmental States, Model Parameters, and Uncontrolled SIR Dynamics

Foundational types, parameter admissibility, policy continuity, individual
running costs (`\eqref{eq:obj_follow}`, `\eqref{eq:obj_indiff}`), and the finite-population to
continuous-time uncontrolled SIR limit from Supporting Information Section 1 of
Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı,
*Incorporating Authority Perception, Economic Status, and Behavioral Response in Infectious Disease
Control* (`arXiv:2512.23188`).

## Main declarations

* `SIRState`, `IncomeTier`, `AuthorityPerception`, `PopulationGroup`: three-state compartmental
  space `{\sS, \sI, \sR}` and six-group socioeconomic-by-authority partition
  `{\lf, \li, \mf, \mi, \hf, \hi}`.
* `EpidemicParams`, `IsAdmissibleParams`: multi-population epidemiological and economic parameter
  tuple and its nonnegativity / normalization / simplex conditions.
* `IsContinuousPolicy`, `IsBoundedContinuousPolicy`, `IsBoundedContinuousPolicy.toContinuous`:
  continuity and boundedness assumptions on public health social-distancing guidelines.
* `desiredSocialization`, `runningCost`: unified target socialization level and running cost
  covering both authority followers and authority indifferents.
* `empiricalProportion`, `uncontrolledSIRGenerator`, `uncontrolledSIRDrift`,
  `existsUnique_uncontrolledSIRSol`, `hasDerivAt_rescaledSIR`: empirical population proportions,
  uncontrolled Markov generator, simplex-preserving SIR ODE well-posedness, and rescaled
  `(S, I, R)` equations.

## Source correspondence

* Main text Model section (lines 125--252) & SI Section 1 (lines 446--494) of `arXiv:2512.23188`:
  * Population stratification and controls: `IncomeTier`, `AuthorityPerception`, `PopulationGroup`,
    `SIRState`, `EpidemicParams`, `IsAdmissibleParams`.
  * Empirical proportion formula (SI line 450): `empiricalProportion`,
    `empiricalProportion_mem_massSimplex`.
  * Uncontrolled generator `\label{eq:q_matrix_sir_uncontrolled}`: `uncontrolledSIRGenerator`,
    `isMarkovGenerator_uncontrolledSIRGenerator`, `uncontrolledSIRDrift`,
    `existsUnique_uncontrolledSIRSol`, `hasDerivAt_rescaledSIR`.
  * Assumption `\label{assu:fbode}` (with `barLam ≤ 1` for `[0, 1]` socialization range):
    `IsContinuousPolicy`, `IsBoundedContinuousPolicy`, `IsBoundedContinuousPolicy.toContinuous`.
  * Running costs `\eqref{eq:obj_follow}` and `\eqref{eq:obj_indiff}`: `desiredSocialization`,
    `runningCost`.

## Formalization Notes

In SI Section 1 (line 481), the rescaled recovery rate is printed as `\gamma R` instead of
`\gamma I`; `hasDerivAt_rescaledSIR` proves the faithful `\gamma I` equation matching the
preceding probabilistic ODE, and the discrepancy is demonstrated in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2512_23188

/-! ### 1. Compartmental states and six population groups -/

/-- Three compartmental health states of the SIR-type model: susceptible (`S`), infected (`I`),
and recovered (`R`). -/
inductive SIRState : Type
  | S
  | I
  | R
  deriving DecidableEq, Repr

/-- Canonical equivalence between `SIRState` and `Fin 3`. -/
def sirStateEquivFin : SIRState ≃ Fin 3 where
  toFun | .S => 0 | .I => 1 | .R => 2
  invFun | 0 => .S | 1 => .I | 2 => .R
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SIRState := Fintype.ofEquiv (Fin 3) sirStateEquivFin.symm

/-- Socioeconomic income brackets: low (`$49,999` or less), middle (`$50,000--$99,999`), and
high (`$100,000` or more). -/
inductive IncomeTier : Type
  | low
  | mid
  | high
  deriving DecidableEq, Repr

/-- Canonical equivalence between `IncomeTier` and `Fin 3`. -/
def incomeTierEquivFin : IncomeTier ≃ Fin 3 where
  toFun | .low => 0 | .mid => 1 | .high => 2
  invFun | 0 => .low | 1 => .mid | 2 => .high
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype IncomeTier := Fintype.ofEquiv (Fin 3) incomeTierEquivFin.symm

/-- Authority perception classification: authority followers (`follower`) and authority
indifferents (`indifferent`). -/
inductive AuthorityPerception : Type
  | follower
  | indifferent
  deriving DecidableEq, Repr

/-- Canonical equivalence between `AuthorityPerception` and `Fin 2`. -/
def authorityEquivFin : AuthorityPerception ≃ Fin 2 where
  toFun | .follower => 0 | .indifferent => 1
  invFun | 0 => .follower | 1 => .indifferent
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype AuthorityPerception := Fintype.ofEquiv (Fin 2) authorityEquivFin.symm

/-- The six stratified population groups `[K] = {\lf, \li, \mf, \mi, \hf, \hi}` obtained by
crossing three income brackets with two authority perception classes. -/
inductive PopulationGroup : Type
  | LF
  | LI
  | MF
  | MI
  | HF
  | HI
  deriving DecidableEq, Repr

/-- Canonical equivalence between `PopulationGroup` and `Fin 6`. -/
def populationGroupEquivFin : PopulationGroup ≃ Fin 6 where
  toFun
    | .LF => 0
    | .LI => 1
    | .MF => 2
    | .MI => 3
    | .HF => 4
    | .HI => 5
  invFun
    | 0 => .LF
    | 1 => .LI
    | 2 => .MF
    | 3 => .MI
    | 4 => .HF
    | 5 => .HI
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype PopulationGroup := Fintype.ofEquiv (Fin 6) populationGroupEquivFin.symm

namespace PopulationGroup

/-- Income bracket of a population group. -/
def tier : PopulationGroup → IncomeTier
  | .LF => .low
  | .LI => .low
  | .MF => .mid
  | .MI => .mid
  | .HF => .high
  | .HI => .high

/-- Authority perception class of a population group. -/
def authority : PopulationGroup → AuthorityPerception
  | .LF => .follower
  | .LI => .indifferent
  | .MF => .follower
  | .MI => .indifferent
  | .HF => .follower
  | .HI => .indifferent

/-- Construct a population group from its income tier and authority perception. -/
def ofPair : IncomeTier → AuthorityPerception → PopulationGroup
  | .low, .follower => .LF
  | .low, .indifferent => .LI
  | .mid, .follower => .MF
  | .mid, .indifferent => .MI
  | .high, .follower => .HF
  | .high, .indifferent => .HI

@[simp, grind =] theorem tier_LF : tier .LF = .low := rfl
@[simp, grind =] theorem tier_LI : tier .LI = .low := rfl
@[simp, grind =] theorem tier_MF : tier .MF = .mid := rfl
@[simp, grind =] theorem tier_MI : tier .MI = .mid := rfl
@[simp, grind =] theorem tier_HF : tier .HF = .high := rfl
@[simp, grind =] theorem tier_HI : tier .HI = .high := rfl

@[simp, grind =] theorem authority_LF : authority .LF = .follower := rfl
@[simp, grind =] theorem authority_LI : authority .LI = .indifferent := rfl
@[simp, grind =] theorem authority_MF : authority .MF = .follower := rfl
@[simp, grind =] theorem authority_MI : authority .MI = .indifferent := rfl
@[simp, grind =] theorem authority_HF : authority .HF = .follower := rfl
@[simp, grind =] theorem authority_HI : authority .HI = .indifferent := rfl

@[simp, grind =] theorem ofPair_tier_authority (k : PopulationGroup) :
    ofPair (tier k) (authority k) = k := by
  cases k <;> rfl

@[simp, grind =] theorem tier_ofPair (t : IncomeTier) (a : AuthorityPerception) :
    tier (ofPair t a) = t := by
  cases t <;> cases a <;> rfl

@[simp, grind =] theorem authority_ofPair (t : IncomeTier) (a : AuthorityPerception) :
    authority (ofPair t a) = a := by
  cases t <;> cases a <;> rfl

/-- Canonical equivalence `(IncomeTier × AuthorityPerception) ≃ PopulationGroup`. -/
def pairEquiv : (IncomeTier × AuthorityPerception) ≃ PopulationGroup where
  toFun p := ofPair p.1 p.2
  invFun k := (tier k, authority k)
  left_inv p := by rcases p with ⟨t, a⟩; cases t <;> cases a <;> rfl
  right_inv k := ofPair_tier_authority k

@[simp, grind =] theorem pairEquiv_apply (t : IncomeTier) (a : AuthorityPerception) :
    pairEquiv (t, a) = ofPair t a := rfl

@[simp, grind =] theorem pairEquiv_symm_apply (k : PopulationGroup) :
    pairEquiv.symm k = (tier k, authority k) := rfl

end PopulationGroup

/-! ### 2. Epidemiological & economic parameters and standing assumptions -/

/-- Parameter collection for the six-group SIR mean field game: group proportions `m`, contact
matrix `w`, transmission rates `beta`, recovery rates `gamma`, immunity waning rates `eta`,
vaccine effectiveness `kappa`, cost weights `cLam`, `cNu`, `cI`, intrinsic sick socialization
`xiI`, and initial compartment distributions `p0`. -/
@[ext]
structure EpidemicParams where
  /-- Group proportions `m^k > 0` summing to `1` across the six population groups. -/
  m : PopulationGroup → ℝ
  /-- Symmetric/pairwise contact connection weights `w(k, l) ∈ [0, 1]`. -/
  w : PopulationGroup → PopulationGroup → ℝ
  /-- Group-specific base disease transmission rate `beta^k > 0`. -/
  beta : PopulationGroup → ℝ
  /-- Group-specific recovery rate `gamma^k > 0`. -/
  gamma : PopulationGroup → ℝ
  /-- Group-specific immunity waning rate `eta^k ≥ 0`. -/
  eta : PopulationGroup → ℝ
  /-- Group-specific vaccine effectiveness rate `kappa^k ≥ 0`. -/
  kappa : PopulationGroup → ℝ
  /-- Cost weight `c_lambda^k > 0` for deviating from target socialization when susceptible. -/
  cLam : PopulationGroup → ℝ
  /-- Vaccination cost weight `c_nu^k > 0` when susceptible. -/
  cNu : PopulationGroup → ℝ
  /-- Treatment cost `c_I^k ≥ 0` incurred while infected. -/
  cI : PopulationGroup → ℝ
  /-- Sickness-related intrinsic socialization level `xi_I ∈ [0, 1]` for authority indifferents. -/
  xiI : ℝ
  /-- Initial compartmental distribution `p_0^k` on `SIRState` for each group `k`. -/
  p0 : PopulationGroup → EuclideanSpace ℝ SIRState

/-- Standing admissibility conditions on `EpidemicParams`: strictly positive group weights
summing to `1`, contact weights in `[0, 1]`, positive transmission/recovery/compliance/vaccination
cost parameters, nonnegative waning/efficacy/treatment parameters, `xiI ∈ [0, 1]`, and initial
compartment distributions lying in `ODE.massSimplex SIRState 1`. -/
def IsAdmissibleParams (P : EpidemicParams) : Prop :=
  (∀ k, 0 < P.m k) ∧ (∑ k, P.m k = 1) ∧
  (∀ k l, P.w k l ∈ Icc (0 : ℝ) 1) ∧
  (∀ k, 0 < P.beta k) ∧ (∀ k, 0 < P.gamma k) ∧
  (∀ k, 0 ≤ P.eta k) ∧ (∀ k, 0 ≤ P.kappa k) ∧
  (∀ k, 0 < P.cLam k) ∧ (∀ k, 0 < P.cNu k) ∧ (∀ k, 0 ≤ P.cI k) ∧
  P.xiI ∈ Icc (0 : ℝ) 1 ∧ (∀ k, P.p0 k ∈ ODE.massSimplex SIRState 1)

/-- Definitional unfolding of `IsAdmissibleParams`. -/
lemma isAdmissibleParams_def (P : EpidemicParams) :
    IsAdmissibleParams P =
      ((∀ k, 0 < P.m k) ∧ (∑ k, P.m k = 1) ∧
        (∀ k l, P.w k l ∈ Icc (0 : ℝ) 1) ∧
        (∀ k, 0 < P.beta k) ∧ (∀ k, 0 < P.gamma k) ∧
        (∀ k, 0 ≤ P.eta k) ∧ (∀ k, 0 ≤ P.kappa k) ∧
        (∀ k, 0 < P.cLam k) ∧ (∀ k, 0 < P.cNu k) ∧ (∀ k, 0 ≤ P.cI k) ∧
        P.xiI ∈ Icc (0 : ℝ) 1 ∧ (∀ k, P.p0 k ∈ ODE.massSimplex SIRState 1)) := rfl

namespace IsAdmissibleParams

/-- Group proportion `P.m k` is strictly positive. -/
lemma m_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 < P.m k := hP.1 k

/-- Group proportion `P.m k` is nonnegative. -/
lemma m_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 ≤ P.m k := (hP.1 k).le

/-- Group proportions sum to `1`. -/
lemma sum_m_eq_one {P : EpidemicParams} (hP : IsAdmissibleParams P) : ∑ k, P.m k = 1 := hP.2.1

/-- Each group proportion `P.m k` is at most `1`. -/
lemma m_le_one {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    P.m k ≤ 1 := by
  simpa only [← hP.2.1] using Finset.single_le_sum (fun l _ ↦ (hP.1 l).le) (Finset.mem_univ k)

/-- Contact connection weight `P.w k l` is nonnegative. -/
lemma w_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k l : PopulationGroup) :
    0 ≤ P.w k l := (hP.2.2.1 k l).1

/-- Contact connection weight `P.w k l` is at most `1`. -/
lemma w_le_one {P : EpidemicParams} (hP : IsAdmissibleParams P) (k l : PopulationGroup) :
    P.w k l ≤ 1 := (hP.2.2.1 k l).2

/-- Transmission rate `P.beta k` is strictly positive. -/
lemma beta_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 < P.beta k := hP.2.2.2.1 k

/-- Transmission rate `P.beta k` is nonnegative. -/
lemma beta_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 ≤ P.beta k := (hP.2.2.2.1 k).le

/-- Recovery rate `P.gamma k` is strictly positive. -/
lemma gamma_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 < P.gamma k := hP.2.2.2.2.1 k

/-- Recovery rate `P.gamma k` is nonnegative. -/
lemma gamma_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 ≤ P.gamma k := (hP.2.2.2.2.1 k).le

/-- Immunity waning rate `P.eta k` is nonnegative. -/
lemma eta_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 ≤ P.eta k := hP.2.2.2.2.2.1 k

/-- Vaccine effectiveness rate `P.kappa k` is nonnegative. -/
lemma kappa_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 ≤ P.kappa k := hP.2.2.2.2.2.2.1 k

/-- Susceptible compliance cost weight `P.cLam k` is strictly positive. -/
lemma cLam_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 < P.cLam k := hP.2.2.2.2.2.2.2.1 k

/-- Vaccination cost weight `P.cNu k` is strictly positive. -/
lemma cNu_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 < P.cNu k := hP.2.2.2.2.2.2.2.2.1 k

/-- Infection treatment cost `P.cI k` is nonnegative. -/
lemma cI_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    0 ≤ P.cI k := hP.2.2.2.2.2.2.2.2.2.1 k

/-- Sickness-related intrinsic socialization `P.xiI` lies in `[0, 1]`. -/
lemma xiI_mem {P : EpidemicParams} (hP : IsAdmissibleParams P) : P.xiI ∈ Icc (0 : ℝ) 1 :=
  hP.2.2.2.2.2.2.2.2.2.2.1

/-- Initial compartment distribution `P.p0 k` lies in `ODE.massSimplex SIRState 1`. -/
lemma p0_mem {P : EpidemicParams} (hP : IsAdmissibleParams P) (k : PopulationGroup) :
    P.p0 k ∈ ODE.massSimplex SIRState 1 :=
  hP.2.2.2.2.2.2.2.2.2.2.2 k

end IsAdmissibleParams

/-! ### 3. Public health social-distancing policies and individual running costs -/

/-- Continuity and `[0, 1]` range condition for public health policy functions `t ↦ lam k e t`
on `[0, T]`. -/
def IsContinuousPolicy (lam : PopulationGroup → SIRState → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ k e, ContinuousOn (lam k e) (Icc 0 T)) ∧
    ∀ k e, ∀ t ∈ Icc 0 T, lam k e t ∈ Icc (0 : ℝ) 1

/-- Bounded continuous policy predicate requiring `lam k e` to be continuous on `[0, T]` with
values in `[0, barLam]`. -/
def IsBoundedContinuousPolicy (lam : PopulationGroup → SIRState → ℝ → ℝ) (T barLam : ℝ) : Prop :=
  (∀ k e, ContinuousOn (lam k e) (Icc 0 T)) ∧
    ∀ k e, ∀ t ∈ Icc 0 T, lam k e t ∈ Icc (0 : ℝ) barLam

/-- Every policy satisfying `IsContinuousPolicy lam T` is continuous on `[0, T]`. -/
theorem IsContinuousPolicy.continuousOn {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ}
    (hlam : IsContinuousPolicy lam T) (k : PopulationGroup) (e : SIRState) :
    ContinuousOn (lam k e) (Icc 0 T) :=
  hlam.1 k e

/-- Every value of `IsContinuousPolicy lam T` lies in `[0, 1]` on `[0, T]`. -/
theorem IsContinuousPolicy.mem_Icc {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ}
    (hlam : IsContinuousPolicy lam T) (k : PopulationGroup) (e : SIRState) {t : ℝ}
    (ht : t ∈ Icc 0 T) : lam k e t ∈ Icc (0 : ℝ) 1 :=
  hlam.2 k e t ht

/-- A `[0, 1]`-valued continuous policy is a special case of `IsBoundedContinuousPolicy`
with `barLam = 1`. -/
theorem IsContinuousPolicy.toBounded {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ}
    (hlam : IsContinuousPolicy lam T) : IsBoundedContinuousPolicy lam T 1 :=
  hlam

/-- Every policy satisfying `IsBoundedContinuousPolicy lam T barLam` is continuous on `[0, T]`. -/
theorem IsBoundedContinuousPolicy.continuousOn {lam : PopulationGroup → SIRState → ℝ → ℝ}
    {T barLam : ℝ} (hlam : IsBoundedContinuousPolicy lam T barLam) (k : PopulationGroup)
    (e : SIRState) : ContinuousOn (lam k e) (Icc 0 T) :=
  hlam.1 k e

/-- Every value of `IsBoundedContinuousPolicy lam T barLam` lies in `[0, barLam]` on `[0, T]`. -/
theorem IsBoundedContinuousPolicy.mem_Icc {lam : PopulationGroup → SIRState → ℝ → ℝ}
    {T barLam : ℝ} (hlam : IsBoundedContinuousPolicy lam T barLam) (k : PopulationGroup)
    (e : SIRState) {t : ℝ} (ht : t ∈ Icc 0 T) : lam k e t ∈ Icc (0 : ℝ) barLam :=
  hlam.2 k e t ht

/-- On a nonempty horizon `0 ≤ T`, any `IsBoundedContinuousPolicy lam T barLam` forces
`0 ≤ barLam`. -/
theorem IsBoundedContinuousPolicy.nonneg_of_le {lam : PopulationGroup → SIRState → ℝ → ℝ}
    {T barLam : ℝ} (hlam : IsBoundedContinuousPolicy lam T barLam) (hT : 0 ≤ T) :
    0 ≤ barLam :=
  (hlam.2 .LF .S 0 ⟨le_rfl, hT⟩).1.trans (hlam.2 .LF .S 0 ⟨le_rfl, hT⟩).2

/-- Any `IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1` satisfies
`IsContinuousPolicy lam T`. -/
theorem IsBoundedContinuousPolicy.toContinuous {lam : PopulationGroup → SIRState → ℝ → ℝ}
    {T barLam : ℝ} (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1) :
    IsContinuousPolicy lam T :=
  ⟨hlam.1, fun k e t ht ↦ ⟨(hlam.2 k e t ht).1, (hlam.2 k e t ht).2.trans hbar⟩⟩

/-- Equivalence between `IsBoundedContinuousPolicy lam T 1` and `IsContinuousPolicy lam T`. -/
theorem isBoundedContinuousPolicy_one_iff_isContinuousPolicy
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (T : ℝ) :
    IsBoundedContinuousPolicy lam T 1 ↔ IsContinuousPolicy lam T :=
  Iff.rfl

/-- Effective desired socialization level for group `k` in state `e` at time `t`: equals
`lam k e t` for authority followers (`LF, MF, HF`), and equals `1` (in states `S, R`) or `P.xiI`
(in state `I`) for authority indifferents (`LI, MI, HI`). -/
def desiredSocialization (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (e : SIRState) (t : ℝ) : ℝ :=
  match k.authority with
  | .follower => lam k e t
  | .indifferent =>
      match e with
      | .S => 1
      | .I => P.xiI
      | .R => 1

lemma desiredSocialization_def (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    desiredSocialization P lam k e t =
      match k.authority with
      | .follower => lam k e t
      | .indifferent => match e with | .S => 1 | .I => P.xiI | .R => 1 := rfl

@[simp, grind =]
theorem desiredSocialization_follower (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup}
    (hk : k.authority = .follower) (e : SIRState) (t : ℝ) :
    desiredSocialization P lam k e t = lam k e t := by
  simp [desiredSocialization, hk]

@[simp, grind =]
theorem desiredSocialization_indifferent_S (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup}
    (hk : k.authority = .indifferent) (t : ℝ) :
    desiredSocialization P lam k .S t = 1 := by
  simp [desiredSocialization, hk]

@[simp, grind =]
theorem desiredSocialization_indifferent_I (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup}
    (hk : k.authority = .indifferent) (t : ℝ) :
    desiredSocialization P lam k .I t = P.xiI := by
  simp [desiredSocialization, hk]

@[simp, grind =]
theorem desiredSocialization_indifferent_R (P : EpidemicParams)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) {k : PopulationGroup}
    (hk : k.authority = .indifferent) (t : ℝ) :
    desiredSocialization P lam k .R t = 1 := by
  simp [desiredSocialization, hk]

theorem continuousOn_desiredSocialization {P : EpidemicParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ}
    (hlam : IsContinuousPolicy lam T) (k : PopulationGroup) (e : SIRState) :
    ContinuousOn (desiredSocialization P lam k e) (Icc 0 T) := by
  rcases hk : k.authority with _ | _
  · have heq : desiredSocialization P lam k e = lam k e :=
      funext fun t ↦ desiredSocialization_follower P lam hk e t
    rw [heq]
    exact hlam.continuousOn k e
  · cases e
    · have heq : desiredSocialization P lam k .S = fun _ ↦ 1 :=
        funext fun t ↦ desiredSocialization_indifferent_S P lam hk t
      rw [heq]
      exact continuousOn_const
    · have heq : desiredSocialization P lam k .I = fun _ ↦ P.xiI :=
        funext fun t ↦ desiredSocialization_indifferent_I P lam hk t
      rw [heq]
      exact continuousOn_const
    · have heq : desiredSocialization P lam k .R = fun _ ↦ 1 :=
        funext fun t ↦ desiredSocialization_indifferent_R P lam hk t
      rw [heq]
      exact continuousOn_const

theorem desiredSocialization_mem_Icc {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T : ℝ} (hlam : IsContinuousPolicy lam T)
    (k : PopulationGroup) (e : SIRState) {t : ℝ} (ht : t ∈ Icc 0 T) :
    desiredSocialization P lam k e t ∈ Icc (0 : ℝ) 1 := by
  rcases hk : k.authority with _ | _
  · rw [desiredSocialization_follower P lam hk]
    exact hlam.mem_Icc k e ht
  · cases e
    · rw [desiredSocialization_indifferent_S P lam hk]; exact ⟨zero_le_one, le_rfl⟩
    · rw [desiredSocialization_indifferent_I P lam hk]; exact hP.xiI_mem
    · rw [desiredSocialization_indifferent_R P lam hk]; exact ⟨zero_le_one, le_rfl⟩

/-- Instantaneous running cost `f^k(t, e, alpha, nu)` for a representative agent in group `k`,
state `e`, and time `t` with socialization control `alpha` and vaccination control `nu`. -/
def runningCost (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (t : ℝ) (e : SIRState) (alpha nu : ℝ) : ℝ :=
  let target := desiredSocialization P lam k e t
  match e with
  | .S => P.cLam k * (target - alpha) ^ 2 + P.cNu k * nu ^ 2
  | .I => (target - alpha) ^ 2 + P.cI k
  | .R => (target - alpha) ^ 2

lemma runningCost_def (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (t : ℝ) (e : SIRState) (alpha nu : ℝ) :
    runningCost P lam k t e alpha nu =
      let target := desiredSocialization P lam k e t
      match e with
      | .S => P.cLam k * (target - alpha) ^ 2 + P.cNu k * nu ^ 2
      | .I => (target - alpha) ^ 2 + P.cI k
      | .R => (target - alpha) ^ 2 := rfl

@[simp, grind =]
theorem runningCost_S (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (t alpha nu : ℝ) :
    runningCost P lam k t .S alpha nu =
      P.cLam k * (desiredSocialization P lam k .S t - alpha) ^ 2 + P.cNu k * nu ^ 2 := rfl

@[simp, grind =]
theorem runningCost_I (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (t alpha nu : ℝ) :
    runningCost P lam k t .I alpha nu =
      (desiredSocialization P lam k .I t - alpha) ^ 2 + P.cI k := rfl

@[simp, grind =]
theorem runningCost_R (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)
    (k : PopulationGroup) (t alpha nu : ℝ) :
    runningCost P lam k t .R alpha nu =
      (desiredSocialization P lam k .R t - alpha) ^ 2 := rfl

theorem runningCost_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)
    (t : ℝ) (e : SIRState) (alpha nu : ℝ) :
    0 ≤ runningCost P lam k t e alpha nu := by
  cases e
  · exact add_nonneg (mul_nonneg (hP.cLam_pos k).le (sq_nonneg _))
      (mul_nonneg (hP.cNu_pos k).le (sq_nonneg _))
  · exact add_nonneg (sq_nonneg _) (hP.cI_nonneg k)
  · exact sq_nonneg _

/-! ### 4. Supporting Information Section 1: Finite-N empirical proportions and uncontrolled SIR -/

/-- Empirical proportion `p_t^N(e) = (1 / N) ∑_{j=1}^N 1_e(X_t^{j,N})` across `N` individuals. -/
noncomputable def empiricalProportion (N : ℕ) (X : Fin N → SIRState) : EuclideanSpace ℝ SIRState :=
  WithLp.toLp 2 fun e ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, if X j = e then 1 else 0

lemma empiricalProportion_def (N : ℕ) (X : Fin N → SIRState) :
    empiricalProportion N X =
      WithLp.toLp 2 fun e ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, if X j = e then 1 else 0 := rfl

@[simp, grind =]
theorem empiricalProportion_apply (N : ℕ) (X : Fin N → SIRState) (e : SIRState) :
    empiricalProportion N X e = (N : ℝ)⁻¹ * ∑ j : Fin N, if X j = e then 1 else 0 := rfl

@[simp, grind =]
theorem sum_SIRState (f : SIRState → ℝ) : ∑ e : SIRState, f e = f .S + f .I + f .R := by
  have huniv : (Finset.univ : Finset SIRState) = {.S, .I, .R} := by
    ext e; cases e <;> simp
  have h1 : SIRState.S ∉ ({SIRState.I, SIRState.R} : Finset SIRState) := by simp
  have h2 : SIRState.I ∉ ({SIRState.R} : Finset SIRState) := by simp
  rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

@[simp, grind =]
theorem sum_populationGroup (f : PopulationGroup → ℝ) :
    ∑ k : PopulationGroup, f k = f .LF + f .LI + f .MF + f .MI + f .HF + f .HI := by
  have huniv : (Finset.univ : Finset PopulationGroup) =
      {.LF, .LI, .MF, .MI, .HF, .HI} := by
    ext k; cases k <;> simp
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, reduceCtorEq]
  ring

/-- When `0 < N`, the empirical proportion vector of any `N`-individual configuration lies in
the probability simplex `ODE.massSimplex SIRState 1`. -/
theorem empiricalProportion_mem_massSimplex {N : ℕ} (hN : 0 < N) (X : Fin N → SIRState) :
    empiricalProportion N X ∈ ODE.massSimplex SIRState 1 := by
  refine ⟨fun e ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num), ?_⟩
  simp only [empiricalProportion_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (j : Fin N) : (∑ e : SIRState, if X j = e then (1 : ℝ) else 0) = 1 := by
    rw [sum_SIRState]; cases X j <;> norm_num
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Transition-rate matrix of the uncontrolled SIR CTMC with base transmission rate `beta`,
recovery rate `gamma`, and infected proportion `p .I`. -/
def uncontrolledSIRGenerator (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    Matrix SIRState SIRState ℝ :=
  fun e e' ↦
    match e, e' with
    | .S, .S => -(beta * p .I)
    | .S, .I => beta * p .I
    | .S, .R => 0
    | .I, .S => 0
    | .I, .I => -gamma
    | .I, .R => gamma
    | .R, .S => 0
    | .R, .I => 0
    | .R, .R => 0

@[simp, grind =]
theorem uncontrolledSIRGenerator_S_S (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRGenerator beta gamma p .S .S = -(beta * p .I) := rfl

@[simp, grind =]
theorem uncontrolledSIRGenerator_S_I (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRGenerator beta gamma p .S .I = beta * p .I := rfl

@[simp, grind =]
theorem uncontrolledSIRGenerator_S_R (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRGenerator beta gamma p .S .R = 0 := rfl

@[simp, grind =]
theorem uncontrolledSIRGenerator_I_I (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRGenerator beta gamma p .I .I = -gamma := rfl

@[simp, grind =]
theorem uncontrolledSIRGenerator_I_R (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRGenerator beta gamma p .I .R = gamma := rfl

/-- `uncontrolledSIRGenerator beta gamma p` is a Markov generator whenever `0 ≤ beta`, `0 ≤ gamma`,
and `0 ≤ p .I`. -/
theorem isMarkovGenerator_uncontrolledSIRGenerator {beta gamma : ℝ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) {p : EuclideanSpace ℝ SIRState} (hpI : 0 ≤ p .I) :
    (uncontrolledSIRGenerator beta gamma p).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j <;> simp only [uncontrolledSIRGenerator] at hij ⊢
    · exact absurd rfl hij
    · exact mul_nonneg hbeta hpI
    · exact le_rfl
    · exact le_rfl
    · exact absurd rfl hij
    · exact hgamma
    · exact le_rfl
    · exact le_rfl
    · exact absurd rfl hij
  · rw [sum_SIRState]
    cases i <;> simp [uncontrolledSIRGenerator]

/-- Mean-field Kolmogorov forward drift `p ↦ p ᵥ* uncontrolledSIRGenerator beta gamma p`
yielding the uncontrolled SIR equations `(dp/dt)(S, I, R) = (-β I S, β I S - γ I, γ I)`. -/
noncomputable def uncontrolledSIRDrift (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    EuclideanSpace ℝ SIRState :=
  Matrix.kolmogorovDrift (uncontrolledSIRGenerator beta gamma) p

@[simp, grind =]
theorem uncontrolledSIRDrift_S (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRDrift beta gamma p .S = -(beta * p .I * p .S) := by
  simp only [uncontrolledSIRDrift, Matrix.kolmogorovDrift_apply, sum_SIRState,
    uncontrolledSIRGenerator]
  ring

@[simp, grind =]
theorem uncontrolledSIRDrift_I (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRDrift beta gamma p .I = beta * p .I * p .S - gamma * p .I := by
  simp only [uncontrolledSIRDrift, Matrix.kolmogorovDrift_apply, sum_SIRState,
    uncontrolledSIRGenerator]
  ring

@[simp, grind =]
theorem uncontrolledSIRDrift_R (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    uncontrolledSIRDrift beta gamma p .R = gamma * p .I := by
  simp only [uncontrolledSIRDrift, Matrix.kolmogorovDrift_apply, sum_SIRState,
    uncontrolledSIRGenerator]
  ring

/-- The uncontrolled SIR drift conserves total probability mass (`∑ e, drift p e = 0`). -/
theorem uncontrolledSIRDrift_sum_eq_zero (beta gamma : ℝ) (p : EuclideanSpace ℝ SIRState) :
    ∑ e : SIRState, uncontrolledSIRDrift beta gamma p e = 0 := by
  rw [sum_SIRState]
  simp only [uncontrolledSIRDrift_S, uncontrolledSIRDrift_I, uncontrolledSIRDrift_R]
  ring

/-- On the unit cube `ODE.boxCube SIRState 0 1`, the uncontrolled SIR drift points inward along
every boundary face `p e = 0`. -/
theorem uncontrolledSIRDrift_inward {beta gamma : ℝ} (hgamma : 0 ≤ gamma)
    {p : EuclideanSpace ℝ SIRState} (hp : ∀ e, p e ∈ Icc (0 : ℝ) 1) (e : SIRState)
    (hpe : p e = 0) : 0 ≤ uncontrolledSIRDrift beta gamma p e := by
  cases e
  · simp [uncontrolledSIRDrift_S, hpe]
  · simp only [uncontrolledSIRDrift_I, hpe]; norm_num
  · simp only [uncontrolledSIRDrift_R]
    exact mul_nonneg hgamma (hp .I).1

/-- The uncontrolled SIR drift is Lipschitz continuous on the unit cube `ODE.boxCube SIRState 0 1`
when `0 ≤ beta` and `0 ≤ gamma`. -/
theorem lipschitzOnWith_uncontrolledSIRDrift {beta gamma : ℝ} (hbeta : 0 ≤ beta)
    (hgamma : 0 ≤ gamma) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (uncontrolledSIRDrift beta gamma) (ODE.boxCube SIRState 0 1) := by
  let L : ℝ≥0 :=
    ⟨Real.sqrt 3 * (6 * beta + 2 * gamma + 1), mul_nonneg (Real.sqrt_nonneg _) (by linarith)⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, sum_SIRState]
  have hxS := (ODE.mem_boxCube_iff.mp hx) .S
  have hxI := (ODE.mem_boxCube_iff.mp hx) .I
  have hyS := (ODE.mem_boxCube_iff.mp hy) .S
  have hyI := (ODE.mem_boxCube_iff.mp hy) .I
  have hS : |x .S - y .S| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) .S
  have hI : |x .I - y .I| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) .I
  have hd_prod : |x .I * x .S - y .I * y .S| ≤ 2 * ‖x - y‖ := by
    rw [show x .I * x .S - y .I * y .S =
        (x .I - y .I) * x .S + y .I * (x .S - y .S) by ring]
    calc |((x .I - y .I) * x .S + y .I * (x .S - y .S))|
        ≤ |(x .I - y .I) * x .S| + |y .I * (x .S - y .S)| := abs_add_le _ _
      _ = |x .I - y .I| * |x .S| + |y .I| * |x .S - y .S| := by rw [abs_mul, abs_mul]
      _ ≤ ‖x - y‖ * 1 + 1 * ‖x - y‖ := add_le_add
          (mul_le_mul hI ((abs_of_nonneg hxS.1).le.trans hxS.2) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul ((abs_of_nonneg hyI.1).le.trans hyI.2) hS (abs_nonneg _) zero_le_one)
      _ = 2 * ‖x - y‖ := by ring
  have h1 : (uncontrolledSIRDrift beta gamma x .S - uncontrolledSIRDrift beta gamma y .S) ^ 2 ≤
      (2 * beta * ‖x - y‖) ^ 2 := by
    rw [uncontrolledSIRDrift_S, uncontrolledSIRDrift_S,
      show -(beta * x .I * x .S) - -(beta * y .I * y .S) =
        -(beta * (x .I * x .S - y .I * y .S)) by ring, ← sq_abs, abs_neg, abs_mul,
      abs_of_nonneg hbeta]
    exact pow_le_pow_left₀ (mul_nonneg hbeta (abs_nonneg _)) (by nlinarith [hd_prod]) 2
  have h2 : (uncontrolledSIRDrift beta gamma x .I - uncontrolledSIRDrift beta gamma y .I) ^ 2 ≤
      ((2 * beta + gamma) * ‖x - y‖) ^ 2 := by
    rw [uncontrolledSIRDrift_I, uncontrolledSIRDrift_I,
      show (beta * x .I * x .S - gamma * x .I) - (beta * y .I * y .S - gamma * y .I) =
        beta * (x .I * x .S - y .I * y .S) - gamma * (x .I - y .I) by ring, ← sq_abs]
    have htri : |beta * (x .I * x .S - y .I * y .S) - gamma * (x .I - y .I)| ≤
        (2 * beta + gamma) * ‖x - y‖ := by
      calc |beta * (x .I * x .S - y .I * y .S) - gamma * (x .I - y .I)|
          ≤ |beta * (x .I * x .S - y .I * y .S)| + |gamma * (x .I - y .I)| := abs_sub _ _
        _ = beta * |x .I * x .S - y .I * y .S| + gamma * |x .I - y .I| := by
            rw [abs_mul, abs_of_nonneg hbeta, abs_mul, abs_of_nonneg hgamma]
        _ ≤ beta * (2 * ‖x - y‖) + gamma * ‖x - y‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hd_prod hbeta)
              (mul_le_mul_of_nonneg_left hI hgamma)
        _ = (2 * beta + gamma) * ‖x - y‖ := by ring
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have h3 : (uncontrolledSIRDrift beta gamma x .R - uncontrolledSIRDrift beta gamma y .R) ^ 2 ≤
      (gamma * ‖x - y‖) ^ 2 := by
    rw [uncontrolledSIRDrift_R, uncontrolledSIRDrift_R, ← mul_sub, ← sq_abs, abs_mul,
      abs_of_nonneg hgamma]
    exact pow_le_pow_left₀ (mul_nonneg hgamma (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hI hgamma) 2
  have hsum :
      (uncontrolledSIRDrift beta gamma x .S - uncontrolledSIRDrift beta gamma y .S) ^ 2 +
      (uncontrolledSIRDrift beta gamma x .I - uncontrolledSIRDrift beta gamma y .I) ^ 2 +
      (uncontrolledSIRDrift beta gamma x .R - uncontrolledSIRDrift beta gamma y .R) ^ 2 ≤
      3 * ((6 * beta + 2 * gamma + 1) * ‖x - y‖) ^ 2 := by
    have h1' : (2 * beta * ‖x - y‖) ^ 2 ≤ ((6 * beta + 2 * gamma + 1) * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hbeta) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) 2
    have h2' : ((2 * beta + gamma) * ‖x - y‖) ^ 2 ≤
        ((6 * beta + 2 * gamma + 1) * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) 2
    have h3' : (gamma * ‖x - y‖) ^ 2 ≤ ((6 * beta + 2 * gamma + 1) * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hgamma (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) 2
    linarith
  have hLcoe : (L : ℝ) = Real.sqrt 3 * (6 * beta + 2 * gamma + 1) := rfl
  have hLsq : ((L : ℝ) * ‖x - y‖) ^ 2 = 3 * ((6 * beta + 2 * gamma + 1) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, hLcoe, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  exact hsum.trans_eq hLsq.symm

/-- Global existence and uniqueness of a simplex-invariant uncontrolled SIR trajectory `p` on
`[0, T]` starting at `p₀ ∈ ODE.massSimplex SIRState 1`. -/
theorem existsUnique_uncontrolledSIRSol {beta gamma T : ℝ} (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (hT : 0 ≤ T) {p₀ : EuclideanSpace ℝ SIRState} (hp₀ : p₀ ∈ ODE.massSimplex SIRState 1) :
    ∃ p : ℝ → EuclideanSpace ℝ SIRState,
      ContinuousOn p (Icc 0 T) ∧ p 0 = p₀ ∧
      (∀ t ∈ Icc 0 T, p t ∈ ODE.massSimplex SIRState 1) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt p (uncontrolledSIRDrift beta gamma (p t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt p (uncontrolledSIRDrift beta gamma (p t)) t) ∧
      ∀ q : ℝ → EuclideanSpace ℝ SIRState, ContinuousOn q (Icc 0 T) → q 0 = p₀ →
        (∀ t ∈ Ioo 0 T, q t ∈ ODE.boxCube SIRState 0 1) →
        (∀ t ∈ Ioo 0 T, HasDerivAt q (uncontrolledSIRDrift beta gamma (q t)) t) →
        EqOn q p (Icc 0 T) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_uncontrolledSIRDrift hbeta hgamma
  exact ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ uncontrolledSIRDrift beta gamma) hT
    zero_le_one hp₀ (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hL)
    (fun _ _ x _ ↦ uncontrolledSIRDrift_sum_eq_zero beta gamma x)
    (fun _ _ x hx e hxe ↦ uncontrolledSIRDrift_inward hgamma hx e hxe)

/-- Rescaled classical SIR ODE equivalence: setting `(S, I, R) = N * (p S, p I, p R)` for
population size `N ≠ 0` transforms the uncontrolled probability ODE into the deterministic
mass-action SIR system `S' = -(beta/N) I S`, `I' = (beta/N) I S - gamma I`, `R' = gamma I`. -/
theorem hasDerivAt_rescaledSIR {beta gamma N : ℝ} (hN : N ≠ 0)
    {p : ℝ → EuclideanSpace ℝ SIRState} {t : ℝ}
    (hp : HasDerivAt p (uncontrolledSIRDrift beta gamma (p t)) t) :
    let S := fun s ↦ N * p s .S
    let I := fun s ↦ N * p s .I
    let R := fun s ↦ N * p s .R
    HasDerivAt S (-(beta / N) * I t * S t) t ∧
      HasDerivAt I ((beta / N) * I t * S t - gamma * I t) t ∧
      HasDerivAt R (gamma * I t) t := by
  have hpS : HasDerivAt (fun s ↦ p s .S) (-(beta * p t .I * p t .S)) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) .S).hasFDerivAt.comp_hasDerivAt t hp
    change HasDerivAt (fun s ↦ p s .S) (uncontrolledSIRDrift beta gamma (p t) .S) t at h
    rwa [uncontrolledSIRDrift_S] at h
  have hpI : HasDerivAt (fun s ↦ p s .I) (beta * p t .I * p t .S - gamma * p t .I) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) .I).hasFDerivAt.comp_hasDerivAt t hp
    change HasDerivAt (fun s ↦ p s .I) (uncontrolledSIRDrift beta gamma (p t) .I) t at h
    rwa [uncontrolledSIRDrift_I] at h
  have hpR : HasDerivAt (fun s ↦ p s .R) (gamma * p t .I) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) .R).hasFDerivAt.comp_hasDerivAt t hp
    change HasDerivAt (fun s ↦ p s .R) (uncontrolledSIRDrift beta gamma (p t) .R) t at h
    rwa [uncontrolledSIRDrift_R] at h
  refine ⟨?_, ?_, ?_⟩
  · convert hpS.const_mul N using 1; field_simp [hN]
  · convert hpI.const_mul N using 1; field_simp [hN]
  · convert hpR.const_mul N using 1; ring

end Papers.arxiv_2512_23188

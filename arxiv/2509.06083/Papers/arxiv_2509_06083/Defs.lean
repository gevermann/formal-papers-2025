module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Piu, Giuseppe Visconti, Gabriella
   Puppo, "Second-order multilane traffic flow models: from the microscopic to the macroscopic
   scale", arXiv:2509.06083 (v2), https://arxiv.org/abs/2509.06083, DOI:
   https://doi.org/10.1051/m2an/2026055. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Microscopic and Macroscopic Multilane Traffic Primitives

Core mathematical primitives for the microscopic hybrid Bando-Follow-the-Leader (BFtL) multilane
traffic model and its second-order macroscopic counterparts from Matteo Piu, Giuseppe Visconti,
and Gabriella Puppo, *Second-order multilane traffic flow models: from the microscopic to the
macroscopic scale* (`arXiv:2509.06083v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_06083.bftlAccel`: microscopic BFtL acceleration along a lane.
* `Papers.arxiv_2509_06083.IsMicroLaneChangeIncentive`,
  `Papers.arxiv_2509_06083.IsMicroLaneChangeSafe`,
  `Papers.arxiv_2509_06083.IsMicroLaneChangeAdmissible`: microscopic lane-changing criteria.
* `Papers.arxiv_2509_06083.localDiscreteDensity`: discrete local density in front of vehicle $n$.
* `Papers.arxiv_2509_06083.piecewiseLaneReconstruction`,
  `Papers.arxiv_2509_06083.piecewiseMacroDensity`,
  `Papers.arxiv_2509_06083.piecewiseMacroVelocity`: piecewise constant reconstructions.
* `Papers.arxiv_2509_06083.arzPressure`, `Papers.arxiv_2509_06083.marzPressure`,
  `Papers.arxiv_2509_06083.modelPressure`: classical ($K = 0$) and modified ($K = l + d_s$)
  pressure laws with exact first derivatives and strict monotonicity of $\rho P'(\rho)$.
* `Papers.arxiv_2509_06083.localGenMomentum`, `Papers.arxiv_2509_06083.macroGenMomentum`:
  local and macroscopic generalized traffic momentum $y = \rho (v + P(\rho))$.
* `Papers.arxiv_2509_06083.interactingLanes`, `Papers.arxiv_2509_06083.gainInsertedPosition`,
  `Papers.arxiv_2509_06083.densityAmplification`, `Papers.arxiv_2509_06083.gainDensity`,
  `Papers.arxiv_2509_06083.lossDensity`: adjacent lane index set $T_j$, convex insertion (V4),
  target-lane amplification $G(\rho_h, \rho_k)$, and post-lane-change densities.

## Source correspondence

References below follow `arXiv:2509.06083v2` (`v14_finale.tex`):

* Microscopic multilane BFtL system (Section 2, Eq. (7)).
* Discrete local density (Section 3, Definition 1).
* Piecewise constant macroscopic density and velocity (Section 3, Definition 2).
* Post-lane-change densities and convex insertion (Section 3.1, Eq. (9)).
* Pressure law (Section 3.1, Eq. (11)).
* Local generalized momentum (Section 3.2, Definition 3).
* Adjacent lane set $T_j$ and amplification $G$ (Section 3.1 and Section 3.4, Eq. (23)).
-/

public section

namespace Papers.arxiv_2509_06083

open Finset Set

/-! ### Microscopic multilane Bando-Follow-the-Leader (BFtL) dynamics -/

/-- Microscopic Bando-Follow-the-Leader (BFtL) acceleration
$\alpha (\tilde{V}_j(\Delta x) - v) + \beta \Delta v / (\Delta x - K)^{\gamma + 1}$ for a vehicle
with velocity $v$, headway $\Delta x$, relative leader velocity $\Delta v$, optimal velocity
profile $\tilde{V}_j$, minimum spacing offset $K$, sensitivity $\alpha$, FtL weight $\beta$, and
exponent $\gamma$. -/
noncomputable def bftlAccel (α β K γ : ℝ) (Vtilde : ℝ → ℝ) (Δx v Δv : ℝ) : ℝ :=
  α * (Vtilde Δx - v) + β * (Δv / (Δx - K) ^ (γ + 1))

theorem bftlAccel_def (α β K γ : ℝ) (Vtilde : ℝ → ℝ) :
    bftlAccel α β K γ Vtilde =
      fun Δx v Δv ↦ α * (Vtilde Δx - v) + β * (Δv / (Δx - K) ^ (γ + 1)) := by
  rfl

@[simp, grind =]
theorem bftlAccel_apply (α β K γ : ℝ) (Vtilde : ℝ → ℝ) (Δx v Δv : ℝ) :
    bftlAccel α β K γ Vtilde Δx v Δv =
      α * (Vtilde Δx - v) + β * (Δv / (Δx - K) ^ (γ + 1)) := by
  rfl

/-- When the Follow-the-Leader interaction weight vanishes ($\beta = 0$, assumption V3), `bftlAccel`
reduces to the pure Bando relaxation term $\alpha (\tilde{V}_j(\Delta x) - v)$. -/
theorem bftlAccel_zero_beta (α K γ : ℝ) (Vtilde : ℝ → ℝ) (Δx v Δv : ℝ) :
    bftlAccel α 0 K γ Vtilde Δx v Δv = α * (Vtilde Δx - v) := by
  simp [bftlAccel]

/-- Microscopic incentive criterion $a_{j'}(x_n, v_n) > (1 + \eta) a_j(x_n, v_n)$ for a lane change
from lane $j$ to target lane $j'$ with threshold parameter $\eta \ge 0$. -/
def IsMicroLaneChangeIncentive (η aCurr aTarget : ℝ) : Prop :=
  (1 + η) * aCurr < aTarget

@[simp, grind =]
theorem isMicroLaneChangeIncentive_iff (η aCurr aTarget : ℝ) :
    IsMicroLaneChangeIncentive η aCurr aTarget ↔ (1 + η) * aCurr < aTarget := by
  rfl

/-- Microscopic safety criterion $\Delta x_n^{j'} > l + d_s$ and $x_n - x_{p_n^{j'}} > l + d_s$
requiring clear headways of at least vehicle length $l$ plus safety distance $d_s$ both ahead of
and behind the candidate vehicle in target lane $j'$. -/
def IsMicroLaneChangeSafe (l ds ΔxTarget gapBehindTarget : ℝ) : Prop :=
  l + ds < ΔxTarget ∧ l + ds < gapBehindTarget

@[simp, grind =]
theorem isMicroLaneChangeSafe_iff (l ds ΔxTarget gapBehindTarget : ℝ) :
    IsMicroLaneChangeSafe l ds ΔxTarget gapBehindTarget ↔
      l + ds < ΔxTarget ∧ l + ds < gapBehindTarget := by
  rfl

/-- Combined admissibility predicate for an instantaneous microscopic lane change from lane $j$ to
lane $j'$, requiring both the incentive criterion and the safety criterion. -/
def IsMicroLaneChangeAdmissible (η l ds aCurr aTarget ΔxTarget gapBehindTarget : ℝ) : Prop :=
  IsMicroLaneChangeIncentive η aCurr aTarget ∧
    IsMicroLaneChangeSafe l ds ΔxTarget gapBehindTarget

theorem isMicroLaneChangeAdmissible_def (η l ds aCurr aTarget ΔxTarget gapBehindTarget : ℝ) :
    IsMicroLaneChangeAdmissible η l ds aCurr aTarget ΔxTarget gapBehindTarget ↔
      IsMicroLaneChangeIncentive η aCurr aTarget ∧
        IsMicroLaneChangeSafe l ds ΔxTarget gapBehindTarget := by
  rfl

@[simp, grind =]
theorem isMicroLaneChangeAdmissible_iff (η l ds aCurr aTarget ΔxTarget gapBehindTarget : ℝ) :
    IsMicroLaneChangeAdmissible η l ds aCurr aTarget ΔxTarget gapBehindTarget ↔
      (1 + η) * aCurr < aTarget ∧ l + ds < ΔxTarget ∧ l + ds < gapBehindTarget := by
  rfl

/-! ### Discrete local density and piecewise constant macroscopic reconstruction -/

/-- Local discrete vehicle density $\rho_j^{(n)} = (l + d_s) / \Delta x_n^j$ in front of a vehicle
with headway $\Delta x$, vehicle length $l$, and safety distance $d_s$. -/
noncomputable def localDiscreteDensity (l ds Δx : ℝ) : ℝ :=
  (l + ds) / Δx

theorem localDiscreteDensity_def (l ds : ℝ) :
    localDiscreteDensity l ds = fun Δx ↦ (l + ds) / Δx := by
  rfl

@[simp, grind =]
theorem localDiscreteDensity_apply (l ds Δx : ℝ) :
    localDiscreteDensity l ds Δx = (l + ds) / Δx := by
  rfl

/-- Positivity of the local discrete density when vehicle length plus safety distance and headway
are strictly positive. -/
theorem localDiscreteDensity_pos {l ds Δx : ℝ} (hlds : 0 < l + ds) (hΔx : 0 < Δx) :
    0 < localDiscreteDensity l ds Δx :=
  div_pos hlds hΔx

/-- When headway is at least the minimum safe spacing $l + d_s > 0$, the normalized local discrete
density satisfies $\rho_j^{(n)} \le 1$. -/
theorem localDiscreteDensity_le_one {l ds Δx : ℝ} (hlds : 0 < l + ds) (hΔx : l + ds ≤ Δx) :
    localDiscreteDensity l ds Δx ≤ 1 := by
  rw [localDiscreteDensity_apply]
  exact (div_le_one (lt_of_lt_of_le hlds hΔx)).mpr hΔx

/-- Recovering the headway $\Delta x = (l + d_s) / \rho$ from the local discrete density. -/
theorem headway_of_localDiscreteDensity {l ds Δx : ℝ} (hlds : l + ds ≠ 0) :
    (l + ds) / localDiscreteDensity l ds Δx = Δx := by
  simp [localDiscreteDensity_apply, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlds]

/-- Piecewise constant macroscopic reconstruction over a finite set of vehicles $I$ in a lane:
at position $x$, sums the value $u_n$ over intervals $[x_n, x_{\mathrm{lead}(n)})$ containing $x$.
When the headway intervals $[x_n, x_{\mathrm{lead}(n)})$ are pairwise disjoint, at most one term is
nonzero and equals $u_n$ on $[x_n, x_{\mathrm{lead}(n)})$. -/
noncomputable def piecewiseLaneReconstruction {ι : Type*} (I : Finset ι)
    (pos leadPos val : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ I, (Ico (pos n) (leadPos n)).indicator (fun _ ↦ val n) x

@[simp]
theorem piecewiseLaneReconstruction_apply {ι : Type*} (I : Finset ι)
    (pos leadPos val : ι → ℝ) (x : ℝ) :
    piecewiseLaneReconstruction I pos leadPos val x =
      ∑ n ∈ I, (Ico (pos n) (leadPos n)).indicator (fun _ ↦ val n) x := by
  rfl

/-- Piecewise constant macroscopic vehicle density $\rho_j(x) = \rho_j^{(n)}$ on
$[x_n, x_{s_n^j})$ for $n \in I_j$. -/
noncomputable def piecewiseMacroDensity {ι : Type*} (l ds : ℝ) (I : Finset ι)
    (pos leadPos : ι → ℝ) (x : ℝ) : ℝ :=
  piecewiseLaneReconstruction I pos leadPos
    (fun n ↦ localDiscreteDensity l ds (leadPos n - pos n)) x

@[simp]
theorem piecewiseMacroDensity_apply {ι : Type*} (l ds : ℝ) (I : Finset ι)
    (pos leadPos : ι → ℝ) (x : ℝ) :
    piecewiseMacroDensity l ds I pos leadPos x =
      piecewiseLaneReconstruction I pos leadPos
        (fun n ↦ localDiscreteDensity l ds (leadPos n - pos n)) x := by
  rfl

/-- Piecewise constant macroscopic mean velocity $v_j(x) = v_n$ on $[x_n, x_{s_n^j})$ for
$n \in I_j$. -/
noncomputable def piecewiseMacroVelocity {ι : Type*} (I : Finset ι)
    (pos leadPos vel : ι → ℝ) (x : ℝ) : ℝ :=
  piecewiseLaneReconstruction I pos leadPos vel x

@[simp]
theorem piecewiseMacroVelocity_apply {ι : Type*} (I : Finset ι)
    (pos leadPos vel : ι → ℝ) (x : ℝ) :
    piecewiseMacroVelocity I pos leadPos vel x =
      piecewiseLaneReconstruction I pos leadPos vel x := by
  rfl

/-- On a pairwise-disjoint family of headway intervals $[x_n, x_{s_n^j})$, the piecewise constant
reconstruction evaluates at $x \in [x_n, x_{s_n^j})$ for $n \in I$ to the local value $u_n$. -/
theorem piecewiseLaneReconstruction_eq_of_mem {ι : Type*} {I : Finset ι}
    {pos leadPos val : ι → ℝ}
    (hdisj : (I : Set ι).PairwiseDisjoint fun m ↦ Ico (pos m) (leadPos m))
    {n : ι} (hn : n ∈ I) {x : ℝ} (hx : x ∈ Ico (pos n) (leadPos n)) :
    piecewiseLaneReconstruction I pos leadPos val x = val n := by
  rw [piecewiseLaneReconstruction_apply, Finset.sum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro m hm hmn
    have hnot : x ∉ Ico (pos m) (leadPos m) := fun hxm ↦
      Set.disjoint_left.mp (hdisj hn hm hmn.symm) hx hxm
    exact Set.indicator_of_notMem hnot _
  · intro hn'
    exact absurd hn hn'

/-- Specializing `piecewiseLaneReconstruction_eq_of_mem` to macroscopic density yields
$\rho_j(x) = \rho_j^{(n)}$ on $[x_n, x_{s_n^j})$. -/
theorem piecewiseMacroDensity_eq_of_mem {ι : Type*} {l ds : ℝ} {I : Finset ι}
    {pos leadPos : ι → ℝ}
    (hdisj : (I : Set ι).PairwiseDisjoint fun m ↦ Ico (pos m) (leadPos m))
    {n : ι} (hn : n ∈ I) {x : ℝ} (hx : x ∈ Ico (pos n) (leadPos n)) :
    piecewiseMacroDensity l ds I pos leadPos x =
      localDiscreteDensity l ds (leadPos n - pos n) :=
  piecewiseLaneReconstruction_eq_of_mem hdisj hn hx

/-- Specializing `piecewiseLaneReconstruction_eq_of_mem` to macroscopic velocity yields
$v_j(x) = v_n$ on $[x_n, x_{s_n^j})$. -/
theorem piecewiseMacroVelocity_eq_of_mem {ι : Type*} {I : Finset ι}
    {pos leadPos vel : ι → ℝ}
    (hdisj : (I : Set ι).PairwiseDisjoint fun m ↦ Ico (pos m) (leadPos m))
    {n : ι} (hn : n ∈ I) {x : ℝ} (hx : x ∈ Ico (pos n) (leadPos n)) :
    piecewiseMacroVelocity I pos leadPos vel x = vel n :=
  piecewiseLaneReconstruction_eq_of_mem hdisj hn hx

/-- Discrete mass identity: summing the interval mass $\rho_j^{(n)} \Delta x_n^j$ over all vehicles
$n \in I_j$ with nonzero headways yields $|I_j| (l + d_s)$. -/
theorem sum_localDiscreteDensity_mul_headway {ι : Type*} {l ds : ℝ} {I : Finset ι}
    {Δx : ι → ℝ} (hΔx : ∀ n ∈ I, Δx n ≠ 0) :
    ∑ n ∈ I, localDiscreteDensity l ds (Δx n) * Δx n = (I.card : ℝ) * (l + ds) := by
  have hterm : ∀ n ∈ I, localDiscreteDensity l ds (Δx n) * Δx n = l + ds := by
    intro n hn
    rw [localDiscreteDensity_apply]
    exact div_mul_cancel₀ (l + ds) (hΔx n hn)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-! ### Pressure laws and generalized momentum -/

/-- Classical Aw-Rascle-Zhang pressure law
$P(\rho) = \frac{\beta}{\gamma (l + d_s)^\gamma} \rho^\gamma$ derived from the microscopic BFtL
model with $K = 0$. -/
noncomputable def arzPressure (β l ds γ ρ : ℝ) : ℝ :=
  (β / (γ * (l + ds) ^ γ)) * ρ ^ γ

theorem arzPressure_def (β l ds γ : ℝ) :
    arzPressure β l ds γ = fun ρ ↦ (β / (γ * (l + ds) ^ γ)) * ρ ^ γ := by
  rfl

@[simp, grind =]
theorem arzPressure_apply (β l ds γ ρ : ℝ) :
    arzPressure β l ds γ ρ = (β / (γ * (l + ds) ^ γ)) * ρ ^ γ := by
  rfl

/-- Derivative $P'(\rho) = \frac{\beta}{(l + d_s)^\gamma} \rho^{\gamma - 1}$ of the classical ARZ
pressure law ($K = 0$). -/
noncomputable def arzPressureDeriv (β l ds γ ρ : ℝ) : ℝ :=
  (β / (l + ds) ^ γ) * ρ ^ (γ - 1)

theorem arzPressureDeriv_def (β l ds γ : ℝ) :
    arzPressureDeriv β l ds γ = fun ρ ↦ (β / (l + ds) ^ γ) * ρ ^ (γ - 1) := by
  rfl

@[simp, grind =]
theorem arzPressureDeriv_apply (β l ds γ ρ : ℝ) :
    arzPressureDeriv β l ds γ ρ = (β / (l + ds) ^ γ) * ρ ^ (γ - 1) := by
  rfl

/-- Modified Aw-Rascle-Zhang (MARZ) pressure law
$P(\rho) = \frac{\beta}{\gamma (l + d_s)^\gamma} (1/\rho - 1/\rho^{\max})^{-\gamma}$ derived from
the microscopic BFtL model with $K = l + d_s$. -/
noncomputable def marzPressure (β l ds γ ρmax ρ : ℝ) : ℝ :=
  (β / (γ * (l + ds) ^ γ)) * (1 / ρ - 1 / ρmax) ^ (-γ)

theorem marzPressure_def (β l ds γ ρmax : ℝ) :
    marzPressure β l ds γ ρmax =
      fun ρ ↦ (β / (γ * (l + ds) ^ γ)) * (1 / ρ - 1 / ρmax) ^ (-γ) := by
  rfl

@[simp, grind =]
theorem marzPressure_apply (β l ds γ ρmax ρ : ℝ) :
    marzPressure β l ds γ ρmax ρ =
      (β / (γ * (l + ds) ^ γ)) * (1 / ρ - 1 / ρmax) ^ (-γ) := by
  rfl

/-- Derivative
$P'(\rho) = \frac{\beta}{(l + d_s)^\gamma} \rho^{-2} (1/\rho - 1/\rho^{\max})^{-(\gamma + 1)}$
of the modified ARZ pressure law ($K = l + d_s$). -/
noncomputable def marzPressureDeriv (β l ds γ ρmax ρ : ℝ) : ℝ :=
  (β / (l + ds) ^ γ) * (1 / ρ ^ 2) * (1 / ρ - 1 / ρmax) ^ (-(γ + 1))

theorem marzPressureDeriv_def (β l ds γ ρmax : ℝ) :
    marzPressureDeriv β l ds γ ρmax =
      fun ρ ↦ (β / (l + ds) ^ γ) * (1 / ρ ^ 2) * (1 / ρ - 1 / ρmax) ^ (-(γ + 1)) := by
  rfl

@[simp, grind =]
theorem marzPressureDeriv_apply (β l ds γ ρmax ρ : ℝ) :
    marzPressureDeriv β l ds γ ρmax ρ =
      (β / (l + ds) ^ γ) * (1 / ρ ^ 2) * (1 / ρ - 1 / ρmax) ^ (-(γ + 1)) := by
  rfl

/-- Unified pressure function selecting the classical ARZ pressure when `modified = false`
($K = 0$) and the modified MARZ pressure when `modified = true` ($K = l + d_s$). -/
noncomputable def modelPressure (modified : Bool) (β l ds γ ρmax ρ : ℝ) : ℝ :=
  if modified then marzPressure β l ds γ ρmax ρ else arzPressure β l ds γ ρ

@[simp]
theorem modelPressure_false (β l ds γ ρmax ρ : ℝ) :
    modelPressure false β l ds γ ρmax ρ = arzPressure β l ds γ ρ := by
  rfl

@[simp]
theorem modelPressure_true (β l ds γ ρmax ρ : ℝ) :
    modelPressure true β l ds γ ρmax ρ = marzPressure β l ds γ ρmax ρ := by
  rfl

/-- Unified pressure derivative matching `modelPressure`. -/
noncomputable def modelPressureDeriv (modified : Bool) (β l ds γ ρmax ρ : ℝ) : ℝ :=
  if modified then marzPressureDeriv β l ds γ ρmax ρ else arzPressureDeriv β l ds γ ρ

@[simp]
theorem modelPressureDeriv_false (β l ds γ ρmax ρ : ℝ) :
    modelPressureDeriv false β l ds γ ρmax ρ = arzPressureDeriv β l ds γ ρ := by
  rfl

@[simp]
theorem modelPressureDeriv_true (β l ds γ ρmax ρ : ℝ) :
    modelPressureDeriv true β l ds γ ρmax ρ = marzPressureDeriv β l ds γ ρmax ρ := by
  rfl

/-- Exact differentiation of the classical ARZ pressure law for $\rho > 0$ and $\gamma \ne 0$. -/
theorem hasDerivAt_arzPressure {β l ds γ ρ : ℝ} (hγ : γ ≠ 0) (hρ : 0 < ρ) :
    HasDerivAt (arzPressure β l ds γ) (arzPressureDeriv β l ds γ ρ) ρ := by
  rw [arzPressure_def, arzPressureDeriv_apply]
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ γ) (γ * ρ ^ (γ - 1)) ρ := by
    simpa using (hasDerivAt_id ρ).rpow_const (Or.inl hρ.ne')
  convert hpow.const_mul (β / (γ * (l + ds) ^ γ)) using 1
  field_simp [hγ]

/-- Strict positivity of `arzPressureDeriv` for $\beta > 0$, $l + d_s > 0$, and $\rho > 0$. -/
theorem arzPressureDeriv_pos {β l ds γ ρ : ℝ} (hβ : 0 < β) (hlds : 0 < l + ds) (hρ : 0 < ρ) :
    0 < arzPressureDeriv β l ds γ ρ := by
  rw [arzPressureDeriv_apply]
  exact mul_pos (div_pos hβ (Real.rpow_pos_of_pos hlds γ)) (Real.rpow_pos_of_pos hρ (γ - 1))

/-- Exact differentiation of $\rho \mapsto \rho P'(\rho)$ for the classical ARZ pressure law, used
to establish Lax genuine nonlinearity of the first characteristic field. -/
theorem hasDerivAt_mul_arzPressureDeriv {β l ds γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r : ℝ ↦ r * arzPressureDeriv β l ds γ r)
      (γ * arzPressureDeriv β l ds γ ρ) ρ := by
  have heq : (fun r : ℝ ↦ r * arzPressureDeriv β l ds γ r) =ᶠ[nhds ρ]
      (fun r : ℝ ↦ (β / (l + ds) ^ γ) * r ^ γ) := by
    filter_upwards [lt_mem_nhds hρ] with r hr
    rw [arzPressureDeriv_apply]
    have hmul : r * r ^ (γ - 1) = r ^ γ := by
      calc r * r ^ (γ - 1)
        _ = r ^ (1 : ℝ) * r ^ (γ - 1) := by rw [Real.rpow_one]
        _ = r ^ (1 + (γ - 1)) := (Real.rpow_add hr 1 (γ - 1)).symm
        _ = r ^ γ := by ring_nf
    calc r * (β / (l + ds) ^ γ * r ^ (γ - 1))
      _ = β / (l + ds) ^ γ * (r * r ^ (γ - 1)) := by ring
      _ = β / (l + ds) ^ γ * r ^ γ := by rw [hmul]
  have hpow : HasDerivAt (fun r : ℝ ↦ (β / (l + ds) ^ γ) * r ^ γ)
      (γ * arzPressureDeriv β l ds γ ρ) ρ := by
    rw [arzPressureDeriv_apply]
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ γ) (γ * ρ ^ (γ - 1)) ρ := by
      simpa using (hasDerivAt_id ρ).rpow_const (Or.inl hρ.ne')
    convert hrpow.const_mul (β / (l + ds) ^ γ) using 1
    ring
  exact hpow.congr_of_eventuallyEq heq

/-- Exact differentiation of the modified ARZ (MARZ) pressure law on $(0, \rho^{\max})$ for
$\gamma \ne 0$. -/
theorem hasDerivAt_marzPressure {β l ds γ ρmax ρ : ℝ} (hγ : γ ≠ 0) (hρ : 0 < ρ)
    (hρmax : ρ < ρmax) :
    HasDerivAt (marzPressure β l ds γ ρmax) (marzPressureDeriv β l ds γ ρmax ρ) ρ := by
  rw [marzPressure_def, marzPressureDeriv_apply]
  have hgap : 0 < 1 / ρ - 1 / ρmax :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hρ hρmax)
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 / r - 1 / ρmax) (-(1 / ρ ^ 2)) ρ := by
    simpa [one_div] using (hasDerivAt_inv hρ.ne').sub_const (1 / ρmax)
  have hpow :
      HasDerivAt (fun r : ℝ ↦ (1 / r - 1 / ρmax) ^ (-γ))
        (-(1 / ρ ^ 2) * (-γ) * (1 / ρ - 1 / ρmax) ^ (-γ - 1)) ρ :=
    hinv.rpow_const (Or.inl hgap.ne')
  convert hpow.const_mul (β / (γ * (l + ds) ^ γ)) using 1
  have hsub : -(γ + 1) = -γ - 1 := by ring
  rw [hsub]
  field_simp [hγ]

/-- Strict positivity of `marzPressureDeriv` on $(0, \rho^{\max})$ for $\beta > 0$ and
$l + d_s > 0$. -/
theorem marzPressureDeriv_pos {β l ds γ ρmax ρ : ℝ} (hβ : 0 < β) (hlds : 0 < l + ds)
    (hρ : 0 < ρ) (hρmax : ρ < ρmax) :
    0 < marzPressureDeriv β l ds γ ρmax ρ := by
  rw [marzPressureDeriv_apply]
  have hgap : 0 < 1 / ρ - 1 / ρmax :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hρ hρmax)
  exact mul_pos
    (mul_pos (div_pos hβ (Real.rpow_pos_of_pos hlds γ)) (one_div_pos.mpr (sq_pos_of_pos hρ)))
    (Real.rpow_pos_of_pos hgap (-(γ + 1)))

/-- Exact differentiation of $\rho \mapsto \rho P'(\rho)$ for the modified ARZ (MARZ) pressure law
on $(0, \rho^{\max})$, used to establish Lax genuine nonlinearity of the first characteristic
field. -/
theorem hasDerivAt_mul_marzPressureDeriv {β l ds γ ρmax ρ : ℝ}
    (hρ : 0 < ρ) (hρmax : ρ < ρmax) :
    HasDerivAt (fun r : ℝ ↦ r * marzPressureDeriv β l ds γ ρmax r)
      ((β / (l + ds) ^ γ) * (1 / ρ ^ 2) * (1 / ρ - 1 / ρmax) ^ (-(γ + 2)) *
        (γ / ρ + 1 / ρmax)) ρ := by
  have hgap : 0 < 1 / ρ - 1 / ρmax :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hρ hρmax)
  have heq : (fun r : ℝ ↦ r * marzPressureDeriv β l ds γ ρmax r) =ᶠ[nhds ρ]
      (fun r : ℝ ↦ (β / (l + ds) ^ γ) * ((1 / r) * (1 / r - 1 / ρmax) ^ (-(γ + 1)))) := by
    filter_upwards [lt_mem_nhds hρ] with r hr
    rw [marzPressureDeriv_apply]
    field_simp [hr.ne']
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / ρ ^ 2)) ρ := by
    simpa [one_div] using hasDerivAt_inv hρ.ne'
  have hpow :
      HasDerivAt (fun r : ℝ ↦ (1 / r - 1 / ρmax) ^ (-(γ + 1)))
        (-(1 / ρ ^ 2) * (-(γ + 1)) * (1 / ρ - 1 / ρmax) ^ (-(γ + 1) - 1)) ρ :=
    (hinv.sub_const (1 / ρmax)).rpow_const (Or.inl hgap.ne')
  have hprod :
      HasDerivAt (fun r : ℝ ↦ (β / (l + ds) ^ γ) * ((1 / r) * (1 / r - 1 / ρmax) ^ (-(γ + 1))))
        ((β / (l + ds) ^ γ) * (1 / ρ ^ 2) * (1 / ρ - 1 / ρmax) ^ (-(γ + 2)) *
          (γ / ρ + 1 / ρmax)) ρ := by
    convert (hinv.mul hpow).const_mul (β / (l + ds) ^ γ) using 1
    have hsub : -(γ + 1) - 1 = -(γ + 2) := by ring
    have hsplit : (1 / ρ - 1 / ρmax) ^ (-(γ + 1)) =
        (1 / ρ - 1 / ρmax) * (1 / ρ - 1 / ρmax) ^ (-(γ + 2)) := by
      calc (1 / ρ - 1 / ρmax) ^ (-(γ + 1))
        _ = (1 / ρ - 1 / ρmax) ^ (1 + -(γ + 2)) := by ring_nf
        _ = (1 / ρ - 1 / ρmax) ^ (1 : ℝ) * (1 / ρ - 1 / ρmax) ^ (-(γ + 2)) :=
          Real.rpow_add hgap 1 (-(γ + 2))
        _ = (1 / ρ - 1 / ρmax) * (1 / ρ - 1 / ρmax) ^ (-(γ + 2)) := by rw [Real.rpow_one]
    rw [hsub, hsplit]
    ring
  exact hprod.congr_of_eventuallyEq heq

/-- Key algebraic identity connecting the continuum BFtL interaction coefficient to $\rho P'(\rho)$
for $K = 0$ (classical ARZ scaling):
$\frac{\beta}{(l + d_s)^\gamma} \frac{1}{\rho (1/\rho)^{\gamma + 1}} = \rho P'(\rho)$ for
$\rho > 0$. -/
theorem rho_mul_arzPressureDeriv_eq {β l ds γ ρ : ℝ} (hρ : 0 < ρ) :
    ρ * arzPressureDeriv β l ds γ ρ =
      (β / (l + ds) ^ γ) * (1 / ρ) * (1 / ((1 / ρ) ^ (γ + 1))) := by
  rw [arzPressureDeriv_apply]
  simp only [one_div, Real.inv_rpow hρ.le, inv_inv]
  have h1 : ρ * ρ ^ (γ - 1) = ρ ^ γ := by
    calc ρ * ρ ^ (γ - 1)
      _ = ρ ^ (1 : ℝ) * ρ ^ (γ - 1) := by rw [Real.rpow_one]
      _ = ρ ^ (1 + (γ - 1)) := (Real.rpow_add hρ 1 (γ - 1)).symm
      _ = ρ ^ γ := by ring_nf
  have h2 : ρ⁻¹ * ρ ^ (γ + 1) = ρ ^ γ := by
    calc ρ⁻¹ * ρ ^ (γ + 1)
      _ = ρ ^ (γ + 1) / ρ ^ (1 : ℝ) := by rw [Real.rpow_one, inv_mul_eq_div]
      _ = ρ ^ ((γ + 1) - 1) := (Real.rpow_sub hρ (γ + 1) 1).symm
      _ = ρ ^ γ := by ring_nf
  calc ρ * (β / (l + ds) ^ γ * ρ ^ (γ - 1))
    _ = β / (l + ds) ^ γ * (ρ * ρ ^ (γ - 1)) := by ring
    _ = β / (l + ds) ^ γ * ρ ^ γ := by rw [h1]
    _ = β / (l + ds) ^ γ * (ρ⁻¹ * ρ ^ (γ + 1)) := by rw [h2]
    _ = β / (l + ds) ^ γ * ρ⁻¹ * ρ ^ (γ + 1) := by ring

/-- Key algebraic identity connecting the continuum BFtL interaction coefficient to $\rho P'(\rho)$
for $K = l + d_s$ with $K / (l + d_s) = 1 / \rho^{\max}$:
$\frac{\beta}{(l + d_s)^\gamma} \frac{1}{\rho (1/\rho - 1/\rho^{\max})^{\gamma + 1}} =
\rho P'(\rho)$ for $0 < \rho < \rho^{\max}$. -/
theorem rho_mul_marzPressureDeriv_eq {β l ds γ ρmax ρ : ℝ} (hρ : 0 < ρ) (hρmax : ρ < ρmax) :
    ρ * marzPressureDeriv β l ds γ ρmax ρ =
      (β / (l + ds) ^ γ) * (1 / ρ) * (1 / (1 / ρ - 1 / ρmax) ^ (γ + 1)) := by
  have hgap : 0 < 1 / ρ - 1 / ρmax :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hρ hρmax)
  rw [marzPressureDeriv_apply, Real.rpow_neg hgap.le, ← one_div]
  field_simp [hρ.ne']

/-- Local generalized traffic momentum $y_j^{(n)} = \rho_j^{(n)} (v_j^{(n)} + P(\rho_j^{(n)}))$
associated with density $\rho$, velocity $v$, and pressure profile $P$. -/
def localGenMomentum (P : ℝ → ℝ) (ρ v : ℝ) : ℝ :=
  ρ * (v + P ρ)

theorem localGenMomentum_def (P : ℝ → ℝ) :
    localGenMomentum P = fun ρ v ↦ ρ * (v + P ρ) := by
  rfl

@[simp, grind =]
theorem localGenMomentum_apply (P : ℝ → ℝ) (ρ v : ℝ) :
    localGenMomentum P ρ v = ρ * (v + P ρ) := by
  rfl

/-- Macroscopic generalized traffic momentum $y_j = \rho_j (v_j + P(\rho_j))$. -/
def macroGenMomentum (P : ℝ → ℝ) (ρ v : ℝ) : ℝ :=
  ρ * (v + P ρ)

theorem macroGenMomentum_def (P : ℝ → ℝ) :
    macroGenMomentum P = fun ρ v ↦ ρ * (v + P ρ) := by
  rfl

@[simp, grind =]
theorem macroGenMomentum_apply (P : ℝ → ℝ) (ρ v : ℝ) :
    macroGenMomentum P ρ v = ρ * (v + P ρ) := by
  rfl

/-- Recovering the velocity $v = y / \rho - P(\rho)$ from nonzero density $\rho \ne 0$ and
generalized momentum $y = \rho (v + P(\rho))$. -/
theorem velocity_of_macroGenMomentum (P : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v : ℝ) :
    macroGenMomentum P ρ v / ρ - P ρ = v := by
  simp [macroGenMomentum_apply, mul_div_cancel_left₀ _ hρ]

/-! ### Adjacent lane topology, convex vehicle insertion, and post-lane-change densities -/

/-- Set $T_j$ of lanes adjacent to lane $j \in \mathrm{Fin}\, J$: $\{k \mid |k - j| = 1\}$. -/
def interactingLanes {J : ℕ} (j : Fin J) : Finset (Fin J) :=
  Finset.univ.filter fun k : Fin J ↦ (k : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (k : ℕ)

@[simp, grind =]
theorem mem_interactingLanes_iff {J : ℕ} {j k : Fin J} :
    k ∈ interactingLanes j ↔ (k : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (k : ℕ) := by
  simp [interactingLanes]

/-- Adjacency in `interactingLanes` is symmetric: $k \in T_j \iff j \in T_k$. -/
theorem mem_interactingLanes_comm {J : ℕ} {j k : Fin J} :
    k ∈ interactingLanes j ↔ j ∈ interactingLanes k := by
  simp [or_comm]

/-- No lane interacts with itself: $j \notin T_j$. -/
theorem notMem_interactingLanes_self {J : ℕ} (j : Fin J) :
    j ∉ interactingLanes j := by
  rw [mem_interactingLanes_iff]
  omega

/-- On a single-lane road ($J = 1$), the set of interacting lanes is empty. -/
@[simp]
theorem interactingLanes_fin_one (j : Fin 1) :
    interactingLanes j = ∅ := by
  ext k
  fin_cases j
  fin_cases k
  simp [interactingLanes]

/-- Every lane has at most two adjacent lanes: $|T_j| \le 2$. -/
theorem card_interactingLanes_le_two {J : ℕ} (j : Fin J) :
    (interactingLanes j).card ≤ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact Fin.elim0 j
  · let kR : Fin J := ⟨(j : ℕ) - 1, by omega⟩
    let kL : Fin J := ⟨min ((j : ℕ) + 1) (J - 1), by omega⟩
    have hsub : interactingLanes j ⊆ {kR, kL} := by
      intro k hk
      rw [mem_interactingLanes_iff] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, kR, kL]
      omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Convex insertion position (assumption V4) of vehicle $n$ entering lane $j$ between follower
$x_p$ and leader $x_s$ with vehicle length plus safety margin $l + d_s$ and weight $\lambda$:
$x_n(t^+) = \lambda (x_s - l - d_s) + (1 - \lambda) (x_p + l + d_s)$. -/
def gainInsertedPosition (l ds lam xp xs : ℝ) : ℝ :=
  lam * (xs - l - ds) + (1 - lam) * (xp + l + ds)

@[simp, grind =]
theorem gainInsertedPosition_apply (l ds lam xp xs : ℝ) :
    gainInsertedPosition l ds lam xp xs = lam * (xs - l - ds) + (1 - lam) * (xp + l + ds) := by
  rfl

/-- Under assumption (V4) with $\lambda \in [0, 1]$ and pre-jump gap $x_s - x_p \ge 2(l + d_s)$,
the inserted position maintains safe spacing $\ge l + d_s$ both ahead of $x_p$ and behind $x_s$. -/
theorem gainInsertedPosition_margins {l ds lam xp xs : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hgap : 2 * (l + ds) ≤ xs - xp) :
    l + ds ≤ gainInsertedPosition l ds lam xp xs - xp ∧
      l + ds ≤ xs - gainInsertedPosition l ds lam xp xs := by
  rw [gainInsertedPosition_apply]
  constructor <;> nlinarith

/-- Density-dependent convex interpolation weight $\lambda(\rho) = 1 - \rho / \rho^{\max}$. -/
noncomputable def insertionWeight (ρmax ρ : ℝ) : ℝ :=
  1 - ρ / ρmax

@[simp, grind =]
theorem insertionWeight_apply (ρmax ρ : ℝ) :
    insertionWeight ρmax ρ = 1 - ρ / ρmax := by
  rfl

/-- Target-lane density amplification factor
$G(\rho_h, \rho_k) = (\lambda(\rho_h) + (1 - 2 \lambda(\rho_h)) \rho_k)^{-1} - 1$ for a lane change
from lane $h$ (density $\rho_h$) into lane $k$ (density $\rho_k$). -/
noncomputable def densityAmplification (lam : ℝ → ℝ) (ρh ρk : ℝ) : ℝ :=
  (lam ρh + (1 - 2 * lam ρh) * ρk)⁻¹ - 1

theorem densityAmplification_def (lam : ℝ → ℝ) :
    densityAmplification lam = fun ρh ρk ↦ (lam ρh + (1 - 2 * lam ρh) * ρk)⁻¹ - 1 := by
  rfl

@[simp, grind =]
theorem densityAmplification_apply (lam : ℝ → ℝ) (ρh ρk : ℝ) :
    densityAmplification lam ρh ρk = (lam ρh + (1 - 2 * lam ρh) * ρk)⁻¹ - 1 := by
  rfl

/-- Post-lane-change density $\rho_j^G = \rho_j + G(\rho_{j'}, \rho_j) \rho_j$ in lane $j$ in the
gain scenario (a vehicle enters lane $j$ from lane $j'$). -/
def gainDensity (A : ℝ → ℝ → ℝ) (ρj ρj' : ℝ) : ℝ :=
  ρj + A ρj' ρj * ρj

@[simp, grind =]
theorem gainDensity_apply (A : ℝ → ℝ → ℝ) (ρj ρj' : ℝ) :
    gainDensity A ρj ρj' = ρj + A ρj' ρj * ρj := by
  rfl

/-- Post-lane-change density $\rho_j^L = \rho_j - G(\rho_j, \rho_{j'}) \rho_{j'}$ in lane $j$ in
the loss scenario (a vehicle leaves lane $j$ for lane $j'$). -/
def lossDensity (A : ℝ → ℝ → ℝ) (ρj ρj' : ℝ) : ℝ :=
  ρj - A ρj ρj' * ρj'

@[simp, grind =]
theorem lossDensity_apply (A : ℝ → ℝ → ℝ) (ρj ρj' : ℝ) :
    lossDensity A ρj ρj' = ρj - A ρj ρj' * ρj' := by
  rfl

/-- Exact pairwise mass conservation of the post-lane-change densities (Section 3.1, Eq. (9)):
when a vehicle moves from lane $h$ to lane $k$, the loss in lane $h$ equals the gain in lane $k$. -/
theorem gainDensity_add_lossDensity (A : ℝ → ℝ → ℝ) (ρh ρk : ℝ) :
    lossDensity A ρh ρk + gainDensity A ρk ρh = ρh + ρk := by
  rw [lossDensity_apply, gainDensity_apply]
  ring

/-- Exact microscopic-to-macroscopic derivation of the gain-scenario post-lane-change density
(Section 3.1, Eq. (9)): when vehicle $n$ enters lane $j$ at convex position
$x_n(t^+) = \lambda (x_s - (l + d_s)) + (1 - \lambda)(x_p + (l + d_s))$ with pre-jump density
$\rho_j = (l + d_s) / (x_s - x_p)$, the new local density $(l + d_s) / (x_n(t^+) - x_p)$ in front
of vehicle $p_n^j$ equals $\rho_j + G(\rho_{j'}, \rho_j) \rho_j$. -/
theorem localDiscreteDensity_gainInsertedPosition {l ds : ℝ} {lam : ℝ → ℝ} {ρj' xp xs : ℝ}
    (hlds : l + ds ≠ 0) (hgap : xs - xp ≠ 0) :
    localDiscreteDensity l ds (gainInsertedPosition l ds (lam ρj') xp xs - xp) =
      gainDensity (densityAmplification lam) (localDiscreteDensity l ds (xs - xp)) ρj' := by
  set ρj := localDiscreteDensity l ds (xs - xp)
  have hxs : xs - xp = (l + ds) / ρj := (headway_of_localDiscreteDensity hlds).symm
  have hρj : ρj ≠ 0 := div_ne_zero hlds hgap
  have hdiff :
      gainInsertedPosition l ds (lam ρj') xp xs - xp =
        (l + ds) / ρj * (lam ρj' + (1 - 2 * lam ρj') * ρj) := by
    rw [gainInsertedPosition_apply]
    have hlin :
        lam ρj' * (xs - l - ds) + (1 - lam ρj') * (xp + l + ds) - xp =
          lam ρj' * (xs - xp) + (1 - 2 * lam ρj') * (l + ds) := by
      ring
    rw [hlin, hxs]
    field_simp [hρj]
  rw [hdiff, localDiscreteDensity_apply, gainDensity_apply, densityAmplification_apply,
    div_mul_eq_div_div, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlds, div_eq_mul_inv]
  ring

/-- Positivity of the denominator $\lambda + (1 - 2 \lambda) \rho_k$ in `densityAmplification` on
the safe target-lane regime $0 \le \rho_k < 1/2$ and $\lambda \ge 0$ when $\lambda > 0$ or
$\rho_k > 0$. -/
theorem amplification_denom_pos {lam_h ρk : ℝ} (hlam0 : 0 ≤ lam_h) (hρ0 : 0 ≤ ρk)
    (hρhalf : ρk < 1 / 2) (hpos : 0 < lam_h ∨ 0 < ρk) :
    0 < lam_h + (1 - 2 * lam_h) * ρk := by
  have hrewrite : lam_h + (1 - 2 * lam_h) * ρk = lam_h * (1 - 2 * ρk) + ρk := by ring
  rw [hrewrite]
  have hsub : 0 < 1 - 2 * ρk := by linarith
  rcases hpos with hlam | hρ
  · exact add_pos_of_pos_of_nonneg (mul_pos hlam hsub) hρ0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hlam0 hsub.le) hρ

/-- Nonnegativity of `densityAmplification` on $0 \le \rho_k < 1/2$ when
$\lambda(\rho_h) \in [0, 1]$ and the denominator is positive. -/
theorem densityAmplification_nonneg {lam : ℝ → ℝ} {ρh ρk : ℝ}
    (hlam0 : 0 ≤ lam ρh) (hlam1 : lam ρh ≤ 1) (hρ0 : 0 ≤ ρk) (hρhalf : ρk < 1 / 2)
    (hpos : 0 < lam ρh ∨ 0 < ρk) :
    0 ≤ densityAmplification lam ρh ρk := by
  rw [densityAmplification_apply, sub_nonneg, one_le_inv₀
    (amplification_denom_pos hlam0 hρ0 hρhalf hpos)]
  nlinarith

end Papers.arxiv_2509_06083

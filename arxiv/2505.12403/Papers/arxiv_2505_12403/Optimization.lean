module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilis K. Papanikolaou, Gui Zhou, Brikena
   Kaziu, Ata Khalili, Panagiotis D. Diamantoulakis, George K. Karagiannidis, Robert Schober,
   "Resolving the Double Near-Far Problem via Wireless Powered Pinching-Antenna Networks",
   arXiv:2505.12403 (v1), https://arxiv.org/abs/2505.12403v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12403.SystemModel

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Rate Maximization and WPPAN Resource Allocation Protocols

Formalization of Section IV (Problems `\label{opt TS}` and `\label{opt TS3}`, Eq. (10)
`\label{eq:optimaluplink}`, Search-based WPPAN, Greedy WPPAN, Naive WPPAN, and Algorithm 1
`\label{alg:WPPAN}`) and the mathematical mechanisms of pinching beamforming and double near-far
mitigation from Section V of `arXiv:2505.12403v1`:

1. **Max-min rate optimization (`\label{opt TS}`, Eq. (8)) and epigraph reformulation
   (`\label{opt TS3}`, Eq. (9))**:
   - Time allocation feasibility `IsFeasibleTimeAlloc` (Constraints $\mathrm{C}_1$ and
     $\mathrm{C}_2$) and bridge to the two-phase frame split `IsValidFrameSplit`.
   - Minimum user data rate objective `minUserRate` ($\min_{m \in \mathcal{M}} R_m$).
   - Epigraph / hypograph constraint bundle `IsEpigraphFeasible` (Constraints $\mathrm{C}_1$,
     $\mathrm{C}_2$, and $\mathrm{C}_3$) and exact equivalence theorems
     `isEpigraphFeasible_iff_le_minUserRate`, `isEpigraphFeasible_minUserRate`, and
     `optTS_optimal_iff_optTS3_optimal`.
2. **Search-based WPPAN and optimal uplink antenna activation (`\label{eq:optimaluplink}`,
   Eq. (10))**:
   - User-wise decoupling and monotonicity of $R_m$ in the squared uplink effective channel gain
     $\|g_m^u(\mathbf{b}_m^u)\|^2$ (`userDataRate_mono_uplink_gain`,
     `userDataRate_strictMono_uplink_gain`).
   - Optimal uplink activation predicate `IsOptimalUplinkActivation`, existence theorem
     `exists_optimalUplinkActivation`, and canonical selector `optimalUplinkActivation` +
     `optimalUplinkActivation_spec`.
   - Full power-set downlink indexing `NonemptyAntennaSubset` and `searchDownlinkActivation`,
     together with `search_dominates_arbitrary_schedule` proving that Search-based WPPAN with
     ${\mathbf{b}_m^u}^*$ dominates every valid choice of downlink activation family, uplink
     activation vectors, and feasible time allocation.
3. **Greedy WPPAN, Naive WPPAN, and Algorithm 1**:
   - Greedy WPPAN (`greedyActivation` with $\mathcal{Q} = \mathcal{M}$ and
     $\mathbf{b}_m^d = \mathbf{b}_m^u = {\mathbf{b}_m^u}^*$) and embedding into Search-based WPPAN
     (`greedy_embed_into_search`).
   - Naive WPPAN one-hot activation (`IsOptimalOneHotActivation`, `exists_optimalOneHotActivation`,
     `optimalOneHotActivation`, `naiveActivation`), lossless equivalence with maximizing
     $\|\mathbf{h}_{m,1}^\mathrm{T} \mathbf{b}\|$
     (`norm_sq_effectiveChannelGain_oneHot_of_unit_waveguide`), uplink channel gain bound
     `norm_sq_optimalOneHotActivation_le_optimalUplinkActivation`, and embedding into Search-based
     WPPAN (`naive_embed_into_search`).
4. **Pinching beamforming array gain and double near-far resolution**:
   - Coherent multi-antenna pinching beamforming gain `pinching_beamforming_array_gain`: activating
     $K \ge 2$ phase-aligned pinching antennas with equal nonzero channel coefficient $h_0$ yields
     $\|g(\mathbf{b})\|^2 = K \|h_0\|^2 > \|h_0\|^2$, strictly outperforming one-hot selection.
   - Double near-far mitigation theorem `double_near_far_resolution_rate`: placing a pinching
     antenna closer in $x$-coordinate to a user strictly reduces 3D propagation distance and, in a
     lossless waveguide, strictly increases both downlink harvested power $\Phi_{\mathrm{EH}}$ and
     uplink data rate $R_m$.

## Main declarations

- `Papers.arxiv_2505_12403.IsFeasibleTimeAlloc`
- `Papers.arxiv_2505_12403.minUserRate`
- `Papers.arxiv_2505_12403.IsEpigraphFeasible`
- `Papers.arxiv_2505_12403.isEpigraphFeasible_iff_le_minUserRate`
- `Papers.arxiv_2505_12403.optTS_optimal_iff_optTS3_optimal`
- `Papers.arxiv_2505_12403.userDataRate_mono_uplink_gain`
- `Papers.arxiv_2505_12403.userDataRate_strictMono_uplink_gain`
- `Papers.arxiv_2505_12403.IsOptimalUplinkActivation`
- `Papers.arxiv_2505_12403.exists_optimalUplinkActivation`
- `Papers.arxiv_2505_12403.optimalUplinkActivation`
- `Papers.arxiv_2505_12403.optimalUplinkActivation_spec`
- `Papers.arxiv_2505_12403.NonemptyAntennaSubset`
- `Papers.arxiv_2505_12403.searchDownlinkActivation`
- `Papers.arxiv_2505_12403.pushforwardToSearch`
- `Papers.arxiv_2505_12403.search_dominates_arbitrary_schedule`
- `Papers.arxiv_2505_12403.greedyActivation`
- `Papers.arxiv_2505_12403.greedy_embed_into_search`
- `Papers.arxiv_2505_12403.IsOptimalOneHotActivation`
- `Papers.arxiv_2505_12403.optimalOneHotActivation`
- `Papers.arxiv_2505_12403.optimalOneHotActivation_spec`
- `Papers.arxiv_2505_12403.norm_sq_effectiveChannelGain_oneHot_of_unit_waveguide`
- `Papers.arxiv_2505_12403.norm_sq_optimalOneHotActivation_le_optimalUplinkActivation`
- `Papers.arxiv_2505_12403.naiveActivation`
- `Papers.arxiv_2505_12403.naive_embed_into_search`
- `Papers.arxiv_2505_12403.pinching_beamforming_array_gain`
- `Papers.arxiv_2505_12403.pinching_beamforming_strict_gain_over_oneHot`
- `Papers.arxiv_2505_12403.norm_devicePos_sub_pinchingAntennaPos_strict_lt_of_closer`
- `Papers.arxiv_2505_12403.double_near_far_resolution_rate`

## Source correspondence

- `arxiv.tex`, Section IV (`\label{opt TS}`,
  lines 181–205): `IsFeasibleTimeAlloc`, `minUserRate`, `IsEpigraphFeasible`,
  `isEpigraphFeasible_iff_le_minUserRate`, `optTS_optimal_iff_optTS3_optimal`.
- `arxiv.tex`, Section IV-A (`\label{eq:optimaluplink}`,
  lines 209–218): `userDataRate_mono_uplink_gain`, `IsOptimalUplinkActivation`,
  `optimalUplinkActivation`, `NonemptyAntennaSubset`, `searchDownlinkActivation`,
  `pushforwardToSearch`, `search_dominates_arbitrary_schedule`.
- `arxiv.tex`, Section IV-B (lines 228–230): `greedyActivation`,
  `greedy_embed_into_search`.
- `arxiv.tex`, Section IV-C & Algorithm 1 (`\label{alg:WPPAN}`,
  lines 231–262): `IsOptimalOneHotActivation`, `optimalOneHotActivation`,
  `norm_sq_effectiveChannelGain_oneHot_of_unit_waveguide`,
  `norm_sq_optimalOneHotActivation_le_optimalUplinkActivation`, `naiveActivation`,
  `naive_embed_into_search`.
- `arxiv.tex`, Section V (lines 265–299):
  `pinching_beamforming_array_gain`, `pinching_beamforming_strict_gain_over_oneHot`,
  `norm_devicePos_sub_pinchingAntennaPos_strict_lt_of_closer`, `double_near_far_resolution_rate`.

## Formalization Notes

None in Section IV–V statements.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2505_12403

/-! ### 1. Max-Min Rate Problem (8) and Epigraph Reformulation (9) -/

section ProblemFormulation

/-- Feasibility of downlink timeslot durations
$\boldsymbol{\tau}_d = \{\tau_q^d\}_{q \in \mathcal{Q}}$ and uplink TDMA timeslot durations
$\boldsymbol{\tau}_u = \{\tau_m^u\}_{m \in \mathcal{M}}$ under Constraints $\mathrm{C}_1$ and
$\mathrm{C}_2$ of Problem `\label{opt TS}` (Eq. (8)):
$$\sum_{q \in \mathcal{Q}} \tau_q^d + \sum_{m=1}^M \tau_m^u \le T, \qquad
\tau_q^d \ge 0,\quad \tau_m^u \ge 0.$$ -/
def IsFeasibleTimeAlloc {M : ℕ} {Q : Type*} [Fintype Q]
    (T : ℝ) (tauD : Q → ℝ) (tauU : Fin M → ℝ) : Prop :=
  (∑ q : Q, tauD q) + (∑ m : Fin M, tauU m) ≤ T ∧
    (∀ q : Q, 0 ≤ tauD q) ∧ (∀ m : Fin M, 0 ≤ tauU m)

/-- Unfolding identity for `IsFeasibleTimeAlloc`. -/
lemma isFeasibleTimeAlloc_def {M : ℕ} {Q : Type*} [Fintype Q]
    (T : ℝ) (tauD : Q → ℝ) (tauU : Fin M → ℝ) :
    IsFeasibleTimeAlloc T tauD tauU =
      ((∑ q : Q, tauD q) + (∑ m : Fin M, tauU m) ≤ T ∧
        (∀ q : Q, 0 ≤ tauD q) ∧ (∀ m : Fin M, 0 ≤ tauU m)) := rfl

@[simp, grind =]
lemma isFeasibleTimeAlloc_iff {M : ℕ} {Q : Type*} [Fintype Q]
    (T : ℝ) (tauD : Q → ℝ) (tauU : Fin M → ℝ) :
    IsFeasibleTimeAlloc T tauD tauU ↔
      (∑ q : Q, tauD q) + (∑ m : Fin M, tauU m) ≤ T ∧
        (∀ q : Q, 0 ≤ tauD q) ∧ (∀ m : Fin M, 0 ≤ tauU m) := Iff.rfl

/-- Every feasible time allocation $(\boldsymbol{\tau}_d, \boldsymbol{\tau}_u)$ induces a valid
two-phase frame split $\tau_0 = \sum_{q \in \mathcal{Q}} \tau_q^d \in [0, T]$ with
$\sum_{m=1}^M \tau_m^u \le T - \tau_0$ (`arxiv.tex:149-150`). -/
theorem IsFeasibleTimeAlloc.isValidFrameSplit {M : ℕ} {Q : Type*} [Fintype Q]
    {T : ℝ} {tauD : Q → ℝ} {tauU : Fin M → ℝ} (h : IsFeasibleTimeAlloc T tauD tauU) :
    IsValidFrameSplit T (∑ q : Q, tauD q) ∧
      (∑ m : Fin M, tauU m) ≤ T - (∑ q : Q, tauD q) := by
  have hD : 0 ≤ ∑ q : Q, tauD q := Finset.sum_nonneg (fun q _ ↦ h.2.1 q)
  have hU : 0 ≤ ∑ m : Fin M, tauU m := Finset.sum_nonneg (fun m _ ↦ h.2.2 m)
  refine ⟨⟨hD, by linarith [h.1]⟩, by linarith [h.1]⟩

/-- The zero time allocation $\boldsymbol{\tau}_d = 0$, $\boldsymbol{\tau}_u = 0$ is feasible
whenever $T \ge 0$. -/
theorem isFeasibleTimeAlloc_zero {M : ℕ} {Q : Type*} [Fintype Q] {T : ℝ} (hT : 0 ≤ T) :
    IsFeasibleTimeAlloc T (fun _ : Q ↦ (0 : ℝ)) (fun _ : Fin M ↦ (0 : ℝ)) := by
  refine ⟨?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  simp [hT]

/-- Minimum achievable user data rate $\min_{m \in \mathcal{M}} R_m$, the objective function of
Problem `\label{opt TS}` (Eq. (8)). -/
noncomputable def minUserRate {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun m : Fin M ↦ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m))

/-- Unfolding identity for `minUserRate`. -/
lemma minUserRate_def {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) :
    minUserRate p P0 rho h1 h2 bD bU tauD tauU =
      Finset.univ.inf' Finset.univ_nonempty
        (fun m : Fin M ↦ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m)) := rfl

/-- The minimum user data rate is bounded above by every individual user's data rate $R_m$. -/
theorem minUserRate_le {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) (m : Fin M) :
    minUserRate p P0 rho h1 h2 bD bU tauD tauU ≤
      userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m) :=
  Finset.inf'_le _ (Finset.mem_univ m)

/-- Universal property of `minUserRate`: $v \le \min_{m \in \mathcal{M}} R_m$ if and only if
$v \le R_m$ for all $m \in \mathcal{M}$. -/
@[simp, grind =]
theorem le_minUserRate_iff {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) (v : ℝ) :
    v ≤ minUserRate p P0 rho h1 h2 bD bU tauD tauU ↔
      ∀ m : Fin M, v ≤ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m) := by
  rw [minUserRate_def, Finset.le_inf'_iff]
  simp

/-- There exists a worst-case user $m \in \mathcal{M}$ attaining `minUserRate`. -/
theorem exists_user_eq_minUserRate {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) :
    ∃ m : Fin M,
      minUserRate p P0 rho h1 h2 bD bU tauD tauU =
        userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m) := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun m : Fin M ↦ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m)) with ⟨m, _, hm⟩
  exact ⟨m, hm⟩

/-- Feasibility of $(\mathbf{b}^d, \mathbf{b}^u, \boldsymbol{\tau}_d, \boldsymbol{\tau}_u, v)$ in
the epigraph / hypograph Problem `\label{opt TS3}` (Eq. (9)), combining Constraints $\mathrm{C}_1$,
$\mathrm{C}_2$, and $\mathrm{C}_3$ ($v \le R_m$ for all $m \in \mathcal{M}$). -/
def IsEpigraphFeasible {N M : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) (v : ℝ) : Prop :=
  IsFeasibleTimeAlloc T tauD tauU ∧
    ∀ m : Fin M, v ≤ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m)

/-- Unfolding identity for `IsEpigraphFeasible`. -/
lemma isEpigraphFeasible_def {N M : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) (v : ℝ) :
    IsEpigraphFeasible p P0 rho T h1 h2 bD bU tauD tauU v =
      (IsFeasibleTimeAlloc T tauD tauU ∧
        ∀ m : Fin M, v ≤ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m)) := rfl

@[simp, grind =]
lemma isEpigraphFeasible_iff {N M : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) (v : ℝ) :
    IsEpigraphFeasible p P0 rho T h1 h2 bD bU tauD tauU v ↔
      IsFeasibleTimeAlloc T tauD tauU ∧
        ∀ m : Fin M, v ≤ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m) := Iff.rfl

/-- Exact equivalence between epigraph feasibility in Problem (9) and time
allocation feasibility with $v \le \min_{m \in \mathcal{M}} R_m$ in Problem (8). -/
theorem isEpigraphFeasible_iff_le_minUserRate {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    (tauD : Q → ℝ) (tauU : Fin M → ℝ) (v : ℝ) :
    IsEpigraphFeasible p P0 rho T h1 h2 bD bU tauD tauU v ↔
      IsFeasibleTimeAlloc T tauD tauU ∧
        v ≤ minUserRate p P0 rho h1 h2 bD bU tauD tauU := by
  rw [isEpigraphFeasible_iff, le_minUserRate_iff]

/-- Every feasible time allocation $(\boldsymbol{\tau}_d, \boldsymbol{\tau}_u)$ is epigraph-feasible
with $v = \min_{m \in \mathcal{M}} R_m$. -/
theorem isEpigraphFeasible_minUserRate {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ)
    {tauD : Q → ℝ} {tauU : Fin M → ℝ} (htau : IsFeasibleTimeAlloc T tauD tauU) :
    IsEpigraphFeasible p P0 rho T h1 h2 bD bU tauD tauU
      (minUserRate p P0 rho h1 h2 bD bU tauD tauU) := by
  rw [isEpigraphFeasible_iff_le_minUserRate]
  exact ⟨htau, le_rfl⟩

/-- Exact equivalence of global optimality between the max-min Problem (8) and
its hypograph reformulation Problem (9). -/
theorem optTS_optimal_iff_optTS3_optimal {N M : ℕ} [NeZero M] {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bDStar : Q → Fin N → ℝ) (bUStar : Fin M → Fin N → ℝ)
    (tauDStar : Q → ℝ) (tauUStar : Fin M → ℝ) :
    (IsFeasibleTimeAlloc T tauDStar tauUStar ∧
      ∀ (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ) (tauD : Q → ℝ) (tauU : Fin M → ℝ),
        IsFeasibleTimeAlloc T tauD tauU →
        minUserRate p P0 rho h1 h2 bD bU tauD tauU ≤
          minUserRate p P0 rho h1 h2 bDStar bUStar tauDStar tauUStar) ↔
    (IsEpigraphFeasible p P0 rho T h1 h2 bDStar bUStar tauDStar tauUStar
        (minUserRate p P0 rho h1 h2 bDStar bUStar tauDStar tauUStar) ∧
      ∀ (bD : Q → Fin N → ℝ) (bU : Fin M → Fin N → ℝ) (tauD : Q → ℝ) (tauU : Fin M → ℝ)
        (v : ℝ),
        IsEpigraphFeasible p P0 rho T h1 h2 bD bU tauD tauU v →
        v ≤ minUserRate p P0 rho h1 h2 bDStar bUStar tauDStar tauUStar) := by
  constructor
  · rintro ⟨hfeas, hmax⟩
    refine ⟨isEpigraphFeasible_minUserRate p P0 rho T h1 h2 bDStar bUStar hfeas, ?_⟩
    intro bD bU tauD tauU v hv
    rw [isEpigraphFeasible_iff_le_minUserRate] at hv
    exact hv.2.trans (hmax bD bU tauD tauU hv.1)
  · rintro ⟨hepi, hmax⟩
    rw [isEpigraphFeasible_iff_le_minUserRate] at hepi
    refine ⟨hepi.1, ?_⟩
    intro bD bU tauD tauU hfeas
    exact hmax bD bU tauD tauU (minUserRate p P0 rho h1 h2 bD bU tauD tauU)
      (isEpigraphFeasible_minUserRate p P0 rho T h1 h2 bD bU hfeas)

end ProblemFormulation

/-! ### 2. Search-Based WPPAN and Optimal Uplink Antenna Activation -/

section SearchBasedWPPAN

/-- Monotonicity of user $m$'s data rate $R_m$ with respect to the squared uplink effective channel
gain $\|g_m^u(\mathbf{b}_m^u)\|^2$ (`arxiv.tex:211-213`). -/
theorem userDataRate_mono_uplink_gain {N : ℕ} {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho)
    (h1 h2 : Fin N → ℂ) (bD : Q → Fin N → ℝ)
    {tauD : Q → ℝ} (htauD : ∀ q : Q, 0 ≤ tauD q)
    {tauU : ℝ} (htauU : 0 ≤ tauU)
    {bU₁ bU₂ : Fin N → ℝ}
    (hg : ‖effectiveChannelGain h1 h2 bU₁‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bU₂‖ ^ 2) :
    userDataRate p P0 rho h1 h2 bD bU₁ tauD tauU ≤
      userDataRate p P0 rho h1 h2 bD bU₂ tauD tauU := by
  rcases eq_or_lt_of_le htauU with rfl | htauU_pos
  · simp
  · rw [userDataRate_def, userDataRate_def]
    apply mul_le_mul_of_nonneg_left _ htauU
    have hE : 0 ≤ totalHarvestedEnergy p P0 h1 h2 bD tauD :=
      totalHarvestedEnergy_nonneg hpMax ha hP0 h1 h2 bD htauD
    have hsnr1_nonneg :
        0 ≤ ((rho * ‖effectiveChannelGain h1 h2 bU₁‖ ^ 2) / tauU) *
          totalHarvestedEnergy p P0 h1 h2 bD tauD := by positivity
    have hsnr_le :
        ((rho * ‖effectiveChannelGain h1 h2 bU₁‖ ^ 2) / tauU) *
          totalHarvestedEnergy p P0 h1 h2 bD tauD ≤
        ((rho * ‖effectiveChannelGain h1 h2 bU₂‖ ^ 2) / tauU) *
          totalHarvestedEnergy p P0 h1 h2 bD tauD := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg hrho) htauU
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Strict monotonicity of user $m$'s data rate $R_m$ with respect to $\|g_m^u(\mathbf{b}_m^u)\|^2$
when $\rho > 0$, total harvested energy $E_m > 0$, and uplink duration $\tau_m^u > 0$. -/
theorem userDataRate_strictMono_uplink_gain {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (h1 h2 : Fin N → ℂ) (bD : Q → Fin N → ℝ)
    {tauD : Q → ℝ} (hE : 0 < totalHarvestedEnergy p P0 h1 h2 bD tauD)
    {tauU : ℝ} (htauU : 0 < tauU)
    {bU₁ bU₂ : Fin N → ℝ}
    (hg : ‖effectiveChannelGain h1 h2 bU₁‖ ^ 2 < ‖effectiveChannelGain h1 h2 bU₂‖ ^ 2) :
    userDataRate p P0 rho h1 h2 bD bU₁ tauD tauU <
      userDataRate p P0 rho h1 h2 bD bU₂ tauD tauU := by
  rw [userDataRate_def, userDataRate_def]
  apply mul_lt_mul_of_pos_left _ htauU
  have hsnr1_nonneg :
      0 ≤ ((rho * ‖effectiveChannelGain h1 h2 bU₁‖ ^ 2) / tauU) *
        totalHarvestedEnergy p P0 h1 h2 bD tauD := by positivity
  have hsnr_lt :
      ((rho * ‖effectiveChannelGain h1 h2 bU₁‖ ^ 2) / tauU) *
        totalHarvestedEnergy p P0 h1 h2 bD tauD <
      ((rho * ‖effectiveChannelGain h1 h2 bU₂‖ ^ 2) / tauU) *
        totalHarvestedEnergy p P0 h1 h2 bD tauD := by
    apply mul_lt_mul_of_pos_right _ hE
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hg hrho) htauU
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)

/-- Predicate stating that ${\mathbf{b}_m^u}^* \in \{0, 1\}^N \setminus \{\mathbf{0}\}$ is an
optimal uplink antenna activation vector maximizing $\|g_m^u(\mathbf{b}_m^u)\|^2$
(`\label{eq:optimaluplink}`, Eq. (10)). -/
def IsOptimalUplinkActivation {N : ℕ} (h1 h2 : Fin N → ℂ) (bStar : Fin N → ℝ) : Prop :=
  IsActiveBinaryVector bStar ∧
    ∀ b : Fin N → ℝ, IsActiveBinaryVector b →
      ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bStar‖ ^ 2

/-- Unfolding identity for `IsOptimalUplinkActivation`. -/
lemma isOptimalUplinkActivation_def {N : ℕ} (h1 h2 : Fin N → ℂ) (bStar : Fin N → ℝ) :
    IsOptimalUplinkActivation h1 h2 bStar =
      (IsActiveBinaryVector bStar ∧
        ∀ b : Fin N → ℝ, IsActiveBinaryVector b →
          ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bStar‖ ^ 2) := rfl

@[simp, grind =]
lemma isOptimalUplinkActivation_iff {N : ℕ} (h1 h2 : Fin N → ℂ) (bStar : Fin N → ℝ) :
    IsOptimalUplinkActivation h1 h2 bStar ↔
      IsActiveBinaryVector bStar ∧
        ∀ b : Fin N → ℝ, IsActiveBinaryVector b →
          ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bStar‖ ^ 2 := Iff.rfl

/-- Type of non-empty subsets of pinching antennas $\mathcal{K}_q \subseteq \mathcal{N}$, indexing
the power set $\mathcal{S} = 2^{\mathcal{N}} \setminus \{\emptyset\}$ of active antenna
combinations (`arxiv.tex:149, 209`). -/
def NonemptyAntennaSubset (N : ℕ) : Type :=
  {S : Finset (Fin N) // S.Nonempty}

/-- Decidable equality on `NonemptyAntennaSubset N`. -/
instance instDecidableEqNonemptyAntennaSubset (N : ℕ) :
    DecidableEq (NonemptyAntennaSubset N) :=
  inferInstanceAs (DecidableEq {S : Finset (Fin N) // S.Nonempty})

/-- Finite type instance for `NonemptyAntennaSubset N`. -/
noncomputable instance instFintypeNonemptyAntennaSubset (N : ℕ) :
    Fintype (NonemptyAntennaSubset N) :=
  Subtype.fintype (fun S : Finset (Fin N) ↦ S.Nonempty)

/-- When $N \ge 1$, `NonemptyAntennaSubset N` is inhabited by `{0}`. -/
instance instNonemptyNonemptyAntennaSubset (N : ℕ) [NeZero N] :
    Nonempty (NonemptyAntennaSubset N) :=
  ⟨⟨{(0 : Fin N)}, Finset.singleton_nonempty 0⟩⟩

/-- Downlink activation vector $\mathbf{b}_q^d$ corresponding to subset $q \in \mathcal{S}$ in
Search-based WPPAN (`arxiv.tex:209-211`). -/
def searchDownlinkActivation (N : ℕ) (q : NonemptyAntennaSubset N) : Fin N → ℝ :=
  subsetActivation q.1

/-- Unfolding identity for `searchDownlinkActivation`. -/
lemma searchDownlinkActivation_def (N : ℕ) (q : NonemptyAntennaSubset N) :
    searchDownlinkActivation N q = subsetActivation q.1 := rfl

/-- Every `searchDownlinkActivation N q` is an active binary vector. -/
theorem isActiveBinaryVector_searchDownlinkActivation (N : ℕ) (q : NonemptyAntennaSubset N) :
    IsActiveBinaryVector (searchDownlinkActivation N q) := by
  rw [searchDownlinkActivation_def, isActiveBinaryVector_subsetActivation_iff]
  exact q.2

/-- Existence of an optimal uplink pinching-antenna activation vector ${\mathbf{b}_m^u}^*$ solving
`\label{eq:optimaluplink}` (Eq. (10)) for any $N \ge 1$. -/
theorem exists_optimalUplinkActivation {N : ℕ} [NeZero N] (h1 h2 : Fin N → ℂ) :
    ∃ bStar : Fin N → ℝ, IsOptimalUplinkActivation h1 h2 bStar := by
  classical
  obtain ⟨qStar, _, hqStar⟩ :=
    Finset.exists_max_image Finset.univ
      (fun q : NonemptyAntennaSubset N ↦
        ‖effectiveChannelGain h1 h2 (searchDownlinkActivation N q)‖ ^ 2)
      Finset.univ_nonempty
  refine ⟨searchDownlinkActivation N qStar,
    isActiveBinaryVector_searchDownlinkActivation N qStar, ?_⟩
  intro b hb
  rw [isActiveBinaryVector_iff_exists_nonempty_finset] at hb
  rcases hb with ⟨S, hS, rfl⟩
  exact hqStar ⟨S, hS⟩ (Finset.mem_univ _)

/-- Canonical optimal uplink activation vector ${\mathbf{b}_m^u}^*$ solving Eq. (10). -/
noncomputable def optimalUplinkActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) : Fin N → ℝ :=
  (exists_optimalUplinkActivation h1 h2).choose

/-- Specification of `optimalUplinkActivation`: it is an active binary vector maximizing
$\|g_m^u(\mathbf{b})\|^2$ over all active binary vectors. -/
theorem optimalUplinkActivation_spec {N : ℕ} [NeZero N] (h1 h2 : Fin N → ℂ) :
    IsOptimalUplinkActivation h1 h2 (optimalUplinkActivation h1 h2) :=
  (exists_optimalUplinkActivation h1 h2).choose_spec

/-- `optimalUplinkActivation h1 h2` is an active binary vector. -/
theorem isActiveBinaryVector_optimalUplinkActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) :
    IsActiveBinaryVector (optimalUplinkActivation h1 h2) :=
  (optimalUplinkActivation_spec h1 h2).1

/-- For any active binary vector $\mathbf{b}$, $\|g_m^u(\mathbf{b})\|^2 \le
\|g_m^u({\mathbf{b}_m^u}^*)\|^2$. -/
theorem norm_sq_effectiveChannelGain_le_optimalUplinkActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) {b : Fin N → ℝ} (hb : IsActiveBinaryVector b) :
    ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤
      ‖effectiveChannelGain h1 h2 (optimalUplinkActivation h1 h2)‖ ^ 2 :=
  (optimalUplinkActivation_spec h1 h2).2 b hb

/-- Replacing any active binary uplink vectors $\mathbf{b}_m^u$ with ${\mathbf{b}_m^u}^*$ from
Eq. (10) weakly increases the minimum user data rate $\min_{m \in \mathcal{M}} R_m$ for every
feasible time allocation (`arxiv.tex:211-217`). -/
theorem minUserRate_le_optimalUplinkActivation {N M : ℕ} [NeZero N] [NeZero M]
    {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ)
    {bU : Fin M → Fin N → ℝ} (hbU : ∀ m : Fin M, IsActiveBinaryVector (bU m))
    {tauD : Q → ℝ} (htauD : ∀ q : Q, 0 ≤ tauD q)
    {tauU : Fin M → ℝ} (htauU : ∀ m : Fin M, 0 ≤ tauU m) :
    minUserRate p P0 rho h1 h2 bD bU tauD tauU ≤
      minUserRate p P0 rho h1 h2 bD (fun m ↦ optimalUplinkActivation (h1 m) h2) tauD tauU := by
  rw [le_minUserRate_iff]
  intro m
  calc
    minUserRate p P0 rho h1 h2 bD bU tauD tauU
      ≤ userDataRate p P0 rho (h1 m) h2 bD (bU m) tauD (tauU m) :=
        minUserRate_le p P0 rho h1 h2 bD bU tauD tauU m
    _ ≤ userDataRate p P0 rho (h1 m) h2 bD
          (optimalUplinkActivation (h1 m) h2) tauD (tauU m) :=
        userDataRate_mono_uplink_gain hpMax ha hP0 hrho (h1 m) h2 bD htauD (htauU m)
          (norm_sq_effectiveChannelGain_le_optimalUplinkActivation (h1 m) h2 (hbU m))

/-- Map sending an active binary vector $\mathbf{b}$ to its non-empty active antenna subset in
`NonemptyAntennaSubset N`. -/
noncomputable def activeBinaryToSubset {N : ℕ} (b : Fin N → ℝ)
    (hb : IsActiveBinaryVector b) : NonemptyAntennaSubset N :=
  ⟨activeAntennaFinset b, by
    have hEq := hb.1.eq_subsetActivation
    have hsum := hb.2
    rw [hEq, sum_subsetActivation, Nat.cast_pos, Finset.card_pos] at hsum
    exact hsum⟩

/-- `searchDownlinkActivation` evaluated at `activeBinaryToSubset b hb` recovers `b`. -/
@[simp, grind =]
theorem searchDownlinkActivation_activeBinaryToSubset {N : ℕ} (b : Fin N → ℝ)
    (hb : IsActiveBinaryVector b) :
    searchDownlinkActivation N (activeBinaryToSubset b hb) = b :=
  hb.1.eq_subsetActivation.symm

/-- Pushforward of any downlink slot duration schedule `tauD : Q → ℝ` along active binary vectors
`bD : Q → Fin N → ℝ` onto the full power-set index `NonemptyAntennaSubset N`. -/
noncomputable def pushforwardToSearch {N : ℕ} {Q : Type*} [Fintype Q]
    (bD : Q → Fin N → ℝ) (hbD : ∀ q : Q, IsActiveBinaryVector (bD q))
    (tauD : Q → ℝ) : NonemptyAntennaSubset N → ℝ :=
  fun s ↦ ∑ q ∈ Finset.univ.filter (fun q : Q ↦ activeBinaryToSubset (bD q) (hbD q) = s), tauD q

/-- Pushing forward a downlink schedule `tauD` to `NonemptyAntennaSubset N` preserves the total
downlink duration $\sum_q \tau_q^d$. -/
theorem sum_pushforwardToSearch {N : ℕ} {Q : Type*} [Fintype Q]
    (bD : Q → Fin N → ℝ) (hbD : ∀ q : Q, IsActiveBinaryVector (bD q))
    (tauD : Q → ℝ) :
    ∑ s : NonemptyAntennaSubset N, pushforwardToSearch bD hbD tauD s = ∑ q : Q, tauD q := by
  classical
  dsimp [pushforwardToSearch]
  exact Finset.sum_fiberwise Finset.univ
    (fun q : Q ↦ activeBinaryToSubset (bD q) (hbD q)) tauD

/-- Pushing forward a nonnegative downlink schedule `tauD` preserves nonnegativity. -/
theorem pushforwardToSearch_nonneg {N : ℕ} {Q : Type*} [Fintype Q]
    (bD : Q → Fin N → ℝ) (hbD : ∀ q : Q, IsActiveBinaryVector (bD q))
    {tauD : Q → ℝ} (htauD : ∀ q : Q, 0 ≤ tauD q) (s : NonemptyAntennaSubset N) :
    0 ≤ pushforwardToSearch bD hbD tauD s :=
  Finset.sum_nonneg (fun q _ ↦ htauD q)

/-- Pushing forward a feasible time allocation `(tauD, tauU)` to Search-based WPPAN preserves
`IsFeasibleTimeAlloc`. -/
theorem isFeasibleTimeAlloc_pushforwardToSearch {N M : ℕ} {Q : Type*} [Fintype Q]
    {T : ℝ} (bD : Q → Fin N → ℝ) (hbD : ∀ q : Q, IsActiveBinaryVector (bD q))
    {tauD : Q → ℝ} {tauU : Fin M → ℝ} (hfeas : IsFeasibleTimeAlloc T tauD tauU) :
    IsFeasibleTimeAlloc T (pushforwardToSearch bD hbD tauD) tauU := by
  refine ⟨?_, pushforwardToSearch_nonneg bD hbD hfeas.2.1, hfeas.2.2⟩
  rw [sum_pushforwardToSearch]
  exact hfeas.1

/-- Pushing forward a downlink schedule `tauD` to Search-based WPPAN preserves every user's total
harvested energy $E_m$. -/
theorem totalHarvestedEnergy_pushforwardToSearch {N : ℕ} {Q : Type*} [Fintype Q]
    (p : EHParams) (P0 : ℝ) (h1 h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (hbD : ∀ q : Q, IsActiveBinaryVector (bD q))
    (tauD : Q → ℝ) :
    totalHarvestedEnergy p P0 h1 h2 (searchDownlinkActivation N)
      (pushforwardToSearch bD hbD tauD) =
      totalHarvestedEnergy p P0 h1 h2 bD tauD := by
  classical
  simp only [totalHarvestedEnergy_def, pushforwardToSearch, Finset.sum_mul]
  have hcongr :
      ∀ s : NonemptyAntennaSubset N,
        (∑ q ∈ Finset.univ.filter (fun q : Q ↦ activeBinaryToSubset (bD q) (hbD q) = s),
          tauD q * slotHarvestedPower p P0 h1 h2 (searchDownlinkActivation N s)) =
        (∑ q ∈ Finset.univ.filter (fun q : Q ↦ activeBinaryToSubset (bD q) (hbD q) = s),
          tauD q * slotHarvestedPower p P0 h1 h2 (bD q)) := by
    intro s
    refine Finset.sum_congr rfl (fun q hq ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← hq, searchDownlinkActivation_activeBinaryToSubset]
  simp_rw [hcongr]
  exact Finset.sum_fiberwise Finset.univ
    (fun q : Q ↦ activeBinaryToSubset (bD q) (hbD q))
    (fun q : Q ↦ tauD q * slotHarvestedPower p P0 h1 h2 (bD q))

/-- Search-based WPPAN global dominance (`arxiv.tex:210-217`): for any downlink slot index set `Q`,
any active binary downlink schedule `bD`, any active binary uplink vectors `bU`, and any feasible
time allocation `(tauD, tauU)`, the pushforward schedule in Search-based WPPAN with
`optimalUplinkActivation` is feasible and achieves at least as high a minimum user data rate. -/
theorem search_dominates_arbitrary_schedule {N M : ℕ} [NeZero N] [NeZero M]
    {Q : Type*} [Fintype Q]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho T : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    (bD : Q → Fin N → ℝ) (hbD : ∀ q : Q, IsActiveBinaryVector (bD q))
    (bU : Fin M → Fin N → ℝ) (hbU : ∀ m : Fin M, IsActiveBinaryVector (bU m))
    {tauD : Q → ℝ} {tauU : Fin M → ℝ} (hfeas : IsFeasibleTimeAlloc T tauD tauU) :
    IsFeasibleTimeAlloc T (pushforwardToSearch bD hbD tauD) tauU ∧
      minUserRate p P0 rho h1 h2 bD bU tauD tauU ≤
        minUserRate p P0 rho h1 h2 (searchDownlinkActivation N)
          (fun m ↦ optimalUplinkActivation (h1 m) h2)
          (pushforwardToSearch bD hbD tauD) tauU := by
  refine ⟨isFeasibleTimeAlloc_pushforwardToSearch bD hbD hfeas, ?_⟩
  have hEq :
      minUserRate p P0 rho h1 h2 (searchDownlinkActivation N) bU
        (pushforwardToSearch bD hbD tauD) tauU =
        minUserRate p P0 rho h1 h2 bD bU tauD tauU := by
    simp only [minUserRate_def, userDataRate_def,
      totalHarvestedEnergy_pushforwardToSearch p P0 _ h2 bD hbD tauD]
  rw [← hEq]
  exact minUserRate_le_optimalUplinkActivation hpMax ha hP0 hrho h1 h2
    (searchDownlinkActivation N) hbU
    (pushforwardToSearch_nonneg bD hbD hfeas.2.1) hfeas.2.2

end SearchBasedWPPAN

/-! ### 3. Greedy WPPAN, Naive WPPAN, and Algorithm 1 -/

section ProtocolsAndAlgorithm

/-- Greedy WPPAN antenna activation family (`arxiv.tex:228-230`, Algorithm 1 lines 245-250):
$\mathcal{Q} = \mathcal{M}$ and $\mathbf{b}_m^d = \mathbf{b}_m^u = {\mathbf{b}_m^u}^*$ for all
$m \in \mathcal{M}$. -/
noncomputable def greedyActivation {N M : ℕ} [NeZero N]
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) : Fin M → Fin N → ℝ :=
  fun m ↦ optimalUplinkActivation (h1 m) h2

/-- Unfolding identity for `greedyActivation`. -/
lemma greedyActivation_def {N M : ℕ} [NeZero N]
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) :
    greedyActivation h1 h2 = fun m ↦ optimalUplinkActivation (h1 m) h2 := rfl

/-- Every Greedy WPPAN activation vector is an active binary vector. -/
theorem isActiveBinaryVector_greedyActivation {N M : ℕ} [NeZero N]
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) (m : Fin M) :
    IsActiveBinaryVector (greedyActivation h1 h2 m) :=
  isActiveBinaryVector_optimalUplinkActivation (h1 m) h2

/-- Every feasible Greedy WPPAN time allocation `(tauD, tauU)` embeds into a feasible Search-based
WPPAN time allocation achieving the exact same minimum user data rate (`arxiv.tex:228-230`). -/
theorem greedy_embed_into_search {N M : ℕ} [NeZero N] [NeZero M]
    (p : EHParams) (P0 rho T : ℝ)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    {tauD tauU : Fin M → ℝ} (hfeas : IsFeasibleTimeAlloc T tauD tauU) :
    ∃ tauDSearch : NonemptyAntennaSubset N → ℝ,
      IsFeasibleTimeAlloc T tauDSearch tauU ∧
      minUserRate p P0 rho h1 h2 (greedyActivation h1 h2) (greedyActivation h1 h2) tauD tauU =
        minUserRate p P0 rho h1 h2 (searchDownlinkActivation N)
          (fun m ↦ optimalUplinkActivation (h1 m) h2) tauDSearch tauU := by
  refine ⟨pushforwardToSearch (greedyActivation h1 h2)
    (isActiveBinaryVector_greedyActivation h1 h2) tauD,
    isFeasibleTimeAlloc_pushforwardToSearch _ _ hfeas, ?_⟩
  simp only [minUserRate_def, userDataRate_def,
    totalHarvestedEnergy_pushforwardToSearch p P0 _ h2 (greedyActivation h1 h2)
      (isActiveBinaryVector_greedyActivation h1 h2) tauD]
  rfl

/-- Predicate stating that $\mathbf{b}^* \in \{0, 1\}^N$ is an optimal one-hot activation vector
($\mathbf{1}^\mathrm{T}\mathbf{b}^* = 1$) maximizing $\|g_m(\mathbf{b})\|^2$ for Naive WPPAN
(`arxiv.tex:231-233`, Algorithm 1 line 253). -/
def IsOptimalOneHotActivation {N : ℕ} (h1 h2 : Fin N → ℂ) (bStar : Fin N → ℝ) : Prop :=
  IsOneHotActivation bStar ∧
    ∀ b : Fin N → ℝ, IsOneHotActivation b →
      ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bStar‖ ^ 2

/-- Unfolding identity for `IsOptimalOneHotActivation`. -/
lemma isOptimalOneHotActivation_def {N : ℕ} (h1 h2 : Fin N → ℂ) (bStar : Fin N → ℝ) :
    IsOptimalOneHotActivation h1 h2 bStar =
      (IsOneHotActivation bStar ∧
        ∀ b : Fin N → ℝ, IsOneHotActivation b →
          ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bStar‖ ^ 2) := rfl

@[simp, grind =]
lemma isOptimalOneHotActivation_iff {N : ℕ} (h1 h2 : Fin N → ℂ) (bStar : Fin N → ℝ) :
    IsOptimalOneHotActivation h1 h2 bStar ↔
      IsOneHotActivation bStar ∧
        ∀ b : Fin N → ℝ, IsOneHotActivation b →
          ‖effectiveChannelGain h1 h2 b‖ ^ 2 ≤ ‖effectiveChannelGain h1 h2 bStar‖ ^ 2 := Iff.rfl

/-- Existence of an optimal one-hot pinching-antenna activation vector by an $N$-element scan over
`Fin N` (`arxiv.tex:232`). -/
theorem exists_optimalOneHotActivation {N : ℕ} [NeZero N] (h1 h2 : Fin N → ℂ) :
    ∃ nStar : Fin N, IsOptimalOneHotActivation h1 h2 (oneHotActivation nStar) := by
  classical
  obtain ⟨nStar, _, hnStar⟩ :=
    Finset.exists_max_image Finset.univ
      (fun n : Fin N ↦ ‖effectiveChannelGain h1 h2 (oneHotActivation n)‖ ^ 2)
      Finset.univ_nonempty
  refine ⟨nStar, isOneHotActivation_oneHotActivation nStar, ?_⟩
  intro b hb
  rw [isOneHotActivation_iff_exists_oneHotActivation] at hb
  rcases hb with ⟨n, rfl⟩
  exact hnStar n (Finset.mem_univ n)

/-- Canonical optimal one-hot activation vector for Naive WPPAN (`arxiv.tex:232`). -/
noncomputable def optimalOneHotActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) : Fin N → ℝ :=
  oneHotActivation (exists_optimalOneHotActivation h1 h2).choose

/-- Specification of `optimalOneHotActivation`: it is a one-hot activation vector maximizing
$\|g_m(\mathbf{b})\|^2$ over all one-hot activation vectors. -/
theorem optimalOneHotActivation_spec {N : ℕ} [NeZero N] (h1 h2 : Fin N → ℂ) :
    IsOptimalOneHotActivation h1 h2 (optimalOneHotActivation h1 h2) :=
  (exists_optimalOneHotActivation h1 h2).choose_spec

/-- `optimalOneHotActivation h1 h2` satisfies `IsOneHotActivation`. -/
theorem isOneHotActivation_optimalOneHotActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) :
    IsOneHotActivation (optimalOneHotActivation h1 h2) :=
  (optimalOneHotActivation_spec h1 h2).1

/-- `optimalOneHotActivation h1 h2` is an active binary vector. -/
theorem isActiveBinaryVector_optimalOneHotActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) :
    IsActiveBinaryVector (optimalOneHotActivation h1 h2) :=
  (isOneHotActivation_optimalOneHotActivation h1 h2).isActiveBinaryVector

/-- In a lossless waveguide ($\kappa = 0$, so $\|h_{2,n}\| = 1$ for all $n$), the squared effective
channel gain under a one-hot vector `oneHotActivation n` equals $\|h_{1,n}\|^2 =
\|\mathbf{h}_{m,1}^\mathrm{T} \mathbf{e}_n\|^2$, reconciling Section IV-C and Algorithm 1
line 253. -/
theorem norm_sq_effectiveChannelGain_oneHot_of_unit_waveguide {N : ℕ}
    (h1 h2 : Fin N → ℂ) (hunit : ∀ n : Fin N, ‖h2 n‖ = 1) (n : Fin N) :
    ‖effectiveChannelGain h1 h2 (oneHotActivation n)‖ ^ 2 = ‖h1 n‖ ^ 2 := by
  rw [effectiveChannelGain_oneHotActivation, norm_mul, hunit n, mul_one]

/-- Because every one-hot vector is an active binary vector, the Naive WPPAN one-hot uplink channel
gain is bounded above by the optimal subset uplink channel gain ${\mathbf{b}_m^u}^*$. -/
theorem norm_sq_optimalOneHotActivation_le_optimalUplinkActivation {N : ℕ} [NeZero N]
    (h1 h2 : Fin N → ℂ) :
    ‖effectiveChannelGain h1 h2 (optimalOneHotActivation h1 h2)‖ ^ 2 ≤
      ‖effectiveChannelGain h1 h2 (optimalUplinkActivation h1 h2)‖ ^ 2 :=
  norm_sq_effectiveChannelGain_le_optimalUplinkActivation h1 h2
    (isActiveBinaryVector_optimalOneHotActivation h1 h2)

/-- Naive WPPAN antenna activation family (`arxiv.tex:231-233`, Algorithm 1 lines 251-256):
$\mathcal{Q} = \mathcal{M}$ and $\mathbf{b}_m^d = \mathbf{b}_m^u =
\mathrm{optimalOneHotActivation}\,(h_{1,m})\,h_2$. -/
noncomputable def naiveActivation {N M : ℕ} [NeZero N]
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) : Fin M → Fin N → ℝ :=
  fun m ↦ optimalOneHotActivation (h1 m) h2

/-- Unfolding identity for `naiveActivation`. -/
lemma naiveActivation_def {N M : ℕ} [NeZero N]
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) :
    naiveActivation h1 h2 = fun m ↦ optimalOneHotActivation (h1 m) h2 := rfl

/-- Every Naive WPPAN activation vector is an active binary vector. -/
theorem isActiveBinaryVector_naiveActivation {N M : ℕ} [NeZero N]
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ) (m : Fin M) :
    IsActiveBinaryVector (naiveActivation h1 h2 m) :=
  isActiveBinaryVector_optimalOneHotActivation (h1 m) h2

/-- Every feasible Naive WPPAN time allocation `(tauD, tauU)` embeds into a feasible Search-based
WPPAN time allocation achieving at least as high a minimum user data rate. -/
theorem naive_embed_into_search {N M : ℕ} [NeZero N] [NeZero M]
    {p : EHParams} (hpMax : 0 ≤ p.pMax) (ha : 0 ≤ p.a)
    {P0 rho T : ℝ} (hP0 : 0 ≤ P0) (hrho : 0 ≤ rho)
    (h1 : Fin M → Fin N → ℂ) (h2 : Fin N → ℂ)
    {tauD tauU : Fin M → ℝ} (hfeas : IsFeasibleTimeAlloc T tauD tauU) :
    ∃ tauDSearch : NonemptyAntennaSubset N → ℝ,
      IsFeasibleTimeAlloc T tauDSearch tauU ∧
      minUserRate p P0 rho h1 h2 (naiveActivation h1 h2) (naiveActivation h1 h2) tauD tauU ≤
        minUserRate p P0 rho h1 h2 (searchDownlinkActivation N)
          (fun m ↦ optimalUplinkActivation (h1 m) h2) tauDSearch tauU := by
  refine ⟨pushforwardToSearch (naiveActivation h1 h2)
    (isActiveBinaryVector_naiveActivation h1 h2) tauD, ?_⟩
  exact search_dominates_arbitrary_schedule hpMax ha hP0 hrho h1 h2
    (naiveActivation h1 h2) (isActiveBinaryVector_naiveActivation h1 h2)
    (naiveActivation h1 h2) (isActiveBinaryVector_naiveActivation h1 h2) hfeas

end ProtocolsAndAlgorithm

/-! ### 4. Pinching Beamforming Array Gain and Double Near-Far Resolution -/

section BeamformingAndNearFar

/-- Pinching beamforming array gain (`arxiv.tex:278, 287`): when a subset $S \subseteq \mathcal{N}$
of pinching antennas is phase-aligned for user $m$ with common composite channel coefficient
$h_{1,n} h_{2,n} = h_0$ for all $n \in S$, activating all antennas in $S$ produces squared effective
channel gain $\|g(\mathbf{b}_S)\|^2 = |S| \cdot \|h_0\|^2$. -/
theorem pinching_beamforming_array_gain {N : ℕ} (h1 h2 : Fin N → ℂ)
    (S : Finset (Fin N)) (h0 : ℂ) (halign : ∀ n ∈ S, h1 n * h2 n = h0) :
    ‖effectiveChannelGain h1 h2 (subsetActivation S)‖ ^ 2 = (S.card : ℝ) * ‖h0‖ ^ 2 := by
  by_cases hS : S.Nonempty
  · have hpos : 0 < ∑ n : Fin N, subsetActivation S n := by
      rw [sum_subsetActivation, Nat.cast_pos, Finset.card_pos]
      exact hS
    rw [norm_sq_effectiveChannelGain h1 h2 hpos, sum_subsetActivation]
    have hsum :
        (∑ n : Fin N, hadamardProd h1 h2 n * (subsetActivation S n : ℂ)) =
          (S.card : ℂ) * h0 := by
      calc
        (∑ n : Fin N, hadamardProd h1 h2 n * (subsetActivation S n : ℂ))
          = ∑ n ∈ S, hadamardProd h1 h2 n := by
              rw [← Finset.sum_subset (Finset.subset_univ S)]
              · refine Finset.sum_congr rfl (fun n hn ↦ ?_)
                simp [subsetActivation_apply, hn]
              · intro n _ hn
                simp [subsetActivation_apply, hn]
        _ = ∑ _n ∈ S, h0 := by
              refine Finset.sum_congr rfl (fun n hn ↦ ?_)
              rw [hadamardProd_apply, halign n hn]
        _ = (S.card : ℂ) * h0 := by simp
    rw [hsum, norm_mul, mul_pow, Complex.norm_natCast]
    have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    field_simp [hcard_ne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [effectiveChannelGain_def, subsetActivation_apply]

/-- When $|S| \ge 2$ phase-aligned pinching antennas share a nonzero composite channel coefficient
$h_0 \ne 0$, multi-antenna pinching beamforming strictly outperforms single-antenna (one-hot)
activation: $\|g(\mathbf{b}_S)\|^2 > \|h_0\|^2$. -/
theorem pinching_beamforming_strict_gain_over_oneHot {N : ℕ} (h1 h2 : Fin N → ℂ)
    (S : Finset (Fin N)) (hcard : 2 ≤ S.card) {h0 : ℂ} (hh0 : h0 ≠ 0)
    (halign : ∀ n ∈ S, h1 n * h2 n = h0) :
    ‖h0‖ ^ 2 < ‖effectiveChannelGain h1 h2 (subsetActivation S)‖ ^ 2 := by
  rw [pinching_beamforming_array_gain h1 h2 S h0 halign]
  have h2_le : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hpos : 0 < ‖h0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh0)
  nlinarith

/-- Placing a pinching antenna closer in $x$-coordinate to a user at $(x_m, y_m, 0)$ strictly
reduces the 3D Euclidean propagation distance (`arxiv.tex:97-103`). -/
theorem norm_devicePos_sub_pinchingAntennaPos_strict_lt_of_closer
    (x y d xNear xFar : ℝ) (hx : |x - xNear| < |x - xFar|) :
    ‖devicePos x y - pinchingAntennaPos d xNear‖ <
      ‖devicePos x y - pinchingAntennaPos d xFar‖ := by
  rw [norm_devicePos_sub_pinchingAntennaPos_eq_sqrt,
    norm_devicePos_sub_pinchingAntennaPos_eq_sqrt]
  apply Real.sqrt_lt_sqrt
  · positivity
  · have hsq : (x - xNear) ^ 2 < (x - xFar) ^ 2 := by
      rw [← sq_abs (x - xNear), ← sq_abs (x - xFar)]
      exact sq_lt_sq.mpr (by simpa using hx)
    linarith

/-- Resolution of the double near-far problem via pinching-antenna proximity (`arxiv.tex:93-103`):
if pinching antenna `nNear` is located strictly closer in $x$-coordinate to user $m$ at
$(x_m, y_m, 0)$ than antenna `nFar` ($|x_m - x_{P,\mathrm{near}}| < |x_m - x_{P,\mathrm{far}}|$) in
a lossless waveguide ($\kappa = 0$, $d > 0$, $\eta > 0$, $P_0 > 0$, $\rho > 0$), then activating
`nNear` instead of `nFar` strictly increases both the downlink harvested power $\Phi_{\mathrm{EH}}$
and the uplink achievable data rate $R_m$. -/
theorem double_near_far_resolution_rate {N : ℕ}
    {p : EHParams} (hp : IsValidEHParams p)
    {eta lam lamG d P0 rho tauD tauU : ℝ}
    (heta : 0 < eta) (hd : 0 < d) (hP0 : 0 < P0) (hrho : 0 < rho)
    (htauD : 0 < tauD) (htauU : 0 < tauU)
    (x y : ℝ) (psiP0 : EuclideanSpace ℝ (Fin 3)) (xP : Fin N → ℝ)
    {nNear nFar : Fin N} (hcloser : |x - xP nNear| < |x - xP nFar|) :
    let psiM := devicePos x y
    let psiP := fun n : Fin N ↦ pinchingAntennaPos d (xP n)
    let h1 := deviceLoSChannel eta lam psiM psiP
    let h2 := waveguideChannel 0 lamG psiP0 psiP
    slotHarvestedPower p P0 h1 h2 (oneHotActivation nFar) <
      slotHarvestedPower p P0 h1 h2 (oneHotActivation nNear) ∧
    userDataRate p P0 rho h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
        (oneHotActivation nFar) (fun _ : Unit ↦ tauD) tauU <
      userDataRate p P0 rho h1 h2 (fun _ : Unit ↦ oneHotActivation nNear)
        (oneHotActivation nNear) (fun _ : Unit ↦ tauD) tauU := by
  intro psiM psiP h1 h2
  have hdist_lt : ‖psiM - psiP nNear‖ < ‖psiM - psiP nFar‖ :=
    norm_devicePos_sub_pinchingAntennaPos_strict_lt_of_closer x y d (xP nNear) (xP nFar) hcloser
  have hdistNear_pos : 0 < ‖psiM - psiP nNear‖ :=
    norm_devicePos_sub_pinchingAntennaPos_pos hd x y (xP nNear)
  have hdistFar_pos : 0 < ‖psiM - psiP nFar‖ :=
    norm_devicePos_sub_pinchingAntennaPos_pos hd x y (xP nFar)
  have hgain_eq : ∀ n : Fin N,
      ‖effectiveChannelGain h1 h2 (oneHotActivation n)‖ = eta / ‖psiM - psiP n‖ := by
    intro n
    dsimp only [h1, h2]
    rw [effectiveChannelGain_oneHotActivation, norm_mul,
      deviceLoSChannel_apply, norm_deviceLoSChannelEntry_of_nonneg heta.le,
      waveguideChannel_apply, norm_waveguideChannelEntry_zero_kappa, mul_one]
  have hgain_lt :
      ‖effectiveChannelGain h1 h2 (oneHotActivation nFar)‖ <
        ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ := by
    rw [hgain_eq nFar, hgain_eq nNear]
    exact div_lt_div_of_pos_left heta hdistNear_pos hdist_lt
  have hgainFar_pos : 0 < ‖effectiveChannelGain h1 h2 (oneHotActivation nFar)‖ := by
    rw [hgain_eq nFar]
    exact div_pos heta hdistFar_pos
  have hgain_sq_lt :
      ‖effectiveChannelGain h1 h2 (oneHotActivation nFar)‖ ^ 2 <
        ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ ^ 2 := by
    nlinarith
  have hrf_lt :
      receivedRFPower P0 h1 h2 (oneHotActivation nFar) <
        receivedRFPower P0 h1 h2 (oneHotActivation nNear) := by
    rw [receivedRFPower_def, receivedRFPower_def]
    exact mul_lt_mul_of_pos_right hgain_sq_lt hP0
  have hrfFar_pos : 0 < receivedRFPower P0 h1 h2 (oneHotActivation nFar) := by
    rw [receivedRFPower_def]
    exact mul_pos (sq_pos_of_pos hgainFar_pos) hP0
  have hslot_lt :
      slotHarvestedPower p P0 h1 h2 (oneHotActivation nFar) <
        slotHarvestedPower p P0 h1 h2 (oneHotActivation nNear) := by
    rw [slotHarvestedPower_def, slotHarvestedPower_def]
    exact harvestedPower_strictMonoOn hp
      (Set.mem_Ici.mpr hrfFar_pos.le)
      (Set.mem_Ici.mpr (lt_trans hrfFar_pos hrf_lt).le) hrf_lt
  refine ⟨hslot_lt, ?_⟩
  have hslotFar_pos : 0 < slotHarvestedPower p P0 h1 h2 (oneHotActivation nFar) :=
    harvestedPower_pos hp hrfFar_pos
  have hEFar_pos :
      0 < totalHarvestedEnergy p P0 h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
        (fun _ : Unit ↦ tauD) := by
    simp only [totalHarvestedEnergy_def, Fintype.sum_unique]
    exact mul_pos htauD hslotFar_pos
  have hE_lt :
      totalHarvestedEnergy p P0 h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
        (fun _ : Unit ↦ tauD) <
      totalHarvestedEnergy p P0 h1 h2 (fun _ : Unit ↦ oneHotActivation nNear)
        (fun _ : Unit ↦ tauD) := by
    simp only [totalHarvestedEnergy_def, Fintype.sum_unique]
    exact mul_lt_mul_of_pos_left hslot_lt htauD
  have hrate1 :
      userDataRate p P0 rho h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
        (oneHotActivation nFar) (fun _ : Unit ↦ tauD) tauU <
      userDataRate p P0 rho h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
        (oneHotActivation nNear) (fun _ : Unit ↦ tauD) tauU :=
    userDataRate_strictMono_uplink_gain p P0 hrho h1 h2 _ hEFar_pos htauU hgain_sq_lt
  have hrate2 :
      userDataRate p P0 rho h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
        (oneHotActivation nNear) (fun _ : Unit ↦ tauD) tauU <
      userDataRate p P0 rho h1 h2 (fun _ : Unit ↦ oneHotActivation nNear)
        (oneHotActivation nNear) (fun _ : Unit ↦ tauD) tauU := by
    rw [userDataRate_def, userDataRate_def]
    apply mul_lt_mul_of_pos_left _ htauU
    have hcoeff_pos :
        0 < (rho * ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ ^ 2) / tauU := by
      have : 0 < ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ :=
        lt_trans hgainFar_pos hgain_lt
      positivity
    have hsnr_lt :
        ((rho * ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ ^ 2) / tauU) *
          totalHarvestedEnergy p P0 h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
            (fun _ : Unit ↦ tauD) <
        ((rho * ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ ^ 2) / tauU) *
          totalHarvestedEnergy p P0 h1 h2 (fun _ : Unit ↦ oneHotActivation nNear)
            (fun _ : Unit ↦ tauD) :=
      mul_lt_mul_of_pos_left hE_lt hcoeff_pos
    have hsnr1_pos :
        0 < ((rho * ‖effectiveChannelGain h1 h2 (oneHotActivation nNear)‖ ^ 2) / tauU) *
          totalHarvestedEnergy p P0 h1 h2 (fun _ : Unit ↦ oneHotActivation nFar)
            (fun _ : Unit ↦ tauD) :=
      mul_pos hcoeff_pos hEFar_pos
    exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  exact lt_trans hrate1 hrate2

end BeamformingAndNearFar

end Papers.arxiv_2505_12403

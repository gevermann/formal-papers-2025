module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import Papers.arxiv_2510_08854.BellmanCLF
public import Papers.arxiv_2510_08854.NonlinearLinearization

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Alternate Construction Optimal Control Problem (AC-OCP), Convergence, and Stability

Formalization of Section 2.2 (`\label{section:sol_IHOCP}`, Solution to the Infinite Horizon
Optimal Control Problem) of Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman Sharma, and Suman
Chakravorty, *Optimal Control with Lyapunov Stability Guarantees for Space Applications*
(`arXiv:2510.08854v1`):

- **Terminal ellipsoidal target set $\Omega_M$ and AC-OCP**:
  `terminalEllipsoid`, `acocpCost`, and `acocpOptCost`.
- **Theorem 1**: convergence
  $\lim_{M \to 0^+} J^M_\infty(x) = J^*_\infty(x)$ (`acocpOptCost_tendsto_ihocpOptCost`).
- **Lemma 1**: outer Bellman optimality outside $\Omega_M$
  (`acocpOptCost_outer_bellman`), existence of an attaining outer Bellman feedback policy under
  continuity and coercivity (`acocpOptCost_exists_outer_bellman_policy`), finite-time entry
  (`acocp_outer_finite_entry`), and global asymptotic stability of the composite switched
  controller (`acocp_composite_isDiscreteGAS` and the smooth-dynamics form
  `acocp_composite_isDiscreteGAS_of_contDiff` directly from Assumptions 1–3).
- **Assumption 4**: forward-invariant terminal region
  extension (`ForwardInvarianceAssumption`, `acocp_outer_bellman_of_forwardInvariance`,
  `acocp_finite_entry_of_forwardInvariance`, and
  `acocp_composite_isDiscreteGAS_of_forwardInvariance`).
-/

public section

open Filter Matrix
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2510_08854

/-! ### 1. Terminal ellipsoid $\Omega_M$ and AC-OCP -/

section ACOCPDefs
variable {n m : Type*}

/-- Sublevel terminal target set `\Omega_M = {x | \bar{J}_∞(x) ≤ M}`. -/
def terminalEllipsoid [Fintype n] (P : Matrix n n ℝ) (M : ℝ) : Set (n → ℝ) :=
  Dynamics.hittingLevelSet (linearTerminalCost P) M

/-- Definitional characterization of `terminalEllipsoid`. -/
theorem terminalEllipsoid_def [Fintype n] (P : Matrix n n ℝ) (M : ℝ) :
    terminalEllipsoid P M = Dynamics.hittingLevelSet (linearTerminalCost P) M := by
  unfold terminalEllipsoid; rfl

/-- Membership characterization `x ∈ terminalEllipsoid P M ↔ linearTerminalCost P x ≤ M`. -/
@[simp]
lemma mem_terminalEllipsoid_iff [Fintype n] {P : Matrix n n ℝ} {M : ℝ} {x : n → ℝ} :
    x ∈ terminalEllipsoid P M ↔ linearTerminalCost P x ≤ M := by
  unfold terminalEllipsoid
  exact Dynamics.mem_hittingLevelSet_iff

/-- Free-final-time regularized AC-OCP objective:
`\sum_{t=0}^{T-1} c(x_t, u_t) + \max(\bar{J}_∞(x_T), M)`. -/
def acocpCost [Fintype n] (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (P : Matrix n n ℝ) (M : ℝ) (x : n → ℝ) (T : ℕ)
    (u : ℕ → m → ℝ) : ℝ :=
  Dynamics.hittingCost f c (linearTerminalCost P) M x T u

/-- Definitional bridge from `acocpCost` to `Dynamics.hittingCost`. -/
theorem acocpCost_def [Fintype n] (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (P : Matrix n n ℝ) (M : ℝ) (x : n → ℝ) (T : ℕ)
    (u : ℕ → m → ℝ) :
    acocpCost f c P M x T u = Dynamics.hittingCost f c (linearTerminalCost P) M x T u := by
  unfold acocpCost; rfl

/-- Optimal AC-OCP cost-to-go `J^M_∞(x)`. -/
noncomputable def acocpOptCost [Fintype n] (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (P : Matrix n n ℝ) (M : ℝ) (x : n → ℝ) : ℝ :=
  Dynamics.hittingLevelValue f c (linearTerminalCost P) M x

/-- Definitional bridge from `acocpOptCost` to `Dynamics.hittingLevelValue`. -/
theorem acocpOptCost_def [Fintype n] (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (P : Matrix n n ℝ) (M : ℝ) (x : n → ℝ) :
    acocpOptCost f c P M x = Dynamics.hittingLevelValue f c (linearTerminalCost P) M x := by
  unfold acocpOptCost; rfl

/-- Assumption 4: forward invariance of `Ω_M` under a local
feedback policy `π` with stage-cost separation `c(x, π(x)) ≤ δ` inside `Ω_M` and `δ < c(x, u)`
outside `Ω_M`. -/
def ForwardInvarianceAssumption (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (M δ : ℝ)
    (π : (n → ℝ) → (m → ℝ)) : Prop :=
  (∀ x ∈ Dynamics.hittingLevelSet W M, f x (π x) ∈ Dynamics.hittingLevelSet W M) ∧
    (∀ x ∈ Dynamics.hittingLevelSet W M, c x (π x) ≤ δ) ∧
    (∀ x ∉ Dynamics.hittingLevelSet W M, ∀ u : m → ℝ, δ < c x u)

/-- Definitional unfolding of `ForwardInvarianceAssumption`. -/
theorem forwardInvarianceAssumption_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (c : (n → ℝ) → (m → ℝ) → ℝ) (W : (n → ℝ) → ℝ) (M δ : ℝ)
    (π : (n → ℝ) → (m → ℝ)) :
    ForwardInvarianceAssumption f c W M δ π =
      ((∀ x ∈ Dynamics.hittingLevelSet W M, f x (π x) ∈ Dynamics.hittingLevelSet W M) ∧
        (∀ x ∈ Dynamics.hittingLevelSet W M, c x (π x) ≤ δ) ∧
        (∀ x ∉ Dynamics.hittingLevelSet W M, ∀ u : m → ℝ, δ < c x u)) := by
  unfold ForwardInvarianceAssumption; rfl

end ACOCPDefs

/-! ### 2. Ellipsoidal geometry, Theorem 1, and Lemma 1 -/

section ACOCPTheorems
variable {n m : Type*}

private lemma posSemidef_quad_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) {v : k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  have hnn := posSemidef_quad_nonneg hS.posSemidef v
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h0.symm)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma posDef_quad_lower_bound {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) : ∃ c₀ > 0, ∀ z : k → ℝ, c₀ * ‖z‖ ^ 2 ≤ z ⬝ᵥ (S *ᵥ z) := by
  classical
  by_cases hn : Nonempty k
  · have hcont : Continuous (fun z : k → ℝ ↦ z ⬝ᵥ (S *ᵥ z)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    have hcomp : IsCompact (Metric.sphere (0 : k → ℝ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : k → ℝ) 1).Nonempty := by
      let i₀ : k := Classical.arbitrary k
      refine ⟨Pi.single i₀ 1, ?_⟩
      simp [Pi.norm_single]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hz₀_norm : ‖z₀‖ = 1 := by simpa using hz₀_mem
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_norm
    refine ⟨z₀ ⬝ᵥ (S *ᵥ z₀), posDef_quad_pos hS hz₀_ne, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let w : k → ℝ := (‖z‖)⁻¹ • z
      have hw_mem : w ∈ Metric.sphere (0 : k → ℝ) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hzn]
      have hmin_w : z₀ ⬝ᵥ (S *ᵥ z₀) ≤ w ⬝ᵥ (S *ᵥ w) := hz₀_min hw_mem
      have hw_quad : w ⬝ᵥ (S *ᵥ w) = (‖z‖ ^ 2)⁻¹ * (z ⬝ᵥ (S *ᵥ z)) := by
        simp only [w, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hw_quad] at hmin_w
      have hzn2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hmul := mul_le_mul_of_nonneg_left hmin_w hzn2_pos.le
      have hcancel : ‖z‖ ^ 2 * ((‖z‖ ^ 2)⁻¹ * (z ⬝ᵥ (S *ᵥ z))) = z ⬝ᵥ (S *ᵥ z) := by
        field_simp [hzn]
      linarith
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hz : z = 0 := funext fun i ↦ (hn ⟨i⟩).elim
    simp [hz]

private lemma continuous_linearTerminalCost [Fintype n] (P : Matrix n n ℝ) :
    Continuous (linearTerminalCost P) := by
  have heq : linearTerminalCost P = fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x) :=
    funext (linearTerminalCost_def P)
  rw [heq]
  unfold dotProduct Matrix.mulVec
  fun_prop

/-- When `P.PosDef`, the sublevel ellipsoids `terminalEllipsoid P M` shrink uniformly to `0` as
`M → 0⁺`. -/
theorem terminalEllipsoid_shrinks_to_zero [Fintype n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∀ r > 0, ∃ μ > 0, ∀ M : ℝ, 0 < M → M < μ →
      ∀ z ∈ terminalEllipsoid P M, dist z 0 < r := by
  obtain ⟨c_P, hcP_pos, hcP⟩ := posDef_quad_lower_bound hP
  intro r hr
  refine ⟨c_P * r ^ 2, mul_pos hcP_pos (sq_pos_of_pos hr), fun M _ hM z hz ↦ ?_⟩
  rw [mem_terminalEllipsoid_iff, linearTerminalCost_def] at hz
  have hsq : c_P * ‖z‖ ^ 2 < c_P * r ^ 2 := (hcP z).trans_lt (hz.trans_lt hM)
  have hsq' : ‖z‖ ^ 2 < r ^ 2 := lt_of_mul_lt_mul_left hsq hcP_pos.le
  rw [dist_zero_right]
  nlinarith [norm_nonneg z]

/-- When `0 < M`, `terminalEllipsoid P M` contains an open ball around `0`. -/
theorem terminalEllipsoid_contains_ball_of_pos [Fintype n] {P : Matrix n n ℝ} {M : ℝ} (hM : 0 < M) :
    ∃ r > 0, ∀ z : n → ℝ, dist z 0 < r → z ∈ terminalEllipsoid P M := by
  have hcont : ContinuousAt (linearTerminalCost P) 0 :=
    (continuous_linearTerminalCost P).continuousAt
  have hball := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcont.tendsto M hM)
  obtain ⟨r, hr_pos, hr⟩ := hball
  refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
  rw [mem_terminalEllipsoid_iff]
  have hd := hr hz
  have h0 : linearTerminalCost P 0 = 0 := by simp [linearTerminalCost_def]
  rw [h0, Real.dist_0_eq_abs] at hd
  exact (le_abs_self _).trans hd.le

/-- When `0 < M`, the origin belongs to the interior of `terminalEllipsoid P M`. -/
theorem zero_mem_interior_terminalEllipsoid [Fintype n] (P : Matrix n n ℝ) {M : ℝ} (hM : 0 < M) :
    (0 : n → ℝ) ∈ interior (terminalEllipsoid P M) := by
  have hopen : IsOpen {x : n → ℝ | linearTerminalCost P x < M} :=
    isOpen_lt (continuous_linearTerminalCost P) continuous_const
  have hsub : {x : n → ℝ | linearTerminalCost P x < M} ⊆ terminalEllipsoid P M := by
    intro z hz
    rw [mem_terminalEllipsoid_iff]
    exact le_of_lt hz
  have h0_mem : (0 : n → ℝ) ∈ {x : n → ℝ | linearTerminalCost P x < M} := by
    simp [linearTerminalCost_def, hM]
  exact interior_mono hsub (by rw [hopen.interior_eq]; exact h0_mem)

/-- Inside `terminalEllipsoid P M`, `acocpOptCost` is identically equal to `M` whenever `c` is
positive definite and `m → ℝ` is nonempty. -/
theorem acocpOptCost_eq_M_of_mem [Fintype n] [Nonempty (m → ℝ)]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hc : CostPositiveDefinite c) (P : Matrix n n ℝ) {M : ℝ} {x : n → ℝ}
    (hx : x ∈ terminalEllipsoid P M) :
    acocpOptCost f c P M x = M := by
  rw [acocpOptCost_def]
  exact Dynamics.hittingLevelValue_eq_of_mem hc.nonneg hx

/-- **Theorem 1**: under Assumption 1
(`CostPositiveDefinite c`), radial separation of `c`, `P.PosDef`, `f 0 0 = 0`, continuity of
`J^*_∞` at `0`, and local/pointwise finiteness of `ihocpExtendedValue f c`, the AC-OCP optimal cost
`J^M_∞(x)` converges to the true infinite-horizon optimal cost `J^*_∞(x)` as `M → 0⁺`. -/
theorem acocpOptCost_tendsto_ihocpOptCost [Fintype n] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hf0 : f 0 0 = 0)
    (hc : CostPositiveDefinite c) (hc_sep : CostRadiallySeparated c)
    {P : Matrix n n ℝ} (hP : P.PosDef)
    (hcont0 : ContinuousAt (ihocpOptCost f c) 0)
    (hfin_loc : ∃ r₀ > 0, ∀ z : n → ℝ, dist z 0 < r₀ → ihocpExtendedValue f c z ≠ ⊤)
    {x : n → ℝ} (hfinx : ihocpExtendedValue f c x ≠ ⊤) :
    Tendsto (fun M : ℝ ↦ acocpOptCost f c P M x) (𝓝[>] 0) (𝓝 (ihocpOptCost f c x)) := by
  have hc0 : c 0 0 = 0 := ((costPositiveDefinite_def c).mp hc).1
  have hsep_unfold : ∀ r > 0, ∃ η > 0, ∀ x u, r ≤ ‖x‖ → η ≤ c x u :=
    (costRadiallySeparated_def c).mp hc_sep
  have hentry : ∃ μ₀ > 0, ∀ M : ℝ, 0 < M → M < μ₀ → ∀ u : ℕ → m → ℝ,
      Summable (fun t ↦ c (Dynamics.autonomousRollout f x u t) (u t)) →
      ∃ T : ℕ, Dynamics.autonomousRollout f x u T ∈
        Dynamics.hittingLevelSet (linearTerminalCost P) M := by
    refine ⟨1, zero_lt_one, fun M hM _ u hu ↦ ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := terminalEllipsoid_contains_ball_of_pos (P := P) hM
    obtain ⟨η, hη_pos, hη⟩ := hsep_unfold r hr_pos
    refine Dynamics.exists_mem_hittingLevelSet_of_summable_of_metric
      (fun z hz ↦ hr z hz) ⟨η, hη_pos, fun z v hdist ↦ ?_⟩ hu
    rw [dist_zero_right] at hdist
    exact hη z v hdist
  have hcont0' : ContinuousAt (Dynamics.infiniteHorizonOptCost f c) 0 := by
    have heq : Dynamics.infiniteHorizonOptCost f c = ihocpOptCost f c :=
      (funext (ihocpOptCost_def f c)).symm
    rwa [heq]
  simp_rw [ihocpExtendedValue_def] at hfin_loc hfinx
  simp_rw [acocpOptCost_def, ihocpOptCost_def]
  exact Dynamics.tendsto_hittingLevelValue_nhdsWithin_zero hc.nonneg hf0 hc0 hcont0'
    hfin_loc (terminalEllipsoid_shrinks_to_zero hP) hentry hfinx

/-- **Lemma 1, Part I**: under Assumption 1
(`CostPositiveDefinite c`), Assumption 2 (`GlobalFiniteTimeControllable f`), and `0 < M`,
`acocpOptCost f c P M x` satisfies the Bellman equation outside `terminalEllipsoid P M`. -/
theorem acocpOptCost_outer_bellman [Fintype n] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hctrl : GlobalFiniteTimeControllable f) (P : Matrix n n ℝ) {M : ℝ} (hM : 0 < M)
    {x : n → ℝ} (hx : x ∉ terminalEllipsoid P M) :
    BddBelow (Set.range fun u : m → ℝ ↦ c x u + acocpOptCost f c P M (f x u)) ∧
      acocpOptCost f c P M x = ⨅ u : m → ℝ, (c x u + acocpOptCost f c P M (f x u)) := by
  have hctrl' := (globalFiniteTimeControllable_def f).mp hctrl
  have hfeas : ∀ z : n → ℝ,
      (Dynamics.hittingFeasible f (Dynamics.hittingLevelSet (linearTerminalCost P) M) z).Nonempty :=
    fun z ↦ hctrl' z (terminalEllipsoid P M) (zero_mem_interior_terminalEllipsoid P hM)
  exact Dynamics.hittingLevelValue_eq_ciInf_of_notMem hfeas hc.nonneg hx

/-- **Existence of an outer AC-OCP Bellman feedback policy**:
for `0 < M`, when `c` is positive definite, continuous and radially coercive in `u`, `f` is
globally finite-time controllable and continuous in `u`, and `acocpOptCost f c P M` is lower
semicontinuous, there exists an outer feedback policy `π_out` attaining the outer Bellman equation
for every `x ∉ terminalEllipsoid P M`. -/
theorem acocpOptCost_exists_outer_bellman_policy [Fintype n] [Fintype m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hc : CostPositiveDefinite c) (hctrl : GlobalFiniteTimeControllable f)
    (P : Matrix n n ℝ) {M : ℝ} (hM : 0 < M)
    (hf_cont : ∀ x, Continuous fun u : m → ℝ ↦ f x u)
    (hc_cont : ∀ x, Continuous fun u : m → ℝ ↦ c x u)
    (hlsc : LowerSemicontinuous (acocpOptCost f c P M))
    (hcoerc : ∀ x (R : ℝ), ∃ B : ℝ, ∀ u : m → ℝ, B ≤ ‖u‖ → R ≤ c x u) :
    ∃ π_out : (n → ℝ) → (m → ℝ), ∀ x ∉ terminalEllipsoid P M,
      c x (π_out x) + acocpOptCost f c P M (f x (π_out x)) = acocpOptCost f c P M x := by
  classical
  have hctrl' := (globalFiniteTimeControllable_def f).mp hctrl
  have hfeas : ∀ z : n → ℝ,
      (Dynamics.hittingFeasible f (Dynamics.hittingLevelSet (linearTerminalCost P) M) z).Nonempty :=
    fun z ↦ hctrl' z (terminalEllipsoid P M) (zero_mem_interior_terminalEllipsoid P hM)
  have hex : ∀ x : n → ℝ, x ∉ terminalEllipsoid P M →
      ∃ u_star : m → ℝ,
        c x u_star + acocpOptCost f c P M (f x u_star) = acocpOptCost f c P M x := by
    intro x hx
    obtain ⟨hbdd, hbell⟩ := acocpOptCost_outer_bellman hc hctrl P hM hx
    let h : (m → ℝ) → ℝ := fun u ↦ c x u + acocpOptCost f c P M (f x u)
    have hh_lsc : LowerSemicontinuous h :=
      (hc_cont x).lowerSemicontinuous.add (hlsc.comp (hf_cont x))
    obtain ⟨B, hB⟩ := hcoerc x (h 0 + 1)
    let R₀ : ℝ := max B 0
    have hR₀_nn : 0 ≤ R₀ := le_max_right B 0
    let K : Set (m → ℝ) := Metric.closedBall 0 R₀
    have h0_mem : (0 : m → ℝ) ∈ K := by
      simp [K, Metric.mem_closedBall, dist_self, hR₀_nn]
    obtain ⟨u_star, _, hu_min⟩ :=
      (hh_lsc.lowerSemicontinuousOn K).exists_isMinOn ⟨0, h0_mem⟩ (isCompact_closedBall 0 R₀)
    have hmin_all : ∀ u : m → ℝ, h u_star ≤ h u := fun u ↦ by
      by_cases hu : u ∈ K
      · exact hu_min hu
      · have hgt : R₀ < ‖u‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
        have hB_le : B ≤ ‖u‖ := (le_max_left B 0).trans hgt.le
        have hc_ge : h 0 + 1 ≤ c x u := hB u hB_le
        have hM_le : M ≤ acocpOptCost f c P M (f x u) := by
          rw [acocpOptCost_def]
          exact Dynamics.le_hittingLevelValue hc.nonneg (hfeas (f x u))
        have hle0 : h u_star ≤ h 0 := hu_min h0_mem
        dsimp [h] at hc_ge ⊢
        linarith
    have hinf_eq : h u_star = ⨅ u : m → ℝ, h u :=
      le_antisymm (le_ciInf hmin_all) (ciInf_le hbdd u_star)
    exact ⟨u_star, hinf_eq.trans hbell.symm⟩
  exact ⟨fun x ↦ if hx : x ∉ terminalEllipsoid P M then (hex x hx).choose else 0, fun x hx ↦ by
    simp only [hx]
    exact (hex x hx).choose_spec⟩

/-- **Lemma 1, Part II (Finite-time entry into $\Omega_M$)**: under Assumption 1, Assumption 2,
radial stage-cost separation, and `0 < M`, any outer Bellman policy `π_out` drives every initial
state `x₀` into `terminalEllipsoid P M` in finite time. -/
theorem acocp_outer_finite_entry [Fintype n] {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hc_sep : CostRadiallySeparated c) (hctrl : GlobalFiniteTimeControllable f)
    (P : Matrix n n ℝ) {M : ℝ} (hM : 0 < M) {π_out : (n → ℝ) → (m → ℝ)}
    (hB_out : ∀ x ∉ terminalEllipsoid P M,
      c x (π_out x) + acocpOptCost f c P M (f x (π_out x)) ≤ acocpOptCost f c P M x)
    (x₀ : n → ℝ) :
    ∃ T : ℕ, (fun z ↦ f z (π_out z))^[T] x₀ ∈ terminalEllipsoid P M := by
  have hctrl' := (globalFiniteTimeControllable_def f).mp hctrl
  have hsep_unfold := (costRadiallySeparated_def c).mp hc_sep
  have hfeas : ∀ z : n → ℝ,
      (Dynamics.hittingFeasible f (Dynamics.hittingLevelSet (linearTerminalCost P) M) z).Nonempty :=
    fun z ↦ hctrl' z (terminalEllipsoid P M) (zero_mem_interior_terminalEllipsoid P hM)
  obtain ⟨r, hr_pos, hr⟩ := terminalEllipsoid_contains_ball_of_pos (P := P) hM
  obtain ⟨η, hη_pos, hη⟩ := hsep_unfold r hr_pos
  have hfloor : ∃ δ > 0, ∀ x ∉ Dynamics.hittingLevelSet (linearTerminalCost P) M,
      ∀ u : m → ℝ, δ ≤ c x u := by
    refine ⟨η, hη_pos, fun x hx u ↦ ?_⟩
    refine hη x u ?_
    by_contra hlt
    push Not at hlt
    exact hx (hr x (by simpa [dist_zero_right] using hlt))
  exact Dynamics.exists_mem_hittingLevelSet_of_outerBellman hB_out hfeas hc.nonneg hfloor x₀

private lemma composite_isDiscreteGAS_of_ellipsoid_invariant [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {c : (n → ℝ) → (m → ℝ) → ℝ}
    {P : Matrix n n ℝ} (hP_pos : P.PosDef)
    {π_loc π_out : (n → ℝ) → (m → ℝ)} {M : ℝ} (hM_pos : 0 < M)
    [DecidablePred (· ∈ terminalEllipsoid P M)]
    (hf0 : f 0 (π_loc 0) = 0)
    (hc : CostPositiveDefinite c) (hc_sep : CostRadiallySeparated c)
    (hctrl : GlobalFiniteTimeControllable f)
    (h0_int : (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet (linearTerminalCost P) M))
    (hΩ_pinv : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_loc x)) Set.univ
      (Dynamics.hittingLevelSet (linearTerminalCost P) M))
    (hW_dec : ∀ r > 0, ∃ η > 0,
      ∀ x ∈ Dynamics.hittingLevelSet (linearTerminalCost P) M, r ≤ ‖x‖ →
        η ≤ linearTerminalCost P x - linearTerminalCost P (f x (π_loc x)))
    (hB_out : ∀ x ∉ terminalEllipsoid P M,
      c x (π_out x) + acocpOptCost f c P M (f x (π_out x)) ≤ acocpOptCost f c P M x) :
    Dynamics.IsDiscreteGAS
      (fun x ↦ f x (if x ∈ terminalEllipsoid P M then π_loc x else π_out x)) := by
  obtain ⟨c_P, hcP_pos, hcP⟩ := posDef_quad_lower_bound hP_pos
  have hW_cont : ContinuousAt (linearTerminalCost P) 0 :=
    (continuous_linearTerminalCost P).continuousAt
  have hW0 : linearTerminalCost P 0 = 0 := by simp [linearTerminalCost_def]
  have hW_nn : ∀ x ∈ Dynamics.hittingLevelSet (linearTerminalCost P) M,
      0 ≤ linearTerminalCost P x := fun x _ ↦ by
    rw [linearTerminalCost_def]; exact posSemidef_quad_nonneg hP_pos.posSemidef x
  have hW_mono : ∀ x ∈ Dynamics.hittingLevelSet (linearTerminalCost P) M,
      linearTerminalCost P (f x (π_loc x)) ≤ linearTerminalCost P x := fun x hx ↦ by
    by_cases hx0 : x = 0
    · simp [hx0, hf0, hW0]
    · obtain ⟨_, _, hηx⟩ := hW_dec ‖x‖ (norm_pos_iff.mpr hx0)
      linarith [hηx x hx le_rfl]
  have hW_pos : ∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet (linearTerminalCost P) M,
      r ≤ ‖x‖ → η ≤ linearTerminalCost P x := fun r hr ↦
    ⟨c_P * r ^ 2, mul_pos hcP_pos (sq_pos_of_pos hr), fun x _ hxr ↦ by
      rw [linearTerminalCost_def]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hxr 2) hcP_pos.le).trans (hcP x)⟩
  exact Dynamics.isDiscreteGAS_compositePolicy h0_int hΩ_pinv.mapsTo hf0 hW_cont hW0 hW_nn
    hW_mono hW_pos hW_dec fun x₀ ↦ acocp_outer_finite_entry hc hc_sep hctrl P hM_pos hB_out x₀

/-- **Lemma 1, Part III (`\label{lemma:Bellman equation}`, Global Asymptotic Stability)**:
combining an outer AC-OCP Bellman policy `π_out` outside `Ω_M` with the local LQR policy `π_loc`
inside `Ω_M` (for `0 < M ≤ M₀`) renders the origin globally asymptotically stable
(`Dynamics.IsDiscreteGAS`) for the nonlinear system `f(x, u) = A x + B u + rem(x, u)`. -/
theorem acocp_composite_isDiscreteGAS [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P) (hP_pos : P.PosDef)
    {rem : (n → ℝ) → (m → ℝ) → (n → ℝ)} {C_rem r_loc : ℝ} (hr_loc : 0 < r_loc)
    (hrem_zero : rem 0 0 = 0)
    (hrem_bound : ∀ x : n → ℝ, ‖x‖ ≤ r_loc →
      ‖rem x (linearFeedbackPolicy A B R P x)‖ ≤ C_rem * ‖x‖ ^ 2)
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hc_sep : CostRadiallySeparated c) :
    let f : (n → ℝ) → (m → ℝ) → (n → ℝ) := fun x u ↦ A *ᵥ x + B *ᵥ u + rem x u
    let π_loc : (n → ℝ) → (m → ℝ) := linearFeedbackPolicy A B R P
    GlobalFiniteTimeControllable f →
    ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ → ∀ [DecidablePred (· ∈ terminalEllipsoid P M)],
      ∀ π_out : (n → ℝ) → (m → ℝ),
        (∀ x ∉ terminalEllipsoid P M,
          c x (π_out x) + acocpOptCost f c P M (f x (π_out x)) ≤ acocpOptCost f c P M x) →
        Dynamics.IsDiscreteGAS
          (fun x ↦ f x (if x ∈ terminalEllipsoid P M then π_loc x else π_out x)) := by
  intro f π_loc hctrl
  obtain ⟨M₀, hM₀_pos, hinv⟩ :=
    local_nonlinear_lqr_ellipsoid_invariant hQ hR hP hP_pos hr_loc hrem_bound
  refine ⟨M₀, hM₀_pos, fun M hM_pos hM_le _ π_out hB_out ↦ ?_⟩
  obtain ⟨h0_int, hΩ_pinv, hW_dec⟩ := hinv M hM_pos hM_le
  have hf0 : f 0 (π_loc 0) = 0 := by simp [f, π_loc, linearFeedbackPolicy_def, hrem_zero]
  exact composite_isDiscreteGAS_of_ellipsoid_invariant hP_pos hM_pos hf0 hc hc_sep hctrl
    h0_int hΩ_pinv hW_dec hB_out

/-- **Lemma 1, smooth-dynamics form**: directly from
Assumptions 1–3 (`f 0 0 = 0`, `ContDiffAt ℝ 2 (Function.uncurry f) (0, 0)`, `Q.PosDef`,
`R.PosDef`, `LinearizationControllable f`, `CostPositiveDefinite c`, `CostRadiallySeparated c`,
and `GlobalFiniteTimeControllable f`), there exists a unique positive-definite stabilizing DARE
solution `P` for the Jacobian linearization `(D_x f(0,0), D_u f(0,0))` such that for all
sufficiently small `M > 0` and any outer AC-OCP Bellman policy `π_out`, the composite switched
controller combining local LQR inside `Ω_M` with `π_out` outside `Ω_M` is globally asymptotically
stable (`Dynamics.IsDiscreteGAS`). -/
theorem acocp_composite_isDiscreteGAS_of_contDiff
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {c : (n → ℝ) → (m → ℝ) → ℝ}
    (hf0 : f 0 0 = 0)
    (hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0))
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hlin_ctrl : LinearizationControllable f)
    (hc : CostPositiveDefinite c) (hc_sep : CostRadiallySeparated c)
    (hctrl : GlobalFiniteTimeControllable f) :
    ∃! P : Matrix n n ℝ,
      Matrix.IsStabilizingDARE (linearizedStateMatrix f) (linearizedInputMatrix f) Q R P ∧
        P.PosDef ∧
        ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ → ∀ [DecidablePred (· ∈ terminalEllipsoid P M)],
          ∀ π_out : (n → ℝ) → (m → ℝ),
            (∀ x ∉ terminalEllipsoid P M,
              c x (π_out x) + acocpOptCost f c P M (f x (π_out x)) ≤ acocpOptCost f c P M x) →
            Dynamics.IsDiscreteGAS
              (fun x ↦ f x (if x ∈ terminalEllipsoid P M then
                linearFeedbackPolicy (linearizedStateMatrix f) (linearizedInputMatrix f) R P x
                else π_out x)) := by
  let A := linearizedStateMatrix f
  let B := linearizedInputMatrix f
  obtain ⟨P, ⟨hP, hP_pos⟩, huniq⟩ :=
    existsUnique_posDef_dare_of_posDef hQ hR ((linearizationControllable_def f).mp hlin_ctrl)
  refine ⟨P, ⟨hP, hP_pos, ?_⟩, fun P' hP' ↦ huniq P' ⟨hP'.1, hP'.2.1⟩⟩
  obtain ⟨M₀, hM₀_pos, hinv⟩ :=
    local_nonlinear_lqr_ellipsoid_invariant_of_contDiff hf0 hfsmooth hQ hR hP hP_pos
  have hW_eq : (fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) = linearTerminalCost P :=
    funext fun x ↦ (linearTerminalCost_def P x).symm
  have hπ_eq : (fun x : n → ℝ ↦ -(Matrix.lqrGain A B R P *ᵥ x)) =
      linearFeedbackPolicy A B R P :=
    funext fun x ↦ (linearFeedbackPolicy_def A B R P x).symm
  refine ⟨M₀, hM₀_pos, fun M hM_pos hM_le _ π_out hB_out ↦ ?_⟩
  obtain ⟨h0_int, hΩ_pinv, hW_dec⟩ := hinv M hM_pos hM_le
  rw [hW_eq] at h0_int hΩ_pinv hW_dec
  rw [hπ_eq] at hΩ_pinv hW_dec
  have hf0' : f 0 (linearFeedbackPolicy A B R P 0) = 0 := by
    simp [linearFeedbackPolicy_def, hf0]
  exact composite_isDiscreteGAS_of_ellipsoid_invariant hP_pos hM_pos hf0' hc hc_sep hctrl
    h0_int hΩ_pinv hW_dec hB_out

/-! ### 3. Assumption 4 extension -/

/-- Under Assumption 4 (`ForwardInvarianceAssumption`) with `0 < δ`, Assumption 1
(`CostPositiveDefinite c`), Assumption 2 (`GlobalFiniteTimeControllable f`), and
`0 ∈ interior (hittingLevelSet W M)`, any outer Bellman policy `π_out` drives every initial state
into `hittingLevelSet W M` in finite time. -/
theorem acocp_finite_entry_of_forwardInvariance {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} {W : (n → ℝ) → ℝ} {M δ : ℝ}
    {π_loc π_out : (n → ℝ) → (m → ℝ)}
    (hc : CostPositiveDefinite c) (hctrl : GlobalFiniteTimeControllable f)
    (h0_int : (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet W M))
    (hδ_pos : 0 < δ) (hfi : ForwardInvarianceAssumption f c W M δ π_loc)
    (hB_out : ∀ x ∉ Dynamics.hittingLevelSet W M,
      c x (π_out x) + Dynamics.hittingLevelValue f c W M (f x (π_out x)) ≤
        Dynamics.hittingLevelValue f c W M x)
    (x₀ : n → ℝ) :
    ∃ T : ℕ, (fun z ↦ f z (π_out z))^[T] x₀ ∈ Dynamics.hittingLevelSet W M := by
  have hctrl' := (globalFiniteTimeControllable_def f).mp hctrl
  have hfi' := (forwardInvarianceAssumption_def f c W M δ π_loc).mp hfi
  have hfeas : ∀ z : n → ℝ,
      (Dynamics.hittingFeasible f (Dynamics.hittingLevelSet W M) z).Nonempty :=
    fun z ↦ hctrl' z (Dynamics.hittingLevelSet W M) h0_int
  have hfloor : ∃ δ₀ > 0, ∀ x ∉ Dynamics.hittingLevelSet W M,
      ∀ u : m → ℝ, δ₀ ≤ c x u :=
    ⟨δ, hδ_pos, fun x hx u ↦ (hfi'.2.2 x hx u).le⟩
  exact Dynamics.exists_mem_hittingLevelSet_of_outerBellman hB_out hfeas hc.nonneg hfloor x₀

/-- Under Assumption 4 (`ForwardInvarianceAssumption`) with `0 < δ` and local Lyapunov decrease of
`W` on `hittingLevelSet W M` under `π_loc`, the composite switched policy renders the origin
globally asymptotically stable (`Dynamics.IsDiscreteGAS`) even without linear controllability. -/
theorem acocp_composite_isDiscreteGAS_of_forwardInvariance [Fintype n]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} {W : (n → ℝ) → ℝ} {M δ : ℝ}
    {Ω : Set (n → ℝ)} [DecidablePred (· ∈ Ω)]
    (hΩ_eq : Ω = Dynamics.hittingLevelSet W M)
    {π_loc π_out : (n → ℝ) → (m → ℝ)}
    (hc : CostPositiveDefinite c) (hctrl : GlobalFiniteTimeControllable f)
    (h0_int : (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet W M))
    (hδ_pos : 0 < δ) (hfi : ForwardInvarianceAssumption f c W M δ π_loc)
    (hf0 : f 0 (π_loc 0) = 0)
    (hW_cont : ContinuousAt W 0) (hW0 : W 0 = 0)
    (hW_nn : ∀ x ∈ Dynamics.hittingLevelSet W M, 0 ≤ W x)
    (hW_pos : ∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ → η ≤ W x)
    (hW_dec : ∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ →
      η ≤ W x - W (f x (π_loc x)))
    (hB_out : ∀ x ∉ Dynamics.hittingLevelSet W M,
      c x (π_out x) + Dynamics.hittingLevelValue f c W M (f x (π_out x)) ≤
        Dynamics.hittingLevelValue f c W M x) :
    Dynamics.IsDiscreteGAS (fun x ↦ f x (if x ∈ Ω then π_loc x else π_out x)) := by
  have hfi' := (forwardInvarianceAssumption_def f c W M δ π_loc).mp hfi
  have hW_mono : ∀ x ∈ Dynamics.hittingLevelSet W M, W (f x (π_loc x)) ≤ W x := fun x hx ↦ by
    by_cases hx0 : x = 0
    · simp [hx0, hf0, hW0]
    · obtain ⟨_, _, hηx⟩ := hW_dec ‖x‖ (norm_pos_iff.mpr hx0)
      linarith [hηx x hx le_rfl]
  subst hΩ_eq
  exact Dynamics.isDiscreteGAS_compositePolicy h0_int hfi'.1 hf0 hW_cont hW0 hW_nn hW_mono
    hW_pos hW_dec fun x₀ ↦
      acocp_finite_entry_of_forwardInvariance hc hctrl h0_int hδ_pos hfi hB_out x₀

/-- **Forward-invariance outer Bellman equation**: under
`ForwardInvarianceAssumption f c W M δ π_loc`, `CostPositiveDefinite c`,
`GlobalFiniteTimeControllable f`, and `0 ∈ interior (hittingLevelSet W M)`, the hitting-level value
`Dynamics.hittingLevelValue f c W M` satisfies the outer Bellman equation and the exterior cost
lower bound `M + δ` outside `hittingLevelSet W M`. -/
theorem acocp_outer_bellman_of_forwardInvariance {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {c : (n → ℝ) → (m → ℝ) → ℝ} {W : (n → ℝ) → ℝ} {M δ : ℝ}
    {π_loc : (n → ℝ) → (m → ℝ)}
    (hc : CostPositiveDefinite c) (hctrl : GlobalFiniteTimeControllable f)
    (h0_int : (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet W M))
    (hfi : ForwardInvarianceAssumption f c W M δ π_loc)
    {x : n → ℝ} (hx : x ∉ Dynamics.hittingLevelSet W M) :
    BddBelow (Set.range fun u : m → ℝ ↦
        c x u + Dynamics.hittingLevelValue f c W M (f x u)) ∧
      Dynamics.hittingLevelValue f c W M x =
        ⨅ u : m → ℝ, (c x u + Dynamics.hittingLevelValue f c W M (f x u)) ∧
      M + δ ≤ Dynamics.hittingLevelValue f c W M x := by
  have hctrl' := (globalFiniteTimeControllable_def f).mp hctrl
  have hfi' := (forwardInvarianceAssumption_def f c W M δ π_loc).mp hfi
  have hfeas : ∀ z : n → ℝ,
      (Dynamics.hittingFeasible f (Dynamics.hittingLevelSet W M) z).Nonempty :=
    fun z ↦ hctrl' z (Dynamics.hittingLevelSet W M) h0_int
  obtain ⟨hbdd, hbell⟩ := Dynamics.hittingLevelValue_eq_ciInf_of_notMem hfeas hc.nonneg hx
  refine ⟨hbdd, hbell, ?_⟩
  rw [Dynamics.hittingLevelValue_def]
  refine le_csInf ((hfeas x).image _) ?_
  rintro _ ⟨⟨T, u⟩, hTu, rfl⟩
  cases T with
  | zero => exact (hx hTu).elim
  | succ S =>
    dsimp only
    rw [Dynamics.hittingCost_succ]
    have hcu : δ < c x (u 0) := hfi'.2.2 x hx (u 0)
    have htail : M ≤ Dynamics.hittingCost f c W M (f x (u 0)) S (fun t ↦ u (t + 1)) := by
      rw [Dynamics.hittingCost_def]
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range S,
          c (Dynamics.autonomousRollout f (f x (u 0)) (fun t ↦ u (t + 1)) t) (u (t + 1)) :=
        Finset.sum_nonneg fun t _ ↦ hc.nonneg _ _
      linarith [le_max_right
        (W (Dynamics.autonomousRollout f (f x (u 0)) (fun t ↦ u (t + 1)) S)) M]
    linarith

end ACOCPTheorems

end Papers.arxiv_2510_08854

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.SymmetricQuadIntegrals
public import Papers.arxiv_2501_08657.RadialRepresentation
public import Papers.arxiv_2501_08657.Preliminaries
public import Papers.arxiv_2501_08657.OperatorCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Quantitative Minimum Principle, Strong Minimum Principle, and Cutoff Bounds

Formalizes the Section 2 minimum principles and the Section 3 half-space cutoff bounds from
Galise–Ishii (`arXiv:2501.08657`):

* `Papers.«arxiv-2501.08657».isMinOn_compact_of_lowerSemicontinuousOn`: infimum attainment on
  compact nonempty subsets for lower semicontinuous functions.
* `Papers.«arxiv-2501.08657».radialPosBarrierProfile`,
  `Papers.«arxiv-2501.08657».radialPosBarrier`, `Papers.«arxiv-2501.08657».prop_w`: explicit
  $C^3$ positive radial barrier with bounded derivatives up to order $3$ and strictly positive
  truncated fractional Laplacians outside the open unit ball.
* `Papers.«arxiv-2501.08657».extendedConst`, `Papers.«arxiv-2501.08657».prop_extended`:
  quantitative minimum comparison across concentric closed balls for nonnegative viscosity
  supersolutions of $\mathcal{I} u = 0$.
* `Papers.«arxiv-2501.08657».IsWellDefOpAt`,
  `Papers.«arxiv-2501.08657».IsWellDefViscositySupersol`,
  `Papers.«arxiv-2501.08657».strongMinimumPrinciple_wellDef`,
  `Papers.«arxiv-2501.08657».cutoff_lower_bound_pos_wellDef`: growth-free generalizations assuming
  well-definedness of $\mathcal{I}$ on patched test functions (supporting the remark after
  Proposition `\ref{1novprop1}`).
* `Papers.«arxiv-2501.08657».isViscositySupersol_zero_of_nonneg_pow`,
  `Papers.«arxiv-2501.08657».strongMinimumPrinciple`: strong minimum principle on open connected
  domains.
* `Papers.«arxiv-2501.08657».ballMinOne`, `Papers.«arxiv-2501.08657».ballMinTwo`,
  `Papers.«arxiv-2501.08657».cutoff_pointwise_bound`,
  `Papers.«arxiv-2501.08657».cutoff_lower_bound_nonpos`,
  `Papers.«arxiv-2501.08657».cutoff_lower_bound_pos`: half-space cutoff estimates for $M_1(R)$
  and $M_2(R)$.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): Proposition `\ref{w}` (`\eqref{0111eq1}`,
`\eqref{301224eq1}`–`\eqref{3110eq1}`), Proposition `\ref{extended}`, Remark `\ref{SMP}`, and
Section 3 cutoff bounds (`\eqref{0111peq1}`–`\eqref{0111peq3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Operator, semicontinuity, and translation helpers -/

section Helpers

/-- A lower semicontinuous function on $\Omega$ attains its infimum `sInf (u '' K)` on any
compact nonempty subset $K \subseteq \Omega$. -/
theorem isMinOn_compact_of_lowerSemicontinuousOn {E : Type*} [TopologicalSpace E]
    {u : E → ℝ} {Ω K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω)
    (hu : LowerSemicontinuousOn u Ω) :
    ∃ a ∈ K, IsMinOn u K a ∧ u a = sInf (u '' K) := by
  obtain ⟨a, haK, haMin⟩ := (hu.mono hKΩ).exists_isMinOn hKne hK
  refine ⟨a, haK, haMin, le_antisymm ?_ ?_⟩
  · exact le_csInf (hKne.image u) (by rintro _ ⟨x, hx, rfl⟩; exact haMin hx)
  · exact csInf_le ⟨u a, by rintro _ ⟨x, hx, rfl⟩; exact haMin hx⟩ (mem_image_of_mem u haK)

/-- Adding a constant to $u$ leaves `truncFracOp op s u x` unchanged. -/
theorem truncFracOp_add_const {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    truncFracOp op s (fun y ↦ u y + c) x = truncFracOp op s u x := by
  cases op with
  | min k =>
    simp only [truncFracOp_min, truncFracOpMin_def, frameSumOp_def, dirFracOp_add_const]
  | max k =>
    simp only [truncFracOp_max, truncFracOpMax_def, frameSumOp_def, dirFracOp_add_const]

/-- Restricting the domain of a viscosity supersolution preserves `IsViscositySupersol`. -/
theorem IsViscositySupersol.mono {N : ℕ} {op : TruncLapKind} {s : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s Ω₂ f u) (hΩ : Ω₁ ⊆ Ω₂) :
    IsViscositySupersol op s Ω₁ f u := by
  rw [isViscositySupersol_iff] at hu ⊢
  exact ⟨hu.1.mono hΩ, hu.2.1.mono hΩ,
    fun x₀ hx₀ r hr hball φ hφ hφ0 hφle ↦
      hu.2.2 x₀ (hΩ hx₀) r hr (hball.trans hΩ) φ hφ hφ0 hφle⟩

/-- Directional integrability and extremal boundedness expressing that `truncFracOp op s v x₀`
is well defined without requiring global sub-$2s$ growth (`MemGrowthSpaceOn`). -/
@[expose] def IsWellDefOpAt {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 →
    IntegrableOn (secondDiffIntegrand s ξ v x₀) (Set.Ioi 0)) ∧
  (∀ k, op = .min k →
    BddBelow (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ v x₀)) ∧
  (∀ k, op = .max k →
    BddAbove (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ v x₀))

/-- Growth-free viscosity supersolution condition assuming that `truncFracOp op s` is well defined
on every patched test function (`main.tex:798-802`). -/
@[expose] def IsWellDefViscositySupersol {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
  ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
      φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) →
      IsWellDefOpAt op s (patchOnBall u φ x₀ r) x₀ ∧
      truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀) ≤ 0

theorem IsViscositySupersol.toWellDef {N : ℕ} {op : TruncLapKind} {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s Ω f u) :
    IsWellDefViscositySupersol op s Ω f u := by
  refine ⟨hu.2.1, fun x₀ hx₀ r hr hball φ hφ hφ0 hφle ↦ ?_⟩
  have hvS : MemGrowthSpaceOn s Ω (patchOnBall u φ x₀ r) :=
    hu.1.patchOnBall hr hφ.continuousOn
  have hv_at : ContDiffAt ℝ 2 (patchOnBall u φ x₀ r) x₀ := by
    have hcd : ContDiffAt ℝ 2 φ x₀ :=
      (hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
        (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact patchOnBall_of_mem u φ hy
  obtain ⟨_, _, hqv⟩ := hasQuadDiffAt_of_contDiffAt hv_at
  refine ⟨⟨fun ξ hξ ↦ integrableOn_secondDiffIntegrand hs₀ hs₁ hvS hx₀ hqv hξ,
    fun k _ ↦ (bdd_range_frameSumOp hs₀ hs₁ hvS hx₀ hqv).1,
    fun k _ ↦ (bdd_range_frameSumOp hs₀ hs₁ hvS hx₀ hqv).2⟩,
    hu.2.2 x₀ hx₀ r hr hball φ hφ hφ0 hφle⟩

theorem IsWellDefViscositySupersol.mono {N : ℕ} {op : TruncLapKind} {s : ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s Ω₂ f u) (hΩ : Ω₁ ⊆ Ω₂) :
    IsWellDefViscositySupersol op s Ω₁ f u :=
  ⟨hu.1.mono hΩ, fun x₀ hx₀ r hr hball φ hφ hφ0 hφle ↦
    hu.2 x₀ (hΩ hx₀) r hr (hball.trans hΩ) φ hφ hφ0 hφle⟩

private theorem isWellDefOpAt_translate {N : ℕ} (op : TruncLapKind) (s : ℝ)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ z : EuclideanSpace ℝ (Fin N)}
    (hv : IsWellDefOpAt op s v (x₀ + z)) :
    IsWellDefOpAt op s (fun x ↦ v (x + z)) x₀ := by
  have hint_eq : ∀ ξ : EuclideanSpace ℝ (Fin N),
      secondDiffIntegrand s ξ (fun x ↦ v (x + z)) x₀ = secondDiffIntegrand s ξ v (x₀ + z) := by
    intro ξ; ext τ; simp only [secondDiffIntegrand_def]
    rw [add_right_comm x₀ (τ • ξ) z, show x₀ - τ • ξ + z = x₀ + z - τ • ξ by abel]
  have hsum_eq : ∀ k (ξ : TauCeti.finiteOrthonormalFrame ℝ k N),
      frameSumOp s ξ (fun x ↦ v (x + z)) x₀ = frameSumOp s ξ v (x₀ + z) := by
    intro k ξ; simp only [frameSumOp_def, dirFracOp_translate]
  refine ⟨fun ξ hξ ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hint_eq ξ]; exact hv.1 ξ hξ
  · simpa only [funext (hsum_eq k)] using hv.2.1 k hk
  · simpa only [funext (hsum_eq k)] using hv.2.2 k hk

private theorem truncFracOp_mono_at_wellDef {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω)
    (hu : MemGrowthSpaceOn s Ω u) (hv : IsWellDefOpAt op s v x₀)
    {r₁ M₁ : ℝ} (hqu : HasQuadDiffAt u x₀ r₁ M₁)
    (hle : ∀ y, u y ≤ v y) (heq : u x₀ = v x₀) :
    truncFracOp op s u x₀ ≤ truncFracOp op s v x₀ := by
  have hdir : ∀ {ξ : EuclideanSpace ℝ (Fin N)}, ‖ξ‖ = 1 →
      dirFracOp s ξ u x₀ ≤ dirFracOp s ξ v x₀ := fun {ξ} hξ ↦ by
    rw [dirFracOp_def, dirFracOp_def]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_secondDiffIntegrand hs₀ hs₁ hu hx₀ hqu hξ) (hv.1 _ hξ)
      measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_) (fracConst_pos hs₀ hs₁).le
    rw [secondDiffIntegrand_def, secondDiffIntegrand_def]
    exact div_le_div_of_nonneg_right (by linarith [hle (x₀ + τ • ξ), hle (x₀ - τ • ξ)])
      (Real.rpow_pos_of_pos hτ _).le
  cases op with
  | min k =>
    refine le_truncFracOpMin hkN fun ξ ↦ ?_
    refine (truncFracOpMin_le_frameSumOp hs₀ hs₁ hu hx₀ hqu ξ).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ hdir (norm_frameVec ξ i)
  | max k =>
    refine truncFracOpMax_le hkN fun ξ ↦ ?_
    refine le_trans ?_ (le_csSup (hv.2.2 k rfl) ⟨ξ, rfl⟩)
    exact Finset.sum_le_sum fun i _ ↦ hdir (norm_frameVec ξ i)

/-- Translation invariance of growth-free viscosity supersolutions of $\mathcal{I} u = 0$ on open
balls. -/
theorem isWellDefViscositySupersol_ball_translate {N : ℕ} {op : TruncLapKind} {s : ℝ}
    {z : EuclideanSpace ℝ (Fin N)} {r : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (Metric.ball z r) (fun _ _ ↦ 0) u) :
    IsWellDefViscositySupersol op s (Metric.ball 0 r) (fun _ _ ↦ 0) (fun x ↦ u (x + z)) := by
  have hmap : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
      x + z ∈ Metric.ball z r := fun x hx ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  refine ⟨hu.1.comp (continuous_id.add continuous_const).continuousOn hmap, ?_⟩
  intro x₀ hx₀ ρ hρ hball φ hφ hφ0 hφle
  have hsub : ∀ y ∈ Metric.ball (x₀ + z) ρ, y - z ∈ Metric.ball x₀ ρ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    simpa [sub_sub, add_comm z x₀] using hy
  have hball' : Metric.ball (x₀ + z) ρ ⊆ Metric.ball z r :=
    fun y hy ↦ by simpa only [sub_add_cancel] using hmap (y - z) (hball (hsub y hy))
  let φ' : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ (y - z)
  have hφ'_cd : ContDiffOn ℝ 2 φ' (Metric.closedBall (x₀ + z) ρ) := by
    have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin N) ↦ y - z)
        (Metric.closedBall (x₀ + z) ρ) (Metric.closedBall x₀ ρ) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      simpa [sub_sub, add_comm z x₀] using hy
    exact hφ.comp ((contDiff_id.sub contDiff_const).contDiffOn) hmaps
  have hφ'0 : φ' (x₀ + z) = u (x₀ + z) := by simp [φ', hφ0]
  have hφ'le : ∀ y ∈ Metric.ball (x₀ + z) ρ, φ' y ≤ u y := fun y hy ↦ by
    have hle := hφle (y - z) (hsub y hy)
    simpa [φ', sub_add_cancel] using hle
  have hpatch : patchOnBall (fun x ↦ u (x + z)) φ x₀ ρ =
      fun x ↦ patchOnBall u φ' (x₀ + z) ρ (x + z) := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ ρ
    · have hxz : x + z ∈ Metric.ball (x₀ + z) ρ := by
        simpa [Metric.mem_ball, dist_add_right] using hx
      rw [patchOnBall_of_mem _ _ hx, patchOnBall_of_mem _ _ hxz]
      simp [φ']
    · have hxz : x + z ∉ Metric.ball (x₀ + z) ρ := by
        simpa [Metric.mem_ball, dist_add_right] using hx
      rw [patchOnBall_of_notMem _ _ hx, patchOnBall_of_notMem _ _ hxz]
  obtain ⟨hwd, hineq⟩ := hu.2 (x₀ + z) (hmap x₀ hx₀) ρ hρ hball' φ' hφ'_cd hφ'0 hφ'le
  rw [hpatch, truncFracOp_translate]
  exact ⟨isWellDefOpAt_translate op s hwd, hineq⟩

/-- Translation invariance of viscosity supersolutions of $\mathcal{I} u = 0$ on open balls. -/
theorem isViscositySupersol_ball_translate {N : ℕ} {op : TruncLapKind} {s : ℝ}
    {z : EuclideanSpace ℝ (Fin N)} {r : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s (Metric.ball z r) (fun _ _ ↦ 0) u) :
    IsViscositySupersol op s (Metric.ball 0 r) (fun _ _ ↦ 0) (fun x ↦ u (x + z)) := by
  rw [isViscositySupersol_iff] at hu ⊢
  have hmap : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
      x + z ∈ Metric.ball z r := fun x hx ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  refine ⟨hu.1.translate hmap, hu.2.1.comp (continuous_id.add continuous_const).continuousOn hmap,
    ?_⟩
  intro x₀ hx₀ ρ hρ hball φ hφ hφ0 hφle
  have hsub : ∀ y ∈ Metric.ball (x₀ + z) ρ, y - z ∈ Metric.ball x₀ ρ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    simpa [sub_sub, add_comm z x₀] using hy
  have hball' : Metric.ball (x₀ + z) ρ ⊆ Metric.ball z r :=
    fun y hy ↦ by simpa only [sub_add_cancel] using hmap (y - z) (hball (hsub y hy))
  let φ' : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ (y - z)
  have hφ'_cd : ContDiffOn ℝ 2 φ' (Metric.closedBall (x₀ + z) ρ) := by
    have hmaps : MapsTo (fun y : EuclideanSpace ℝ (Fin N) ↦ y - z)
        (Metric.closedBall (x₀ + z) ρ) (Metric.closedBall x₀ ρ) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      simpa [sub_sub, add_comm z x₀] using hy
    exact hφ.comp ((contDiff_id.sub contDiff_const).contDiffOn) hmaps
  have hφ'0 : φ' (x₀ + z) = u (x₀ + z) := by simp [φ', hφ0]
  have hφ'le : ∀ y ∈ Metric.ball (x₀ + z) ρ, φ' y ≤ u y := fun y hy ↦ by
    have hle := hφle (y - z) (hsub y hy)
    simpa [φ', sub_add_cancel] using hle
  have hpatch : patchOnBall (fun x ↦ u (x + z)) φ x₀ ρ =
      fun x ↦ patchOnBall u φ' (x₀ + z) ρ (x + z) := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ ρ
    · have hxz : x + z ∈ Metric.ball (x₀ + z) ρ := by
        simpa [Metric.mem_ball, dist_add_right] using hx
      rw [patchOnBall_of_mem _ _ hx, patchOnBall_of_mem _ _ hxz]
      simp [φ']
    · have hxz : x + z ∉ Metric.ball (x₀ + z) ρ := by
        simpa [Metric.mem_ball, dist_add_right] using hx
      rw [patchOnBall_of_notMem _ _ hx, patchOnBall_of_notMem _ _ hxz]
  rw [hpatch, truncFracOp_translate]
  exact hu.2.2 (x₀ + z) (hmap x₀ hx₀) ρ hρ hball' φ' hφ'_cd hφ'0 hφ'le

private lemma rank_bounds_of_admissible {N : ℕ} (hN : 1 ≤ N) {op : TruncLapKind}
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) :
    1 ≤ op.rank ∧ op.rank ≤ N := by
  rcases hop with rfl | ⟨k, rfl, hk₁, hkN⟩
  · exact ⟨hN, le_rfl⟩
  · exact ⟨hk₁, hkN⟩

end Helpers

/-! ### Smooth radial positive barrier -/

section RadialBarrier

/-- Radial profile $r \mapsto \mathrm{radialPosProfile}\,(1/2)\,(\tilde\gamma(N,s) + 1)\,(r^2)$
for the barrier $w$. -/
@[expose] def radialPosBarrierProfile (N : ℕ) (s r : ℝ) : ℝ :=
  radialPosProfile (1 / 2) (gammaTilde N s + 1) (r ^ 2)

theorem radialPosBarrierProfile_def (N : ℕ) (s r : ℝ) :
    radialPosBarrierProfile N s r = radialPosProfile (1 / 2) (gammaTilde N s + 1) (r ^ 2) := rfl

/-- Explicit $C^3$ positive radial barrier $w(x) = w_{\mathrm{rad}}(|x|)$ for the truncated
fractional operators $\mathcal{I}^-_N$ and $\mathcal{I}^+_k$. -/
@[expose] def radialPosBarrier {N : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  radialPosFun (1 / 2) (gammaTilde N s + 1) x

theorem radialPosBarrier_def {N : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialPosBarrier s x = radialPosFun (1 / 2) (gammaTilde N s + 1) x := rfl

theorem radialPosBarrier_eq_profile {N : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialPosBarrier s x = radialPosBarrierProfile N s ‖x‖ := by
  rw [radialPosBarrier_def, radialPosFun_def, radialPosBarrierProfile_def]

theorem radialPosBarrier_pos {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < radialPosBarrier s x := by
  have hγ : 0 < gammaTilde N s + 1 := by linarith [(gammaTilde_spec hN hs₀ hs₁).1]
  rw [radialPosBarrier_def]
  exact radialPosFun_pos (by norm_num) hγ x

theorem contDiff_radialPosBarrier {N : ℕ} (s : ℝ) :
    ContDiff ℝ 3 (radialPosBarrier (N := N) s) := by
  rw [show (radialPosBarrier (N := N) s) = radialPosFun (1 / 2) (gammaTilde N s + 1) from
    funext (radialPosBarrier_def s)]
  exact contDiff_radialPosFun (by norm_num)

theorem continuous_radialPosBarrierProfile (N : ℕ) (s : ℝ) :
    Continuous (radialPosBarrierProfile N s) := by
  have h : radialPosBarrierProfile N s =
      fun r ↦ radialPosProfile (1 / 2) (gammaTilde N s + 1) (r ^ 2) :=
    funext (radialPosBarrierProfile_def N s)
  rw [h]
  exact (contDiff_radialPosProfile (r₀ := 1 / 2) (γ := gammaTilde N s + 1)
    (by norm_num)).continuous.comp (continuous_pow 2)

theorem exists_bound_iteratedFDeriv_radialPosBarrier {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {m : ℕ} (hm : m ≤ 3) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N),
      ‖iteratedFDeriv ℝ m (radialPosBarrier s) x‖ ≤ M := by
  have hγ : 0 < gammaTilde N s + 1 := by linarith [(gammaTilde_spec hN hs₀ hs₁).1]
  simpa only [show radialPosBarrier (N := N) s = radialPosFun (1 / 2) (gammaTilde N s + 1) from
    funext (radialPosBarrier_def s)] using
    exists_bound_iteratedFDeriv_radialPosFun (N := N) (by norm_num) hγ hm

theorem strictAntiOn_radialPosBarrierProfile {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictAntiOn (radialPosBarrierProfile N s) (Set.Ici 0) := by
  have hγ : 0 < gammaTilde N s + 1 := by linarith [(gammaTilde_spec hN hs₀ hs₁).1]
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [radialPosBarrierProfile_def, radialPosBarrierProfile_def]
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [mem_Ici.1 hr₁, mem_Ici.1 hr₂]
  exact strictAntiOn_radialPosProfile (by norm_num) hγ (sq_nonneg r₁) (sq_nonneg r₂) hsq

theorem truncFracOp_radialPosBarrier_pos {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 ≤ ‖x‖) :
    0 < truncFracOp op s (radialPosBarrier s) x := by
  have hspec := gammaTilde_spec hN hs₀ hs₁
  set γ : ℝ := gammaTilde N s + 1
  have hγ_pos : 0 < γ := by linarith [hspec.1]
  have hc_pos : 0 < cRadial N s γ := hspec.2.2.2 γ (by linarith)
  let g : ℝ → ℝ := radialPosProfile (1 / 2) γ
  have hw_eq : radialPosBarrier (N := N) s = fun z ↦ g (‖z‖ ^ 2) :=
    funext fun z ↦ by rw [radialPosBarrier_def, radialPosFun_def]
  have hg_cd : ContDiff ℝ 2 g := (contDiff_radialPosProfile (by norm_num)).of_le (by norm_num)
  have hg_anti : StrictAntiOn g (Set.Ici 0) := strictAntiOn_radialPosProfile (by norm_num) hγ_pos
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g := convexOn_radialPosProfile (by norm_num) hγ_pos
  have hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)) :=
    convexOn_deriv_deriv_radialPosProfile (by norm_num) hγ_pos
  have hw_mem : MemGrowthSpaceOn s (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
      (fun z ↦ g (‖z‖ ^ 2)) := by
    obtain ⟨M, hM⟩ := exists_bound_radialPosFun (N := N) (r₀ := 1 / 2) (by norm_num) hγ_pos
    exact MemGrowthSpaceOn.of_bounded hs₀ (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
      ((contDiff_radialPosFun (N := N) (r₀ := 1 / 2) (γ := γ)
        (by norm_num)).continuous.measurable)
      hM
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hxr : 0 < ‖x‖ := by linarith
  have hN1 : 1 ≤ N := by omega
  have hmin_pos : 0 < truncFracOpMin N s (radialPosBarrier s) x := by
    rw [hw_eq, truncFracOpMin_N_radial hN1 hs₀ hs₁ hg_cd hg2_conv hw_mem (mem_univ x) hx0]
    have ha2 : (2 / Real.sqrt N) ^ 2 ≤ 2 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      rw [div_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by linarith)]
      linarith
    have hx2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    have hcongr : Set.EqOn
        (fun τ : ℝ ↦ (g (‖x‖ ^ 2 * (1 + τ ^ 2 + 2 * τ * (1 / Real.sqrt N))) +
          g (‖x‖ ^ 2 * (1 + τ ^ 2 - 2 * τ * (1 / Real.sqrt N))) - 2 * g (‖x‖ ^ 2)) /
          τ ^ (1 + 2 * s))
        (fun τ : ℝ ↦ ((‖x‖ ^ 2 * (1 + τ ^ 2 + 2 * τ * (1 / Real.sqrt N))) ^ (-γ / 2) +
          (‖x‖ ^ 2 * (1 + τ ^ 2 - 2 * τ * (1 / Real.sqrt N))) ^ (-γ / 2) -
          2 * (‖x‖ ^ 2) ^ (-γ / 2)) / τ ^ (1 + 2 * s)) (Set.Ioi 0) := by
      intro τ _
      have hp : 1 / 2 ≤ 1 + τ ^ 2 + (2 / Real.sqrt N) * τ := quad_ge_half ha2 τ
      have hm : 1 / 2 ≤ 1 + τ ^ 2 + (2 / Real.sqrt N) * (-τ) := by
        simpa using quad_ge_half ha2 (-τ)
      have hp' : 1 / 2 ≤ ‖x‖ ^ 2 * (1 + τ ^ 2 + 2 * τ * (1 / Real.sqrt N)) := by
        nlinarith [show 1 + τ ^ 2 + 2 * τ * (1 / Real.sqrt N) =
          1 + τ ^ 2 + (2 / Real.sqrt N) * τ by ring]
      have hm' : 1 / 2 ≤ ‖x‖ ^ 2 * (1 + τ ^ 2 - 2 * τ * (1 / Real.sqrt N)) := by
        nlinarith [show 1 + τ ^ 2 - 2 * τ * (1 / Real.sqrt N) =
          1 + τ ^ 2 + (2 / Real.sqrt N) * (-τ) by ring]
      dsimp only
      rw [show g = radialPosProfile (1 / 2) γ from rfl, radialPosProfile_of_ge hp',
        radialPosProfile_of_ge hm', radialPosProfile_of_ge (by linarith : (1 / 2 : ℝ) ≤ ‖x‖ ^ 2)]
    rw [radialDirIntegral_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
      radialIntegral_rpow_eq_cRadial hN hxr γ]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    exact mul_pos hN_pos (mul_pos (mul_pos (fracConst_pos hs₀ hs₁) hc_pos)
      (Real.rpow_pos_of_pos hxr _))
  rcases hop with rfl | ⟨k, rfl, hk₁, hkN⟩
  · simpa [truncFracOp_min] using hmin_pos
  · rw [truncFracOp_max]
    have hle := truncFracOpMin_N_le_truncFracOpMax hk₁ hkN hs₀ hs₁ hg_cd hg_anti hg_conv hg2_conv
      hw_mem (mem_univ x) hx0
    rw [← hw_eq] at hle
    exact lt_of_lt_of_le hmin_pos hle

/-- Existence of a positive $C^3$ radial function with bounded derivatives up to order $3$,
strictly decreasing radial profile on $[0, \infty)$, and strictly positive fractional truncated
Laplacians outside the open unit ball. -/
theorem prop_w {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ) (wRad : ℝ → ℝ),
      (∀ x, w x = wRad ‖x‖) ∧
      (∀ x, 0 < w x) ∧
      ContDiff ℝ 3 w ∧
      (∀ m : ℕ, m ≤ 3 → ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ m w x‖ ≤ M) ∧
      StrictAntiOn wRad (Set.Ici 0) ∧
      (∀ op : TruncLapKind,
        (op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) →
        ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → 0 < truncFracOp op s w x) :=
  ⟨radialPosBarrier s, radialPosBarrierProfile N s,
    radialPosBarrier_eq_profile s, radialPosBarrier_pos hN hs₀ hs₁,
    contDiff_radialPosBarrier s,
    fun _ hm ↦ exists_bound_iteratedFDeriv_radialPosBarrier hN hs₀ hs₁ hm,
    strictAntiOn_radialPosBarrierProfile hN hs₀ hs₁,
    fun op hop _ hx ↦ truncFracOp_radialPosBarrier_pos hN hs₀ hs₁ op hop hx⟩

end RadialBarrier

/-! ### Quantitative minimum comparison and strong minimum principle -/

section StrongMinPrinciple

/-- Constant $(w_{\mathrm{rad}}(2) - w_{\mathrm{rad}}(4)) / (w_{\mathrm{rad}}(0) -
w_{\mathrm{rad}}(4))$ in the quantitative minimum principle on concentric balls. -/
@[expose] def extendedConst (N : ℕ) (s : ℝ) : ℝ :=
  (radialPosBarrierProfile N s 2 - radialPosBarrierProfile N s 4) /
    (radialPosBarrierProfile N s 0 - radialPosBarrierProfile N s 4)

theorem extendedConst_def (N : ℕ) (s : ℝ) :
    extendedConst N s =
      (radialPosBarrierProfile N s 2 - radialPosBarrierProfile N s 4) /
        (radialPosBarrierProfile N s 0 - radialPosBarrierProfile N s 4) := rfl

theorem extendedConst_pos {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < extendedConst N s := by
  have hanti := strictAntiOn_radialPosBarrierProfile hN hs₀ hs₁
  have h24 : radialPosBarrierProfile N s 4 < radialPosBarrierProfile N s 2 :=
    hanti (by norm_num) (by norm_num) (by norm_num)
  have h04 : radialPosBarrierProfile N s 4 < radialPosBarrierProfile N s 0 :=
    hanti (by norm_num) (by norm_num) (by norm_num)
  rw [extendedConst_def]
  exact div_pos (sub_pos.2 h24) (sub_pos.2 h04)

private theorem prop_extended_zero_wellDef {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {R : ℝ} (hR : 0 < R) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s (Metric.ball 0 (2 * R)) (fun _ _ ↦ 0) u)
    (hu_nn : ∀ x, 0 ≤ u x) :
    extendedConst N s * sInf (u '' Metric.closedBall 0 (R / 2)) ≤
      sInf (u '' Metric.closedBall 0 R) := by
  have hkN : op.rank ≤ N := (rank_bounds_of_admissible (by omega) hop).2
  let w := radialPosBarrier (N := N) s
  let wRad := radialPosBarrierProfile N s
  have hw_anti : StrictAntiOn wRad (Set.Ici 0) :=
    strictAntiOn_radialPosBarrierProfile hN hs₀ hs₁
  have hw_cont : Continuous wRad := continuous_radialPosBarrierProfile N s
  have hw_cd : ContDiff ℝ 3 w := contDiff_radialPosBarrier s
  have hw_pos : ∀ x, 0 < w x := radialPosBarrier_pos hN hs₀ hs₁
  have hw_pos_op : ∀ x, 1 ≤ ‖x‖ → 0 < truncFracOp op s w x :=
    fun _ hx ↦ truncFracOp_radialPosBarrier_pos hN hs₀ hs₁ op hop hx
  have h04 : 0 < wRad 0 - wRad 4 :=
    sub_pos.2 (hw_anti (by norm_num) (by norm_num) (by norm_num))
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w ((2 / R) • x)
  let φRad : ℝ → ℝ := fun r ↦ (wRad (2 * r / R) - wRad 4) / (wRad 0 - wRad 4)
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ψ x - wRad 4) / (wRad 0 - wRad 4)
  have hφ_rad : ∀ x, φ x = φRad ‖x‖ := fun x ↦ by
    simp only [φ, φRad, ψ, w, wRad, radialPosBarrier_eq_profile, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / R)]
    congr 3; ring
  have hφ0 : φRad 0 = 1 := by simp [φRad, div_self h04.ne']
  have hφR : φRad R = extendedConst N s := by
    simp [φRad, extendedConst_def, wRad, show 2 * R / R = 2 by field_simp]
  have hφ2R : φRad (2 * R) = 0 := by
    simp [φRad, show 2 * (2 * R) / R = 4 by field_simp; ring]
  have hφ_anti : StrictAntiOn φRad (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    dsimp only [φRad]
    refine div_lt_div_of_pos_right (sub_lt_sub_right ?_ _) h04
    exact hw_anti (div_nonneg (mul_nonneg zero_le_two (mem_Ici.1 hr₁)) hR.le)
      (div_nonneg (mul_nonneg zero_le_two (mem_Ici.1 hr₂)) hR.le) (by gcongr)
  have hφ_cont : Continuous φRad :=
    ((hw_cont.comp ((continuous_const.mul continuous_id).div_const R)).sub
      continuous_const).div_const _
  have hφ_cd2 : ContDiff ℝ 2 φ := by
    have hψ_cd : ContDiff ℝ 3 ψ := hw_cd.comp (contDiff_id.const_smul (2 / R))
    exact ((hψ_cd.sub contDiff_const).div_const (wRad 0 - wRad 4)).of_le (by norm_num)
  have hφ_bd : ∀ x, |φ x| ≤ (wRad 0 + |wRad 4|) / (wRad 0 - wRad 4) := fun x ↦ by
    have hw_rad : ∀ y, w y = wRad ‖y‖ := radialPosBarrier_eq_profile s
    have hw_le : |w ((2 / R) • x)| ≤ wRad 0 := by
      have hw0 : 0 < w ((2 / R) • x) := hw_pos _
      rw [abs_of_pos hw0, hw_rad]
      exact hw_anti.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (norm_nonneg _)) (norm_nonneg _)
    rw [show φ x = (w ((2 / R) • x) - wRad 4) / (wRad 0 - wRad 4) from rfl, abs_div,
      abs_of_pos h04]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) h04.le
  have hφ_mem : MemGrowthSpaceOn s (Metric.ball 0 (2 * R)) φ :=
    MemGrowthSpaceOn.of_bounded hs₀ (Metric.ball 0 (2 * R)) hφ_cd2.continuous.measurable hφ_bd
  have hφ_op : ∀ x, R / 2 ≤ ‖x‖ → 0 < truncFracOp op s φ x := fun x hx ↦ by
    have hψ_op : 0 < truncFracOp op s ψ x := by
      rw [show ψ = fun y ↦ w ((2 / R) • y) from rfl, truncFracOp_rescale op hkN (by positivity)]
      refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hw_pos_op _ ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_div_cancel₀ (2 : ℝ) hR.ne']
    have hφ_eq : φ = fun y ↦ (wRad 0 - wRad 4)⁻¹ * (ψ y + (-wRad 4)) := funext fun y ↦ by
      simp [φ, div_eq_inv_mul, sub_eq_add_neg]
    rw [hφ_eq, truncFracOp_smul_nonneg op hkN (inv_nonneg.2 h04.le), truncFracOp_add_const]
    exact mul_pos (inv_pos.2 h04) hψ_op
  have hsub_half :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2) ⊆ Metric.ball 0 (2 * R) :=
    Metric.closedBall_subset_ball (by linarith)
  have hsub_one : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R ⊆ Metric.ball 0 (2 * R) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨x_half, hx_half_mem, hx_half_min, hx_half_eq⟩ :=
    isMinOn_compact_of_lowerSemicontinuousOn (isCompact_closedBall 0 (R / 2))
      ⟨0, mem_closedBall_self (by positivity)⟩ hsub_half hu.1
  obtain ⟨x_one, hx_one_mem, _, hx_one_eq⟩ :=
    isMinOn_compact_of_lowerSemicontinuousOn (isCompact_closedBall 0 R)
      ⟨0, mem_closedBall_self hR.le⟩ hsub_one hu.1
  set M_half := sInf (u '' Metric.closedBall 0 (R / 2))
  set M_one := sInf (u '' Metric.closedBall 0 R)
  have hM_half_nn : 0 ≤ M_half := by rw [← hx_half_eq]; exact hu_nn x_half
  rcases eq_or_lt_of_le hM_half_nn with hM0 | hM_pos
  · rw [← hM0, mul_zero, ← hx_one_eq]
    exact hu_nn x_one
  · let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ M_half * φ x
    have hv_ge : ∀ x, v x ≤ u x := by
      by_contra hnot
      push Not at hnot
      obtain ⟨y, hy⟩ := hnot
      have hy_gt : R / 2 < ‖y‖ := by
        by_contra hle
        rw [not_lt] at hle
        have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hle
        have huy : M_half ≤ u y := by rw [← hx_half_eq]; exact hx_half_min hy_mem
        have hφy : φ y ≤ 1 := by
          rw [hφ_rad, ← hφ0]
          exact hφ_anti.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (norm_nonneg y)) (norm_nonneg y)
        have hvy : v y ≤ M_half := by simpa [v] using mul_le_mul_of_nonneg_left hφy hM_pos.le
        linarith
      have hy_lt : ‖y‖ < 2 * R := by
        by_contra hge
        rw [not_lt] at hge
        have hφy : φ y ≤ 0 := by
          rw [hφ_rad, ← hφ2R]
          exact hφ_anti.antitoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (norm_nonneg y)) hge
        have hvy : v y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM_pos.le hφy
        linarith [hu_nn y]
      set δ : ℝ := (v y - u y) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hv_cont2R : ContinuousAt (fun r ↦ M_half * φRad r) (2 * R) :=
        (continuousAt_const.mul hφ_cont.continuousAt)
      obtain ⟨ε, hε, hε_bd⟩ := Metric.continuousAt_iff.1 hv_cont2R δ hδ
      set ρ : ℝ := max ‖y‖ (2 * R - min R (ε / 2))
      have hmin_pos : 0 < min R (ε / 2) := lt_min hR (half_pos hε)
      have hρ_gt : R / 2 < ρ := lt_of_lt_of_le hy_gt (le_max_left _ _)
      have hρ_lt : ρ < 2 * R := max_lt hy_lt (by linarith)
      have hK_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ρ ⊆ Metric.ball 0 (2 * R) :=
        Metric.closedBall_subset_ball hρ_lt
      have hlsc_sub : LowerSemicontinuousOn (fun x ↦ u x - v x) (Metric.ball 0 (2 * R)) := by
        have hv_lsc : LowerSemicontinuousOn (fun x ↦ -v x) (Metric.ball 0 (2 * R)) :=
          ((continuous_const.mul hφ_cd2.continuous).neg).continuousOn.lowerSemicontinuousOn
        simpa [sub_eq_add_neg] using hu.1.add hv_lsc
      have hyK : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_max_left ‖y‖ (2 * R - min R (ε / 2))
      obtain ⟨x_R, hx_R_mem, hx_R_min, _⟩ :=
        isMinOn_compact_of_lowerSemicontinuousOn (isCompact_closedBall 0 ρ)
          ⟨y, hyK⟩ hK_sub hlsc_sub
      have hx_R_neg : u x_R - v x_R < 0 := lt_of_le_of_lt (hx_R_min hyK) (by linarith)
      have hx_R_gt : R / 2 < ‖x_R‖ := by
        by_contra hle
        rw [not_lt] at hle
        have hx_mem : x_R ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hle
        have hux : M_half ≤ u x_R := by rw [← hx_half_eq]; exact hx_half_min hx_mem
        have hφx : φ x_R ≤ 1 := by
          rw [hφ_rad, ← hφ0]
          exact hφ_anti.antitoneOn (mem_Ici.2 le_rfl)
            (mem_Ici.2 (norm_nonneg x_R)) (norm_nonneg x_R)
        have hvx : v x_R ≤ M_half := by simpa [v] using mul_le_mul_of_nonneg_left hφx hM_pos.le
        linarith
      have hx_R_ball : x_R ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) :=
        hK_sub hx_R_mem
      have hmin_all : ∀ x, u x_R - v x_R ≤ u x - v x := fun x ↦ by
        by_cases hxK : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) ρ
        · exact hx_R_min hxK
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
          by_cases hx2R : 2 * R ≤ ‖x‖
          · have hφx : φ x ≤ 0 := by
              rw [hφ_rad, ← hφ2R]
              exact hφ_anti.antitoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (norm_nonneg x)) hx2R
            have hvx : v x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM_pos.le hφx
            linarith [hu_nn x]
          · rw [not_le] at hx2R
            have hx_near : dist ‖x‖ (2 * R) < ε := by
              rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
              have hρ_right : 2 * R - min R (ε / 2) ≤ ρ := le_max_right _ _
              linarith [min_le_right R (ε / 2)]
            have hv_small : v x < δ := by
              have hb := hε_bd hx_near
              rw [Real.dist_eq, hφ2R, mul_zero, sub_zero, ← hφ_rad] at hb
              exact (le_abs_self _).trans_lt hb
            have hle_y : u x_R - v x_R ≤ u y - v y := hx_R_min hyK
            have hu_y_eq : u y - v y = -2 * δ := by dsimp [δ]; ring
            linarith [hu_nn x]
      have hx_R_norm : ‖x_R‖ < 2 * R := by
        simpa [Metric.mem_ball, dist_zero_right] using hx_R_ball
      set r_test : ℝ := (2 * R - ‖x_R‖) / 2
      have hr_test : 0 < r_test := by dsimp [r_test]; linarith
      have hball_test : Metric.ball x_R r_test ⊆ Metric.ball 0 (2 * R) := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have htri : ‖x‖ ≤ ‖x - x_R‖ + ‖x_R‖ := norm_le_norm_sub_add x x_R
        dsimp [r_test] at hx
        linarith
      let φ_test : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ v x + (u x_R - v x_R)
      have hφ_test_cd : ContDiffOn ℝ 2 φ_test (Metric.closedBall x_R r_test) :=
        ((contDiff_const.mul hφ_cd2).add contDiff_const).contDiffOn
      have hφ_test0 : φ_test x_R = u x_R := by dsimp [φ_test]; ring
      have hφ_test_le_all : ∀ x, φ_test x ≤ u x := fun x ↦ by
        dsimp [φ_test]; linarith [hmin_all x]
      obtain ⟨hwd, hvisc⟩ := hu.2 x_R hx_R_ball r_test hr_test hball_test φ_test hφ_test_cd
        hφ_test0 fun x _ ↦ hφ_test_le_all x
      have hpatch_ge : ∀ x, φ_test x ≤ patchOnBall u φ_test x_R r_test x := fun x ↦ by
        by_cases hx : x ∈ Metric.ball x_R r_test
        · rw [patchOnBall_of_mem _ _ hx]
        · rw [patchOnBall_of_notMem _ _ hx]; exact hφ_test_le_all x
      have hpatch_eq : φ_test x_R = patchOnBall u φ_test x_R r_test x_R := by
        rw [patchOnBall_of_mem _ _ (mem_ball_self hr_test)]
      have hφ_test_mem : MemGrowthSpaceOn s (Metric.ball 0 (2 * R)) φ_test :=
        (hφ_mem.smul M_half).add_const (u x_R - v x_R)
      obtain ⟨r₁, M₁, hq1⟩ := hasQuadDiffAt_of_contDiffAt
        ((contDiff_const.mul hφ_cd2).add contDiff_const).contDiffAt
      have hmono := truncFracOp_mono_at_wellDef op hkN hs₀ hs₁ hx_R_ball hφ_test_mem hwd hq1
        hpatch_ge hpatch_eq
      have hval : truncFracOp op s φ_test x_R = M_half * truncFracOp op s φ x_R := by
        dsimp [φ_test, v]
        rw [truncFracOp_add_const, truncFracOp_smul_nonneg op hkN hM_pos.le]
      have hpos : 0 < truncFracOp op s φ_test x_R := by
        rw [hval]
        exact mul_pos hM_pos (hφ_op x_R hx_R_gt.le)
      linarith
    have hx_one_norm : ‖x_one‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_one_mem
    have hφ_le : extendedConst N s ≤ φ x_one := by
      rw [hφ_rad, ← hφR]
      exact hφ_anti.antitoneOn (mem_Ici.2 (norm_nonneg x_one)) (mem_Ici.2 hR.le) hx_one_norm
    have hmul : extendedConst N s * M_half ≤ M_half * φ x_one := by
      rw [mul_comm (extendedConst N s) M_half]
      exact mul_le_mul_of_nonneg_left hφ_le hM_pos.le
    rw [← hx_one_eq]
    exact hmul.trans (hv_ge x_one)

/-- Quantitative minimum comparison across concentric closed balls using `extendedConst N s`
without requiring global sub-$2s$ growth (`IsWellDefViscositySupersol`). -/
theorem prop_extended_const_wellDef {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {R : ℝ} (hR : 0 < R) (z : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : IsWellDefViscositySupersol op s (Metric.ball z (2 * R)) (fun _ _ ↦ 0) u)
    (hu_nn : ∀ x, 0 ≤ u x) :
    extendedConst N s * sInf (u '' Metric.closedBall z (R / 2)) ≤
      sInf (u '' Metric.closedBall z R) := by
  let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u (x + z)
  have hu₀ : IsWellDefViscositySupersol op s (Metric.ball 0 (2 * R)) (fun _ _ ↦ 0) u₀ :=
    isWellDefViscositySupersol_ball_translate hu
  have himg : ∀ ρ : ℝ, u₀ '' Metric.closedBall 0 ρ = u '' Metric.closedBall z ρ := fun ρ ↦ by
    ext y
    simp only [mem_image, Metric.mem_closedBall, dist_eq_norm, u₀]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + z, by simpa using hx, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w - z, by simpa [sub_zero] using hw, by simp⟩
  have hres := prop_extended_zero_wellDef hN hs₀ hs₁ op hop hR hu₀ (fun x ↦ hu_nn (x + z))
  rwa [himg (R / 2), himg R] at hres

/-- Quantitative minimum comparison across concentric closed balls using `extendedConst N s`. -/
theorem prop_extended_const {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {R : ℝ} (hR : 0 < R) (z : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : IsViscositySupersol op s (Metric.ball z (2 * R)) (fun _ _ ↦ 0) u)
    (hu_nn : ∀ x, 0 ≤ u x) :
    extendedConst N s * sInf (u '' Metric.closedBall z (R / 2)) ≤
      sInf (u '' Metric.closedBall z R) :=
  prop_extended_const_wellDef hN hs₀ hs₁ op hop hR z u (hu.toWellDef hs₀ hs₁) hu_nn

/-- Growth-free quantitative minimum comparison across concentric closed balls for nonnegative
viscosity supersolutions of $\mathcal{I} u = 0$. -/
theorem prop_extended_wellDef {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) :
    ∃ c > 0, ∀ (R : ℝ), 0 < R → ∀ (z : EuclideanSpace ℝ (Fin N))
      (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsWellDefViscositySupersol op s (Metric.ball z (2 * R)) (fun _ _ ↦ 0) u →
      (∀ x, 0 ≤ u x) →
      c * sInf (u '' Metric.closedBall z (R / 2)) ≤ sInf (u '' Metric.closedBall z R) :=
  ⟨extendedConst N s, extendedConst_pos hN hs₀ hs₁,
    fun _ hR z u hu hu_nn ↦ prop_extended_const_wellDef hN hs₀ hs₁ op hop hR z u hu hu_nn⟩

/-- Quantitative minimum comparison across concentric closed balls for nonnegative viscosity
supersolutions of $\mathcal{I} u = 0$. -/
theorem prop_extended {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N) :
    ∃ c > 0, ∀ (R : ℝ), 0 < R → ∀ (z : EuclideanSpace ℝ (Fin N))
      (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsViscositySupersol op s (Metric.ball z (2 * R)) (fun _ _ ↦ 0) u →
      (∀ x, 0 ≤ u x) →
      c * sInf (u '' Metric.closedBall z (R / 2)) ≤ sInf (u '' Metric.closedBall z R) :=
  ⟨extendedConst N s, extendedConst_pos hN hs₀ hs₁,
    fun _ hR z u hu hu_nn ↦ prop_extended_const hN hs₀ hs₁ op hop hR z u hu hu_nn⟩

/-- Any nonnegative growth-free viscosity supersolution of $\mathcal{I} u + u^p = 0$ is also a
growth-free viscosity supersolution of $\mathcal{I} u = 0$. -/
theorem isWellDefViscositySupersol_zero_of_nonneg_pow {N : ℕ} {op : TruncLapKind} {s p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s Ω (fun _ y ↦ y ^ p) u)
    (hu_nn : ∀ x ∈ Ω, 0 ≤ u x) :
    IsWellDefViscositySupersol op s Ω (fun _ _ ↦ 0) u := by
  refine ⟨hu.1, fun x₀ hx₀ r hr hball φ hφ hφ0 hφle ↦ ?_⟩
  obtain ⟨hwd, hineq⟩ := hu.2 x₀ hx₀ r hr hball φ hφ hφ0 hφle
  have hpow : 0 ≤ (u x₀) ^ p := Real.rpow_nonneg (hu_nn x₀ hx₀) p
  exact ⟨hwd, by linarith⟩

/-- Any nonnegative viscosity supersolution of $\mathcal{I} u + u^p = 0$ is also a viscosity
supersolution of $\mathcal{I} u = 0$. -/
theorem isViscositySupersol_zero_of_nonneg_pow {N : ℕ} {op : TruncLapKind} {s p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s Ω (fun _ y ↦ y ^ p) u)
    (hu_nn : ∀ x ∈ Ω, 0 ≤ u x) :
    IsViscositySupersol op s Ω (fun _ _ ↦ 0) u := by
  rw [isViscositySupersol_iff] at hu ⊢
  refine ⟨hu.1, hu.2.1, fun x₀ hx₀ r hr hball φ hφ hφ0 hφle ↦ ?_⟩
  have hineq := hu.2.2 x₀ hx₀ r hr hball φ hφ hφ0 hφle
  have hpow : 0 ≤ (u x₀) ^ p := Real.rpow_nonneg (hu_nn x₀ hx₀) p
  linarith

/-- Growth-free strong minimum principle on an open connected domain $\Omega \subseteq \mathbb{R}^N$
for nonnegative viscosity supersolutions of $\mathcal{I} u = 0$ with
$\mathcal{I} \in \{\mathcal{I}^-_N, \mathcal{I}^+_1, \dots, \mathcal{I}^+_N\}$. -/
theorem strongMinimumPrinciple_wellDef {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsWellDefViscositySupersol op s Ω (fun _ _ ↦ 0) u) (hu_nn : ∀ x, 0 ≤ u x) :
    (∀ x ∈ Ω, u x = 0) ∨ (∀ x ∈ Ω, 0 < u x) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨x₁, hx₁Ω, hx₁ne⟩, ⟨x₂, hx₂Ω, hx₂le⟩⟩
  have hx₁pos : 0 < u x₁ := lt_of_le_of_ne (hu_nn x₁) (Ne.symm hx₁ne)
  have hx₂zero : u x₂ = 0 := le_antisymm hx₂le (hu_nn x₂)
  obtain ⟨F, hF_closed, hF_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hu.1 0
  let Z : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | u x = 0}
  let P : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Ω | 0 < u x}
  have hZ_eq : Z = Ω ∩ F := by
    ext x
    have hmem : x ∈ Ω ∩ u ⁻¹' Set.Iic 0 ↔ x ∈ Ω ∩ F := by rw [hF_eq]
    simp only [Z, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic] at hmem ⊢
    constructor
    · rintro ⟨hxΩ, hux⟩
      exact hmem.1 ⟨hxΩ, le_of_eq hux⟩
    · rintro ⟨hxΩ, hxF⟩
      have hux := (hmem.2 ⟨hxΩ, hxF⟩).2
      exact ⟨hxΩ, le_antisymm hux (hu_nn x)⟩
  have hP_eq : P = Ω ∩ Fᶜ := by
    ext x
    rw [mem_inter_iff, mem_compl_iff]
    have hmem : x ∈ Z ↔ x ∈ Ω ∩ F := by rw [hZ_eq]
    simp only [Z, P, mem_ofPred_eq, mem_inter_iff] at hmem ⊢
    constructor
    · rintro ⟨hxΩ, hux⟩
      exact ⟨hxΩ, fun hxF ↦ absurd (hmem.2 ⟨hxΩ, hxF⟩).2 hux.ne'⟩
    · rintro ⟨hxΩ, hxnF⟩
      refine ⟨hxΩ, lt_of_le_of_ne (hu_nn x) fun h0 ↦ hxnF (hmem.1 ⟨hxΩ, h0.symm⟩).2⟩
  have hP_open : IsOpen P := by rw [hP_eq]; exact hΩ_open.inter hF_closed.isOpen_compl
  have hz_exists : ∃ z ∈ closure P ∩ Ω, z ∉ P := by
    by_contra hsub
    push Not at hsub
    have hcov : Ω ⊆ P ∪ (closure P)ᶜ := fun x hxΩ ↦ by
      by_cases hxP : x ∈ P
      · exact Or.inl hxP
      · exact Or.inr fun hxcl ↦ hxP (hsub x ⟨hxcl, hxΩ⟩)
    have hdisj : (Ω ∩ (P ∩ (closure P)ᶜ)).Nonempty :=
      hΩ_conn P (closure P)ᶜ hP_open isClosed_closure.isOpen_compl hcov
        ⟨x₁, hx₁Ω, hx₁Ω, hx₁pos⟩
        ⟨x₂, hx₂Ω, fun hxcl ↦
          absurd (hsub x₂ ⟨hxcl, hx₂Ω⟩).2 (by rw [hx₂zero]; exact lt_irrefl 0)⟩
    rcases hdisj with ⟨x, _, hxP, hxncl⟩
    exact hxncl (subset_closure hxP)
  obtain ⟨z, ⟨hz_cl, hzΩ⟩, hznP⟩ := hz_exists
  have hzZ : z ∈ Z := ⟨hzΩ, le_antisymm (not_lt.1 fun hlt ↦ hznP ⟨hzΩ, hlt⟩) (hu_nn z)⟩
  obtain ⟨R₀, hR₀, hball_R₀⟩ := Metric.isOpen_iff.1 hΩ_open z hzΩ
  set R : ℝ := R₀ / 5
  have hR : 0 < R := by dsimp [R]; linarith
  have hball_5R : Metric.ball z (5 * R) ⊆ Ω := by
    rwa [show 5 * R = R₀ by dsimp [R]; ring]
  obtain ⟨y, hyP, hy_dist⟩ := Metric.mem_closure_iff.1 hz_cl R hR
  have hy_ball : y ∈ Metric.ball z R := by
    simpa [Metric.mem_ball, dist_comm] using hy_dist
  have hball_4R : Metric.ball y (4 * R) ⊆ Ω := fun x hx ↦ by
    apply hball_5R
    rw [Metric.mem_ball] at hx hy_ball ⊢
    linarith [dist_triangle x y z]
  let K : Set (EuclideanSpace ℝ (Fin N)) := F ∩ Metric.closedBall y (dist z y)
  have hK_compact : IsCompact K := (isCompact_closedBall y (dist z y)).inter_left hF_closed
  have hzF : z ∈ F := by
    have : z ∈ Ω ∩ F := by rw [← hZ_eq]; exact hzZ
    exact this.2
  have hzK : z ∈ K := ⟨hzF, Metric.mem_closedBall.2 le_rfl⟩
  obtain ⟨q, hqK, hqMin⟩ :=
    hK_compact.exists_isMinOn ⟨z, hzK⟩ (continuous_id.dist continuous_const).continuousOn
  have hq_dist_le : dist q y ≤ dist z y := hqK.2
  have hq_lt_R : dist q y < R := lt_of_le_of_lt hq_dist_le (by simpa [dist_comm] using hy_dist)
  have hqΩ : q ∈ Ω := hball_4R (Metric.mem_ball.2 (by linarith))
  have hqZ : q ∈ Z := by rw [hZ_eq]; exact ⟨hqΩ, hqK.1⟩
  have hq_zero : u q = 0 := hqZ.2
  set r : ℝ := dist q y
  have hr_pos : 0 < r := dist_pos.2 fun hqy ↦ by
    have h0 := hq_zero
    rw [hqy] at h0
    linarith [hyP.2]
  have hr_lt_R : r < R := hq_lt_R
  have hball_r_P : Metric.ball y r ⊆ P := fun x hx ↦ by
    have hx_dist : dist x y < r := Metric.mem_ball.1 hx
    have hxΩ : x ∈ Ω := hball_4R (Metric.mem_ball.2 (by linarith))
    have hxnZ : x ∉ Z := fun hxZ ↦ by
      have hxF : x ∈ F := by
        have : x ∈ Ω ∩ F := by rw [← hZ_eq]; exact hxZ
        exact this.2
      have hxK : x ∈ K := ⟨hxF, Metric.mem_closedBall.2 (hx_dist.le.trans hq_dist_le)⟩
      have hle : r ≤ dist x y := hqMin hxK
      linarith
    have hx_pos : 0 < u x := lt_of_le_of_ne (hu_nn x) fun h0 ↦ hxnZ ⟨hxΩ, h0.symm⟩
    exact ⟨hxΩ, hx_pos⟩
  set ρ : ℝ := (2 / 3) * r
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt_r : ρ < r := by dsimp [ρ]; linarith
  have hr_lt_2ρ : r < 2 * ρ := by dsimp [ρ]; linarith
  have hball_4ρ : Metric.ball y (2 * (2 * ρ)) ⊆ Ω := fun x hx ↦
    hball_4R (Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hx) (by dsimp [ρ]; linarith)))
  obtain ⟨c, hc_pos, hc_ext⟩ := prop_extended_wellDef hN hs₀ hs₁ op hop
  have hext := hc_ext (2 * ρ) (by positivity) y u (hu.mono hball_4ρ) hu_nn
  rw [show (2 * ρ) / 2 = ρ by ring] at hext
  have hcb_sub : Metric.closedBall y ρ ⊆ Ω := fun x hx ↦
    (hball_r_P (Metric.closedBall_subset_ball hρ_lt_r hx)).1
  obtain ⟨m, hm_mem, _, hm_eq⟩ :=
    isMinOn_compact_of_lowerSemicontinuousOn (isCompact_closedBall y ρ)
      ⟨y, mem_closedBall_self hρ_pos.le⟩ hcb_sub hu.1
  have hmP : m ∈ P := hball_r_P (Metric.closedBall_subset_ball hρ_lt_r hm_mem)
  have hinf_pos : 0 < sInf (u '' Metric.closedBall y ρ) := by
    rw [← hm_eq]; exact hmP.2
  have hq_mem_2ρ : q ∈ Metric.closedBall y (2 * ρ) :=
    Metric.mem_closedBall.2 hr_lt_2ρ.le
  have hbdd : BddBelow (u '' Metric.closedBall y (2 * ρ)) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hu_nn x⟩
  have hinf_le_zero : sInf (u '' Metric.closedBall y (2 * ρ)) ≤ 0 := by
    calc sInf (u '' Metric.closedBall y (2 * ρ)) ≤ u q :=
          csInf_le hbdd (mem_image_of_mem u hq_mem_2ρ)
      _ = 0 := hq_zero
  have hmul_pos : 0 < c * sInf (u '' Metric.closedBall y ρ) := mul_pos hc_pos hinf_pos
  linarith

/-- Strong minimum principle on an open connected domain $\Omega \subseteq \mathbb{R}^N$ for
nonnegative viscosity supersolutions of $\mathcal{I} u = 0$ with
$\mathcal{I} \in \{\mathcal{I}^-_N, \mathcal{I}^+_1, \dots, \mathcal{I}^+_N\}$. -/
theorem strongMinimumPrinciple {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (op : TruncLapKind) (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySupersol op s Ω (fun _ _ ↦ 0) u) (hu_nn : ∀ x, 0 ≤ u x) :
    (∀ x ∈ Ω, u x = 0) ∨ (∀ x ∈ Ω, 0 < u x) :=
  strongMinimumPrinciple_wellDef hN hs₀ hs₁ op hop hΩ_open hΩ_conn (hu.toWellDef hs₀ hs₁) hu_nn

end StrongMinPrinciple

/-! ### Section 3 cutoff bounds -/

section CutoffBounds

/-- Minimum of $u$ on the closed ball $\overline{B_R(5 R e_N)}$, denoted $M_1(R)$. -/
@[expose] def ballMinOne {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) (R : ℝ) : ℝ :=
  sInf (u '' Metric.closedBall ((5 * R) • eLast N) R)

theorem ballMinOne_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) (R : ℝ) :
    ballMinOne u R = sInf (u '' Metric.closedBall ((5 * R) • eLast N) R) := rfl

/-- Minimum of $u$ on the closed ball $\overline{B_{2R}(5 R e_N)}$, denoted $M_2(R)$. -/
@[expose] def ballMinTwo {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) (R : ℝ) : ℝ :=
  sInf (u '' Metric.closedBall ((5 * R) • eLast N) (2 * R))

theorem ballMinTwo_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) (R : ℝ) :
    ballMinTwo u R = sInf (u '' Metric.closedBall ((5 * R) • eLast N) (2 * R)) := rfl

private theorem abs_secondDiff_le_of_iteratedFDeriv_two_le {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ y : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 2 u y‖ ≤ M)
    (x h : EuclideanSpace ℝ (Fin N)) :
    |u (x + h) + u (x - h) - 2 * u x| ≤ 2 * M * ‖h‖ ^ 2 := by
  have hu_diff : ∀ y, DifferentiableAt ℝ u y := fun y ↦ hu.differentiable (by norm_num) y
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : ∀ y, DifferentiableAt ℝ (fderiv ℝ u) y :=
    fun y ↦ hfd_c1.differentiable one_ne_zero y
  have hM_bd : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := fun y ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ u) (x := y),
      norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (n := 1) (x := y)]
    exact hbd y
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hu1 : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (fderiv ℝ u (x + t • h) h) t :=
      (hu_diff _).hasFDerivAt.comp_hasDerivAt t h1
    have hu2 : HasDerivAt (fun s : ℝ ↦ u (x - s • h)) (-(fderiv ℝ u (x - t • h) h)) t := by
      simpa [Function.comp_def] using (hu_diff _).hasFDerivAt.comp_hasDerivAt t h2
    simpa [g, g', sub_eq_add_neg] using (hu1.add hu2).sub_const (2 * u x)
  have hbd_g' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hfd_diff y) (fun y _ ↦ hM_bd y) (mem_univ (x - t • h)) (mem_univ (x + t • h))
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd_g'
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = u (x + h) + u (x - h) - 2 * u x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

private def cutoffFun {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

private lemma contDiff_cutoffFun {N : ℕ} : ContDiff ℝ 2 (cutoffFun (N := N)) := by
  have harg : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ (4 - ‖x‖ ^ 2) / 3) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3
  exact Real.smoothTransition.contDiff.comp harg

private lemma cutoffFun_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ cutoffFun x :=
  Real.smoothTransition.nonneg _

private lemma cutoffFun_le_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : cutoffFun x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutoffFun_eq_one {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ 1) :
    cutoffFun x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  linarith

private lemma cutoffFun_eq_zero {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : 2 ≤ ‖x‖) :
    cutoffFun x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : 4 ≤ ‖x‖ ^ 2 := by nlinarith
  linarith

private theorem integrableOn_cutoff_majorant {s M : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn
      (fun τ : ℝ ↦ if τ < 1 then M * τ ^ (1 - 2 * s) else 4 * τ ^ (-1 - 2 * s))
      (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun τ : ℝ ↦ M * τ ^ (1 - 2 * s)) (Set.Ioo 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1.mono_set
      Ioo_subset_Ioc_self).const_mul _
  have h2 : IntegrableOn (fun τ : ℝ ↦ 4 * τ ^ (-1 - 2 * s)) (Set.Ici 1) :=
    ((integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) one_pos).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul _
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext τ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun h ↦ by
        rcases lt_or_ge τ 1 with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1],
      fun h ↦ h.elim And.left (lt_of_lt_of_le one_pos)⟩
  rw [hIoi]
  exact IntegrableOn.union (h1.congr_fun (fun τ hτ ↦ by simp [hτ.2]) measurableSet_Ioo)
    (h2.congr_fun (fun τ hτ ↦ by simp [not_lt_of_ge hτ]) measurableSet_Ici)

private theorem exists_cutoff_truncFracOp_lower_bound {N : ℕ} (op : TruncLapKind)
    (hkN : op.rank ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ Cη > 0, ∀ x : EuclideanSpace ℝ (Fin N), -Cη ≤ truncFracOp op s cutoffFun x := by
  obtain ⟨M₀, hM₀⟩ := (contDiff_cutoffFun (N := N)).exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm
    (g := fun _ ↦ (0 : ℝ)) (R := 2) (C := 0)
    (fun x hx ↦ cutoffFun_eq_zero hx.le)
    (fun x _ ↦ by rw [iteratedFDeriv_const_of_ne two_ne_zero (0 : ℝ)]; simp)
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 2 cutoffFun x‖ ≤ M :=
    fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  let bnd : ℝ → ℝ := fun τ ↦ if τ < 1 then (2 * M) * τ ^ (1 - 2 * s) else 4 * τ ^ (-1 - 2 * s)
  have hbnd_int : IntegrableOn bnd (Set.Ioi 0) := integrableOn_cutoff_majorant hs₀ hs₁
  set I₀ := ∫ τ in Set.Ioi (0 : ℝ), bnd τ
  have hI₀_nn : 0 ≤ I₀ := by
    refine setIntegral_nonneg measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    dsimp [bnd]
    split_ifs
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg hτ.le _)
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hτ.le _)
  set B₀ := fracConst s * I₀
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (fracConst_pos hs₀ hs₁).le hI₀_nn
  have hmem : MemGrowthSpaceOn s Set.univ (cutoffFun (N := N)) :=
    MemGrowthSpaceOn.of_bounded hs₀ Set.univ contDiff_cutoffFun.continuous.measurable
      fun x ↦ by rw [abs_of_nonneg (cutoffFun_nonneg x)]; exact cutoffFun_le_one x
  have hdir_bd : ∀ x : EuclideanSpace ℝ (Fin N), ∀ ξ : EuclideanSpace ℝ (Fin N),
      ‖ξ‖ = 1 → |dirFracOp s ξ cutoffFun x| ≤ B₀ := fun x ξ hξ ↦ by
    have hq : HasQuadDiffAt cutoffFun x 1 (2 * M) := by
      refine ⟨one_pos, by positivity, fun h _ ↦ ?_⟩
      exact abs_secondDiff_le_of_iteratedFDeriv_two_le contDiff_cutoffFun hM_nn hM_bd x h
    have hint := integrableOn_secondDiffIntegrand hs₀ hs₁ hmem (mem_univ x) hq hξ
    rw [dirFracOp_def, abs_mul, abs_of_pos (fracConst_pos hs₀ hs₁)]
    refine mul_le_mul_of_nonneg_left ?_ (fracConst_pos hs₀ hs₁).le
    calc |∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ cutoffFun x τ|
        ≤ ∫ τ in Set.Ioi (0 : ℝ), |secondDiffIntegrand s ξ cutoffFun x τ| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun τ ↦ secondDiffIntegrand s ξ cutoffFun x τ)
      _ ≤ I₀ := by
          refine setIntegral_mono_on hint.abs hbnd_int measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
          rw [secondDiffIntegrand_def, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
          dsimp [bnd]
          split_ifs with hτ1
          · have h2 := abs_secondDiff_le_of_iteratedFDeriv_two_le contDiff_cutoffFun hM_nn hM_bd
              x (τ • ξ)
            rw [norm_smul, Real.norm_of_nonneg hτ.le, hξ, mul_one] at h2
            calc |cutoffFun (x + τ • ξ) + cutoffFun (x - τ • ξ) - 2 * cutoffFun x| /
                  τ ^ (1 + 2 * s)
                ≤ (2 * M * τ ^ 2) / τ ^ (1 + 2 * s) :=
                  div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hτ.le _)
              _ = (2 * M) * τ ^ (1 - 2 * s) := by
                  rw [mul_div_assoc, ← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ]
                  congr 2; ring
          · have hnum :
                |cutoffFun (x + τ • ξ) + cutoffFun (x - τ • ξ) - 2 * cutoffFun x| ≤ 4 := by
              have h1 : 0 ≤ cutoffFun (x + τ • ξ) := cutoffFun_nonneg _
              have h2 : cutoffFun (x + τ • ξ) ≤ 1 := cutoffFun_le_one _
              have h3 : 0 ≤ cutoffFun (x - τ • ξ) := cutoffFun_nonneg _
              have h4 : cutoffFun (x - τ • ξ) ≤ 1 := cutoffFun_le_one _
              have h5 : 0 ≤ cutoffFun x := cutoffFun_nonneg _
              have h6 : cutoffFun x ≤ 1 := cutoffFun_le_one _
              exact abs_le.2 ⟨by linarith, by linarith⟩
            exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ.le _)).trans_eq (by
              rw [div_eq_mul_inv, ← Real.rpow_neg hτ.le]; ring_nf)
  set Cη := (op.rank : ℝ) * B₀ + 1
  refine ⟨Cη, by positivity, fun x ↦ ?_⟩
  have hframe_bd : ∀ k (ξ : TauCeti.finiteOrthonormalFrame ℝ k N),
      -(k * B₀) ≤ frameSumOp s ξ cutoffFun x := fun k ξ ↦ by
    have hsum : |frameSumOp s ξ cutoffFun x| ≤ (k : ℝ) * B₀ := by
      rw [frameSumOp_def]
      calc |∑ i : Fin k, dirFracOp s (frameVec ξ i) cutoffFun x|
          ≤ ∑ i : Fin k, |dirFracOp s (frameVec ξ i) cutoffFun x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, B₀ :=
            Finset.sum_le_sum fun i _ ↦ hdir_bd x (frameVec ξ i) (norm_frameVec ξ i)
        _ = (k : ℝ) * B₀ := by simp
    linarith [neg_abs_le (frameSumOp s ξ cutoffFun x)]
  cases op with
  | min k =>
    rw [TruncLapKind.rank_min] at hkN
    rw [truncFracOp_min]
    refine le_truncFracOpMin hkN fun ξ ↦ ?_
    have hCη_eq : Cη = (k : ℝ) * B₀ + 1 := by simp only [Cη, TruncLapKind.rank_min]
    linarith [hframe_bd k ξ, hCη_eq]
  | max k =>
    rw [TruncLapKind.rank_max] at hkN
    rw [truncFracOp_max]
    have hq : HasQuadDiffAt cutoffFun x 1 (2 * M) :=
      ⟨one_pos, by positivity, fun h _ ↦
        abs_secondDiff_le_of_iteratedFDeriv_two_le contDiff_cutoffFun hM_nn hM_bd x h⟩
    let ξ₀ := TauCeti.finiteOrthonormalFrame.standard ℝ hkN
    have hle := frameSumOp_le_truncFracOpMax hs₀ hs₁ hmem (mem_univ x) hq ξ₀
    have hCη_eq : Cη = (k : ℝ) * B₀ + 1 := by simp only [Cη, TruncLapKind.rank_max]
    linarith [hframe_bd k ξ₀, hle, hCη_eq]

/-- Growth-free pointwise cutoff estimate for positive half-space supersolutions of
$\mathcal{I} u + u^p = 0$. -/
theorem cutoff_pointwise_bound_wellDef {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (_hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ Cη > 0, ∀ (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u →
      (∀ x ∉ halfSpacePos N, 0 ≤ u x) →
      (∀ x ∈ halfSpacePos N, 0 < u x) →
      ∀ R : ℝ, 0 < R →
        0 < ballMinOne u R ∧
        ∃ z ∈ Metric.ball ((5 * R) • eLast N) (2 * R),
          u z ≤ ballMinOne u R ∧
          u z ^ p ≤ Cη * ballMinOne u R * R ^ (-2 * s) := by
  obtain ⟨Cη, hCη_pos, hCη_bd⟩ := exists_cutoff_truncFracOp_lower_bound op hkN hs₀ hs₁
  refine ⟨Cη, hCη_pos, fun p u hu hu_out hu_pos R hR ↦ ?_⟩
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact (hu_pos x hx).le
    · exact hu_out x hx
  set x₀ : EuclideanSpace ℝ (Fin N) := (5 * R) • eLast N
  have hx₀_last : lastCoord x₀ = 5 * R := by
    dsimp only [x₀]
    rw [lastCoord_smul, lastCoord_eLast hN, mul_one]
  have hball1_sub : Metric.closedBall x₀ R ⊆ halfSpacePos N :=
    closedBall_subset_halfSpacePos (by linarith)
  have hball2_sub : Metric.closedBall x₀ (2 * R) ⊆ halfSpacePos N :=
    closedBall_subset_halfSpacePos (by linarith)
  obtain ⟨x_min, hx_min_mem, hx_min_isMin, hx_min_eq⟩ :=
    isMinOn_compact_of_lowerSemicontinuousOn (isCompact_closedBall x₀ R)
      ⟨x₀, mem_closedBall_self hR.le⟩ hball1_sub hu.1
  have hM1_eq : u x_min = ballMinOne u R := by rw [ballMinOne_def, hx_min_eq]
  have hM1_pos : 0 < ballMinOne u R := by
    rw [← hM1_eq]
    exact hu_pos x_min (hball1_sub hx_min_mem)
  set M₁ : ℝ := ballMinOne u R
  let ζ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ M₁ * cutoffFun ((1 / R) • (x - x₀))
  have hζ_cd : ContDiff ℝ 2 ζ := by
    have haff : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / R) • (x - x₀)) :=
      (contDiff_id.sub contDiff_const).const_smul (1 / R)
    exact contDiff_const.mul (contDiff_cutoffFun.comp haff)
  have hζ_bd : ∀ x, |ζ x| ≤ M₁ := fun x ↦ by
    dsimp [ζ]
    rw [abs_mul, abs_of_pos hM1_pos, abs_of_nonneg (cutoffFun_nonneg _)]
    exact mul_le_of_le_one_right hM1_pos.le (cutoffFun_le_one _)
  have hζ_mem : MemGrowthSpaceOn s (halfSpacePos N) ζ :=
    MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N) hζ_cd.continuous.measurable hζ_bd
  have hζ_one : ∀ x ∈ Metric.closedBall x₀ R, ζ x = M₁ := fun x hx ↦ by
    have hnorm : ‖(1 / R) • (x - x₀)‖ ≤ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / R) * ‖x - x₀‖ ≤ (1 / R) * R := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = 1 := one_div_mul_cancel hR.ne'
    dsimp [ζ]
    rw [cutoffFun_eq_one hnorm, mul_one]
  have hζ_zero : ∀ x, 2 * R ≤ ‖x - x₀‖ → ζ x = 0 := fun x hx ↦ by
    have hnorm : 2 ≤ ‖(1 / R) • (x - x₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 2 = (1 / R) * (2 * R) := by field_simp
        _ ≤ (1 / R) * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hx (by positivity)
    dsimp [ζ]
    rw [cutoffFun_eq_zero hnorm, mul_zero]
  have hz_exists : ∃ z ∈ Metric.ball x₀ (2 * R),
      (∀ x, u z - ζ z ≤ u x - ζ x) ∧ u z ≤ ζ z := by
    by_cases hnonneg : ∀ x ∈ Metric.closedBall x₀ (2 * R), 0 ≤ u x - ζ x
    · refine ⟨x_min, Metric.closedBall_subset_ball (by linarith) hx_min_mem, ?_, ?_⟩
      · have hzero : u x_min - ζ x_min = 0 := by
          rw [hζ_one x_min hx_min_mem, hM1_eq]; ring
        intro x
        rw [hzero]
        by_cases hx : x ∈ Metric.closedBall x₀ (2 * R)
        · exact hnonneg x hx
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
          rw [hζ_zero x hx.le, sub_zero]
          exact hu_all_nn x
      · rw [hζ_one x_min hx_min_mem, hM1_eq]
    · push Not at hnonneg
      obtain ⟨w, hw_mem, hw_neg⟩ := hnonneg
      have hlsc_sub : LowerSemicontinuousOn (fun x ↦ u x - ζ x) (halfSpacePos N) := by
        have hζ_lsc : LowerSemicontinuousOn (fun x ↦ -ζ x) (halfSpacePos N) :=
          hζ_cd.continuous.neg.continuousOn.lowerSemicontinuousOn
        simpa [sub_eq_add_neg] using hu.1.add hζ_lsc
      obtain ⟨z, hz_mem, hz_min, _⟩ :=
        isMinOn_compact_of_lowerSemicontinuousOn (isCompact_closedBall x₀ (2 * R))
          ⟨x₀, mem_closedBall_self (by positivity)⟩ hball2_sub hlsc_sub
      have hz_neg : u z - ζ z < 0 := lt_of_le_of_lt (hz_min hw_mem) hw_neg
      have hz_lt : ‖z - x₀‖ < 2 * R := by
        by_contra hge
        rw [not_lt] at hge
        rw [hζ_zero z hge, sub_zero] at hz_neg
        linarith [hu_all_nn z]
      refine ⟨z, Metric.mem_ball.2 (by simpa [dist_eq_norm] using hz_lt), ?_, by linarith⟩
      intro x
      by_cases hx : x ∈ Metric.closedBall x₀ (2 * R)
      · exact hz_min hx
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
        rw [hζ_zero x hx.le, sub_zero]
        exact le_trans hz_neg.le (hu_all_nn x)
  obtain ⟨z, hz_ball, hz_min_all, hz_le_ζ⟩ := hz_exists
  have hz_half : z ∈ halfSpacePos N := hball2_sub (Metric.ball_subset_closedBall hz_ball)
  have hz_ux_le : u z ≤ M₁ := hz_le_ζ.trans (by
    dsimp [ζ]; exact mul_le_of_le_one_right hM1_pos.le (cutoffFun_le_one _))
  refine ⟨hM1_pos, z, hz_ball, hz_ux_le, ?_⟩
  set r_test : ℝ := lastCoord z
  have hr_test : 0 < r_test := hz_half
  have hball_test : Metric.ball z r_test ⊆ halfSpacePos N := ball_subset_halfSpacePos le_rfl
  let φ_test : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ζ x + (u z - ζ z)
  have hφ_test_cd : ContDiffOn ℝ 2 φ_test (Metric.closedBall z r_test) :=
    (hζ_cd.add contDiff_const).contDiffOn
  have hφ_test0 : φ_test z = u z := by dsimp [φ_test]; ring
  have hφ_test_le_all : ∀ x, φ_test x ≤ u x := fun x ↦ by
    dsimp [φ_test]; linarith [hz_min_all x]
  obtain ⟨hwd, hvisc⟩ := hu.2 z hz_half r_test hr_test hball_test φ_test hφ_test_cd hφ_test0
    fun x _ ↦ hφ_test_le_all x
  have hpatch_ge : ∀ x, φ_test x ≤ patchOnBall u φ_test z r_test x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball z r_test
    · rw [patchOnBall_of_mem _ _ hx]
    · rw [patchOnBall_of_notMem _ _ hx]; exact hφ_test_le_all x
  have hpatch_eq : φ_test z = patchOnBall u φ_test z r_test z := by
    rw [patchOnBall_of_mem _ _ (mem_ball_self hr_test)]
  have hφ_test_mem : MemGrowthSpaceOn s (halfSpacePos N) φ_test :=
    hζ_mem.add_const (u z - ζ z)
  obtain ⟨r₁, M₁', hq1⟩ := hasQuadDiffAt_of_contDiffAt (hζ_cd.add contDiff_const).contDiffAt
  have hmono := truncFracOp_mono_at_wellDef op hkN hs₀ hs₁ hz_half hφ_test_mem hwd hq1
    hpatch_ge hpatch_eq
  have hζ_op_eq : truncFracOp op s φ_test z =
      M₁ * R ^ (-2 * s) * truncFracOp op s cutoffFun ((1 / R) • (z - x₀)) := by
    dsimp [φ_test]
    rw [truncFracOp_add_const]
    have hζ_eq : ζ = fun y ↦ M₁ * (fun w ↦ cutoffFun ((1 / R) • w)) (y + (-x₀)) := by
      ext y; dsimp [ζ]; rw [sub_eq_add_neg]
    rw [hζ_eq, truncFracOp_smul_nonneg op hkN hM1_pos.le,
      truncFracOp_translate op s (fun w ↦ cutoffFun ((1 / R) • w)) z (-x₀),
      truncFracOp_rescale op hkN (by positivity : 0 < 1 / R)]
    have hpow : (1 / R) ^ (2 * s) = R ^ (-2 * s) := by
      rw [one_div, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]; ring_nf
    rw [hpow, ← sub_eq_add_neg, mul_assoc]
  have hlb := hCη_bd ((1 / R) • (z - x₀))
  have hfac_nn : 0 ≤ M₁ * R ^ (-2 * s) := mul_nonneg hM1_pos.le (Real.rpow_nonneg hR.le _)
  have hmul_lb : -(Cη * M₁ * R ^ (-2 * s)) ≤ truncFracOp op s φ_test z := by
    rw [hζ_op_eq]
    nlinarith [mul_le_mul_of_nonneg_left hlb hfac_nn]
  linarith

/-- Pointwise cutoff estimate for positive half-space supersolutions of
$\mathcal{I} u + u^p = 0$. -/
theorem cutoff_pointwise_bound {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ Cη > 0, ∀ (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsHalfSpacePowSupersol op s p u →
      (∀ x ∈ halfSpacePos N, 0 < u x) →
      ∀ R : ℝ, 0 < R →
        0 < ballMinOne u R ∧
        ∃ z ∈ Metric.ball ((5 * R) • eLast N) (2 * R),
          u z ≤ ballMinOne u R ∧
          u z ^ p ≤ Cη * ballMinOne u R * R ^ (-2 * s) := by
  obtain ⟨Cη, hCη_pos, hpt⟩ := cutoff_pointwise_bound_wellDef hN op hk₁ hkN hs₀ hs₁
  exact ⟨Cη, hCη_pos, fun p u hu hu_pos R hR ↦
    hpt p u (hu.1.toWellDef hs₀ hs₁) hu.2 hu_pos R hR⟩

/-- Growth-free quantitative lower bound for $M_1(R)$ in the case $p \le 0$. -/
theorem cutoff_lower_bound_nonpos_wellDef {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {p : ℝ} (hp : p ≤ 0) :
    ∃ Cη > 0, ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u →
      (∀ x ∉ halfSpacePos N, 0 ≤ u x) →
      (∀ x ∈ halfSpacePos N, 0 < u x) →
      ∀ R : ℝ, 0 < R →
        0 < ballMinOne u R ∧
        1 ≤ Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
  obtain ⟨Cη, hCη_pos, hpt⟩ := cutoff_pointwise_bound_wellDef hN op hk₁ hkN hs₀ hs₁
  refine ⟨Cη, hCη_pos, fun u hu hu_out hu_pos R hR ↦ ?_⟩
  obtain ⟨hM1_pos, z, hz_ball, hz_le, hz_pow⟩ := hpt p u hu hu_out hu_pos R hR
  have hz_half : z ∈ halfSpacePos N :=
    ball_subset_halfSpacePos (by
      simp only [lastCoord_smul, lastCoord_eLast hN, mul_one]; linarith) hz_ball
  have huz_pos : 0 < u z := hu_pos z hz_half
  have hM1_pow_le : (ballMinOne u R) ^ p ≤ (u z) ^ p :=
    Real.rpow_le_rpow_of_nonpos huz_pos hz_le hp
  have h1 : (ballMinOne u R) ^ p ≤ Cη * ballMinOne u R * R ^ (-2 * s) := hM1_pow_le.trans hz_pow
  have hneg_pos : 0 < (ballMinOne u R) ^ (-p) := Real.rpow_pos_of_pos hM1_pos (-p)
  have hmul := mul_le_mul_of_nonneg_right h1 hneg_pos.le
  have hlhs : (ballMinOne u R) ^ p * (ballMinOne u R) ^ (-p) = 1 := by
    rw [← Real.rpow_add hM1_pos, add_neg_cancel, Real.rpow_zero]
  have hrhs : Cη * ballMinOne u R * R ^ (-2 * s) * (ballMinOne u R) ^ (-p) =
      Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
    have hpow : ballMinOne u R * (ballMinOne u R) ^ (-p) = (ballMinOne u R) ^ (1 - p) := by
      nth_rw 1 [← Real.rpow_one (ballMinOne u R), ← Real.rpow_add hM1_pos, ← sub_eq_add_neg]
    calc Cη * ballMinOne u R * R ^ (-2 * s) * (ballMinOne u R) ^ (-p)
        = Cη * R ^ (-2 * s) * (ballMinOne u R * (ballMinOne u R) ^ (-p)) := by ring
      _ = Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by rw [hpow]
  rw [hlhs, hrhs] at hmul
  exact ⟨hM1_pos, hmul⟩

/-- Quantitative lower bound for $M_1(R)$ in the case $p \le 0$. -/
theorem cutoff_lower_bound_nonpos {N : ℕ} (hN : 1 ≤ N) (op : TruncLapKind)
    (hk₁ : 1 ≤ op.rank) (hkN : op.rank ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {p : ℝ} (hp : p ≤ 0) :
    ∃ Cη > 0, ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsHalfSpacePowSupersol op s p u →
      (∀ x ∈ halfSpacePos N, 0 < u x) →
      ∀ R : ℝ, 0 < R →
        0 < ballMinOne u R ∧
        1 ≤ Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
  obtain ⟨Cη, hCη_pos, hlb⟩ := cutoff_lower_bound_nonpos_wellDef hN op hk₁ hkN hs₀ hs₁ hp
  exact ⟨Cη, hCη_pos, fun u hu hu_pos R hR ↦
    hlb u (hu.1.toWellDef hs₀ hs₁) hu.2 hu_pos R hR⟩

/-- Growth-free quantitative lower bound for $M_1(R)$ in the case $p > 0$ using the quantitative
minimum principle for $\mathcal{I}^-_N$ and $\mathcal{I}^+_k$. -/
theorem cutoff_lower_bound_pos_wellDef {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsWellDefViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u →
      (∀ x ∉ halfSpacePos N, 0 ≤ u x) →
      (∀ x ∈ halfSpacePos N, 0 < u x) →
      ∀ R : ℝ, 0 < R →
        0 < ballMinOne u R ∧
        1 ≤ C * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hk₁, hkN⟩ := rank_bounds_of_admissible hN1 hop
  obtain ⟨c, hc_pos, hc_ext⟩ := prop_extended_wellDef hN hs₀ hs₁ op hop
  obtain ⟨Cη, hCη_pos, hpt⟩ := cutoff_pointwise_bound_wellDef hN1 op hk₁ hkN hs₀ hs₁
  refine ⟨c ^ (-p) * Cη, mul_pos (Real.rpow_pos_of_pos hc_pos (-p)) hCη_pos,
    fun u hu hu_out hu_pos R hR ↦ ?_⟩
  obtain ⟨hM1_pos, z, hz_ball, _, hz_pow⟩ := hpt p u hu hu_out hu_pos R hR
  have hu_all_nn : ∀ x, 0 ≤ u x := fun x ↦ by
    by_cases hx : x ∈ halfSpacePos N
    · exact (hu_pos x hx).le
    · exact hu_out x hx
  have hbdd2 : BddBelow (u '' Metric.closedBall ((5 * R) • eLast N) (2 * R)) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hu_all_nn x⟩
  have hM2_le : ballMinTwo u R ≤ u z := by
    rw [ballMinTwo_def]
    exact csInf_le hbdd2 (mem_image_of_mem u (Metric.ball_subset_closedBall hz_ball))
  have hM2_nn : 0 ≤ ballMinTwo u R := by
    rw [ballMinTwo_def]
    exact le_csInf
      ⟨u ((5 * R) • eLast N), mem_image_of_mem u (mem_closedBall_self (by positivity))⟩
      (by rintro _ ⟨x, _, rfl⟩; exact hu_all_nn x)
  have hM2_pow : (ballMinTwo u R) ^ p ≤ Cη * ballMinOne u R * R ^ (-2 * s) :=
    (Real.rpow_le_rpow hM2_nn hM2_le hp.le).trans hz_pow
  have hball4_sub : Metric.ball ((5 * R) • eLast N) (2 * (2 * R)) ⊆ halfSpacePos N :=
    ball_subset_halfSpacePos (by
      simp only [lastCoord_smul, lastCoord_eLast hN1, mul_one]; linarith)
  have hu_zero : IsWellDefViscositySupersol op s
      (Metric.ball ((5 * R) • eLast N) (2 * (2 * R))) (fun _ _ ↦ 0) u :=
    (isWellDefViscositySupersol_zero_of_nonneg_pow hu (fun x hx ↦ (hu_pos x hx).le)).mono
      hball4_sub
  have hext := hc_ext (2 * R) (by positivity) ((5 * R) • eLast N) u hu_zero hu_all_nn
  rw [show (2 * R) / 2 = R by ring, ← ballMinOne_def, ← ballMinTwo_def] at hext
  have hcM1_pow : (c * ballMinOne u R) ^ p ≤ (ballMinTwo u R) ^ p :=
    Real.rpow_le_rpow (mul_nonneg hc_pos.le hM1_pos.le) hext hp.le
  rw [Real.mul_rpow hc_pos.le hM1_pos.le] at hcM1_pow
  have h1 : c ^ p * (ballMinOne u R) ^ p ≤ Cη * ballMinOne u R * R ^ (-2 * s) :=
    hcM1_pow.trans hM2_pow
  have hfac_pos : 0 < c ^ (-p) * (ballMinOne u R) ^ (-p) :=
    mul_pos (Real.rpow_pos_of_pos hc_pos (-p)) (Real.rpow_pos_of_pos hM1_pos (-p))
  have hmul := mul_le_mul_of_nonneg_right h1 hfac_pos.le
  have hlhs : c ^ p * (ballMinOne u R) ^ p * (c ^ (-p) * (ballMinOne u R) ^ (-p)) = 1 := by
    have hc1 : c ^ p * c ^ (-p) = 1 := by
      rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero]
    have hm1 : (ballMinOne u R) ^ p * (ballMinOne u R) ^ (-p) = 1 := by
      rw [← Real.rpow_add hM1_pos, add_neg_cancel, Real.rpow_zero]
    calc c ^ p * (ballMinOne u R) ^ p * (c ^ (-p) * (ballMinOne u R) ^ (-p))
        = (c ^ p * c ^ (-p)) * ((ballMinOne u R) ^ p * (ballMinOne u R) ^ (-p)) := by ring
      _ = 1 := by rw [hc1, hm1, mul_one]
  have hrhs : Cη * ballMinOne u R * R ^ (-2 * s) * (c ^ (-p) * (ballMinOne u R) ^ (-p)) =
      c ^ (-p) * Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
    have hpow : ballMinOne u R * (ballMinOne u R) ^ (-p) = (ballMinOne u R) ^ (1 - p) := by
      nth_rw 1 [← Real.rpow_one (ballMinOne u R), ← Real.rpow_add hM1_pos, ← sub_eq_add_neg]
    calc Cη * ballMinOne u R * R ^ (-2 * s) * (c ^ (-p) * (ballMinOne u R) ^ (-p))
        = c ^ (-p) * Cη * R ^ (-2 * s) * (ballMinOne u R * (ballMinOne u R) ^ (-p)) := by ring
      _ = c ^ (-p) * Cη * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by rw [hpow]
  rw [hlhs, hrhs] at hmul
  exact ⟨hM1_pos, hmul⟩

/-- Quantitative lower bound for $M_1(R)$ in the case $p > 0$ using the quantitative minimum
principle for $\mathcal{I}^-_N$ and $\mathcal{I}^+_k$. -/
theorem cutoff_lower_bound_pos {N : ℕ} (hN : 2 ≤ N) (op : TruncLapKind)
    (hop : op = .min N ∨ ∃ k, op = .max k ∧ 1 ≤ k ∧ k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ),
      IsHalfSpacePowSupersol op s p u →
      (∀ x ∈ halfSpacePos N, 0 < u x) →
      ∀ R : ℝ, 0 < R →
        0 < ballMinOne u R ∧
        1 ≤ C * R ^ (-2 * s) * (ballMinOne u R) ^ (1 - p) := by
  obtain ⟨C, hC_pos, hlb⟩ := cutoff_lower_bound_pos_wellDef hN op hop hs₀ hs₁ hp
  exact ⟨C, hC_pos, fun u hu hu_pos R hR ↦
    hlb u (hu.1.toWellDef hs₀ hs₁) hu.2 hu_pos R hR⟩

end CutoffBounds

end Papers.arxiv_2501_08657

end

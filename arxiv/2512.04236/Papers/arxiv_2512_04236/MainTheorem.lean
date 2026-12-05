module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Papers.arxiv_2512_04236.SystemIProof
public import Papers.arxiv_2512_04236.SystemIIProof

/-! # Main Theorem, Schmidt/McMullen Corollaries, and Classical Consequences

Section 2.4 (`finishproof`) and main theorems of `arXiv:2512.04236v1` under standard Lean axioms:

- `mem_twistedBadlyApprox_of_equicontinuous_tendsto`: uniform equicontinuity on compact `[0, 1]`
  lifts positive orbit-center separation along `c_n → w` to `w ∈ twistedBadlyApprox T f`.
- `mainthm_systemI`, `mainthm_systemII`, `mainthm`: for every equicontinuous sequence
  `f : ℕ → UnitInterval → UnitInterval`, `twistedBadlyApprox T f` is `β`-absolute winning for all
  `β ∈ (0, 1 / 3)` under both System I (`x ↦ γ x mod 1`, `γ ≥ 2` integer) and System II
  (the Gauss map).
- `cor1`, `cor2`: `α`-winning in Schmidt's game for all `α ∈ (0, 1 / 2)` and local Hausdorff
  dimension `1` on every nonempty open subset of `UnitInterval`.
- `classicthm1`, `classicthm2`, `classicthm3`, `IsGammaAdicRational`, `IsNormalToBase`,
  `not_isNormalToBase_of_mem_compl_shrinkingTargetSet`, `isAbsWinning_not_isNormalToBase`,
  `dimH_not_isNormalToBase_eq_one`, `not_normal_to_any_base_alphaWinning_and_dimH`: specializations
  to `(shrinkingTargetSet T y)ᶜ`, `(recurrentSet T)ᶜ`, `badlyApproxUnitInterval`, non-normality
  in a fixed integer base `γ ≥ 2`, and non-normality to every integer base `γ ≥ 2`.
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric MeasureTheory Set Topology
open MetricSchmidtGame McMullenGame

/-! ### Section 2.4 (`finishproof`): Uniform equicontinuity and limit-point separation -/

/-- If `f : ℕ → X → X` is equicontinuous on a compact metric space `X`, `c n → w`, and
`dist (T^[n] w) (f n (c n)) ≥ δ > 0` for all `n : ℕ`, then `w ∈ twistedBadlyApprox T f`. -/
theorem mem_twistedBadlyApprox_of_equicontinuous_tendsto {X : Type*} [MetricSpace X]
    [CompactSpace X] {T : X → X} {f : ℕ → X → X} (hf : Equicontinuous f)
    {c : ℕ → X} {w : X} (hc : Filter.Tendsto c atTop (𝓝 w)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n : ℕ, δ ≤ dist (T^[n] w) (f n (c n))) :
    w ∈ twistedBadlyApprox T f := by
  have hue : UniformEquicontinuous f := CompactSpace.uniformEquicontinuous_of_equicontinuous hf
  obtain ⟨δ', hδ', hmod⟩ := Metric.uniformEquicontinuous_iff.mp hue (δ / 2) (half_pos hδ)
  have hev_ball : ∀ᶠ n : ℕ in atTop, dist (c n) w < δ' := hc.eventually (Metric.ball_mem_nhds w hδ')
  rw [mem_twistedBadlyApprox_iff]
  refine ⟨δ / 2, half_pos hδ, hev_ball.mono fun n hn ↦ ?_⟩
  have hfn : dist (f n (c n)) (f n w) < δ / 2 := hmod (c n) w hn n
  have htri : dist (T^[n] w) (f n (c n)) ≤ dist (T^[n] w) (f n w) + dist (f n w) (f n (c n)) :=
    dist_triangle _ _ _
  rw [dist_comm (f n w) (f n (c n))] at htri
  linarith [hsep n]

/-- In any legal play against `sysIStrategy`, `⋂ t, (B t).toSet` is a singleton and Alice wins
`twistedBadlyApprox (systemIMap (γ : ℝ)) f`. -/
theorem isBetaAbsWinning_twistedBadlyApprox_systemI {γ : ℕ} (hγ : 2 ≤ γ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {f : ℕ → UnitInterval → UnitInterval}
    (hf : Equicontinuous f) :
    IsBetaAbsWinning β (twistedBadlyApprox (systemIMap (γ : ℝ)) f) := by
  refine ⟨sysIStrategy γ β f hγ hβ0, isLegalAbsAliceStrategy_sysIStrategy f hγ hβ0,
    fun B hplay ↦ ?_⟩
  obtain ⟨w, hw⟩ := nonempty_iInter_bob_unitInterval hplay
  obtain ⟨δ, hδ, _, hsep, _, hc_tend⟩ := sysI_resultprop hγ hβ0 hβ1 hplay
  exact ⟨w, hw, mem_twistedBadlyApprox_of_equicontinuous_tendsto hf (hc_tend w hw) hδ (hsep w hw)⟩

/-- In any legal play against `sysIIStrategy`, `⋂ t, (B t).toSet` is a singleton and Alice wins
`twistedBadlyApprox systemIIMap f`. -/
theorem isBetaAbsWinning_twistedBadlyApprox_systemII {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f) :
    IsBetaAbsWinning β (twistedBadlyApprox systemIIMap f) := by
  refine ⟨sysIIStrategy β f hβ0, isLegalAbsAliceStrategy_sysIIStrategy f hβ0, fun B hplay ↦ ?_⟩
  obtain ⟨w, hw⟩ := nonempty_iInter_bob_unitInterval hplay
  obtain ⟨δ, hδ, _, hsep, _, hc_tend⟩ := sysII_resultprop hβ0 hβ1 hplay
  exact ⟨w, hw, mem_twistedBadlyApprox_of_equicontinuous_tendsto hf (hc_tend w hw) hδ (hsep w hw)⟩

/-- Uniqueness of the intersection point along a legal play against `sysIStrategy`. -/
theorem iInter_eq_singleton_sysI {γ : ℕ} (hγ : 2 ≤ γ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {f : ℕ → UnitInterval → UnitInterval} {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    ∃! w : UnitInterval, w ∈ ⋂ t : ℕ, (B t).toSet := by
  obtain ⟨w, hw⟩ := nonempty_iInter_bob_unitInterval hplay
  obtain ⟨_, _, _, _, hrad, _⟩ := sysI_resultprop hγ hβ0 hβ1 hplay
  refine ⟨w, hw, fun y hy ↦ ?_⟩
  have hdist0 : ∀ m : ℕ, dist y w ≤ 2 * (sysILevelBall hγ hβ0 hβ1 hplay m).radius := fun m ↦ by
    have h1 := ClosedBall.mem_toSet_iff.mp
      (Set.mem_iInter.mp hy (sysILevelRound hγ hβ0 hβ1 hplay m))
    have h2 := ClosedBall.mem_toSet_iff.mp
      (Set.mem_iInter.mp hw (sysILevelRound hγ hβ0 hβ1 hplay m))
    rw [← sysILevelBall_def hγ hβ0 hβ1 hplay m] at h1 h2
    exact (dist_triangle_right y w _).trans (by linarith)
  have hle0 : dist y w ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using hrad.const_mul (2 : ℝ)) (Eventually.of_forall hdist0)
  exact eq_of_dist_eq_zero (le_antisymm hle0 dist_nonneg)

/-- Uniqueness of the intersection point along a legal play against `sysIIStrategy`. -/
theorem iInter_eq_singleton_sysII {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {f : ℕ → UnitInterval → UnitInterval} {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIIStrategy β f hβ0) B)) :
    ∃! w : UnitInterval, w ∈ ⋂ t : ℕ, (B t).toSet := by
  obtain ⟨w, hw⟩ := nonempty_iInter_bob_unitInterval hplay
  obtain ⟨_, _, _, _, hrad, _⟩ := sysII_resultprop hβ0 hβ1 hplay
  refine ⟨w, hw, fun y hy ↦ ?_⟩
  have hdist0 : ∀ m : ℕ, dist y w ≤ 2 * (sysIILevelBall hβ0 hβ1 hplay m).radius := fun m ↦ by
    have h1 := ClosedBall.mem_toSet_iff.mp
      (Set.mem_iInter.mp hy (sysIILevelRound hβ0 hβ1 hplay m))
    have h2 := ClosedBall.mem_toSet_iff.mp
      (Set.mem_iInter.mp hw (sysIILevelRound hβ0 hβ1 hplay m))
    rw [← sysIILevelBall_def hβ0 hβ1 hplay m] at h1 h2
    exact (dist_triangle_right y w _).trans (by linarith)
  have hle0 : dist y w ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using hrad.const_mul (2 : ℝ)) (Eventually.of_forall hdist0)
  exact eq_of_dist_eq_zero (le_antisymm hle0 dist_nonneg)

/-! ### Main theorem and Schmidt/Hausdorff corollaries -/

/-- For every integer `γ ≥ 2` and every equicontinuous family `f : ℕ → UnitInterval → UnitInterval`,
`twistedBadlyApprox (systemIMap (γ : ℝ)) f` is `β`-absolute winning for all `β ∈ (0, 1 / 3)`. -/
theorem mainthm_systemI {γ : ℕ} (hγ : 2 ≤ γ) {f : ℕ → UnitInterval → UnitInterval}
    (hf : Equicontinuous f) :
    IsAbsWinning (twistedBadlyApprox (systemIMap (γ : ℝ)) f) :=
  fun _ hβ0 hβ1 ↦ isBetaAbsWinning_twistedBadlyApprox_systemI hγ hβ0 hβ1 hf

/-- For every equicontinuous family `f : ℕ → UnitInterval → UnitInterval`,
`twistedBadlyApprox systemIIMap f` is `β`-absolute winning for all `β ∈ (0, 1 / 3)`. -/
theorem mainthm_systemII {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f) :
    IsAbsWinning (twistedBadlyApprox systemIIMap f) :=
  fun _ hβ0 hβ1 ↦ isBetaAbsWinning_twistedBadlyApprox_systemII hβ0 hβ1 hf

/-- Main theorem: in both System I (for any integer `γ ≥ 2`) and System II, for any
equicontinuous sequence `f : ℕ → UnitInterval → UnitInterval`, `twistedBadlyApprox T f` is
`β`-absolute winning for all `β ∈ (0, 1 / 3)`. -/
theorem mainthm {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f) :
    (∀ γ : ℕ, 2 ≤ γ → IsAbsWinning (twistedBadlyApprox (systemIMap (γ : ℝ)) f)) ∧
      IsAbsWinning (twistedBadlyApprox systemIIMap f) :=
  ⟨fun _ hγ ↦ mainthm_systemI hγ hf, mainthm_systemII hf⟩

/-- In System I (`2 ≤ γ`), `twistedBadlyApprox (systemIMap (γ : ℝ)) f` is `α`-winning in
Schmidt's game for all `α ∈ (0, 1 / 2)` when `f` is equicontinuous. -/
theorem cor1_systemI {γ : ℕ} (hγ : 2 ≤ γ) {f : ℕ → UnitInterval → UnitInterval}
    (hf : Equicontinuous f) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    MetricSchmidtGame.IsAlphaWinning α (twistedBadlyApprox (systemIMap (γ : ℝ)) f) :=
  secgameprop4 (mainthm_systemI hγ hf) hα0 hα1

/-- In System II, `twistedBadlyApprox systemIIMap f` is `α`-winning in Schmidt's game for all
`α ∈ (0, 1 / 2)` when `f` is equicontinuous. -/
theorem cor1_systemII {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    MetricSchmidtGame.IsAlphaWinning α (twistedBadlyApprox systemIIMap f) :=
  secgameprop4 (mainthm_systemII hf) hα0 hα1

/-- In both Systems I (`2 ≤ γ`) and II, for any equicontinuous family
`f : ℕ → UnitInterval → UnitInterval`, `twistedBadlyApprox T f` is `α`-winning in Schmidt's game
for all `α ∈ (0, 1 / 2)`. -/
theorem cor1 {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (∀ γ : ℕ, 2 ≤ γ →
      MetricSchmidtGame.IsAlphaWinning α (twistedBadlyApprox (systemIMap (γ : ℝ)) f)) ∧
      MetricSchmidtGame.IsAlphaWinning α (twistedBadlyApprox systemIIMap f) :=
  ⟨fun _ hγ ↦ cor1_systemI hγ hf hα0 hα1, cor1_systemII hf hα0 hα1⟩

/-- In System I (`2 ≤ γ`), `twistedBadlyApprox (systemIMap (γ : ℝ)) f` has local Hausdorff
dimension `1` on every nonempty open subset `U ⊆ UnitInterval` (and global Hausdorff dimension `1`).
-/
theorem cor2_systemI {γ : ℕ} (hγ : 2 ≤ γ) {f : ℕ → UnitInterval → UnitInterval}
    (hf : Equicontinuous f) :
    (∀ U : Set UnitInterval, IsOpen U → U.Nonempty →
      dimH (twistedBadlyApprox (systemIMap (γ : ℝ)) f ∩ U) = 1) ∧
      dimH (twistedBadlyApprox (systemIMap (γ : ℝ)) f) = 1 :=
  ⟨fun _ hU hUne ↦ (mainthm_systemI hγ hf).dimH_inter_isOpen_eq_unitInterval hU hUne,
   (mainthm_systemI hγ hf).dimH_eq_unitInterval⟩

/-- In System II, `twistedBadlyApprox systemIIMap f` has local Hausdorff dimension `1` on every
nonempty open subset `U ⊆ UnitInterval` (and global Hausdorff dimension `1`). -/
theorem cor2_systemII {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f) :
    (∀ U : Set UnitInterval, IsOpen U → U.Nonempty →
      dimH (twistedBadlyApprox systemIIMap f ∩ U) = 1) ∧
      dimH (twistedBadlyApprox systemIIMap f) = 1 :=
  ⟨fun _ hU hUne ↦ (mainthm_systemII hf).dimH_inter_isOpen_eq_unitInterval hU hUne,
   (mainthm_systemII hf).dimH_eq_unitInterval⟩

/-- In both Systems I (`2 ≤ γ`) and II, for any equicontinuous family
`f : ℕ → UnitInterval → UnitInterval`, `twistedBadlyApprox T f` has local Hausdorff dimension `1`
(and global Hausdorff dimension `1`). -/
theorem cor2 {f : ℕ → UnitInterval → UnitInterval} (hf : Equicontinuous f) :
    (∀ γ : ℕ, 2 ≤ γ → ∀ U : Set UnitInterval, IsOpen U → U.Nonempty →
      dimH (twistedBadlyApprox (systemIMap (γ : ℝ)) f ∩ U) = 1) ∧
      (∀ U : Set UnitInterval, IsOpen U → U.Nonempty →
        dimH (twistedBadlyApprox systemIIMap f ∩ U) = 1) :=
  ⟨fun _ hγ ↦ (cor2_systemI hγ hf).1, (cor2_systemII hf).1⟩

/-! ### Classical consequences: shrinking targets, non-recurrence, and `𝔅𝔄` -/

private lemma equicontinuous_const_fn {X : Type*} [MetricSpace X] (y : X) :
    Equicontinuous (fun (_ : ℕ) (_ : X) ↦ y) :=
  fun _ ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simpa⟩

private lemma equicontinuous_id_fn {X : Type*} [MetricSpace X] :
    Equicontinuous (fun (_ : ℕ) (x : X) ↦ x) :=
  UniformEquicontinuous.equicontinuous fun _ hU ↦ Filter.mem_of_superset hU fun _ hp _ ↦ hp

/-- Non-recurrent set `(recurrentSet (systemIMap (γ : ℝ)))ᶜ` is `β`-absolute winning for every
integer `γ ≥ 2`. -/
theorem isAbsWinning_compl_recurrentSet_systemI {γ : ℕ} (hγ : 2 ≤ γ) :
    IsAbsWinning (recurrentSet (systemIMap (γ : ℝ)))ᶜ := by
  rw [compl_recurrentSet_eq_twistedBadlyApprox_id]
  exact mainthm_systemI hγ equicontinuous_id_fn

/-- Non-recurrent set `(recurrentSet systemIIMap)ᶜ` is `β`-absolute winning for System II. -/
theorem isAbsWinning_compl_recurrentSet_systemII :
    IsAbsWinning (recurrentSet systemIIMap)ᶜ := by
  rw [compl_recurrentSet_eq_twistedBadlyApprox_id]
  exact mainthm_systemII equicontinuous_id_fn

/-- The non-shrinking-target sets `(shrinkingTargetSet (systemIMap (γ : ℝ)) y)ᶜ` (`2 ≤ γ`,
`y ∈ [0, 1]`) and `(shrinkingTargetSet systemIIMap unitZero)ᶜ` are `β`-absolute winning for all
`β ∈ (0, 1 / 3)`. -/
theorem classicthm3 :
    (∀ (γ : ℕ), 2 ≤ γ → ∀ (y : UnitInterval),
      IsAbsWinning (shrinkingTargetSet (systemIMap (γ : ℝ)) y)ᶜ) ∧
      IsAbsWinning (shrinkingTargetSet systemIIMap unitZero)ᶜ := by
  refine ⟨fun γ hγ y ↦ ?_, ?_⟩
  · rw [compl_shrinkingTargetSet_eq_twistedBadlyApprox_const]
    exact mainthm_systemI hγ (equicontinuous_const_fn y)
  · rw [compl_shrinkingTargetSet_eq_twistedBadlyApprox_const]
    exact mainthm_systemII (equicontinuous_const_fn unitZero)

/-- `badlyApproxUnitInterval` (`𝔅𝔄`) is `β`-absolute winning for all `β ∈ (0, 1 / 3)`. -/
theorem isAbsWinning_badlyApproxUnitInterval : IsAbsWinning badlyApproxUnitInterval := by
  rw [badlyApproxUnitInterval_eq_compl_shrinkingTargetSet_zero]
  exact classicthm3.2

/-- Arbitrary non-shrinking-target sets `(shrinkingTargetSet systemIIMap y)ᶜ` are `β`-absolute
winning in System II. -/
theorem isAbsWinning_compl_shrinkingTargetSet_systemII (y : UnitInterval) :
    IsAbsWinning (shrinkingTargetSet systemIIMap y)ᶜ := by
  rw [compl_shrinkingTargetSet_eq_twistedBadlyApprox_const]
  exact mainthm_systemII (equicontinuous_const_fn y)

/-- The non-shrinking-target sets `(shrinkingTargetSet (systemIMap (γ : ℝ)) y)ᶜ` (`2 ≤ γ`,
`y ∈ [0, 1]`) and `(shrinkingTargetSet systemIIMap unitZero)ᶜ` are `α`-winning in Schmidt's game
for all `α ∈ (0, 1 / 2)`. -/
theorem classicthm2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (∀ (γ : ℕ), 2 ≤ γ → ∀ (y : UnitInterval),
      MetricSchmidtGame.IsAlphaWinning α (shrinkingTargetSet (systemIMap (γ : ℝ)) y)ᶜ) ∧
      MetricSchmidtGame.IsAlphaWinning α (shrinkingTargetSet systemIIMap unitZero)ᶜ :=
  ⟨fun γ hγ y ↦ secgameprop4 (classicthm3.1 γ hγ y) hα0 hα1,
   secgameprop4 classicthm3.2 hα0 hα1⟩

/-- A real number `r` is a `γ`-adic rational (`r = k / γ ^ m` for `k : ℤ` and `m : ℕ`). -/
def IsGammaAdicRational (γ : ℕ) (r : ℝ) : Prop :=
  ∃ (k : ℤ) (m : ℕ), r = (k : ℝ) / (γ : ℝ) ^ m

theorem isGammaAdicRational_def (γ : ℕ) (r : ℝ) :
    IsGammaAdicRational γ r = (∃ (k : ℤ) (m : ℕ), r = (k : ℝ) / (γ : ℝ) ^ m) := by rfl

@[simp] theorem isGammaAdicRational_iff {γ : ℕ} {r : ℝ} :
    IsGammaAdicRational γ r ↔ ∃ (k : ℤ) (m : ℕ), r = (k : ℝ) / (γ : ℝ) ^ m := .rfl

/-- A point `x : UnitInterval` is *normal to integer base `γ ≥ 2`* (`main-4.tex:178-182`) if
for every interval `I ⊆ [0, 1]` with `γ`-adic rational endpoints `u ≤ v`, the asymptotic
visitation frequency of `(systemIMap (γ : ℝ))^[k] x` in `I` equals `MeasureTheory.volume.real I`.
-/
noncomputable def IsNormalToBase (γ : ℕ) (x : UnitInterval) : Prop := by
  classical
  exact ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    IsGammaAdicRational γ u → IsGammaAdicRational γ v →
    ∀ I : Set ℝ, Set.Ioo u v ⊆ I → I ⊆ Set.Icc u v →
      Filter.Tendsto
        (fun n : ℕ ↦ ((Finset.range n).filter
          (fun k ↦ ((systemIMap (γ : ℝ))^[k] x : ℝ) ∈ I)).card / (n : ℝ))
        atTop (𝓝 (MeasureTheory.volume.real I))

theorem isNormalToBase_def (γ : ℕ) (x : UnitInterval) :
    IsNormalToBase γ x = (by
      classical
      exact ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        IsGammaAdicRational γ u → IsGammaAdicRational γ v →
        ∀ I : Set ℝ, Set.Ioo u v ⊆ I → I ⊆ Set.Icc u v →
          Filter.Tendsto
            (fun n : ℕ ↦ ((Finset.range n).filter
              (fun k ↦ ((systemIMap (γ : ℝ))^[k] x : ℝ) ∈ I)).card / (n : ℝ))
            atTop (𝓝 (MeasureTheory.volume.real I))) := by rfl

/-- Every point in `(shrinkingTargetSet (systemIMap (γ : ℝ)) unitZero)ᶜ` (`2 ≤ γ`) fails to be
normal to base `γ` (`main-4.tex:183`). -/
theorem not_isNormalToBase_of_mem_compl_shrinkingTargetSet {γ : ℕ} (hγ : 2 ≤ γ)
    {x : UnitInterval} (hx : x ∈ (shrinkingTargetSet (systemIMap (γ : ℝ)) unitZero)ᶜ) :
    ¬ IsNormalToBase γ x := by
  classical
  rw [compl_shrinkingTargetSet_eq_twistedBadlyApprox_const, mem_twistedBadlyApprox_iff_exists_nat]
    at hx
  obtain ⟨c, hc, N, hN⟩ := hx
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (1 / c))
  have hm_pow : max 1 (1 / c) < (γ : ℝ) ^ m := by
    have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hpow : (2 : ℝ) ^ m ≤ (γ : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hγ) m
    exact hm.trans (h2.trans_le hpow)
  have hγm_pos : (0 : ℝ) < (γ : ℝ) ^ m := by positivity
  have hγm_gt1 : (1 : ℝ) < (γ : ℝ) ^ m := (le_max_left _ _).trans_lt hm_pow
  have hinv_lt_c : 1 / (γ : ℝ) ^ m < c :=
    (div_lt_comm₀ hc hγm_pos).mp ((le_max_right _ _).trans_lt hm_pow)
  have hinv_le1 : 1 / (γ : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ hγm_gt1.le hγm_pos.le
  intro hnorm
  rw [isNormalToBase_def] at hnorm
  let I : Set ℝ := Set.Ico 0 (1 / (γ : ℝ) ^ m)
  have htend := hnorm 0 (1 / (γ : ℝ) ^ m) le_rfl (by positivity) hinv_le1
    ⟨0, 0, by simp⟩ ⟨1, m, by simp⟩ I Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self
  have hnot_in : ∀ k ≥ N, ((systemIMap (γ : ℝ))^[k] x : ℝ) ∉ I := fun k hk hmem ↦ by
    have hk_dist := hN k hk
    rw [dist_unitInterval_eq, coe_unitZero, sub_zero,
      abs_of_nonneg ((systemIMap (γ : ℝ))^[k] x).2.1] at hk_dist
    linarith [hmem.2]
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (N : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hvol_le0 : MeasureTheory.volume.real I ≤ 0 := by
    refine le_of_tendsto_of_tendsto htend hzero (Eventually.of_forall fun n ↦ ?_)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans_eq (Finset.card_range N))
    intro k hk
    simp only [@Finset.mem_filter] at hk
    rw [Finset.mem_range]
    by_contra hge
    exact hnot_in k (not_lt.mp hge) hk.2
  have hvol_eq : MeasureTheory.volume.real I = 1 / (γ : ℝ) ^ m := by
    simp [I, MeasureTheory.measureReal_def, Real.volume_Ico, sub_zero]
  linarith [show (0 : ℝ) < 1 / (γ : ℝ) ^ m by positivity]

/-- For every integer base `γ ≥ 2`, `{x : UnitInterval | ¬ IsNormalToBase γ x}` is `β`-absolute
winning in McMullen's game for all `β ∈ (0, 1 / 3)`. -/
theorem isAbsWinning_not_isNormalToBase {γ : ℕ} (hγ : 2 ≤ γ) :
    IsAbsWinning {x : UnitInterval | ¬ IsNormalToBase γ x} :=
  (classicthm3.1 γ hγ unitZero).mono_set fun _ hx ↦
    not_isNormalToBase_of_mem_compl_shrinkingTargetSet hγ hx

/-- For every integer base `γ ≥ 2`, the collection `{x : UnitInterval | ¬ IsNormalToBase γ x}` of
numbers in `[0, 1]` not normal to base `γ` has Hausdorff dimension `1` (`main-4.tex:191`). -/
theorem dimH_not_isNormalToBase_eq_one {γ : ℕ} (hγ : 2 ≤ γ) :
    dimH {x : UnitInterval | ¬ IsNormalToBase γ x} = 1 :=
  (isAbsWinning_not_isNormalToBase hγ).dimH_eq_unitInterval

/-- The collection `{x : UnitInterval | ∀ γ : ℕ, 2 ≤ γ → ¬ IsNormalToBase γ x}` of numbers in
`[0, 1]` normal to no integer base `γ ≥ 2` is `α`-winning in Schmidt's game for all
`α ∈ (0, 1 / 2)` and has Hausdorff dimension `1` (`main-4.tex:199`). -/
theorem not_normal_to_any_base_alphaWinning_and_dimH :
    (∀ α : ℝ, 0 < α → α < 1 / 2 →
      MetricSchmidtGame.IsAlphaWinning α
        {x : UnitInterval | ∀ γ : ℕ, 2 ≤ γ → ¬ IsNormalToBase γ x}) ∧
      dimH {x : UnitInterval | ∀ γ : ℕ, 2 ≤ γ → ¬ IsNormalToBase γ x} = 1 := by
  have heq : {x : UnitInterval | ∀ γ : ℕ, 2 ≤ γ → ¬ IsNormalToBase γ x} =
      ⋂ γ : {g : ℕ // 2 ≤ g}, {x : UnitInterval | ¬ IsNormalToBase γ.1 x} := by
    ext x
    simp
  have hwin : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      MetricSchmidtGame.IsAlphaWinning α
        {x : UnitInterval | ∀ γ : ℕ, 2 ≤ γ → ¬ IsNormalToBase γ x} := fun α hα0 hα1 ↦ by
    rw [heq]
    exact secgameprop2 hα0 (by linarith) fun γ ↦
      secgameprop4 (isAbsWinning_not_isNormalToBase γ.2) hα0 hα1
  refine ⟨hwin, ?_⟩
  have hW : MetricSchmidtGame.IsWinning
      {x : UnitInterval | ∀ γ : ℕ, 2 ≤ γ → ¬ IsNormalToBase γ x} :=
    ⟨1 / 4, by norm_num, by norm_num, hwin (1 / 4) (by norm_num) (by norm_num)⟩
  simpa using secgameprop3 (X := UnitInterval) (μ := unitIntervalMeasure) zero_lt_one
    isAhlforsRegularUpTo_unitIntervalMeasure hW

/-- Countable intersection across all integer bases `γ ≥ 2` of points whose orbits under
`γ x mod 1` avoid `0` (all of which fail `IsNormalToBase` for every `γ ≥ 2` by
`not_isNormalToBase_of_mem_compl_shrinkingTargetSet`) is `α`-winning in Schmidt's game for all
`α ∈ (0, 1 / 2)` and has Hausdorff dimension `1`. -/
theorem not_normal_iInter_alphaWinning_and_dimH :
    (∀ α : ℝ, 0 < α → α < 1 / 2 →
      MetricSchmidtGame.IsAlphaWinning α
        (⋂ γ : {g : ℕ // 2 ≤ g}, (shrinkingTargetSet (systemIMap (γ.1 : ℝ)) unitZero)ᶜ)) ∧
      dimH (⋂ γ : {g : ℕ // 2 ≤ g}, (shrinkingTargetSet (systemIMap (γ.1 : ℝ)) unitZero)ᶜ) = 1 := by
  have hwin : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      MetricSchmidtGame.IsAlphaWinning α
        (⋂ γ : {g : ℕ // 2 ≤ g}, (shrinkingTargetSet (systemIMap (γ.1 : ℝ)) unitZero)ᶜ) :=
    fun α hα0 hα1 ↦ secgameprop2 hα0 (by linarith) fun γ ↦ (classicthm2 hα0 hα1).1 γ.1 γ.2 unitZero
  refine ⟨hwin, ?_⟩
  have hW : MetricSchmidtGame.IsWinning
      (⋂ γ : {g : ℕ // 2 ≤ g}, (shrinkingTargetSet (systemIMap (γ.1 : ℝ)) unitZero)ᶜ) :=
    ⟨1 / 4, by norm_num, by norm_num, hwin (1 / 4) (by norm_num) (by norm_num)⟩
  simpa using secgameprop3 (X := UnitInterval) (μ := unitIntervalMeasure) zero_lt_one
    isAhlforsRegularUpTo_unitIntervalMeasure hW

/-- The non-shrinking-target sets `(shrinkingTargetSet (systemIMap (γ : ℝ)) y)ᶜ` (`2 ≤ γ`,
`y ∈ [0, 1]`), `(shrinkingTargetSet systemIIMap unitZero)ᶜ`, and `badlyApproxUnitInterval` all
have Hausdorff dimension `1`. -/
theorem classicthm1 :
    (∀ (γ : ℕ), 2 ≤ γ → ∀ (y : UnitInterval),
      dimH (shrinkingTargetSet (systemIMap (γ : ℝ)) y)ᶜ = 1) ∧
      dimH (shrinkingTargetSet systemIIMap unitZero)ᶜ = 1 ∧
      dimH badlyApproxUnitInterval = 1 :=
  ⟨fun γ hγ y ↦ (classicthm3.1 γ hγ y).dimH_eq_unitInterval,
   classicthm3.2.dimH_eq_unitInterval,
   isAbsWinning_badlyApproxUnitInterval.dimH_eq_unitInterval⟩

/-- Concrete joint satisfiability / density / non-vacuity sanity check: on `UnitInterval`, the
non-recurrent sets of `systemIMap 2` and `systemIIMap`, as well as `badlyApproxUnitInterval`, are
all dense, nonempty, and of Hausdorff dimension `1`. -/
theorem twistedBadlyApprox_concrete_witnesses :
    Dense (recurrentSet (systemIMap 2))ᶜ ∧
      Dense (recurrentSet systemIIMap)ᶜ ∧
      Dense badlyApproxUnitInterval ∧
      dimH (recurrentSet (systemIMap 2))ᶜ = 1 ∧
      dimH (recurrentSet systemIIMap)ᶜ = 1 := by
  have h1 : IsAbsWinning (recurrentSet (systemIMap 2))ᶜ := by
    simpa using isAbsWinning_compl_recurrentSet_systemI (γ := 2) (by omega)
  have h2 : IsAbsWinning (recurrentSet systemIIMap)ᶜ :=
    isAbsWinning_compl_recurrentSet_systemII
  have h3 : IsAbsWinning badlyApproxUnitInterval := isAbsWinning_badlyApproxUnitInterval
  have hw1 : MetricSchmidtGame.IsWinning (recurrentSet (systemIMap 2))ᶜ :=
    ⟨1 / 4, by norm_num, by norm_num, secgameprop4 h1 (by norm_num) (by norm_num)⟩
  have hw2 : MetricSchmidtGame.IsWinning (recurrentSet systemIIMap)ᶜ :=
    ⟨1 / 4, by norm_num, by norm_num, secgameprop4 h2 (by norm_num) (by norm_num)⟩
  have hw3 : MetricSchmidtGame.IsWinning badlyApproxUnitInterval :=
    ⟨1 / 4, by norm_num, by norm_num, secgameprop4 h3 (by norm_num) (by norm_num)⟩
  exact ⟨secgameprop1 hw1, secgameprop1 hw2, secgameprop1 hw3,
    h1.dimH_eq_unitInterval, h2.dimH_eq_unitInterval⟩

end Papers.arxiv_2512_04236

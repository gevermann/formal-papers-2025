module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205 (2025-09-15), https://arxiv.org/abs/2509.12205. Original paper
   copyright (c) 2025 Achraf Bouhmady, Mustapha Serhani, and Nadia Raissi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.ObstacleHJB
public import Papers.arxiv_2509_12205.LongTermViability

import PaperLib.Analysis.Viscosity.ObstacleComparison
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Long-Term Capture Basin, Regularity, Obstacle HJB (`HJB2`), and Table 2 Witness

Formalizes Phase 2 of Section 5.1 (`main.tex` lines 782–838) and the Table 2 equilibrium
verification (`main.tex` lines 1042–1056) of Bouhmady–Serhani–Raissi:

1. **Properties of `Viab_{C'}`**: `isClosed_longTermViabilityKernel` (via global `1`-Lipschitz
   continuity of `longTermViabValue` at `λ = longTermFieldLip P U + 1`) and
   `longTermViabilityKernel_subset_interior_domain`.
2. **Phase 2 penalties, capture basin, and value function (`eqs. (g), (v0)`)**:
   `longTermConstraintPenalty`, `longTermViabTargetPenalty`, `longTermCaptureBasin`, and
   `longTermCaptureValue`, with terminal, open-interval, and lower-obstacle bounds.
3. **Capture basin characterization (`main.tex:813–815`)**: `longTermCaptureBasin_eq` proving
   `Cap_{Viab_{C'}}(t) = {y ∈ Ω | v(t, y) ≤ 0}` via `exists_longTermTraj_limit_on_Icc`.
4. **Dynamic programming, regularity, and `HJB2` (`main.tex:816–831`)**:
   `longTermCaptureValue_dpp`, spatial/temporal Lipschitz bounds, local Lipschitz continuity on
   `Icc 0 t₁ ×ˢ closedBall 0 R`, joint continuity, linear growth, viscosity subsolution,
   supersolution, solution, and comparison uniqueness (`longTermCaptureValue_unique`).
5. **Table 2 non-vacuity (`table2_longTermCapture_nonvacuous`)**: explicit equilibrium witness
   `!₂[279 / 275, 30, 217 / 55]` under constant control `(259 / 2, 36)` and `sbar = 40`.

## Main declarations

* `isClosed_longTermViabilityKernel`, `longTermViabilityKernel_subset_interior_domain`.
* `longTermConstraintPenalty`, `longTermViabTargetPenalty`, `longTermCaptureBasin`,
  `longTermCaptureValue`.
* `longTermCaptureBasin_eq`, `longTermCaptureValue_dpp`.
* `abs_longTermCaptureValue_sub_space_le`, `abs_longTermCaptureValue_sub_time_le`,
  `abs_longTermCaptureValue_sub_time_abs_le`, `lipschitzOnWith_longTermCaptureValue_prod`,
  `continuousOn_longTermCaptureValue`, `abs_longTermCaptureValue_le_growth`.
* `longTermCaptureValue_isEvolutiveObstacleHJSubsolutionOn`,
  `longTermCaptureValue_isEvolutiveObstacleHJSupersolutionOn`,
  `longTermCaptureValue_isEvolutiveObstacleHJSolutionOn`, `longTermCaptureValue_unique`.
* `table2_longTermCapture_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Section 5.1 Phase 2 (`lines 782–838`) and Section 6.2 Table 2 (`lines 1042–1056`).

## Formalization notes

None in this module (the Section 5.1 Hamiltonian discrepancy witnesses live in
`Papers/arxiv_2509_12205/Hamiltonians.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12205

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### 1. Shared Helper Lemmas and Closedness of `Viab_{C'}` -/

section ViabilityKernelProperties

private lemma abs_max_sub_max_le {a b c d C : ℝ} (h1 : |a - c| ≤ C) (h2 : |b - d| ≤ C) :
    |max a b - max c d| ≤ C := by
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp h1
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp h2
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hle : max a b ≤ max c d + C :=
      max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
    linarith
  · have hle : max c d ≤ max a b + C :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith

private lemma abs_csInf_range_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ} {C : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ a, |f a - g a| ≤ C) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ C := by
  have hle : ∀ {u v : α → ℝ}, BddBelow (Set.range u) → (∀ a, u a ≤ v a + C) →
      sInf (Set.range u) - sInf (Set.range v) ≤ C := fun {u v} hu huv ↦ by
    have hinf : sInf (Set.range u) - C ≤ sInf (Set.range v) := by
      refine le_csInf (Set.range_nonempty v) ?_
      rintro _ ⟨a, rfl⟩
      have h1 : sInf (Set.range u) ≤ u a := csInf_le hu ⟨a, rfl⟩
      linarith [huv a]
    linarith
  refine abs_sub_le_iff.mpr ⟨hle hf fun a ↦ ?_, hle hg fun a ↦ ?_⟩
  · linarith [(abs_sub_le_iff.mp (h a)).1]
  · linarith [(abs_sub_le_iff.mp (h a)).2]

private lemma abs_csSup_range_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ} {C : ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    (h : ∀ a, |f a - g a| ≤ C) :
    |sSup (Set.range f) - sSup (Set.range g)| ≤ C := by
  have hle : ∀ {u v : α → ℝ}, BddAbove (Set.range v) → (∀ a, u a ≤ v a + C) →
      sSup (Set.range u) - sSup (Set.range v) ≤ C := fun {u v} hv huv ↦ by
    have hsup : sSup (Set.range u) ≤ sSup (Set.range v) + C := by
      refine csSup_le (Set.range_nonempty u) ?_
      rintro _ ⟨a, rfl⟩
      have h1 : v a ≤ sSup (Set.range v) := le_csSup hv ⟨a, rfl⟩
      linarith [huv a]
    linarith
  refine abs_sub_le_iff.mpr ⟨hle hg fun a ↦ ?_, hle hf fun a ↦ ?_⟩
  · linarith [(abs_sub_le_iff.mp (h a)).1]
  · linarith [(abs_sub_le_iff.mp (h a)).2]

private lemma nonempty_admissibleLongTermControl {P : ProductionParameters} {sbar : ℝ}
    (hp : P.pMin ≤ P.pMax) (hs : 0 ≤ sbar) :
    Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
  ⟨⟨fun _ ↦ (P.pMin, 0), isBoxControl_const ⟨⟨le_rfl, hp⟩, ⟨le_rfl, hs⟩⟩⟩⟩

private lemma s_mul_exp_neg_le_one {a s : ℝ} (ha : 0 < a) : s * Real.exp (-a * s) ≤ 1 / a := by
  have hdiv : s ≤ Real.exp (a * s) / a :=
    (le_div_iff₀' ha).mpr (by linarith [Real.add_one_le_exp (a * s)])
  calc s * Real.exp (-a * s)
    _ ≤ (Real.exp (a * s) / a) * Real.exp (-a * s) :=
      mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    _ = (Real.exp (a * s) * Real.exp (-a * s)) / a := by ring
    _ = 1 / a := by rw [← Real.exp_add, show a * s + -a * s = 0 by ring, Real.exp_zero]

private lemma bddAbove_longTermTraj_range {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) :
    BddAbove (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
      Real.exp (-lam * s.1) *
        longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1)) := by
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ longTermStateDomain := by simp
  have hlam_pos : 0 < lam := lt_trans zero_lt_one ((one_le_longTermFieldLip P U).trans_lt hlam)
  have hdiff_pos : 0 < lam - longTermFieldLip P U := sub_pos.mpr hlam
  refine ⟨|longTermTargetPenalty L 0| + ‖y‖ +
    (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) / (lam - longTermFieldLip P U), ?_⟩
  rintro _ ⟨⟨s, hs⟩, rfl⟩
  dsimp only
  have hpen := HamiltonJacobi.abs_signedDist_le_add_dist (M := longTermTargetSet L)
    (Ω := longTermStateDomain) (x :=
      longTermTraj P hP U sbar 0 s hs ω.1 (ω.2.on_Icc le_rfl) y s) hx₀
  have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar 0 s hs ω.1
    (ω.2.on_Icc le_rfl) y s ⟨hs, le_rfl⟩
  rw [sub_zero] at hdisp
  have hdist : dist (longTermTraj P hP U sbar 0 s hs ω.1 (ω.2.on_Icc le_rfl) y s) 0 ≤
      ‖y‖ + ‖longTermTraj P hP U sbar 0 s hs ω.1 (ω.2.on_Icc le_rfl) y s - y‖ := by
    rw [dist_zero_right]
    simpa only [add_sub_cancel] using
      norm_add_le y (longTermTraj P hP U sbar 0 s hs ω.1 (ω.2.on_Icc le_rfl) y s - y)
  have hexp1 : Real.exp (-lam * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) hs)
  have hexp2 : Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * s) ≤
      1 / (lam - longTermFieldLip P U) := by
    have heq : Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * s) =
        s * Real.exp (-(lam - longTermFieldLip P U) * s) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rw [heq]; exact s_mul_exp_neg_le_one hdiff_pos
  have hc_nn : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖ :=
    add_nonneg (longTermFieldBound_nonneg P U sbar)
      (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg _))
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-lam * s) *
        |longTermTargetPenalty L (longTermTraj P hP U sbar 0 s hs ω.1 (ω.2.on_Icc le_rfl) y s)|
    _ ≤ Real.exp (-lam * s) * (|longTermTargetPenalty L 0| + ‖y‖ +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
            Real.exp (longTermFieldLip P U * s) * s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        rw [← longTermTargetPenalty_def, ← longTermTargetPenalty_def] at hpen
        linarith [hpen, hdist, hdisp]
    _ = Real.exp (-lam * s) * (|longTermTargetPenalty L 0| + ‖y‖) +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
            (Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * s)) := by ring
    _ ≤ 1 * (|longTermTargetPenalty L 0| + ‖y‖) +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
            (1 / (lam - longTermFieldLip P U)) :=
        add_le_add (mul_le_mul_of_nonneg_right hexp1 (by positivity))
          (mul_le_mul_of_nonneg_left hexp2 hc_nn)
    _ = |longTermTargetPenalty L 0| + ‖y‖ +
          (longTermFieldBound P U sbar +
            longTermFieldLip P U * ‖y‖) / (lam - longTermFieldLip P U) := by
        ring

private lemma lipschitzWith_longTermViabValue_aux {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    LipschitzWith 1 (longTermViabValue P hP U sbar (longTermFieldLip P U + 1) L) := by
  let lam := longTermFieldLip P U + 1
  have hlam : longTermFieldLip P U < lam := lt_add_one _
  have hne := nonempty_admissibleLongTermControl hp hs
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
    longTermViabValue_def, longTermViabValue_def]
  refine abs_csInf_range_sub_le (bddBelow_longTermViabValue_range hP L hlam y)
    (bddBelow_longTermViabValue_range hP L hlam y') fun ω ↦ ?_
  refine abs_csSup_range_sub_le (bddAbove_longTermTraj_range hP L hlam ω y)
    (bddAbove_longTermTraj_range hP L hlam ω y') fun s ↦ ?_
  have hpen := (lipschitzWith_longTermTargetPenalty hp_min hq_min hi_min).dist_le_mul
    (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1)
    (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y' s.1)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hpen
  have hgron := norm_longTermTraj_sub_le P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl)
    y y' s.1 ⟨s.2, le_rfl⟩
  rw [sub_zero] at hgron
  have hexp_le : Real.exp (-lam * s.1) * Real.exp (longTermFieldLip P U * s.1) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [s.2]
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-lam * s.1) *
        |longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1) -
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y' s.1)|
    _ ≤ Real.exp (-lam * s.1) * (Real.exp (longTermFieldLip P U * s.1) * ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left (hpen.trans hgron) (Real.exp_nonneg _)
    _ = (Real.exp (-lam * s.1) * Real.exp (longTermFieldLip P U * s.1)) * ‖y - y'‖ := by ring
    _ ≤ 1 * ‖y - y'‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    _ = ‖y - y'‖ := one_mul _

private lemma continuous_longTermViabValue_aux {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    Continuous (longTermViabValue P hP U sbar (longTermFieldLip P U + 1) L) :=
  (lipschitzWith_longTermViabValue_aux hP hp hs U hp_min hq_min hi_min).continuous

/-- Closedness of the long-term viability kernel `Viab_{C'}` when `C' ⊆ interior Ω`. -/
theorem isClosed_longTermViabilityKernel {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    IsClosed (longTermViabilityKernel P hP U sbar L) := by
  rw [longTermViabilityKernel_eq hP hp hs L hL (lt_add_one (longTermFieldLip P U))]
  have heq : {y ∈ longTermStateDomain |
        longTermViabValue P hP U sbar (longTermFieldLip P U + 1) L y ≤ 0} =
      longTermStateDomain ∩
        (longTermViabValue P hP U sbar (longTermFieldLip P U + 1) L ⁻¹' Iic 0) := rfl
  rw [heq]
  exact isClosed_longTermStateDomain.inter
    (isClosed_Iic.preimage (continuous_longTermViabValue_aux hP hp hs U hp_min hq_min hi_min))

/-- Every point of `Viab_{C'}` lies in `interior longTermStateDomain` when `C'` has strictly
positive lower bounds. -/
theorem longTermViabilityKernel_subset_interior_domain {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) {L : LongTermConstraints} (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    longTermViabilityKernel P hP U sbar L ⊆ interior longTermStateDomain := by
  rw [interior_longTermStateDomain_eq]
  intro y hy
  have ht := longTermViabilityKernel_subset_targetSet hy
  exact ⟨hp_min.trans_le ht.1.1, hq_min.trans_le ht.2.1.1, hi_min.trans_le ht.2.2.1⟩

end ViabilityKernelProperties

/-! ### 2. Phase 2 Penalties, Capture Basin, and Value Function (`eqs. (g), (v0)`) -/

section Phase2Definitions

/-- Signed distance penalty `g` for the long-term constraint set `K` relative to `Ω = ℝ_+^3`
(`eq. (g)`). -/
def longTermConstraintPenalty (L : LongTermConstraints) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  HamiltonJacobi.signedDist (longTermConstraintSet L) longTermStateDomain

/-- Definitional unfolding of `longTermConstraintPenalty`. -/
theorem longTermConstraintPenalty_def (L : LongTermConstraints)
    (x : EuclideanSpace ℝ (Fin 3)) :
    longTermConstraintPenalty L x =
      HamiltonJacobi.signedDist (longTermConstraintSet L) longTermStateDomain x := by
  rw [longTermConstraintPenalty]

/-- Under `L.Valid`, `g x ≤ 0` if and only if `x ∈ longTermConstraintSet L`. -/
@[grind =]
theorem longTermConstraintPenalty_nonpos_iff {L : LongTermConstraints} (hL : L.Valid)
    (x : EuclideanSpace ℝ (Fin 3)) :
    longTermConstraintPenalty L x ≤ 0 ↔ x ∈ longTermConstraintSet L :=
  HamiltonJacobi.signedDist_nonpos_iff (isClosed_longTermConstraintSet L)
    (nonempty_longTermConstraintSet hL) x

/-- When `0 < L.prodMin, L.qualMin, L.invMin`, `K ⊆ interior Ω`, so `g` agrees with the
unrestricted signed distance to `K`. -/
theorem longTermConstraintPenalty_eq_univ {L : LongTermConstraints} (hp : 0 < L.prodMin)
    (hq : 0 < L.qualMin) (hi : 0 < L.invMin) :
    longTermConstraintPenalty L =
      HamiltonJacobi.signedDist (longTermConstraintSet L) Set.univ :=
  HamiltonJacobi.signedDist_eq_univ_of_subset_interior (isClosed_longTermConstraintSet L)
    (longTermConstraintSet_subset_interior_domain hp hq hi)

/-- When `0 < L.prodMin, L.qualMin, L.invMin`, `longTermConstraintPenalty L` is globally
`1`-Lipschitz. -/
theorem lipschitzWith_longTermConstraintPenalty {L : LongTermConstraints} (hp : 0 < L.prodMin)
    (hq : 0 < L.qualMin) (hi : 0 < L.invMin) :
    LipschitzWith 1 (longTermConstraintPenalty L) := by
  rw [longTermConstraintPenalty_eq_univ hp hq hi]
  exact HamiltonJacobi.lipschitzWith_signedDist_univ (isClosed_longTermConstraintSet L)

/-- Global continuity of `longTermConstraintPenalty L` when `0 < L.prodMin, L.qualMin, L.invMin`. -/
theorem continuous_longTermConstraintPenalty {L : LongTermConstraints} (hp : 0 < L.prodMin)
    (hq : 0 < L.qualMin) (hi : 0 < L.invMin) :
    Continuous (longTermConstraintPenalty L) :=
  (lipschitzWith_longTermConstraintPenalty hp hq hi).continuous

private lemma abs_signedDist_longTerm_le (M : Set (EuclideanSpace ℝ (Fin 3)))
    (z : EuclideanSpace ℝ (Fin 3)) :
    |HamiltonJacobi.signedDist M longTermStateDomain z| ≤
      |HamiltonJacobi.signedDist M longTermStateDomain 0| + ‖z‖ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ longTermStateDomain := by
    rw [mem_longTermStateDomain_iff]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  simpa only [dist_zero_right] using HamiltonJacobi.abs_signedDist_le_add_dist (M := M) h0

/-- Origin triangle bound for `longTermConstraintPenalty`. -/
theorem abs_longTermConstraintPenalty_le (L : LongTermConstraints)
    (z : EuclideanSpace ℝ (Fin 3)) :
    |longTermConstraintPenalty L z| ≤ |longTermConstraintPenalty L 0| + ‖z‖ := by
  simpa only [longTermConstraintPenalty_def] using
    abs_signedDist_longTerm_le (longTermConstraintSet L) z

/-- Signed distance penalty `v₀` for the long-term viability kernel `Viab_{C'}` relative to
`Ω = ℝ_+^3` (`eq. (v0)`). -/
def longTermViabTargetPenalty (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  HamiltonJacobi.signedDist (longTermViabilityKernel P hP U sbar L) longTermStateDomain

/-- Definitional unfolding of `longTermViabTargetPenalty`. -/
theorem longTermViabTargetPenalty_def (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (x : EuclideanSpace ℝ (Fin 3)) :
    longTermViabTargetPenalty P hP U sbar L x =
      HamiltonJacobi.signedDist (longTermViabilityKernel P hP U sbar L) longTermStateDomain x := by
  rw [longTermViabTargetPenalty]

/-- When `Viab_{C'}` is closed and nonempty, `v₀ x ≤ 0 ↔ x ∈ Viab_{C'}`. -/
@[grind =]
theorem longTermViabTargetPenalty_nonpos_iff {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin)
    (hViab_ne : (longTermViabilityKernel P hP U sbar L).Nonempty)
    (x : EuclideanSpace ℝ (Fin 3)) :
    longTermViabTargetPenalty P hP U sbar L x ≤ 0 ↔
      x ∈ longTermViabilityKernel P hP U sbar L :=
  HamiltonJacobi.signedDist_nonpos_iff
    (isClosed_longTermViabilityKernel hP hp hs U hL hp_min hq_min hi_min) hViab_ne x

/-- When `C' ⊆ interior Ω`, `Viab_{C'} ⊆ interior Ω` is closed, so `v₀` agrees with the
unrestricted signed distance to `Viab_{C'}`. -/
theorem longTermViabTargetPenalty_eq_univ {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    longTermViabTargetPenalty P hP U sbar L =
      HamiltonJacobi.signedDist (longTermViabilityKernel P hP U sbar L) Set.univ :=
  HamiltonJacobi.signedDist_eq_univ_of_subset_interior
    (isClosed_longTermViabilityKernel hP hp hs U hL hp_min hq_min hi_min)
    (longTermViabilityKernel_subset_interior_domain hP U sbar hp_min hq_min hi_min)

/-- Global `1`-Lipschitz continuity of `longTermViabTargetPenalty` when `C' ⊆ interior Ω`. -/
theorem lipschitzWith_longTermViabTargetPenalty {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    LipschitzWith 1 (longTermViabTargetPenalty P hP U sbar L) := by
  rw [longTermViabTargetPenalty_eq_univ hP hp hs U hL hp_min hq_min hi_min]
  exact HamiltonJacobi.lipschitzWith_signedDist_univ
    (isClosed_longTermViabilityKernel hP hp hs U hL hp_min hq_min hi_min)

/-- Continuity of `longTermViabTargetPenalty` when `C' ⊆ interior Ω`. -/
theorem continuous_longTermViabTargetPenalty {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin) :
    Continuous (longTermViabTargetPenalty P hP U sbar L) :=
  (lipschitzWith_longTermViabTargetPenalty hP hp hs U hL hp_min hq_min hi_min).continuous

/-- Origin triangle bound for `longTermViabTargetPenalty`. -/
theorem abs_longTermViabTargetPenalty_le (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (z : EuclideanSpace ℝ (Fin 3)) :
    |longTermViabTargetPenalty P hP U sbar L z| ≤
      |longTermViabTargetPenalty P hP U sbar L 0| + ‖z‖ := by
  simpa only [longTermViabTargetPenalty_def] using
    abs_signedDist_longTerm_le (longTermViabilityKernel P hP U sbar L) z

/-- Phase 2 capture basin `Cap_{Viab_{C'}}(t)` at time `t` for terminal time `t₁`
(`main.tex:782, 814`). -/
def longTermCaptureBasin (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (t₁ t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y ∈ longTermStateDomain |
    ∃ (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) (ω : ℝ → ℝ × ℝ)
      (hω : IsAdmissibleLongTermControl P sbar ω),
      longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y t₁ ∈
        longTermViabilityKernel P hP U sbar L ∧
      ∀ s ∈ Ioo t t₁,
        longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y s ∈ longTermConstraintSet L}

/-- Definitional unfolding of `longTermCaptureBasin`. -/
theorem longTermCaptureBasin_def (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (t₁ t : ℝ) :
    longTermCaptureBasin P hP U sbar L t₁ t =
      {y ∈ longTermStateDomain |
        ∃ (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) (ω : ℝ → ℝ × ℝ)
          (hω : IsAdmissibleLongTermControl P sbar ω),
          longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y t₁ ∈
            longTermViabilityKernel P hP U sbar L ∧
          ∀ s ∈ Ioo t t₁,
            longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y s ∈
              longTermConstraintSet L} := by
  rw [longTermCaptureBasin]

/-- Membership characterization for `longTermCaptureBasin`. -/
@[simp, grind =]
theorem mem_longTermCaptureBasin_iff (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (t₁ t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ longTermCaptureBasin P hP U sbar L t₁ t ↔
      y ∈ longTermStateDomain ∧
      ∃ (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) (ω : ℝ → ℝ × ℝ)
        (hω : IsAdmissibleLongTermControl P sbar ω),
        longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y t₁ ∈
          longTermViabilityKernel P hP U sbar L ∧
        ∀ s ∈ Ioo t t₁,
          longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y s ∈
            longTermConstraintSet L := by
  rw [longTermCaptureBasin_def, Set.mem_ofPred_eq]

/-- Phase 2 capture value function `v(t, y)` (`main.tex:808`), penalized on `[t, t₁]` (`0` outside
`0 ≤ t ≤ t₁`). -/
def longTermCaptureValue (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (t₁ t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if h : 0 ≤ t ∧ t ≤ t₁ then
    sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermViabTargetPenalty P hP U sbar L
            (longTermTraj P hP U sbar t t₁ h.2 ω.1 (ω.2.on_Icc h.1) y t₁))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t t₁ h.2 ω.1 (ω.2.on_Icc h.1) y '' Icc t t₁)))
  else 0

/-- Definitional unfolding of `longTermCaptureValue`. -/
theorem longTermCaptureValue_def (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) (t₁ t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermCaptureValue P hP U sbar L t₁ t y =
      if h : 0 ≤ t ∧ t ≤ t₁ then
        sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
          max (longTermViabTargetPenalty P hP U sbar L
                (longTermTraj P hP U sbar t t₁ h.2 ω.1 (ω.2.on_Icc h.1) y t₁))
            (sSup (longTermConstraintPenalty L ∘
              longTermTraj P hP U sbar t t₁ h.2 ω.1 (ω.2.on_Icc h.1) y '' Icc t t₁)))
      else 0 := by
  rw [longTermCaptureValue]

/-- Unfolding `longTermCaptureValue` on `[0, t₁]`. -/
theorem longTermCaptureValue_of_mem_Icc {P : ProductionParameters} {hP : P.Nonneg}
    {U sbar : ℝ} {L : LongTermConstraints} {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermCaptureValue P hP U sbar L t₁ t y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        max (longTermViabTargetPenalty P hP U sbar L
              (longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y t₁))
          (sSup (longTermConstraintPenalty L ∘
            longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y '' Icc t t₁))) := by
  rw [longTermCaptureValue_def]; split_ifs with h
  · rfl
  · exact absurd ⟨ht0, ht1⟩ h

/-- Uniform trajectory norm bound on `[t, t₁]` for `longTermTraj`. -/
theorem norm_longTermTraj_le {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    {t t₁ : ℝ} (ht1 : t ≤ t₁) {ω : ℝ → ℝ × ℝ} (hω : IsAdmissibleLongTermControlOn P sbar t t₁ ω)
    (y : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : s ∈ Icc t t₁) :
    ‖longTermTraj P hP U sbar t t₁ ht1 ω hω y s‖ ≤
      ‖y‖ + (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t) := by
  have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar t t₁ ht1 ω hω y s hs
  have hC_nn : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖ :=
    add_nonneg (longTermFieldBound_nonneg P U sbar)
      (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg y))
  have hexp_le : Real.exp (longTermFieldLip P U * (s - t)) ≤
      Real.exp (longTermFieldLip P U * (t₁ - t)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t)
      (longTermFieldLip_nonneg P U))
  have hstep : (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
      Real.exp (longTermFieldLip P U * (s - t)) * (s - t) ≤
      (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_nn) (sub_le_sub_right hs.2 t)
      (sub_nonneg.mpr hs.1) (mul_nonneg hC_nn (Real.exp_nonneg _))
  have htri : ‖longTermTraj P hP U sbar t t₁ ht1 ω hω y s‖ ≤
      ‖y‖ + ‖longTermTraj P hP U sbar t t₁ ht1 ω hω y s - y‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le y (longTermTraj P hP U sbar t t₁ ht1 ω hω y s - y)
  linarith

/-- Upper boundedness of the running constraint penalty along any long-term trajectory. -/
theorem bddAbove_longTermConstraint_image {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) (L : LongTermConstraints) (t t₁ : ℝ) (ht1 : t ≤ t₁) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleLongTermControlOn P sbar t t₁ ω) (y : EuclideanSpace ℝ (Fin 3)) :
    BddAbove (longTermConstraintPenalty L ∘
      longTermTraj P hP U sbar t t₁ ht1 ω hω y '' Icc t t₁) := by
  let R := ‖y‖ + (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
    Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t)
  refine ⟨|longTermConstraintPenalty L 0| + R, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 := abs_longTermConstraintPenalty_le L (longTermTraj P hP U sbar t t₁ ht1 ω hω y s)
  have h2 := norm_longTermTraj_le hP U sbar ht1 hω y hs
  have h3 := le_abs_self (longTermConstraintPenalty L (longTermTraj P hP U sbar t t₁ ht1 ω hω y s))
  dsimp only [Function.comp_apply] at h3 ⊢; linarith

/-- Uniform absolute bound for the penalized Phase 2 cost functional. -/
theorem abs_longTermCaptureCost_le {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) (L : LongTermConstraints) (t t₁ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ t₁)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) :
    |max (longTermViabTargetPenalty P hP U sbar L
            (longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y t₁))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y '' Icc t t₁))| ≤
      max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| +
        (‖y‖ + (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
          Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t)) := by
  let x := longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y
  let R := ‖y‖ + (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
    Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t)
  let B := max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| + R
  have hv₀ : |longTermViabTargetPenalty P hP U sbar L (x t₁)| ≤ B := by
    have h1 := abs_longTermViabTargetPenalty_le P hP U sbar L (x t₁)
    have h2 := norm_longTermTraj_le hP U sbar ht1 (ω.2.on_Icc ht0) y ⟨ht1, le_rfl⟩
    have h3 : |longTermViabTargetPenalty P hP U sbar L 0| ≤
        max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| :=
      le_max_left _ _
    linarith
  have hg_mem : ∀ s ∈ Icc t t₁, |longTermConstraintPenalty L (x s)| ≤ B := fun s hs ↦ by
    have h1 := abs_longTermConstraintPenalty_le L (x s)
    have h2 := norm_longTermTraj_le hP U sbar ht1 (ω.2.on_Icc ht0) y hs
    have h3 : |longTermConstraintPenalty L 0| ≤
        max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| :=
      le_max_right _ _
    linarith
  have hg_sup : |sSup (longTermConstraintPenalty L ∘ x '' Icc t t₁)| ≤ B := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hle := le_csSup (bddAbove_longTermConstraint_image hP U sbar L t t₁ ht1
        (ω.2.on_Icc ht0) y) ⟨t, ⟨le_rfl, ht1⟩, rfl⟩
      have h0 := (abs_le.mp (hg_mem t ⟨le_rfl, ht1⟩)).1
      dsimp only [Function.comp_apply] at hle; linarith
    · refine csSup_le ⟨longTermConstraintPenalty L (x t), ⟨t, ⟨le_rfl, ht1⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩; exact (abs_le.mp (hg_mem s hs)).2
  exact abs_le.mpr
    ⟨le_max_of_le_left (abs_le.mp hv₀).1, max_le (abs_le.mp hv₀).2 (abs_le.mp hg_sup).2⟩

/-- The image minimized in `longTermCaptureValue` is bounded below for any `0 ≤ t ≤ t₁`. -/
theorem bddBelow_longTermCaptureValue_range {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) (L : LongTermConstraints) (t₁ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    BddBelow (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermViabTargetPenalty P hP U sbar L
            (longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y t₁))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y '' Icc t t₁))) := by
  let R := ‖y‖ + (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
    Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t)
  refine ⟨-(max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| + R),
    ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact (abs_le.mp (abs_longTermCaptureCost_le hP U sbar L t t₁ ht0 ht1 ω y)).1

/-- At terminal time `t = t₁` (`0 ≤ t₁`), `longTermCaptureValue ... t₁ y = max (v₀ y) (g y)`. -/
theorem longTermCaptureValue_terminal {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ) (L : LongTermConstraints)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermCaptureValue P hP U sbar L t₁ t₁ y =
      max (longTermViabTargetPenalty P hP U sbar L y) (longTermConstraintPenalty L y) := by
  rw [longTermCaptureValue_of_mem_Icc ht₁ le_rfl]
  have hne := nonempty_admissibleLongTermControl hp hs
  have hconst : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermViabTargetPenalty P hP U sbar L
            (longTermTraj P hP U sbar t₁ t₁ le_rfl ω.1 (ω.2.on_Icc ht₁) y t₁))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t₁ t₁ le_rfl ω.1 (ω.2.on_Icc ht₁) y '' Icc t₁ t₁))) =
      {max (longTermViabTargetPenalty P hP U sbar L y) (longTermConstraintPenalty L y)} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff, Icc_self, image_singleton,
      Function.comp_apply, longTermTraj_initial, csSup_singleton, exists_const, eq_comm]
  rw [hconst, csInf_singleton]

/-- Lower obstacle bound `g y ≤ v(t, y)` for all `0 ≤ t ≤ t₁`. -/
theorem longTermConstraintPenalty_le_longTermCaptureValue {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    (L : LongTermConstraints) {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermConstraintPenalty L y ≤ longTermCaptureValue P hP U sbar L t₁ t y := by
  rw [longTermCaptureValue_of_mem_Icc ht0 ht1]
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  refine le_csInf ⟨_, ω₀, rfl⟩ ?_
  rintro _ ⟨ω, rfl⟩
  refine le_max_of_le_right ?_
  exact le_csSup (bddAbove_longTermConstraint_image hP U sbar L t t₁ ht1 (ω.2.on_Icc ht0) y)
    ⟨t, ⟨le_rfl, ht1⟩, by simp only [Function.comp_apply, longTermTraj_initial]⟩

/-- For `0 ≤ t < t₁` with `0 < L.prodMin, L.qualMin, L.invMin`, replacing `Icc t t₁` by
`Ioo t t₁` in `longTermCaptureValue` gives the same value (`main.tex:808`). -/
theorem longTermCaptureValue_eq_Ioo {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) {L : LongTermConstraints} (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermCaptureValue P hP U sbar L t₁ t y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        max (longTermViabTargetPenalty P hP U sbar L
              (longTermTraj P hP U sbar t t₁ ht1.le ω.1 (ω.2.on_Icc ht0) y t₁))
          (sSup (longTermConstraintPenalty L ∘
            longTermTraj P hP U sbar t t₁ ht1.le ω.1 (ω.2.on_Icc ht0) y '' Ioo t t₁))) := by
  rw [longTermCaptureValue_of_mem_Icc ht0 ht1.le]
  congr 1; ext r; simp only [Set.mem_range]; refine exists_congr fun ω ↦ ?_
  let x := longTermTraj P hP U sbar t t₁ ht1.le ω.1 (ω.2.on_Icc ht0) y
  have hsup_eq : sSup (longTermConstraintPenalty L ∘ x '' Icc t t₁) =
      sSup (longTermConstraintPenalty L ∘ x '' Ioo t t₁) := by
    have hIoo_ne : (longTermConstraintPenalty L ∘ x '' Ioo t t₁).Nonempty :=
      ⟨longTermConstraintPenalty L (x ((t + t₁) / 2)), (t + t₁) / 2,
        ⟨by linarith, by linarith⟩, rfl⟩
    have hBdd_Icc := bddAbove_longTermConstraint_image hP U sbar L t t₁ ht1.le (ω.2.on_Icc ht0) y
    have hBdd_Ioo : BddAbove (longTermConstraintPenalty L ∘ x '' Ioo t t₁) :=
      hBdd_Icc.mono (image_mono Ioo_subset_Icc_self)
    refine le_antisymm ?_ (csSup_le_csSup hBdd_Icc hIoo_ne (image_mono Ioo_subset_Icc_self))
    refine csSup_le ⟨longTermConstraintPenalty L (x t), t, ⟨le_rfl, ht1.le⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcont : ContinuousOn (longTermConstraintPenalty L ∘ x) (closure (Ioo t t₁)) := by
      rw [closure_Ioo ht1.ne]
      exact (continuous_longTermConstraintPenalty hp_min hq_min hi_min).comp_continuousOn
        (continuousOn_longTermTraj P hP U sbar t t₁ ht1.le ω.1 (ω.2.on_Icc ht0) y)
    have himg : longTermConstraintPenalty L (x s) ∈
        closure (longTermConstraintPenalty L ∘ x '' Ioo t t₁) :=
      hcont.image_closure ⟨s, by rwa [closure_Ioo ht1.ne], rfl⟩
    exact (isClosed_Iic.closure_subset_iff.mpr fun _ hz ↦ le_csSup hBdd_Ioo hz) himg
  rw [hsup_eq]

end Phase2Definitions

/-! ### 3. Phase 2 Capture Basin Characterization (`main.tex:813–815`) -/

section CaptureBasin

private lemma infDist_le_max_signedDist {E : Type*} [PseudoMetricSpace E]
    (M Ω : Set E) (z : E) :
    Metric.infDist z M ≤ max (HamiltonJacobi.signedDist M Ω z) 0 := by
  by_cases hz : z ∈ M
  · rw [Metric.infDist_zero_of_mem hz]; exact le_max_right _ _
  · rw [← HamiltonJacobi.signedDist_of_notMem (Ω := Ω) hz]; exact le_max_left _ _

/-- Phase 2 capture basin theorem (`main.tex:813–815`):
`Cap_{Viab_{C'}}(t) = {y ∈ Ω | v(t, y) ≤ 0}` for all `0 ≤ t ≤ t₁`. -/
theorem longTermCaptureBasin_eq {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin)
    (hViab_ne : (longTermViabilityKernel P hP U sbar L).Nonempty)
    {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) :
    longTermCaptureBasin P hP U sbar L t₁ t =
      {y ∈ longTermStateDomain | longTermCaptureValue P hP U sbar L t₁ t y ≤ 0} := by
  have hpt : 0 < L.prodTargetMin := hp_min.trans_le hL.2.1
  have hqt : 0 < L.qualTargetMin := hq_min.trans_le hL.2.2.2.2.2.1
  have hit : 0 < L.invTargetMin := hi_min.trans_le hL.2.2.2.2.2.2.2.2.2.1
  have hViab_closed := isClosed_longTermViabilityKernel hP hp hs U hL hpt hqt hit
  ext y
  rw [mem_longTermCaptureBasin_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, _, ω, hω, hxT, hxK⟩
    rw [longTermCaptureValue_of_mem_Icc ht0 ht1]
    have hv0 : longTermViabTargetPenalty P hP U sbar L
        (longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y t₁) ≤ 0 :=
      (longTermViabTargetPenalty_nonpos_iff hP hp hs U hL hpt hqt hit hViab_ne _).mpr hxT
    have hg : sSup (longTermConstraintPenalty L ∘
        longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y '' Icc t t₁) ≤ 0 := by
      refine csSup_le ⟨longTermConstraintPenalty L y, t, ⟨le_rfl, ht1⟩,
        by simp only [Function.comp_apply, longTermTraj_initial]⟩ ?_
      rintro _ ⟨s, hs_mem, rfl⟩
      refine (longTermConstraintPenalty_nonpos_iff hL _).mpr ?_
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · obtain rfl : s = t := le_antisymm hs_mem.2 hs_mem.1
        rw [longTermTraj_initial] at hxT ⊢
        exact longTermViabilityKernel_subset_constraintSet hL hxT
      · have hclosed : IsClosed (Icc t t₁ ∩
            longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y ⁻¹'
              longTermConstraintSet L) :=
          (continuousOn_longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0)
            y).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_longTermConstraintSet L)
        have hcl : closure (Ioo t t₁) ⊆ Icc t t₁ ∩
            longTermTraj P hP U sbar t t₁ ht1 ω (hω.on_Icc ht0) y ⁻¹'
              longTermConstraintSet L :=
          hclosed.closure_subset_iff.mpr fun r hr ↦ ⟨⟨hr.1.le, hr.2.le⟩, hxK r hr⟩
        rw [closure_Ioo hlt.ne] at hcl; exact (hcl hs_mem).2
    exact (csInf_le (bddBelow_longTermCaptureValue_range hP U sbar L t₁ t ht0 ht1 y)
      ⟨⟨ω, hω⟩, rfl⟩).trans (max_le hv0 hg)
  · intro hv_le
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · rw [longTermCaptureValue_terminal hP hp hs U L ht0 y] at hv_le
      obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
      refine ⟨ht0, le_rfl, ω₀.1, ω₀.2, ?_,
        fun s hs_mem ↦ False.elim (not_lt_of_ge hs_mem.1.le hs_mem.2)⟩
      rw [longTermTraj_initial]
      exact (longTermViabTargetPenalty_nonpos_iff hP hp hs U hL hpt hqt hit hViab_ne y).mp
        ((max_le_iff.mp hv_le).1)
    · have hseq : ∀ j : ℕ, ∃ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
          max (longTermViabTargetPenalty P hP U sbar L
                (longTermTraj P hP U sbar t t₁ hlt.le ω.1 (ω.2.on_Icc ht0) y t₁))
            (sSup (longTermConstraintPenalty L ∘
              longTermTraj P hP U sbar t t₁ hlt.le ω.1 (ω.2.on_Icc ht0) y '' Icc t t₁)) <
            1 / ((j : ℝ) + 1) := fun j ↦ by
        have hlt_j : longTermCaptureValue P hP U sbar L t₁ t y < 1 / ((j : ℝ) + 1) :=
          lt_of_le_of_lt hv_le (by positivity)
        rw [longTermCaptureValue_of_mem_Icc ht0 hlt.le] at hlt_j
        obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
        obtain ⟨_, ⟨ω, rfl⟩, hr⟩ := (csInf_lt_iff
          (bddBelow_longTermCaptureValue_range hP U sbar L t₁ t ht0 hlt.le y)
          ⟨_, ω₀, rfl⟩).mp hlt_j
        exact ⟨ω, hr⟩
      choose ωs hωs using hseq
      obtain ⟨φ, ωLim, hωLim, hφ_mono, hunif⟩ := exists_longTermTraj_limit_on_Icc hP hp hs U
        ht0 hlt y (fun j ↦ (ωs j).1) (fun j ↦ (ωs j).2)
      let traj (j : ℕ) :=
        longTermTraj P hP U sbar t t₁ hlt.le (ωs j).1 ((ωs j).2.on_Icc ht0) y
      let xLim := longTermTraj P hP U sbar t t₁ hlt.le ωLim (hωLim.on_Icc ht0) y
      have hinv_tend : Tendsto (fun r : ℕ ↦ 1 / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      refine ⟨ht0, hlt.le, ωLim, hωLim, ?_, ?_⟩
      · have hdist_le : ∀ r, Metric.infDist (traj (φ r) t₁)
            (longTermViabilityKernel P hP U sbar L) ≤ 1 / ((φ r : ℝ) + 1) := fun r ↦
          (infDist_le_max_signedDist _ longTermStateDomain _).trans
            (max_le ((le_max_left _ _).trans (hωs (φ r)).le) (by positivity))
        have hdist_tend := ((Metric.continuous_infDist_pt
          (longTermViabilityKernel P hP U sbar L)).continuousAt.tendsto).comp
          (hunif.tendsto_at ⟨hlt.le, le_rfl⟩)
        have h0 : Metric.infDist (xLim t₁) (longTermViabilityKernel P hP U sbar L) = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto' hdist_tend hinv_tend hdist_le)
            Metric.infDist_nonneg
        rw [← hViab_closed.closure_eq]
        exact (Metric.mem_closure_iff_infDist_zero hViab_ne).mpr h0
      · intro s hs_mem
        have hsIcc : s ∈ Icc t t₁ := ⟨hs_mem.1.le, hs_mem.2.le⟩
        have hdist_le : ∀ r, Metric.infDist (traj (φ r) s) (longTermConstraintSet L) ≤
            1 / ((φ r : ℝ) + 1) := fun r ↦ by
          have hg_le : longTermConstraintPenalty L (traj (φ r) s) ≤ 1 / ((φ r : ℝ) + 1) :=
            ((le_csSup (bddAbove_longTermConstraint_image hP U sbar L t t₁ hlt.le
              ((ωs (φ r)).2.on_Icc ht0) y) ⟨s, hsIcc, rfl⟩).trans
              (le_max_right _ _)).trans (hωs (φ r)).le
          exact (infDist_le_max_signedDist _ longTermStateDomain _).trans
            (max_le hg_le (by positivity))
        have hdist_tend := ((Metric.continuous_infDist_pt
          (longTermConstraintSet L)).continuousAt.tendsto).comp (hunif.tendsto_at hsIcc)
        have h0 : Metric.infDist (xLim s) (longTermConstraintSet L) = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto' hdist_tend hinv_tend hdist_le)
            Metric.infDist_nonneg
        rw [← (isClosed_longTermConstraintSet L).closure_eq]
        exact (Metric.mem_closure_iff_infDist_zero (nonempty_longTermConstraintSet hL)).mpr h0

end CaptureBasin

end Papers.arxiv_2509_12205

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco A. Colque-Choquecallata, Efrain
   Cruz-Mullisaca, Victor H. Patty-Yujra, "Controllability of induced bilinear systems on the
   sphere", arXiv:2506.07749, https://arxiv.org/abs/2506.07749. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_07749/README.md.
-/

public import Papers.arxiv_2506_07749.InducedVectorField
public import Papers.arxiv_2506_07749.LARC
public import Papers.arxiv_2506_07749.Trajectories

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Controllability of Induced Skew-Symmetric Bilinear Systems on the Sphere

Formalizes the remainder of Section 3 of Colque-Choquecallata, Cruz-Mullisaca, and Patty-Yujra,
*Controllability of induced bilinear systems on the sphere* (`arXiv:2506.07749`, 2025):
piecewise-constant trajectories, global controllability of induced skew-symmetric systems on
`𝕊²` (Theorem 3.1), its orthogonal normal-form corollary for general
skew-symmetric `3 × 3` matrices, and the worked system Example 3.1.

## Main declarations

* `Papers.arxiv_2506_07749.IsPiecewiseTrajectory`: piecewise-constant-control ODE solutions
  `s' = h_A(s) + u h_B(s)` on `[0, T]` valued in `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
* `Papers.arxiv_2506_07749.IsControllableOnSphere`: positive-time piecewise-constant transfer
  between any two points of `𝕊²`.
* `isControllableOnSphere_canonicalSkew`: Theorem 3.1 for canonical `A = canonicalSkewA a` (`a >
  0`) and
  `B = canonicalSkewB b₁ b₂ b₃` with `[A, B] ≠ 0`, proved for all `(s₀, s₁) ∈ 𝕊² × 𝕊²`.
* `Papers.arxiv_2506_07749.isControllableOnSphere_of_skewSymmetric`,
  `Papers.arxiv_2506_07749.isControllableOnSphere_iff_satisfiesLARC_of_skewSymmetric`:
  general skew-symmetric controllability and equivalence with LARC and `[A, B] ≠ 0`.
* `Papers.arxiv_2506_07749.exampleThreeA`, `Papers.arxiv_2506_07749.exampleThreeB`,
  `Papers.arxiv_2506_07749.exampleThreeTrajZero`:
  Example 3.1 (`a = 1, b₁ = 0, b₂ = 1, b₃ = 1`), explicit `u = 0` and `u ≠ 0` trajectories,
  pole-reaching trajectories at `u = ±1` and `T = 2π / (3√3)`, circle centers
  `(-1/3, 1/3, ∓1/3)` of squared radius `2/3`, and controllability on `𝕊²`.
* `Papers.arxiv_2506_07749.controllability_nonvacuity_example`: joint non-vacuity witness for
  skew-symmetry, `[A, B] ≠ 0`, LARC, and spherical controllability.

## Source correspondence

* `paper_MColque_ECruz_VPatty_2025.tex`: Theorem 3.1 (`\label{teocontrol}`, lines 545–760) and
  Example 3.1 (lines 764–860).

## Formalization Notes

* The proof of Theorem 3.1 (`\label{teocontrol}`, lines 581–759) explicitly writes only the three
  sign cases `(π₃(s̃₀) = 0, π₃(s̃₁) = 0)`, `(π₃(s̃₀) = 0, π₃(s̃₁) > 0)`, and
  `(π₃(s̃₀) < 0, π₃(s̃₁) > 0)` instead of all sign pairs on `𝕊² × 𝕊²`, while Case 1 of lines
  551–566 divides by `b₃` under only `α = b₂² + b₃² ≠ 0` (already handled `b₃`-free in
  `Trajectories.lean`). The proof here covers every `(s̃₀, s̃₁) ∈ 𝕊² × 𝕊²` uniformly via
  horizontal-circle matching (`exists_pos_trajZero_eq`) and the pole-reaching circles of
  `exists_pole_reaching_traj`.
-/

public section

namespace Papers.arxiv_2506_07749

open scoped InnerProductSpace Matrix

/-! ### Piecewise-constant trajectories -/

/-- Inductive specification of piecewise-constant-control trajectories of
`s' = h_A(s) + u • h_B(s)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` over `[0, T]`
with strictly positive segment durations. -/
inductive IsPiecewiseTrajectory (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (ℝ → EuclideanSpace ℝ (Fin 3)) → (ℝ → ℝ) → ℝ → Prop
  | single {s : ℝ → EuclideanSpace ℝ (Fin 3)} {u₀ T : ℝ} (hT : 0 < T)
      (hcont : ContinuousOn s (Set.Icc 0 T))
      (hsphere : ∀ t ∈ Set.Icc 0 T, s t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hderiv : ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt s (inducedField A (s t) + u₀ • inducedField B (s t)) t) :
      IsPiecewiseTrajectory A B s (fun _ ↦ u₀) T
  | append {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {u₁ u₂ : ℝ → ℝ} {T₁ T₂ : ℝ}
      (h₁ : IsPiecewiseTrajectory A B s₁ u₁ T₁)
      (h₂ : IsPiecewiseTrajectory A B s₂ u₂ T₂)
      (hjoin : s₁ T₁ = s₂ 0) :
      IsPiecewiseTrajectory A B
        (fun t ↦ if t ≤ T₁ then s₁ t else s₂ (t - T₁))
        (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁))
        (T₁ + T₂)

/-- Positive-time duration of any piecewise-constant trajectory. -/
theorem IsPiecewiseTrajectory.pos {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} {T : ℝ}
    (h : IsPiecewiseTrajectory A B s u T) : 0 < T := by
  induction h with
  | single hT _ _ _ => exact hT
  | append _ _ _ ih₁ ih₂ => exact add_pos ih₁ ih₂

/-- Any piecewise-constant trajectory stays on the unit sphere `𝕊²` throughout `[0, T]`. -/
theorem IsPiecewiseTrajectory.mem_sphere {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} {T : ℝ}
    (h : IsPiecewiseTrajectory A B s u T) :
    ∀ t ∈ Set.Icc 0 T, s t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  induction h with
  | single _ _ hsphere _ => exact hsphere
  | @append s₁ s₂ u₁ u₂ T₁ T₂ h₁ h₂ _ ih₁ ih₂ =>
      intro t ht
      dsimp only
      by_cases hle : t ≤ T₁
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot)]
        exact ih₁ t ⟨ht.1, hle⟩
      · rw [ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' hle)]
        have ht' : t - T₁ ∈ Set.Icc 0 T₂ := ⟨by linarith, by linarith [ht.2]⟩
        exact ih₂ (t - T₁) ht'

/-- Any piecewise-constant trajectory is continuous on `[0, T]`. -/
theorem IsPiecewiseTrajectory.continuousOn {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} {T : ℝ}
    (h : IsPiecewiseTrajectory A B s u T) :
    ContinuousOn s (Set.Icc 0 T) := by
  induction h with
  | single _ hcont _ _ => exact hcont
  | @append s₁ s₂ u₁ u₂ T₁ T₂ h₁ h₂ hjoin ih₁ ih₂ =>
      have hT₁ : 0 < T₁ := h₁.pos
      have hT₂ : 0 < T₂ := h₂.pos
      have hpiece : ContinuousOn (fun t ↦ if t ≤ T₁ then s₁ t else s₂ (t - T₁))
          (Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂)) := by
        refine ContinuousOn.if ?_ (ih₁.mono ?_) ?_
        · intro t ht
          have ht1 : t = T₁ := by
            have hfr := ht.2
            change t ∈ frontier (Set.Iic T₁) at hfr
            rwa [frontier_Iic, Set.mem_singleton_iff] at hfr
          subst ht1
          simp [hjoin]
        · intro t ht
          have hcl : t ≤ T₁ := by
            have h2 := ht.2
            change t ∈ closure (Set.Iic T₁) at h2
            rwa [closure_Iic] at h2
          rcases ht.1 with ⟨h0, _⟩ | ⟨hge, _⟩
          · exact ⟨h0, hcl⟩
          · exact ⟨by linarith, hcl⟩
        · have hsub : ContinuousOn (fun t ↦ s₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) :=
            ih₂.comp (continuous_id.sub continuous_const).continuousOn
              (fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩)
          refine hsub.mono ?_
          intro t ht
          have hcompl : ({a : ℝ | ¬a ≤ T₁}) = Set.Ioi T₁ := by
            ext x; simp
          have hcl : T₁ ≤ t := by
            have h2 := ht.2
            rw [hcompl, closure_Ioi] at h2
            exact h2
          rcases ht.1 with ⟨_, hle⟩ | ⟨_, hsum⟩
          · exact ⟨hcl, by linarith⟩
          · exact ⟨hcl, hsum⟩
      have hunion : Set.Icc 0 (T₁ + T₂) = Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) := by
        ext t
        simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro ⟨h0, hsum⟩
          rcases le_total t T₁ with hle | hge
          · exact Or.inl ⟨h0, hle⟩
          · exact Or.inr ⟨hge, hsum⟩
        · rintro (⟨h0, hle⟩ | ⟨hge, hsum⟩)
          · exact ⟨h0, hle.trans (by linarith)⟩
          · exact ⟨by linarith, hsum⟩
      rwa [hunion]

/-- Every `t ∈ [0, T]` admits an open-partition property: at all points outside finitely many
switching times in `(0, T)`, `u` is locally constant and `s` satisfies
`HasDerivAt s (inducedField A (s t) + u t • inducedField B (s t)) t`. -/
theorem IsPiecewiseTrajectory.exists_partition {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} {T : ℝ}
    (h : IsPiecewiseTrajectory A B s u T) :
    ∃ (n : ℕ) (p : Fin (n + 1) → ℝ),
      p 0 = 0 ∧ p (Fin.last n) = T ∧ StrictMono p ∧
      ∀ i : Fin n, ∃ c : ℝ,
        (∀ t ∈ Set.Ioo (p i.castSucc) (p i.succ), u t = c) ∧
        ∀ t ∈ Set.Ioo (p i.castSucc) (p i.succ),
          HasDerivAt s (inducedField A (s t) + c • inducedField B (s t)) t := by
  induction h with
  | @single s u₀ T hT _ _ hderiv =>
      refine ⟨1, ![0, T], rfl, rfl, ?_, fun i ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i
        exact ⟨u₀, fun _ _ ↦ rfl, hderiv⟩
  | @append s₁ s₂ u₁ u₂ T₁ T₂ h₁ h₂ _ ih₁ ih₂ =>
      obtain ⟨n₁, p₁, hp₁0, hp₁n, hmono₁, hseg₁⟩ := ih₁
      obtain ⟨n₂, p₂, hp₂0, hp₂n, hmono₂, hseg₂⟩ := ih₂
      have hn₁ : 1 ≤ n₁ := by
        by_contra h0
        have hn0 : n₁ = 0 := by omega
        subst hn0
        have hT₁ : 0 < T₁ := h₁.pos
        have heq : p₁ 0 = p₁ (Fin.last 0) := rfl
        rw [hp₁0, hp₁n] at heq
        linarith
      have hn₂ : 1 ≤ n₂ := by
        by_contra h0
        have hn0 : n₂ = 0 := by omega
        subst hn0
        have hT₂ : 0 < T₂ := h₂.pos
        have heq : p₂ 0 = p₂ (Fin.last 0) := rfl
        rw [hp₂0, hp₂n] at heq
        linarith
      let p : Fin ((n₁ + n₂) + 1) → ℝ := fun k ↦
        if hk : k.1 ≤ n₁ then p₁ ⟨k.1, Nat.lt_succ_of_le hk⟩
        else T₁ + p₂ ⟨k.1 - n₁, by omega⟩
      have hp0 : p 0 = 0 := by
        simp [p, hp₁0]
      have hpn : p (Fin.last (n₁ + n₂)) = T₁ + T₂ := by
        have hnot : ¬ (n₁ + n₂ ≤ n₁) := by omega
        simp only [p, Fin.val_last, hnot, ↓reduceDIte]
        have hid : (⟨n₁ + n₂ - n₁, by omega⟩ : Fin (n₂ + 1)) = Fin.last n₂ := by
          ext; simp
        rw [hid, hp₂n]
      have hp_mono : StrictMono p := by
        intro a b hab
        by_cases ha : a.1 ≤ n₁
        · by_cases hb : b.1 ≤ n₁
          · simp only [p, ha, hb, ↓reduceDIte]
            exact hmono₁ (Fin.mk_lt_mk.mpr hab)
          · simp only [p, ha, hb, ↓reduceDIte]
            have hle1 : p₁ ⟨a.1, Nat.lt_succ_of_le ha⟩ ≤ p₁ (Fin.last n₁) :=
              hmono₁.monotone (Fin.mk_le_mk.mpr ha)
            rw [hp₁n] at hle1
            have hb_pos : (⟨0, Nat.zero_lt_succ n₂⟩ : Fin (n₂ + 1)) < ⟨b.1 - n₁, by omega⟩ :=
              Fin.mk_lt_mk.mpr (by omega)
            have hlt2 : p₂ ⟨0, Nat.zero_lt_succ n₂⟩ < p₂ ⟨b.1 - n₁, by omega⟩ := hmono₂ hb_pos
            have hp₂0' : p₂ ⟨0, Nat.zero_lt_succ n₂⟩ = 0 := hp₂0
            rw [hp₂0'] at hlt2
            linarith
        · have hb : ¬ (b.1 ≤ n₁) := by omega
          simp only [p, ha, hb, ↓reduceDIte]
          have hlt2 : p₂ ⟨a.1 - n₁, by omega⟩ < p₂ ⟨b.1 - n₁, by omega⟩ :=
            hmono₂ (Fin.mk_lt_mk.mpr (by omega))
          linarith
      refine ⟨n₁ + n₂, p, hp0, hpn, hp_mono, fun i ↦ ?_⟩
      by_cases hi : i.1 < n₁
      · obtain ⟨c, huc, hdc⟩ := hseg₁ ⟨i.1, hi⟩
        have hcast_le : i.castSucc.1 ≤ n₁ := by simp; omega
        have hsucc_le : i.succ.1 ≤ n₁ := by simp; omega
        have hp_left : p i.castSucc = p₁ ⟨i.1, Nat.lt_succ_of_le (by omega)⟩ := by
          simp only [p, hcast_le, ↓reduceDIte]
          congr 1
        have hp_right : p i.succ = p₁ ⟨i.1 + 1, Nat.lt_succ_of_le (by omega)⟩ := by
          simp only [p, hsucc_le, ↓reduceDIte]
          congr 1
        refine ⟨c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rw [hp_left, hp_right] at ht
          have hle_T1 : t ≤ T₁ := by
            have hle_last : p₁ ⟨i.1 + 1, Nat.lt_succ_of_le (by omega)⟩ ≤ p₁ (Fin.last n₁) :=
              hmono₁.monotone (Fin.mk_le_mk.mpr (by omega))
            rw [hp₁n] at hle_last
            linarith [ht.2]
          dsimp only
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle_T1 hnot)]
          exact huc t ht
        · rw [hp_left, hp_right] at ht
          have hlt_T1 : t < T₁ := by
            have hle_last : p₁ ⟨i.1 + 1, Nat.lt_succ_of_le (by omega)⟩ ≤ p₁ (Fin.last n₁) :=
              hmono₁.monotone (Fin.mk_le_mk.mpr (by omega))
            rw [hp₁n] at hle_last
            linarith [ht.2]
          have hcongr : (fun τ ↦ if τ ≤ T₁ then s₁ τ else s₂ (τ - T₁)) =ᶠ[nhds t] s₁ := by
            filter_upwards [eventually_le_nhds hlt_T1] with τ hτ
            exact ite_eq_left_iff.mpr (fun hnot ↦ absurd hτ hnot)
          have hd := hdc t ht
          have hs_eq : (fun τ ↦ if τ ≤ T₁ then s₁ τ else s₂ (τ - T₁)) t = s₁ t :=
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt_T1.le hnot)
          rw [hs_eq]
          exact hd.congr_of_eventuallyEq hcongr
      · let j : Fin n₂ := ⟨i.1 - n₁, by omega⟩
        obtain ⟨c, huc, hdc⟩ := hseg₂ j
        have hcast_eq : p i.castSucc = T₁ + p₂ j.castSucc := by
          by_cases h0 : i.1 = n₁
          · have hj0 : j.castSucc = 0 := by ext; simp [j, h0]
            have hcast_le : i.castSucc.1 ≤ n₁ := by simp [h0]
            simp only [p, hcast_le, ↓reduceDIte, hj0, hp₂0, add_zero]
            have hmk :
                (⟨i.castSucc.1, Nat.lt_succ_of_le hcast_le⟩ : Fin (n₁ + 1)) = Fin.last n₁ := by
              ext; simp [h0]
            rw [hmk, hp₁n]
          · have hcast_gt : ¬ (i.castSucc.1 ≤ n₁) := by simp; omega
            simp only [p, hcast_gt, ↓reduceDIte]
            congr 1
        have hsucc_gt : ¬ (i.succ.1 ≤ n₁) := by simp; omega
        have hsucc_eq : p i.succ = T₁ + p₂ j.succ := by
          simp only [p, hsucc_gt, ↓reduceDIte]
          have hfin : (⟨i.succ.1 - n₁, by omega⟩ : Fin (n₂ + 1)) = j.succ := by
            ext
            simp [j]
            omega
          rw [hfin]
        refine ⟨c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rw [hcast_eq, hsucc_eq] at ht
          have hp₂_nonneg : 0 ≤ p₂ j.castSucc := by
            rw [← hp₂0]
            exact hmono₂.monotone (Fin.zero_le _)
          have hgt_T1 : T₁ < t := by linarith [ht.1]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hgt_T1))]
          exact huc (t - T₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [hcast_eq, hsucc_eq] at ht
          have hp₂_nonneg : 0 ≤ p₂ j.castSucc := by
            rw [← hp₂0]
            exact hmono₂.monotone (Fin.zero_le _)
          have hgt_T1 : T₁ < t := by linarith [ht.1]
          have hcongr : (fun τ ↦ if τ ≤ T₁ then s₁ τ else s₂ (τ - T₁)) =ᶠ[nhds t]
              (fun τ ↦ s₂ (τ - T₁)) := by
            filter_upwards [eventually_gt_nhds hgt_T1] with τ hτ
            exact ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hτ))
          have hd_shift : HasDerivAt (fun τ ↦ s₂ (τ - T₁))
              (inducedField A (s₂ (t - T₁)) + c • inducedField B (s₂ (t - T₁))) t := by
            have hsub : HasDerivAt (fun τ : ℝ ↦ τ - T₁) 1 t := by
              simpa using (hasDerivAt_id t).sub_const T₁
            have hcomp := (hdc (t - T₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩).scomp t hsub
            simpa [Function.comp_def] using hcomp
          have hs_eq : (fun τ ↦ if τ ≤ T₁ then s₁ τ else s₂ (τ - T₁)) t = s₂ (t - T₁) :=
            ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hgt_T1))
          rw [hs_eq]
          exact hd_shift.congr_of_eventuallyEq hcongr

/-- Left endpoint of `IsPiecewiseTrajectory.append`. -/
theorem IsPiecewiseTrajectory.append_zero {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {T₁ : ℝ} (hT₁ : 0 ≤ T₁) :
    (fun t ↦ if t ≤ T₁ then s₁ t else s₂ (t - T₁)) 0 = s₁ 0 := by
  simp [hT₁]

/-- Right endpoint of `IsPiecewiseTrajectory.append`. -/
theorem IsPiecewiseTrajectory.append_end {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {T₁ T₂ : ℝ} (hT₂ : 0 < T₂) :
    (fun t ↦ if t ≤ T₁ then s₁ t else s₂ (t - T₁)) (T₁ + T₂) = s₂ T₂ := by
  have hnot : ¬ (T₁ + T₂ ≤ T₁) := by linarith
  simp [hnot]

/-- Reachability by a piecewise-constant trajectory in strictly positive time. -/
def IsControllableOnSphere (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ s₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ T > 0, ∃ s u, IsPiecewiseTrajectory A B s u T ∧ s 0 = s₀ ∧ s T = s₁

theorem isControllableOnSphere_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsControllableOnSphere A B ↔
      ∀ s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ s₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ∃ T > 0, ∃ s u, IsPiecewiseTrajectory A B s u T ∧ s 0 = s₀ ∧ s T = s₁ := by
  unfold IsControllableOnSphere
  rfl

private lemma single_segment_of_hasDerivAt {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {u₀ T : ℝ} (hT : 0 < T)
    (hsphere : ∀ t, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hderiv : ∀ t, HasDerivAt γ (inducedField A (γ t) + u₀ • inducedField B (γ t)) t) :
    IsPiecewiseTrajectory A B γ (fun _ ↦ u₀) T :=
  IsPiecewiseTrajectory.single hT
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hsphere t)
    (fun t _ ↦ hderiv t)

private lemma single_segment_shifted {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {u₀ t₀ ΔT : ℝ} (hΔT : 0 < ΔT)
    (hsphere : ∀ t, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hderiv : ∀ t, HasDerivAt γ (inducedField A (γ t) + u₀ • inducedField B (γ t)) t) :
    IsPiecewiseTrajectory A B (fun τ ↦ γ (t₀ + τ)) (fun _ ↦ u₀) ΔT := by
  refine single_segment_of_hasDerivAt hΔT (fun τ ↦ hsphere (t₀ + τ)) fun τ ↦ ?_
  have hshift : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 τ := by
    simpa using (hasDerivAt_id τ).const_add t₀
  have hcomp := (hderiv (t₀ + τ)).scomp τ hshift
  simpa [Function.comp_def] using hcomp

private lemma reachable_trans {A B : Matrix (Fin 3) (Fin 3) ℝ} {s₀ s₁ s₂ : EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∃ T > 0, ∃ s u, IsPiecewiseTrajectory A B s u T ∧ s 0 = s₀ ∧ s T = s₁)
    (h₂ : ∃ T > 0, ∃ s u, IsPiecewiseTrajectory A B s u T ∧ s 0 = s₁ ∧ s T = s₂) :
    ∃ T > 0, ∃ s u, IsPiecewiseTrajectory A B s u T ∧ s 0 = s₀ ∧ s T = s₂ := by
  obtain ⟨T₁, hT₁, sA, uA, hpA, hA0, hAend⟩ := h₁
  obtain ⟨T₂, hT₂, sB, uB, hpB, hB0, hBend⟩ := h₂
  refine ⟨T₁ + T₂, add_pos hT₁ hT₂,
    (fun t ↦ if t ≤ T₁ then sA t else sB (t - T₁)),
    (fun t ↦ if t ≤ T₁ then uA t else uB (t - T₁)),
    IsPiecewiseTrajectory.append hpA hpB (hAend.trans hB0.symm),
    ?_, ?_⟩
  · simpa [hT₁.le] using hA0
  · exact (IsPiecewiseTrajectory.append_end (s₁ := sA) (s₂ := sB) hT₂).trans hBend

private lemma reachable_u0_of_eq_third {a : ℝ} (ha : 0 < a) (b₁ b₂ b₃ : ℝ)
    {s₀ s₁ : EuclideanSpace ℝ (Fin 3)}
    (hs₀ : s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hs₁ : s₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hz : s₀ 2 = s₁ 2) :
    ∃ T > 0, ∃ s u,
      IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s u T ∧
        s 0 = s₀ ∧ s T = s₁ := by
  obtain ⟨T, hT, hreach⟩ := exists_pos_trajZero_eq ha hs₀ hs₁ hz
  refine ⟨T, hT, trajZero a s₀, fun _ ↦ 0, ?_, trajZero_zero a s₀, hreach⟩
  refine single_segment_of_hasDerivAt hT (fun t ↦ trajZero_mem_sphere a hs₀ t) fun t ↦ ?_
  rw [zero_smul, add_zero]
  exact hasDerivAt_trajZero_inducedField a s₀ t

/-! ### Theorem 3.1: global controllability on `𝕊²` -/

private lemma hasDerivAt_traj_canonical {a b₁ b₂ b₃ u : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ
      (Matrix.toEuclideanLin (canonicalSkewA a + u • canonicalSkewB b₁ b₂ b₃)
        (γ t)) t) (t : ℝ) :
    HasDerivAt γ
      (inducedField (canonicalSkewA a) (γ t) +
        u • inducedField (canonicalSkewB b₁ b₂ b₃) (γ t)) t := by
  have hA : inducedField (canonicalSkewA a) (γ t) =
      Matrix.toEuclideanLin (canonicalSkewA a) (γ t) :=
    inducedField_of_skewSymmetric (canonicalSkewA_transpose a) (γ t)
  have hB : inducedField (canonicalSkewB b₁ b₂ b₃) (γ t) =
      Matrix.toEuclideanLin (canonicalSkewB b₁ b₂ b₃) (γ t) :=
    inducedField_of_skewSymmetric (canonicalSkewB_transpose b₁ b₂ b₃) (γ t)
  rw [hA, hB, ← LinearMap.smul_apply, ← LinearMap.add_apply, ← map_smul, ← map_add]
  exact hγ t

private lemma third_coord_bound_of_mem_sphere {s : EuclideanSpace ℝ (Fin 3)}
    (hs : s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    -1 ≤ s 2 ∧ s 2 ≤ 1 := by
  have hsq : ‖s‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp hs, one_pow]
  have hsum : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
    linarith
  have h2sq : s 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
  exact ⟨by nlinarith [sq_nonneg (s 2 + 1)], by nlinarith [sq_nonneg (s 2 - 1)]⟩

/-- **Theorem 3.1**: for `A = canonicalSkewA a` (`a > 0`) and
`B = canonicalSkewB b₁ b₂ b₃`, if `[A, B] ≠ 0`, then the induced bilinear system on `𝕊²` is
globally controllable in positive time. Every pair `(s₀, s₁) ∈ 𝕊² × 𝕊²` is transferred by
routing `s₀` along `u = 0` circles and the pole-reaching `u ≠ 0` arcs of
`exists_pole_reaching_traj` to an equatorial basepoint `Pnorth`, and then from `Pnorth` to `s₁`. -/
theorem isControllableOnSphere_canonicalSkew {a : ℝ} (ha : 0 < a) (b₁ b₂ b₃ : ℝ)
    (hAB : ⁅canonicalSkewA a, canonicalSkewB b₁ b₂ b₃⁆ ≠ 0) :
    IsControllableOnSphere (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) := by
  have hα : alpha b₂ b₃ ≠ 0 := by
    rw [alpha_def]
    exact (canonicalSkewA_lie_canonicalSkewB_ne_zero_iff ha.ne' b₁ b₂ b₃).mp hAB
  obtain ⟨u, _, Tpole, hTpole, Pnorth, Psouth, γnorth, γsouth,
      hPn_mem, hPs_mem, hPn2, hPs2, hγn_mem, hγs_mem,
      hγn_deriv, hγs_deriv, hγn0, hγnT, hγn2T, hγs0, hγsT, hγs2T⟩ :=
    exists_pole_reaching_traj ha hα
  have hγn_ind : ∀ t, HasDerivAt γnorth
      (inducedField (canonicalSkewA a) (γnorth t) +
        u • inducedField (canonicalSkewB b₁ b₂ b₃) (γnorth t)) t :=
    hasDerivAt_traj_canonical hγn_deriv
  have hγs_ind : ∀ t, HasDerivAt γsouth
      (inducedField (canonicalSkewA a) (γsouth t) +
        u • inducedField (canonicalSkewB b₁ b₂ b₃) (γsouth t)) t :=
    hasDerivAt_traj_canonical hγs_deriv
  have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 ↦ ℝ) 2)
  have hreach_to_Pn : ∀ s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ T > 0, ∃ s v,
        IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s v T ∧
          s 0 = s₀ ∧ s T = Pnorth := by
    intro s₀ hs₀
    obtain ⟨hs₀_ge, hs₀_le⟩ := third_coord_bound_of_mem_sphere hs₀
    rcases le_total 0 (s₀ 2) with hs₀_nonneg | hs₀_nonpos
    · have hcont : ContinuousOn (fun t ↦ γnorth t 2) (Set.Icc 0 Tpole) :=
        fun t _ ↦ (hcoord.continuousAt.comp (hγn_ind t).continuousAt).continuousWithinAt
      have h0_val : γnorth 0 2 = 0 := by rw [hγn0, hPn2]
      have hT_val : γnorth Tpole 2 = 1 := by
        rw [hγnT]
        simp [Matrix.cons_val_two]
      have hmem : s₀ 2 ∈ Set.Icc (γnorth 0 2) (γnorth Tpole 2) := by
        rw [h0_val, hT_val]
        exact ⟨hs₀_nonneg, hs₀_le⟩
      obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
        intermediate_value_Icc hTpole.le hcont hmem
      have hstep1 := reachable_u0_of_eq_third ha b₁ b₂ b₃ hs₀ (hγn_mem t₁) ht₁_eq.symm
      have hΔ : 0 < 2 * Tpole - t₁ := by linarith [ht₁_mem.2]
      have hstep2 : ∃ T > 0, ∃ s v,
          IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s v T ∧
            s 0 = γnorth t₁ ∧ s T = Pnorth := by
        refine ⟨2 * Tpole - t₁, hΔ, fun τ ↦ γnorth (t₁ + τ), fun _ ↦ u,
          single_segment_shifted hΔ hγn_mem hγn_ind, by simp, ?_⟩
        dsimp only
        rw [add_sub_cancel, hγn2T]
      exact reachable_trans hstep1 hstep2
    · have hcont : ContinuousOn (fun t ↦ γsouth t 2) (Set.Icc 0 Tpole) :=
        fun t _ ↦ (hcoord.continuousAt.comp (hγs_ind t).continuousAt).continuousWithinAt
      have h0_val : γsouth 0 2 = 0 := by rw [hγs0, hPs2]
      have hT_val : γsouth Tpole 2 = -1 := by
        rw [hγsT]
        simp [Matrix.cons_val_two]
      have hmem : s₀ 2 ∈ Set.Icc (γsouth Tpole 2) (γsouth 0 2) := by
        rw [h0_val, hT_val]
        exact ⟨hs₀_ge, hs₀_nonpos⟩
      obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
        intermediate_value_Icc' hTpole.le hcont hmem
      have hstep1 := reachable_u0_of_eq_third ha b₁ b₂ b₃ hs₀ (hγs_mem t₁) ht₁_eq.symm
      have hΔ : 0 < 2 * Tpole - t₁ := by linarith [ht₁_mem.2]
      have hstep2 : ∃ T > 0, ∃ s v,
          IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s v T ∧
            s 0 = γsouth t₁ ∧ s T = Psouth := by
        refine ⟨2 * Tpole - t₁, hΔ, fun τ ↦ γsouth (t₁ + τ), fun _ ↦ u,
          single_segment_shifted hΔ hγs_mem hγs_ind, by simp, ?_⟩
        dsimp only
        rw [add_sub_cancel, hγs2T]
      have hstep3 := reachable_u0_of_eq_third ha b₁ b₂ b₃ hPs_mem hPn_mem (hPs2.trans hPn2.symm)
      exact reachable_trans (reachable_trans hstep1 hstep2) hstep3
  have hreach_from_Pn : ∀ s₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ T > 0, ∃ s v,
        IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s v T ∧
          s 0 = Pnorth ∧ s T = s₁ := by
    intro s₁ hs₁
    obtain ⟨hs₁_ge, hs₁_le⟩ := third_coord_bound_of_mem_sphere hs₁
    rcases le_total 0 (s₁ 2) with hs₁_nonneg | hs₁_nonpos
    · have hcont : ContinuousOn (fun t ↦ γnorth t 2) (Set.Icc 0 Tpole) :=
        fun t _ ↦ (hcoord.continuousAt.comp (hγn_ind t).continuousAt).continuousWithinAt
      have h0_val : γnorth 0 2 = 0 := by rw [hγn0, hPn2]
      have hT_val : γnorth Tpole 2 = 1 := by
        rw [hγnT]
        simp [Matrix.cons_val_two]
      have hmem : s₁ 2 ∈ Set.Icc (γnorth 0 2) (γnorth Tpole 2) := by
        rw [h0_val, hT_val]
        exact ⟨hs₁_nonneg, hs₁_le⟩
      obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ :=
        intermediate_value_Icc hTpole.le hcont hmem
      rcases eq_or_lt_of_le ht₂_mem.1 with ht₂0 | ht₂_pos
      · have hs₁2 : s₁ 2 = 0 := by
          dsimp only at ht₂_eq
          rw [← ht₂_eq, ← ht₂0, h0_val]
        exact reachable_u0_of_eq_third ha b₁ b₂ b₃ hPn_mem hs₁ (hPn2.trans hs₁2.symm)
      · have hstep1 : ∃ T > 0, ∃ s v,
            IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s v T ∧
              s 0 = Pnorth ∧ s T = γnorth t₂ :=
          ⟨t₂, ht₂_pos, γnorth, fun _ ↦ u,
            single_segment_of_hasDerivAt ht₂_pos hγn_mem hγn_ind, hγn0, rfl⟩
        have hstep2 := reachable_u0_of_eq_third ha b₁ b₂ b₃ (hγn_mem t₂) hs₁ ht₂_eq
        exact reachable_trans hstep1 hstep2
    · have hcont : ContinuousOn (fun t ↦ γsouth t 2) (Set.Icc 0 Tpole) :=
        fun t _ ↦ (hcoord.continuousAt.comp (hγs_ind t).continuousAt).continuousWithinAt
      have h0_val : γsouth 0 2 = 0 := by rw [hγs0, hPs2]
      have hT_val : γsouth Tpole 2 = -1 := by
        rw [hγsT]
        simp [Matrix.cons_val_two]
      have hmem : s₁ 2 ∈ Set.Icc (γsouth Tpole 2) (γsouth 0 2) := by
        rw [h0_val, hT_val]
        exact ⟨hs₁_ge, hs₁_nonpos⟩
      obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ :=
        intermediate_value_Icc' hTpole.le hcont hmem
      have hstep0 := reachable_u0_of_eq_third ha b₁ b₂ b₃ hPn_mem hPs_mem (hPn2.trans hPs2.symm)
      rcases eq_or_lt_of_le ht₂_mem.1 with ht₂0 | ht₂_pos
      · have hs₁2 : s₁ 2 = 0 := by
          dsimp only at ht₂_eq
          rw [← ht₂_eq, ← ht₂0, h0_val]
        exact reachable_u0_of_eq_third ha b₁ b₂ b₃ hPn_mem hs₁ (hPn2.trans hs₁2.symm)
      · have hstep1 : ∃ T > 0, ∃ s v,
            IsPiecewiseTrajectory (canonicalSkewA a) (canonicalSkewB b₁ b₂ b₃) s v T ∧
              s 0 = Psouth ∧ s T = γsouth t₂ :=
          ⟨t₂, ht₂_pos, γsouth, fun _ ↦ u,
            single_segment_of_hasDerivAt ht₂_pos hγs_mem hγs_ind, hγs0, rfl⟩
        have hstep2 := reachable_u0_of_eq_third ha b₁ b₂ b₃ (hγs_mem t₂) hs₁ ht₂_eq
        exact reachable_trans (reachable_trans hstep0 hstep1) hstep2
  intro s₀ hs₀ s₁ hs₁
  exact reachable_trans (hreach_to_Pn s₀ hs₀) (hreach_from_Pn s₁ hs₁)

/-! ### Orthogonal conjugacy invariance and general skew-symmetric controllability -/

private lemma toEuclideanLin_orthogonal_apply (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin P.1 (Matrix.toEuclideanLin P.1ᵀ x) = x := by
  have hmul : Matrix.toEuclideanLin (P.1 * P.1ᵀ) x =
      Matrix.toEuclideanLin P.1 (Matrix.toEuclideanLin P.1ᵀ x) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hPPt : P.1 * P.1ᵀ = 1 := P.2.2
  rw [← hmul, hPPt]
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_orthogonal_transpose_apply (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin P.1ᵀ (Matrix.toEuclideanLin P.1 x) = x := by
  have hmul : Matrix.toEuclideanLin (P.1ᵀ * P.1) x =
      Matrix.toEuclideanLin P.1ᵀ (Matrix.toEuclideanLin P.1 x) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hPtP : P.1ᵀ * P.1 = 1 := P.2.1
  rw [← hmul, hPtP]
  ext i
  simp [Matrix.toEuclideanLin]

private lemma orthogonal_mem_sphere_iff (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin P.1 s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hinner : ⟪Matrix.toEuclideanLin P.1 s, Matrix.toEuclideanLin P.1 s⟫_ℝ = ⟪s, s⟫_ℝ := by
    have hadj : ∀ x y : EuclideanSpace ℝ (Fin 3),
        ⟪Matrix.toEuclideanLin P.1 x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin P.1ᵀ y⟫_ℝ := by
      intro x y
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Matrix.mulVec, Matrix.transpose_apply]
      ring
    rw [hadj, toEuclideanLin_orthogonal_transpose_apply]
  simp only [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have hsq : ‖s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← hinner, real_inner_self_eq_norm_sq, h, one_pow]
    nlinarith [norm_nonneg s]
  · intro h
    have hsq : ‖Matrix.toEuclideanLin P.1 s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner, real_inner_self_eq_norm_sq, h, one_pow]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin P.1 s)]

private lemma orthogonal_transpose_mem_sphere_iff (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin P.1ᵀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := orthogonal_mem_sphere_iff P (Matrix.toEuclideanLin P.1ᵀ s)
  rw [toEuclideanLin_orthogonal_apply] at h
  exact h.symm

private lemma isPiecewiseTrajectory_conj_orthogonal (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    {A B : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ} {T : ℝ}
    (h : IsPiecewiseTrajectory (P.1⁻¹ * A * P.1) (P.1⁻¹ * B * P.1) s u T) :
    IsPiecewiseTrajectory A B (fun t ↦ Matrix.toEuclideanLin P.1 (s t)) u T := by
  let LP : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin P.1).toContinuousLinearMap
  induction h with
  | @single s u₀ T hT hcont hsphere hderiv =>
      refine IsPiecewiseTrajectory.single hT (LP.continuous.comp_continuousOn hcont)
        (fun t ht ↦ (orthogonal_mem_sphere_iff P (s t)).mpr (hsphere t ht))
        fun t ht ↦ ?_
      have hcomp := LP.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
      have hconj : ∀ C : Matrix (Fin 3) (Fin 3) ℝ,
          Matrix.toEuclideanLin P.1 (inducedField (P.1⁻¹ * C * P.1) (s t)) =
            inducedField C (Matrix.toEuclideanLin P.1 (s t)) := by
        intro C
        have h1 := inducedField_conj_orthogonal P C (Matrix.toEuclideanLin P.1 (s t))
        rw [toEuclideanLin_orthogonal_transpose_apply] at h1
        rw [h1, toEuclideanLin_orthogonal_apply]
      have hderiv_eq : LP (inducedField (P.1⁻¹ * A * P.1) (s t) +
          u₀ • inducedField (P.1⁻¹ * B * P.1) (s t)) =
          inducedField A (Matrix.toEuclideanLin P.1 (s t)) +
            u₀ • inducedField B (Matrix.toEuclideanLin P.1 (s t)) := by
        change Matrix.toEuclideanLin P.1
            (inducedField (P.1⁻¹ * A * P.1) (s t) + u₀ • inducedField (P.1⁻¹ * B * P.1) (s t)) = _
        rw [map_add, map_smul, hconj A, hconj B]
      rw [hderiv_eq] at hcomp
      exact hcomp
  | @append s₁ s₂ u₁ u₂ T₁ T₂ h₁ h₂ hjoin ih₁ ih₂ =>
      have hjoin' : Matrix.toEuclideanLin P.1 (s₁ T₁) = Matrix.toEuclideanLin P.1 (s₂ 0) :=
        congrArg (Matrix.toEuclideanLin P.1) hjoin
      have happ := IsPiecewiseTrajectory.append ih₁ ih₂ hjoin'
      have hfun : (fun t ↦ if t ≤ T₁ then Matrix.toEuclideanLin P.1 (s₁ t)
          else Matrix.toEuclideanLin P.1 (s₂ (t - T₁))) =
          (fun t ↦ Matrix.toEuclideanLin P.1 (if t ≤ T₁ then s₁ t else s₂ (t - T₁))) := by
        ext t
        split_ifs <;> rfl
      simpa [hfun] using happ

/-- Orthogonal conjugation preserves spherical controllability. -/
theorem isControllableOnSphere_of_conj_orthogonal (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsControllableOnSphere (P.1⁻¹ * A * P.1) (P.1⁻¹ * B * P.1)) :
    IsControllableOnSphere A B := by
  intro s₀ hs₀ s₁ hs₁
  obtain ⟨T, hT, s, u, hp, h0, hend⟩ := h (Matrix.toEuclideanLin P.1ᵀ s₀)
    ((orthogonal_transpose_mem_sphere_iff P s₀).mpr hs₀)
    (Matrix.toEuclideanLin P.1ᵀ s₁)
    ((orthogonal_transpose_mem_sphere_iff P s₁).mpr hs₁)
  refine ⟨T, hT, (fun t ↦ Matrix.toEuclideanLin P.1 (s t)), u,
    isPiecewiseTrajectory_conj_orthogonal P hp, ?_, ?_⟩
  · dsimp only
    rw [h0, toEuclideanLin_orthogonal_apply]
  · dsimp only
    rw [hend, toEuclideanLin_orthogonal_apply]

/-- General skew-symmetric controllability theorem: for arbitrary skew-symmetric matrices
`A, B : Matrix (Fin 3) (Fin 3) ℝ` (`Aᵀ = -A`, `Bᵀ = -B`), if `[A, B] ≠ 0`, then the induced
bilinear system on `𝕊²` is controllable in positive time. -/
theorem isControllableOnSphere_of_skewSymmetric {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hAB : ⁅A, B⁆ ≠ 0) :
    IsControllableOnSphere A B := by
  have hAne : A ≠ 0 := by
    intro h0
    apply hAB
    rw [h0]
    simp [Ring.lie_def]
  obtain ⟨a, ha, P, hPA⟩ := exists_orthogonal_conj_canonicalSkew_of_ne_zero hA hAne
  have hB' : (P.1⁻¹ * B * P.1)ᵀ = -(P.1⁻¹ * B * P.1) := skewSymmetric_conj_orthogonal P hB
  have hB'_eq := eq_canonicalSkewB_of_skewSymmetric hB'
  have hlie' : ⁅P.1⁻¹ * A * P.1, P.1⁻¹ * B * P.1⁆ ≠ 0 :=
    (conj_orthogonal_lie_ne_zero_iff P A B).mpr hAB
  rw [hPA, hB'_eq] at hlie'
  have hctrl : IsControllableOnSphere (canonicalSkewA a)
      (canonicalSkewB ((P.1⁻¹ * B * P.1) 0 1) ((P.1⁻¹ * B * P.1) 0 2)
        ((P.1⁻¹ * B * P.1) 1 2)) :=
    isControllableOnSphere_canonicalSkew ha _ _ _ hlie'
  rw [← hPA, ← hB'_eq] at hctrl
  exact isControllableOnSphere_of_conj_orthogonal P hctrl

/-- Failure of controllability when `[A, B] = 0` for skew-symmetric `A, B`: a common unit
eigenvector of `A` and `B` is fixed by every trajectory of `s' = h_A(s) + u h_B(s)`. -/
theorem not_isControllableOnSphere_of_skewSymmetric_lie_eq_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hAB : ⁅A, B⁆ = 0) :
    ¬ IsControllableOnSphere A B := by
  have hzero_vec : ∀ (C : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      Cᵀ = -C → (Matrix.toEuclideanLin C v = 0 ↔
        ∃ lam : ℝ, Matrix.toEuclideanLin C v = lam • v) := by
    intro C v hC
    constructor
    · intro hv
      exact ⟨0, by simpa using hv⟩
    · rintro ⟨lam, hlam⟩
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have h0 := inner_toEuclideanLin_self_of_skewSymmetric hC v
        rw [hlam, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h0
        have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
        have hlam0 : lam = 0 := (mul_eq_zero.mp h0).resolve_right hnv
        rw [hlam, hlam0, zero_smul]
  have hcommon : ∃ s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Matrix.toEuclideanLin A s₀ = 0 ∧ Matrix.toEuclideanLin B s₀ = 0 := by
    by_cases hAne : A = 0
    · obtain ⟨s₀, hs₀, lam, hlam⟩ := exists_unit_eigenvector B
      refine ⟨s₀, hs₀, ?_, (hzero_vec B s₀ hB).mpr ⟨lam, hlam⟩⟩
      rw [hAne, map_zero, LinearMap.zero_apply]
    · obtain ⟨a, ha, P, hPA⟩ := exists_orthogonal_conj_canonicalSkew_of_ne_zero hA hAne
      have hB' : (P.1⁻¹ * B * P.1)ᵀ = -(P.1⁻¹ * B * P.1) := skewSymmetric_conj_orthogonal P hB
      have hB'_eq := eq_canonicalSkewB_of_skewSymmetric hB'
      have hlie' : ⁅canonicalSkewA a,
          canonicalSkewB ((P.1⁻¹ * B * P.1) 0 1) ((P.1⁻¹ * B * P.1) 0 2)
            ((P.1⁻¹ * B * P.1) 1 2)⁆ = 0 := by
        rw [← hPA, ← hB'_eq, lie_conj_orthogonal, hAB, Matrix.mul_zero, Matrix.zero_mul]
      have hb_sq : (P.1⁻¹ * B * P.1) 0 2 ^ 2 + (P.1⁻¹ * B * P.1) 1 2 ^ 2 = 0 := by
        by_contra hne
        exact (canonicalSkewA_lie_canonicalSkewB_ne_zero_iff ha.ne' _ _ _).mpr hne hlie'
      have hb2 : (P.1⁻¹ * B * P.1) 0 2 = 0 := by nlinarith
      have hb3 : (P.1⁻¹ * B * P.1) 1 2 = 0 := by nlinarith
      let e₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
      have he₃_mem : e₃ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [e₃, Fin.sum_univ_three]
      let s₀ := Matrix.toEuclideanLin P.1 e₃
      have hs₀_mem : s₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        (orthogonal_mem_sphere_iff P e₃).mpr he₃_mem
      have hC_zero : ∀ C : Matrix (Fin 3) (Fin 3) ℝ,
          Matrix.toEuclideanLin (P.1⁻¹ * C * P.1) e₃ = 0 →
          Matrix.toEuclideanLin C s₀ = 0 := by
        intro C hCe
        have heq1 : Matrix.toEuclideanLin (P.1⁻¹ * C * P.1) e₃ =
            Matrix.toEuclideanLin P.1ᵀ (Matrix.toEuclideanLin C s₀) := by
          have hPinv : P.1⁻¹ = P.1ᵀ := Matrix.inv_eq_left_inv P.2.1
          have hmul : ∀ M N : Matrix (Fin 3) (Fin 3) ℝ, ∀ y,
              Matrix.toEuclideanLin (M * N) y =
                Matrix.toEuclideanLin M (Matrix.toEuclideanLin N y) := fun M N y ↦ by
            ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          rw [hPinv, hmul, hmul]
        rw [hCe] at heq1
        have h2 := congrArg (Matrix.toEuclideanLin P.1) heq1.symm
        rw [toEuclideanLin_orthogonal_apply, map_zero] at h2
        exact h2
      refine ⟨s₀, hs₀_mem, hC_zero A ?_, hC_zero B ?_⟩
      · rw [hPA]
        ext i
        fin_cases i <;>
          simp [canonicalSkewA_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Fin.sum_univ_three, e₃]
      · rw [hB'_eq, hb2, hb3, canonicalSkewB_zero_right]
        ext i
        fin_cases i <;>
          simp [canonicalSkewA_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Fin.sum_univ_three, e₃]
  obtain ⟨s₀, hs₀_mem, hAs₀, hBs₀⟩ := hcommon
  intro hctrl
  obtain ⟨T, hT, s, u, hp, hs0, hsT⟩ := hctrl s₀ hs₀_mem (-s₀) (by
    simpa [mem_sphere_zero_iff_norm] using hs₀_mem)
  have hconst_seg : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)) (u₀ a₀ b₀ : ℝ),
      a₀ ≤ b₀ → ContinuousOn f (Set.Icc a₀ b₀) →
      (∀ t ∈ Set.Ioo a₀ b₀,
        HasDerivAt f (inducedField A (f t) + u₀ • inducedField B (f t)) t) →
      f a₀ = s₀ → ∀ t ∈ Set.Icc a₀ b₀, f t = s₀ := by
    intro f u₀ a₀ b₀ hab hcf hdf hfa t ht
    have hnorm : ∀ τ ∈ Set.Icc a₀ b₀, ‖f τ - s₀‖ ^ 2 = 0 := by
      let g : ℝ → ℝ := fun τ ↦ ⟪f τ - s₀, f τ - s₀⟫_ℝ
      have hg_cont : ContinuousOn g (Set.Icc a₀ b₀) :=
        (hcf.sub continuousOn_const).inner (hcf.sub continuousOn_const)
      have hg_deriv : ∀ τ ∈ Set.Ioo a₀ b₀, HasDerivAt g 0 τ := by
        intro τ hτ
        have hd_diff : HasDerivAt (fun r ↦ f r - s₀)
            (Matrix.toEuclideanLin (A + u₀ • B) (f τ - s₀)) τ := by
          have hfd := hdf τ hτ
          rw [inducedField_of_skewSymmetric hA, inducedField_of_skewSymmetric hB,
            ← LinearMap.smul_apply, ← LinearMap.add_apply, ← map_smul, ← map_add] at hfd
          have hsub : Matrix.toEuclideanLin (A + u₀ • B) s₀ = 0 := by
            rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              hAs₀, hBs₀, smul_zero, add_zero]
          rw [map_sub, hsub, sub_zero]
          simpa using hfd.sub_const s₀
        have hAB_skew : (A + u₀ • B)ᵀ = -(A + u₀ • B) := by
          rw [Matrix.transpose_add, Matrix.transpose_smul, hA, hB]
          ext i j; simp; ring
        have h0 := inner_toEuclideanLin_self_of_skewSymmetric hAB_skew (f τ - s₀)
        have h0' : ⟪f τ - s₀, Matrix.toEuclideanLin (A + u₀ • B) (f τ - s₀)⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact h0
        have hg_d := HasDerivAt.inner ℝ hd_diff hd_diff
        simp only [h0, h0', add_zero] at hg_d
        exact hg_d
      intro τ hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hgt
      · simp [hfa]
      · have hconst_open : ∀ a₁ ∈ Set.Ioo a₀ τ, g τ = g a₁ := by
          intro a₁ ha₁
          have hsub_icc : Set.Icc a₁ τ ⊆ Set.Icc a₀ b₀ :=
            Set.Icc_subset_Icc ha₁.1.le hτ.2
          exact constant_of_has_deriv_right_zero (hg_cont.mono hsub_icc)
            (fun r hr ↦ (hg_deriv r ⟨lt_of_lt_of_le ha₁.1 hr.1,
              lt_of_lt_of_le hr.2 hτ.2⟩).hasDerivWithinAt)
            τ ⟨ha₁.2.le, le_rfl⟩
        have hnhds_le : nhdsWithin a₀ (Set.Ioo a₀ τ) ≤ nhdsWithin a₀ (Set.Icc a₀ b₀) :=
          nhdsWithin_mono a₀ (fun x hx ↦ ⟨hx.1.le, le_trans hx.2.le hτ.2⟩)
        have htend_a₀ : Filter.Tendsto g (nhdsWithin a₀ (Set.Ioo a₀ τ)) (nhds (g a₀)) :=
          (hg_cont a₀ ⟨le_rfl, hab⟩).mono_left hnhds_le
        have htend_τ : Filter.Tendsto g (nhdsWithin a₀ (Set.Ioo a₀ τ)) (nhds (g τ)) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with a₁ ha₁
            exact hconst_open a₁ ha₁)
        have hne : Filter.NeBot (nhdsWithin a₀ (Set.Ioo a₀ τ)) := by
          rw [Filter.neBot_iff]
          intro hbot
          have hempty : (∅ : Set ℝ) ∈ nhdsWithin a₀ (Set.Ioo a₀ τ) := by
            simp [hbot]
          rw [mem_nhdsWithin] at hempty
          obtain ⟨U, hU_open, ha₀_U, hU_sub⟩ := hempty
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open a₀ ha₀_U
          let δ := min (r / 2) ((τ - a₀) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hgt))
          have hx_U : a₀ + δ ∈ U := hr_sub (by
            rw [Metric.mem_ball, Real.dist_eq]
            have h1 : a₀ + δ - a₀ = δ := by ring
            rw [h1, abs_of_pos hδ_pos]
            linarith [min_le_left (r / 2) ((τ - a₀) / 2)])
          have hx_Ioo : a₀ + δ ∈ Set.Ioo a₀ τ :=
            ⟨by linarith, by linarith [min_le_right (r / 2) ((τ - a₀) / 2)]⟩
          exact hU_sub ⟨hx_U, hx_Ioo⟩
        have hg_eq : g τ = g a₀ :=
          @tendsto_nhds_unique _ _ _ _ g _ (g τ) (g a₀) hne htend_τ htend_a₀
        have hga : g a₀ = 0 := by simp [g, hfa]
        have hgτ : g τ = 0 := hg_eq.trans hga
        simpa [g, real_inner_self_eq_norm_sq] using hgτ
    have h0 := hnorm t ht
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have hconst : ∀ {s' : ℝ → EuclideanSpace ℝ (Fin 3)} {u' : ℝ → ℝ} {T' : ℝ},
      IsPiecewiseTrajectory A B s' u' T' → s' 0 = s₀ → s' T' = s₀ := by
    intro s' u' T' hp' hs'0
    induction hp' with
    | @single f u₀ T₀ hT₀ hcf _ hdf =>
        exact hconst_seg f u₀ 0 T₀ hT₀.le hcf hdf hs'0 T₀ ⟨hT₀.le, le_rfl⟩
    | @append f₁ f₂ u₁ u₂ T₁ T₂ h₁ h₂ hjoin ih₁ ih₂ =>
        have h1_zero : f₁ 0 = s₀ := by
          simpa [h₁.pos.le] using hs'0
        have hf₁T₁ : f₁ T₁ = s₀ := ih₁ h1_zero
        have hf₂0 : f₂ 0 = s₀ := hjoin.symm.trans hf₁T₁
        have hf₂T₂ : f₂ T₂ = s₀ := ih₂ hf₂0
        exact (IsPiecewiseTrajectory.append_end (s₁ := f₁) (s₂ := f₂) h₂.pos).trans hf₂T₂
  have hsT_eq : s T = s₀ := hconst hp hs0
  rw [hsT] at hsT_eq
  have hs₀_zero : s₀ = 0 := by
    have h2 : (-1 : ℝ) • s₀ = s₀ := by simpa using hsT_eq
    have hsum : (2 : ℝ) • s₀ = 0 := by
      calc (2 : ℝ) • s₀ = s₀ + s₀ := two_smul ℝ s₀
        _ = (-1 : ℝ) • s₀ + s₀ := by rw [h2]
        _ = 0 := by simp
    exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  rw [mem_sphere_zero_iff_norm, hs₀_zero, norm_zero] at hs₀_mem
  norm_num at hs₀_mem

/-- Complete characterization for arbitrary skew-symmetric `3 × 3` matrices: the induced
bilinear system on `𝕊²` is controllable if and only if `[A, B] ≠ 0` (equivalently, iff LARC
holds). -/
theorem isControllableOnSphere_iff_satisfiesLARC_of_skewSymmetric
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    IsControllableOnSphere A B ↔ SatisfiesLARC A B := by
  rw [satisfiesLARC_iff_lie_ne_zero_of_skewSymmetric hA hB]
  exact ⟨fun h h0 ↦ not_isControllableOnSphere_of_skewSymmetric_lie_eq_zero hA hB h0 h,
    isControllableOnSphere_of_skewSymmetric hA hB⟩

/-! ### Example 3.1 (lines 764–860) -/

/-- Drift matrix `A = canonicalSkewA 1` from Example 3.1. -/
def exampleThreeA : Matrix (Fin 3) (Fin 3) ℝ := canonicalSkewA 1

/-- Control matrix `B = canonicalSkewB 0 1 1` from Example 3.1. -/
def exampleThreeB : Matrix (Fin 3) (Fin 3) ℝ := canonicalSkewB 0 1 1

/-- Initial point `s₀ = (0, 1, 0)` from Example 3.1. -/
noncomputable def exampleThreeStart : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]

/-- First circle center `P₀ = (-1/3, 1/3, -1/3)` for `u = 1` in Example 3.1. -/
noncomputable def exampleThreeCenterPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(1 / 3), 1 / 3, -(1 / 3)]

/-- Second circle center `P₁ = (-1/3, 1/3, 1/3)` for `u = -1` in Example 3.1. -/
noncomputable def exampleThreeCenterNeg : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(1 / 3), 1 / 3, 1 / 3]

/-- Characteristic polynomial `λ (λ² + 1 + 2 u²)` in Example 3.1. -/
theorem charpoly_exampleThree (u : ℝ) :
    (exampleThreeA + u • exampleThreeB).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (1 + 2 * u ^ 2)) := by
  have hchar := charpoly_canonicalPair 1 0 1 1 u
  have hbsq : beta 1 0 1 1 u ^ 2 = 1 + 2 * u ^ 2 := by
    rw [beta_sq]; ring
  rw [hbsq] at hchar
  exact hchar

/-- Explicit trajectory of Example 3.1 for `u = 0` and initial condition `s₀ ∈ 𝕊²`. -/
theorem exampleThreeTrajZero (s₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trajZero 1 s₀ t =
      WithLp.toLp 2
        ![s₀ 1 * Real.sin t + s₀ 0 * Real.cos t,
          -(s₀ 0 * Real.sin t) + s₀ 1 * Real.cos t,
          s₀ 2] := by
  ext i
  fin_cases i <;>
    simp [trajZero_def, sub_eq_add_neg, add_comm, Matrix.cons_val_two]

/-- Explicit trajectory of Example 3.1 for `u ≠ 0` starting at `s₀ = (0, 1, 0)`. -/
noncomputable def exampleThreeTraj (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let β := Real.sqrt (1 + 2 * u ^ 2)
  WithLp.toLp 2
    ![-(u ^ 2 / β ^ 2) + (u ^ 2 / β ^ 2) * Real.cos (β * t) + (1 / β) * Real.sin (β * t),
      u ^ 2 / β ^ 2 + ((1 + u ^ 2) / β ^ 2) * Real.cos (β * t),
      -(u / β ^ 2) + (u / β ^ 2) * Real.cos (β * t) - (u / β) * Real.sin (β * t)]

private lemma beta_exampleThree (u : ℝ) :
    beta 1 0 1 1 u = Real.sqrt (1 + 2 * u ^ 2) := by
  rw [beta_def]
  congr 1
  ring

theorem exampleThreeTraj_eq_trajNonzeroGeneral {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    exampleThreeTraj u t =
      trajNonzeroGeneral 1 0 1 1 u
        (-(u / (1 + 2 * u ^ 2))) (u / (1 + 2 * u ^ 2)) (-(u / Real.sqrt (1 + 2 * u ^ 2))) t := by
  have hβ_pos : 0 < 1 + 2 * u ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + 2 * u ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ_pos)
  have hsqrt_sq' : Real.sqrt (1 + u ^ 2 * 2) ^ 2 = 1 + u ^ 2 * 2 := Real.sq_sqrt (by positivity)
  have hsqrt_cube :
      Real.sqrt (1 + u ^ 2 * 2) ^ 3 = (1 + u ^ 2 * 2) * Real.sqrt (1 + u ^ 2 * 2) := by
    rw [pow_succ', hsqrt_sq', mul_comm]
  have hβ_val : beta 1 0 1 1 u = Real.sqrt (1 + 2 * u ^ 2) := beta_exampleThree u
  have hα_val : alpha 1 1 = 2 := by norm_num [alpha_def]
  ext i
  fin_cases i
  · simp only [exampleThreeTraj, trajNonzeroGeneral_def, hβ_val, hα_val, PiLp.toLp_apply]
    dsimp
    field_simp [hu, hsqrt_ne]
    ring_nf
    rw [hsqrt_sq', hsqrt_cube]
    ring
  · simp only [exampleThreeTraj, trajNonzeroGeneral_def, hβ_val, hα_val, PiLp.toLp_apply]
    dsimp
    field_simp [hu, hsqrt_ne]
    ring_nf
    rw [hsqrt_sq', hsqrt_cube]
    ring
  · simp only [exampleThreeTraj, trajNonzeroGeneral_def, hβ_val, hα_val, PiLp.toLp_apply]
    dsimp
    field_simp [hu, hsqrt_ne]
    ring_nf
    rw [hsqrt_sq']
    ring

theorem exampleThreeTraj_zero (u : ℝ) :
    exampleThreeTraj u 0 = exampleThreeStart := by
  have hβ_pos : 0 < 1 + 2 * u ^ 2 := by positivity
  have hsqrt_sq : Real.sqrt (1 + 2 * u ^ 2) ^ 2 = 1 + 2 * u ^ 2 := Real.sq_sqrt hβ_pos.le
  ext i
  fin_cases i
  · simp [exampleThreeTraj, exampleThreeStart]
  · simp only [exampleThreeTraj, exampleThreeStart, PiLp.toLp_apply]
    dsimp
    rw [mul_zero, Real.cos_zero, mul_one, hsqrt_sq]
    field_simp [hβ_pos.ne']
    ring
  · simp [exampleThreeTraj, exampleThreeStart, Matrix.cons_val_two]

theorem hasDerivAt_exampleThreeTraj {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    HasDerivAt (exampleThreeTraj u)
      (inducedField exampleThreeA (exampleThreeTraj u t) +
        u • inducedField exampleThreeB (exampleThreeTraj u t)) t := by
  have hfun : exampleThreeTraj u = trajNonzeroGeneral 1 0 1 1 u
      (-(u / (1 + 2 * u ^ 2))) (u / (1 + 2 * u ^ 2)) (-(u / Real.sqrt (1 + 2 * u ^ 2))) :=
    funext (exampleThreeTraj_eq_trajNonzeroGeneral hu)
  rw [hfun, exampleThreeA, exampleThreeB]
  exact hasDerivAt_traj_canonical
    (fun τ ↦ hasDerivAt_trajNonzeroGeneral 1 0 hu (by norm_num [alpha_def]) _ _ _ τ) t

theorem exampleThreeTraj_mem_sphere {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    exampleThreeTraj u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hstart : exampleThreeStart ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [exampleThreeStart, Fin.sum_univ_three]
  have hskew : (exampleThreeA + u • exampleThreeB)ᵀ = -(exampleThreeA + u • exampleThreeB) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, exampleThreeA, exampleThreeB,
      canonicalSkewA_transpose, canonicalSkewB_transpose]
    ext i j; simp; ring
  refine mem_sphere_of_hasDerivAt_skewSymmetric hskew (fun τ ↦ ?_) (t₀ := 0) ?_ t
  · have hd := hasDerivAt_exampleThreeTraj hu τ
    rw [exampleThreeA, exampleThreeB,
      inducedField_of_skewSymmetric (canonicalSkewA_transpose 1),
      inducedField_of_skewSymmetric (canonicalSkewB_transpose 0 1 1),
      ← LinearMap.smul_apply, ← LinearMap.add_apply, ← map_smul, ← map_add] at hd
    exact hd
  · rw [exampleThreeTraj_zero]
    exact hstart

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have hadd : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [hadd, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have hadd : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [hadd, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- At `u = 1` and `T = 2 π / (3 √3)`, `exampleThreeTraj 1` reaches `(0, 0, -1)` and lies on
the circle centered at `P₀ = (-1/3, 1/3, -1/3)` of squared radius `2/3`. -/
theorem exampleThreeTraj_pos_one_reach_and_circle (t : ℝ) :
    exampleThreeTraj 1 (2 * Real.pi / (3 * Real.sqrt 3)) = WithLp.toLp 2 ![0, 0, -1] ∧
      dist (exampleThreeTraj 1 t) exampleThreeCenterPos ^ 2 = 2 / 3 := by
  have hsqrt3_eq : Real.sqrt (1 + 2 * (1 : ℝ) ^ 2) = Real.sqrt 3 := by norm_num
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by norm_num
  have harg : Real.sqrt 3 * (2 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
    field_simp [hsqrt3_ne]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := cos_two_pi_div_three_val
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := sin_two_pi_div_three_val
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [exampleThreeTraj, hsqrt3_eq, harg, hcos, hsin, PiLp.toLp_apply]
      dsimp
      rw [Real.sq_sqrt (by norm_num)]
      field_simp [hsqrt3_ne]
      ring
    · simp only [exampleThreeTraj, hsqrt3_eq, harg, hcos, PiLp.toLp_apply]
      dsimp
      rw [Real.sq_sqrt (by norm_num)]
      ring
    · simp only [exampleThreeTraj, hsqrt3_eq, harg, hcos, hsin, PiLp.toLp_apply]
      dsimp
      rw [Real.sq_sqrt (by norm_num)]
      field_simp [hsqrt3_ne]
      ring
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [exampleThreeTraj, exampleThreeCenterPos, hsqrt3_eq, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.dist_eq, sq_abs]
    rw [Real.sq_sqrt (by norm_num)]
    have htrig := Real.sin_sq_add_cos_sq (Real.sqrt 3 * t)
    have hsin_sq : Real.sin (Real.sqrt 3 * t) ^ 2 = 1 - Real.cos (Real.sqrt 3 * t) ^ 2 := by
      linarith
    field_simp [hsqrt3_ne]
    ring_nf
    rw [Real.sq_sqrt (by norm_num), hsin_sq]
    ring

/-- At `u = -1` and `T = 2 π / (3 √3)`, `exampleThreeTraj (-1)` reaches `(0, 0, 1)` and lies on
the circle centered at `P₁ = (-1/3, 1/3, 1/3)` of squared radius `2/3`. -/
theorem exampleThreeTraj_neg_one_reach_and_circle (t : ℝ) :
    exampleThreeTraj (-1) (2 * Real.pi / (3 * Real.sqrt 3)) = WithLp.toLp 2 ![0, 0, 1] ∧
      dist (exampleThreeTraj (-1) t) exampleThreeCenterNeg ^ 2 = 2 / 3 := by
  have hsqrt3_eq : Real.sqrt (1 + 2 * (-1 : ℝ) ^ 2) = Real.sqrt 3 := by norm_num
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by norm_num
  have harg : Real.sqrt 3 * (2 * Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
    field_simp [hsqrt3_ne]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := cos_two_pi_div_three_val
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := sin_two_pi_div_three_val
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [exampleThreeTraj, hsqrt3_eq, harg, hcos, hsin, PiLp.toLp_apply]
      dsimp
      rw [Real.sq_sqrt (by norm_num)]
      field_simp [hsqrt3_ne]
      ring
    · simp only [exampleThreeTraj, hsqrt3_eq, harg, hcos, PiLp.toLp_apply]
      dsimp
      rw [Real.sq_sqrt (by norm_num)]
      ring
    · simp only [exampleThreeTraj, hsqrt3_eq, harg, hcos, hsin, PiLp.toLp_apply]
      dsimp
      rw [Real.sq_sqrt (by norm_num)]
      field_simp [hsqrt3_ne]
      ring
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [exampleThreeTraj, exampleThreeCenterNeg, hsqrt3_eq, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.dist_eq, sq_abs]
    rw [Real.sq_sqrt (by norm_num)]
    have htrig := Real.sin_sq_add_cos_sq (Real.sqrt 3 * t)
    have hsin_sq : Real.sin (Real.sqrt 3 * t) ^ 2 = 1 - Real.cos (Real.sqrt 3 * t) ^ 2 := by
      linarith
    field_simp [hsqrt3_ne]
    ring_nf
    rw [Real.sq_sqrt (by norm_num), hsin_sq]
    ring

/-- The system of Example 3.1 is controllable on `𝕊²`. -/
theorem isControllableOnSphere_exampleThree :
    IsControllableOnSphere exampleThreeA exampleThreeB := by
  have hAB : ⁅canonicalSkewA 1, canonicalSkewB 0 1 1⁆ ≠ 0 := by
    rw [canonicalSkewA_lie_canonicalSkewB_ne_zero_iff one_ne_zero]
    norm_num
  exact isControllableOnSphere_canonicalSkew one_pos 0 1 1 hAB

/-- Joint non-vacuity witness for the headline controllability and LARC theorems using
Example 3.1 (`exampleThreeA = canonicalSkewA 1`, `exampleThreeB = canonicalSkewB 0 1 1`). -/
theorem controllability_nonvacuity_example :
    exampleThreeAᵀ = -exampleThreeA ∧
      exampleThreeBᵀ = -exampleThreeB ∧
      ⁅exampleThreeA, exampleThreeB⁆ ≠ 0 ∧
      SatisfiesLARC exampleThreeA exampleThreeB ∧
      IsControllableOnSphere exampleThreeA exampleThreeB := by
  have hAB : ⁅exampleThreeA, exampleThreeB⁆ ≠ 0 := by
    rw [exampleThreeA, exampleThreeB, canonicalSkewA_lie_canonicalSkewB_ne_zero_iff one_ne_zero]
    norm_num
  exact ⟨canonicalSkewA_transpose 1, canonicalSkewB_transpose 0 1 1, hAB,
    satisfiesLARC_canonicalSkew_of_lie_ne_zero one_pos hAB,
    isControllableOnSphere_exampleThree⟩

end Papers.arxiv_2506_07749

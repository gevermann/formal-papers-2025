module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Solutions
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Comparison Principles for the Non-Local Quenching System

Proofs of the cooperative non-local comparison principle (Lemma 2.1), the linear cooperative
comparison principle used for velocity bounds, and the well-posedness specification
`AFJWellPosednessHypothesis` (proved unconditionally in `Papers.arxiv_2512_13291.WellPosedness`).

## Main declarations

* `Papers.arxiv_2512_13291.AFJWellPosednessHypothesis`: local existence, maximal existence
  dichotomy with proper quenching limit, uniqueness, and continuous dependence on initial data.
* `Papers.arxiv_2512_13291.comparison_principle`: Lemma 2.1 (`lemacomparacion`).
* `Papers.arxiv_2512_13291.linear_cooperative_comparison`: cooperative comparison for linear
  time-dependent non-local systems, used in Corollary 2.3.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (equation (1.3) / `eq-m`) and Section 2 (Lemma 2.1).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Well-Posedness Specification for System (1.1) -/

/-- Well-posedness package for system (1.1) on admissible domains, kernels, and parameters
(proved unconditionally via Banach-space Picard--Lindelöf theory in
`Papers.arxiv_2512_13291.afjWellPosedness`):
1. Existence of a unique maximal classical solution $(u, v)$ on $[0, T)$ for any positive
   continuous initial data $(u_0, v_0) \in C(\overline{\Omega}) \times C(\overline{\Omega})$.
2. Maximal existence dichotomy: either $T = \top$ (global) or $T < \top$ and the solution
   quenches in finite time with the proper limit
   $\lim_{t \nearrow T} \min\{\min_{\overline{\Omega}} u(\cdot, t),
   \min_{\overline{\Omega}} v(\cdot, t)\} = 0$ (equation (1.3)).
3. Continuous dependence on initial data on compact subintervals $[0, \hat{t}] \subset [0, T)$. -/
def AFJWellPosednessHypothesis {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ) : Prop :=
  ∀ (hΩ : IsNonlocalDomain Ω),
    IsNonlocalKernel J →
    IsPosParams lam mu p q alpha beta →
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    (∀ (u₀ v₀ : C(closure Ω, ℝ)),
      (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) →
      ∃ (T : WithTop ℝ) (u v : ℝ → C(closure Ω, ℝ)),
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v ∧
        (T = ⊤ ∨ ∃ T_fin : ℝ, T = (T_fin : WithTop ℝ) ∧ Quenches T_fin u v) ∧
        (∀ T_fin : ℝ, T = (T_fin : WithTop ℝ) →
          Tendsto (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
            (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0)) ∧
        (∀ (u' v' : ℝ → C(closure Ω, ℝ)) (T' : WithTop ℝ),
          IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T' u' v' →
          (T' = ⊤ ∨ ∃ T_fin' : ℝ, T' = (T_fin' : WithTop ℝ) ∧ Quenches T_fin' u' v') →
          T' = T ∧ ∀ t ∈ timeInterval T, u' t = u t ∧ v' t = v t) ∧
        (∀ (t_hat : ℝ), t_hat ∈ timeInterval T → ∀ (η : ℝ), 0 < η →
          ∃ δ > 0, ∀ (u₀' v₀' : C(closure Ω, ℝ)),
            (∀ x : closure Ω, 0 < u₀' x ∧ 0 < v₀' x) →
            ‖u₀' - u₀‖ < δ → ‖v₀' - v₀‖ < δ →
            ∃ (T' : WithTop ℝ) (u' v' : ℝ → C(closure Ω, ℝ)),
              IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀' v₀' T' u' v' ∧
              (T' = ⊤ ∨ ∃ T_fin' : ℝ, T' = (T_fin' : WithTop ℝ) ∧ Quenches T_fin' u' v') ∧
              t_hat ∈ timeInterval T' ∧
              ‖u' t_hat - u t_hat‖ < η ∧ ‖v' t_hat - v t_hat‖ < η))

@[simp, grind =]
theorem afjWellPosednessHypothesis_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ) :
    AFJWellPosednessHypothesis Ω J lam mu p q alpha beta ↔
      ∀ (hΩ : IsNonlocalDomain Ω),
        IsNonlocalKernel J →
        IsPosParams lam mu p q alpha beta →
        let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
        (∀ (u₀ v₀ : C(closure Ω, ℝ)),
          (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) →
          ∃ (T : WithTop ℝ) (u v : ℝ → C(closure Ω, ℝ)),
            IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v ∧
            (T = ⊤ ∨ ∃ T_fin : ℝ, T = (T_fin : WithTop ℝ) ∧ Quenches T_fin u v) ∧
            (∀ T_fin : ℝ, T = (T_fin : WithTop ℝ) →
              Tendsto (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
                (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0)) ∧
            (∀ (u' v' : ℝ → C(closure Ω, ℝ)) (T' : WithTop ℝ),
              IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T' u' v' →
              (T' = ⊤ ∨ ∃ T_fin' : ℝ, T' = (T_fin' : WithTop ℝ) ∧ Quenches T_fin' u' v') →
              T' = T ∧ ∀ t ∈ timeInterval T, u' t = u t ∧ v' t = v t) ∧
            (∀ (t_hat : ℝ), t_hat ∈ timeInterval T → ∀ (η : ℝ), 0 < η →
              ∃ δ > 0, ∀ (u₀' v₀' : C(closure Ω, ℝ)),
                (∀ x : closure Ω, 0 < u₀' x ∧ 0 < v₀' x) →
                ‖u₀' - u₀‖ < δ → ‖v₀' - v₀‖ < δ →
                ∃ (T' : WithTop ℝ) (u' v' : ℝ → C(closure Ω, ℝ)),
                  IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀' v₀' T' u' v' ∧
                  (T' = ⊤ ∨ ∃ T_fin' : ℝ, T' = (T_fin' : WithTop ℝ) ∧ Quenches T_fin' u' v') ∧
                  t_hat ∈ timeInterval T' ∧
                  ‖u' t_hat - u t_hat‖ < η ∧ ‖v' t_hat - v t_hat‖ < η)) := Iff.rfl

/-! ### Linearity Helpers for `nonlocalDiff` -/

section NonlocalDiffLinearity

theorem nonlocalDiff_sub_eq {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (u v : C(closure Ω, ℝ)) (x : closure Ω) :
    nonlocalDiff Ω J u x - nonlocalDiff Ω J v x =
      kernelOp Ω hΩ_bdd J hJ.continuous (u - v) x - (u - v) x := by
  rw [nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ,
    nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ, sub_sub_sub_comm]
  have h1 : (u - 1) - (v - 1) = u - v := by
    ext y
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply]
    ring
  have h2 : kernelOp Ω hΩ_bdd J hJ.continuous ((u - 1) - (v - 1)) x =
      kernelOp Ω hΩ_bdd J hJ.continuous (u - 1) x -
      kernelOp Ω hΩ_bdd J hJ.continuous (v - 1) x := by
    rw [map_sub, ContinuousMap.sub_apply]
  rw [← h2, h1]
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply]
  ring

theorem kernelOp_sub_le_zero_of_max {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {w : C(closure Ω, ℝ)} {x_star : closure Ω} {E : ℝ}
    (hE : 0 ≤ E) (hle : ∀ y : closure Ω, w y ≤ E) (hat : w x_star = E) :
    kernelOp Ω hΩ.isBounded J hJ.continuous w x_star - w x_star ≤ 0 := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have h1 : kernelOp Ω hΩ.isBounded J hJ.continuous w x_star ≤
      kernelOp Ω hΩ.isBounded J hJ.continuous (ContinuousMap.const (closure Ω) E) x_star :=
    kernelOp_mono hΩ.isBounded hJ.continuous hJ.nonneg hle x_star
  have h2 :
      kernelOp Ω hΩ.isBounded J hJ.continuous (ContinuousMap.const (closure Ω) E) x_star ≤ E :=
    (kernelOp_le_const hΩ.isBounded hJ (fun _ ↦ le_refl E) x_star).trans (max_le (le_refl E) hE)
  linarith

end NonlocalDiffLinearity

/-! ### Auxiliary Calculus and Compactness Lemmas -/

section Helpers

/-- Joint continuity on `X × I` of `(x, t) ↦ f t x` when `f : ℝ → C(X, ℝ)` is continuous on `I`
and `X` is a compact topological space. -/
private lemma continuousOn_eval_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ → C(X, ℝ)} {I : Set ℝ} (hf : ContinuousOn f I) :
    ContinuousOn (fun p : X × ℝ ↦ f p.2 p.1) (Set.univ ×ˢ I) := by
  rw [continuousOn_iff]
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩ s hs_open hfs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open (f t₀ x₀) hfs
  let U : Set X := f t₀ ⁻¹' Metric.ball (f t₀ x₀) (ε / 2)
  have hU_open : IsOpen U := (f t₀).continuous.isOpen_preimage _ Metric.isOpen_ball
  have hx₀_U : x₀ ∈ U := Metric.mem_ball_self (half_pos hε)
  obtain ⟨V, hV_open, ht₀_V, hft⟩ := continuousOn_iff.mp hf t₀ ht₀
    (Metric.ball (f t₀) (ε / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
  refine ⟨U ×ˢ V, hU_open.prod hV_open, ⟨hx₀_U, ht₀_V⟩, ?_⟩
  rintro ⟨x, t⟩ ⟨⟨hx_U, ht_V⟩, ⟨-, ht_I⟩⟩
  apply hball
  rw [Metric.mem_ball]
  have h1 : dist (f t x) (f t₀ x) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist x).trans_lt
      (by simpa [Metric.mem_ball] using hft ⟨ht_V, ht_I⟩)
  have h2 : dist (f t₀ x) (f t₀ x₀) < ε / 2 := by simpa [U, Metric.mem_ball] using hx_U
  calc dist (f t x) (f t₀ x₀)
      ≤ dist (f t x) (f t₀ x) + dist (f t₀ x) (f t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- If $g : \mathbb{R} \to \mathbb{R}$ attains a local minimum at $t_* > \tau_0$ on
$(\tau_0, t_*]$ with $g(t_*) = 0$ and $g(t) \ge 0$ for $t \in (\tau_0, t_*)$, then any derivative
of $g$ within a set containing $(\tau_0, t_*)$ is non-positive. -/
private lemma derivWithin_nonpos_of_left_min {g : ℝ → ℝ} {S : Set ℝ} {τ₀ t_star d : ℝ}
    (ht : τ₀ < t_star) (hsub : Set.Ioo τ₀ t_star ⊆ S)
    (hd : HasDerivWithinAt g d S t_star)
    (hnonneg : ∀ t ∈ Set.Ioo τ₀ t_star, 0 ≤ g t) (hzero : g t_star = 0) :
    d ≤ 0 := by
  have hd' : HasDerivWithinAt g d (Set.Ioo τ₀ t_star) t_star := hd.mono hsub
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd'
  have hdiff : Set.Ioo τ₀ t_star \ {t_star} = Set.Ioo τ₀ t_star :=
    Set.sdiff_singleton_eq_self (by simp)
  rw [hdiff] at hsl
  have hle : ∀ᶠ t in nhdsWithin t_star (Set.Ioo τ₀ t_star), slope g t_star t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht_mem
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hnonneg t ht_mem) (sub_nonpos.mpr ht_mem.2.le)
  have : NeBot (nhdsWithin t_star (Set.Ioo τ₀ t_star)) := by
    rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
    rintro ⟨δ, hδ, hsub_bot⟩
    let s := max ((τ₀ + t_star) / 2) (t_star - δ / 2)
    have hs_mem : s ∈ Metric.ball t_star δ ∩ Set.Ioo τ₀ t_star := by
      refine ⟨?_, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · have : t_star - δ / 2 ≤ s := le_max_right _ _
        linarith
      · have : s < t_star := max_lt (by linarith) (by linarith)
        linarith
    exact hsub_bot hs_mem
  exact le_of_tendsto hsl hle

/-- First hitting time of $\{ \phi \le 0 \lor \psi \le 0 \}$ on $[\tau_0, t_1]$ for continuous
functions $\phi, \psi : X \times \mathbb{R} \to \mathbb{R}$ that are strictly positive at
$t = \tau_0$. -/
private lemma exists_first_nonpos_time {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ϕ ψ : X → ℝ → ℝ} {τ₀ t₁ : ℝ} (_ht₁ : τ₀ < t₁)
    (hϕ : ContinuousOn (fun p : X × ℝ ↦ ϕ p.1 p.2) (Set.univ ×ˢ Set.Icc τ₀ t₁))
    (hψ : ContinuousOn (fun p : X × ℝ ↦ ψ p.1 p.2) (Set.univ ×ˢ Set.Icc τ₀ t₁))
    (hinit : ∀ x : X, 0 < ϕ x τ₀ ∧ 0 < ψ x τ₀)
    (hbad : ∃ x : X, ∃ t ∈ Set.Icc τ₀ t₁, ϕ x t ≤ 0 ∨ ψ x t ≤ 0) :
    ∃ t_star ∈ Set.Ioo τ₀ t₁ ∪ {t₁},
      (∀ t ∈ Set.Ico τ₀ t_star, ∀ x : X, 0 < ϕ x t ∧ 0 < ψ x t) ∧
      (∀ x : X, 0 ≤ ϕ x t_star ∧ 0 ≤ ψ x t_star) ∧
      (∃ x_star : X, ϕ x_star t_star = 0 ∨ ψ x_star t_star = 0) := by
  let K : Set (X × ℝ) := Set.univ ×ˢ Set.Icc τ₀ t₁
  let Z : Set (X × ℝ) := {p ∈ K | ϕ p.1 p.2 ≤ 0 ∨ ψ p.1 p.2 ≤ 0}
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hK_closed : IsClosed K := isClosed_univ.prod isClosed_Icc
  have hZ_eq : Z = (K ∩ (fun p : X × ℝ ↦ ϕ p.1 p.2) ⁻¹' Set.Iic 0) ∪
      (K ∩ (fun p : X × ℝ ↦ ψ p.1 p.2) ⁻¹' Set.Iic 0) := by
    ext p
    simp only [Z, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iic]
    tauto
  have hZ_closed : IsClosed Z := by
    rw [hZ_eq]
    exact (hϕ.preimage_isClosed_of_isClosed hK_closed isClosed_Iic).union
      (hψ.preimage_isClosed_of_isClosed hK_closed isClosed_Iic)
  have hZ_comp : IsCompact Z := hK_comp.of_isClosed_subset hZ_closed (fun _ hp ↦ hp.1)
  let S : Set ℝ := Prod.snd '' Z
  have hS_comp : IsCompact S := hZ_comp.image continuous_snd
  obtain ⟨x₀, t₀, ht₀, hbad₀⟩ := hbad
  have hS_ne : S.Nonempty := ⟨t₀, ⟨(x₀, t₀), ⟨⟨Set.mem_univ _, ht₀⟩, hbad₀⟩, rfl⟩⟩
  let t_star : ℝ := sInf S
  have ht_star_mem : t_star ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  obtain ⟨⟨x_star, _⟩, ⟨⟨_, ht_icc⟩, hx_bad⟩, rfl⟩ := ht_star_mem
  have hne_init : t_star ≠ τ₀ := by
    intro h0
    rw [h0] at hx_bad
    rcases hx_bad with h1 | h2
    · exact not_le_of_gt (hinit x_star).1 h1
    · exact not_le_of_gt (hinit x_star).2 h2
  have hlt_init : τ₀ < t_star := lt_of_le_of_ne ht_icc.1 (Ne.symm hne_init)
  have ht_star_range : t_star ∈ Set.Ioo τ₀ t₁ ∪ {t₁} := by
    rcases eq_or_lt_of_le ht_icc.2 with h1 | h1
    · exact Or.inr h1
    · exact Or.inl ⟨hlt_init, h1⟩
  have hpos_before : ∀ t ∈ Set.Ico τ₀ t_star, ∀ x : X, 0 < ϕ x t ∧ 0 < ψ x t := by
    intro t ht x
    by_contra hnot
    push Not at hnot
    have ht_in_S : t ∈ S := by
      refine ⟨(x, t), ⟨⟨Set.mem_univ _, ⟨ht.1, ht.2.le.trans ht_icc.2⟩⟩, ?_⟩, rfl⟩
      by_cases h1 : ϕ x t ≤ 0
      · exact Or.inl h1
      · exact Or.inr (hnot (lt_of_not_ge h1))
    exact not_lt_of_ge (csInf_le hS_comp.bddBelow ht_in_S) ht.2
  have hnonneg_at : ∀ x : X, 0 ≤ ϕ x t_star ∧ 0 ≤ ψ x t_star := by
    intro x
    have hcont_x : ContinuousOn (fun t ↦ ϕ x t) (Set.Icc τ₀ t₁) :=
      hϕ.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨Set.mem_univ _, ht⟩)
    have hcont_y : ContinuousOn (fun t ↦ ψ x t) (Set.Icc τ₀ t₁) :=
      hψ.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨Set.mem_univ _, ht⟩)
    have hlim_x : Tendsto (fun t ↦ ϕ x t) (nhdsWithin t_star (Set.Ico τ₀ t_star))
        (nhds (ϕ x t_star)) :=
      (hcont_x.continuousWithinAt ht_icc).tendsto.mono_left
        (nhdsWithin_mono t_star fun t ht ↦ ⟨ht.1, ht.2.le.trans ht_icc.2⟩)
    have hlim_y : Tendsto (fun t ↦ ψ x t) (nhdsWithin t_star (Set.Ico τ₀ t_star))
        (nhds (ψ x t_star)) :=
      (hcont_y.continuousWithinAt ht_icc).tendsto.mono_left
        (nhdsWithin_mono t_star fun t ht ↦ ⟨ht.1, ht.2.le.trans ht_icc.2⟩)
    have : NeBot (nhdsWithin t_star (Set.Ico τ₀ t_star)) := by
      rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
      rintro ⟨δ, hδ, hsub_bot⟩
      let s := max ((τ₀ + t_star) / 2) (t_star - δ / 2)
      have hs_mem : s ∈ Metric.ball t_star δ ∩ Set.Ico τ₀ t_star := by
        refine ⟨?_, ⟨le_of_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _)),
          max_lt (by linarith) (by linarith)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        refine ⟨?_, ?_⟩
        · have : t_star - δ / 2 ≤ s := le_max_right _ _
          linarith
        · have : s < t_star := max_lt (by linarith) (by linarith)
          linarith
      exact hsub_bot hs_mem
    refine ⟨ge_of_tendsto hlim_x ?_, ge_of_tendsto hlim_y ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hpos_before t ht x).1.le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hpos_before t ht x).2.le
  refine ⟨t_star, ht_star_range, hpos_before, hnonneg_at, x_star, ?_⟩
  rcases hx_bad with h1 | h2
  · exact Or.inl (le_antisymm h1 (hnonneg_at x_star).1)
  · exact Or.inr (le_antisymm h2 (hnonneg_at x_star).2)

/-- Real power $s \mapsto s^r$ is globally Lipschitz on any compact positive interval $[m_0, M_0]$
($0 < m_0 \le M_0$). -/
private lemma rpow_lipschitzOn_Icc {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (r : ℝ) :
    ∃ L ≥ 0, ∀ a ∈ Set.Icc m₀ M₀, ∀ b ∈ Set.Icc m₀ M₀, |a ^ r - b ^ r| ≤ L * |a - b| := by
  let C : ℝ := |r| * max (m₀ ^ (r - 1)) (M₀ ^ (r - 1))
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg r)
    (le_trans (Real.rpow_nonneg hm₀.le _) (le_max_left _ _))
  refine ⟨C, hC, fun a ha b hb ↦ ?_⟩
  have hderiv : ∀ x ∈ Set.Icc m₀ M₀,
      HasDerivWithinAt (fun s : ℝ ↦ s ^ r) (r * x ^ (r - 1)) (Set.Icc m₀ M₀) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (hm₀.trans_le hx.1).ne')).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc m₀ M₀, ‖r * x ^ (r - 1)‖ ≤ C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hm₀.trans_le hx.1).le _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    by_cases hr : 0 ≤ r - 1
    · exact (Real.rpow_le_rpow (hm₀.trans_le hx.1).le hx.2 hr).trans (le_max_right _ _)
    · push Not at hr
      exact (Real.rpow_le_rpow_of_nonpos hm₀ hx.1 hr.le).trans (le_max_left _ _)
  have hnn : ∀ x ∈ Set.Icc m₀ M₀, ‖r * x ^ (r - 1)‖₊ ≤ ⟨C, hC⟩ := fun x hx ↦
    Subtype.mk_le_mk.mpr (by simpa [Real.norm_eq_abs] using hbound x hx)
  have hlip := (convex_Icc m₀ M₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv hnn
  have hdist := hlip.dist_le_mul a ha b hb
  dsimp [Real.dist_eq] at hdist
  exact hdist

/-- Cooperative Lipschitz lower bound for $-c\,y^{-q} x^{-r}$ when $x_1 - x_2 = -E$ ($E > 0$)
and $y_1 - y_2 \ge -E$. -/
private lemma cooperative_reaction_lower_bound {c q r m₀ M₀ B₀ L_x L_y E : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hr_pos : 0 < r) (hm₀ : 0 < m₀)
    (hB₀_x : m₀ ^ (-r) ≤ B₀) (hB₀_y : m₀ ^ (-q) ≤ B₀)
    (hLy_nn : 0 ≤ L_y)
    (hLx : ∀ a ∈ Set.Icc m₀ M₀, ∀ b ∈ Set.Icc m₀ M₀, |a ^ (-r) - b ^ (-r)| ≤ L_x * |a - b|)
    (hLy : ∀ a ∈ Set.Icc m₀ M₀, ∀ b ∈ Set.Icc m₀ M₀, |a ^ (-q) - b ^ (-q)| ≤ L_y * |a - b|)
    {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc m₀ M₀) (hx₂ : x₂ ∈ Set.Icc m₀ M₀)
    (hy₁ : y₁ ∈ Set.Icc m₀ M₀) (hy₂ : y₂ ∈ Set.Icc m₀ M₀)
    (hE : 0 < E) (hx_eq : x₁ - x₂ = -E) (hy_ge : -E ≤ y₁ - y₂) :
    -(c * B₀ * (L_x + L_y)) * E ≤ -c * y₁ ^ (-q) * x₁ ^ (-r) - (-c * y₂ ^ (-q) * x₂ ^ (-r)) := by
  have hx_abs : |x₁ - x₂| = E := by rw [hx_eq, abs_neg, abs_of_pos hE]
  have hy₁_pow : y₁ ^ (-q) ≤ B₀ :=
    (Real.rpow_le_rpow_of_nonpos hm₀ hy₁.1 (neg_nonpos.mpr hq.le)).trans hB₀_y
  have hx₂_pow : x₂ ^ (-r) ≤ B₀ :=
    (Real.rpow_le_rpow_of_nonpos hm₀ hx₂.1 (neg_nonpos.mpr hr_pos.le)).trans hB₀_x
  have hB₀_nn : 0 ≤ B₀ := (Real.rpow_nonneg (hm₀.trans_le hy₁.1).le _).trans hy₁_pow
  by_cases hy_cmp : y₂ ≤ y₁
  · have hy_pow_le : y₁ ^ (-q) ≤ y₂ ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (hm₀.trans_le hy₂.1) hy_cmp (neg_nonpos.mpr hq.le)
    have hx_diff : |x₁ ^ (-r) - x₂ ^ (-r)| ≤ L_x * E := by
      simpa [hx_abs] using hLx x₁ hx₁ x₂ hx₂
    have hstep1 : y₁ ^ (-q) * x₁ ^ (-r) - y₂ ^ (-q) * x₂ ^ (-r) ≤
        y₁ ^ (-q) * (x₁ ^ (-r) - x₂ ^ (-r)) := by
      have h1 : (y₁ ^ (-q) - y₂ ^ (-q)) * x₂ ^ (-r) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_pow_le)
          (Real.rpow_nonneg (hm₀.trans_le hx₂.1).le _)
      linarith [show y₁ ^ (-q) * x₁ ^ (-r) - y₂ ^ (-q) * x₂ ^ (-r) =
        y₁ ^ (-q) * (x₁ ^ (-r) - x₂ ^ (-r)) + (y₁ ^ (-q) - y₂ ^ (-q)) * x₂ ^ (-r) by ring]
    have hstep2 : y₁ ^ (-q) * (x₁ ^ (-r) - x₂ ^ (-r)) ≤ B₀ * (L_x * E) := by
      calc y₁ ^ (-q) * (x₁ ^ (-r) - x₂ ^ (-r))
          ≤ y₁ ^ (-q) * |x₁ ^ (-r) - x₂ ^ (-r)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (hm₀.trans_le hy₁.1).le _)
        _ ≤ B₀ * (L_x * E) :=
            mul_le_mul hy₁_pow hx_diff (abs_nonneg _)
              (le_trans (Real.rpow_nonneg (hm₀.trans_le hy₁.1).le _) hy₁_pow)
    have hstep3 : B₀ * (L_x * E) ≤ B₀ * (L_x + L_y) * E := by
      have : 0 ≤ B₀ * L_y * E := mul_nonneg (mul_nonneg hB₀_nn hLy_nn) hE.le
      linarith [show B₀ * (L_x + L_y) * E = B₀ * (L_x * E) + B₀ * L_y * E by ring]
    nlinarith
  · push Not at hy_cmp
    have hy_abs : |y₁ - y₂| ≤ E := by
      rw [abs_of_neg (sub_neg.mpr hy_cmp)]
      linarith
    have hx_diff : |x₁ ^ (-r) - x₂ ^ (-r)| ≤ L_x * E := by
      simpa [hx_abs] using hLx x₁ hx₁ x₂ hx₂
    have hy_diff : |y₁ ^ (-q) - y₂ ^ (-q)| ≤ L_y * E :=
      (hLy y₁ hy₁ y₂ hy₂).trans (mul_le_mul_of_nonneg_left hy_abs hLy_nn)
    have hprod : y₁ ^ (-q) * x₁ ^ (-r) - y₂ ^ (-q) * x₂ ^ (-r) ≤ B₀ * (L_x + L_y) * E := by
      calc y₁ ^ (-q) * x₁ ^ (-r) - y₂ ^ (-q) * x₂ ^ (-r)
          = y₁ ^ (-q) * (x₁ ^ (-r) - x₂ ^ (-r)) + (y₁ ^ (-q) - y₂ ^ (-q)) * x₂ ^ (-r) := by ring
        _ ≤ y₁ ^ (-q) * |x₁ ^ (-r) - x₂ ^ (-r)| + |y₁ ^ (-q) - y₂ ^ (-q)| * x₂ ^ (-r) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (le_abs_self _)
                (Real.rpow_nonneg (hm₀.trans_le hy₁.1).le _)
            · exact mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg (hm₀.trans_le hx₂.1).le _)
        _ ≤ B₀ * (L_x * E) + (L_y * E) * B₀ := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hy₁_pow hx_diff (abs_nonneg _)
                ((Real.rpow_nonneg (hm₀.trans_le hy₁.1).le _).trans hy₁_pow)
            · exact mul_le_mul hy_diff hx₂_pow
                (Real.rpow_nonneg (hm₀.trans_le hx₂.1).le _) (mul_nonneg hLy_nn hE.le)
        _ = B₀ * (L_x + L_y) * E := by ring
    nlinarith

end Helpers

/-! ### Section 2: Comparison Principle (Lemma 2.1) -/

/-- Comparison principle for system (1.1) (Lemma 2.1, `lemacomparacion`):
if $(\overline{u}, \overline{v})$ is a supersolution on $[\tau_0, \overline{\tau})$ and
$(\underline{u}, \underline{v})$ is a subsolution on $[\tau_0, \underline{\tau})$ with
$\overline{u}(\cdot, \tau_0) \ge \underline{u}(\cdot, \tau_0)$ and
$\overline{v}(\cdot, \tau_0) \ge \underline{v}(\cdot, \tau_0)$, then
$\overline{u}(x, t) \ge \underline{u}(x, t)$ and $\overline{v}(x, t) \ge \underline{v}(x, t)$
for all
$(x, t) \in \overline{\Omega} \times [\tau_0, \min\{\overline{\tau}, \underline{\tau}\})$. -/
theorem comparison_principle {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀_bar v₀_bar u₀_sub v₀_sub : C(closure Ω, ℝ)}
    {τ₀ : ℝ} {τ_bar τ_sub : WithTop ℝ}
    {u_bar v_bar u_sub v_sub : ℝ → C(closure Ω, ℝ)}
    (hbar :
      IsSupersolution Ω hΩ.isBounded J lam mu p q alpha beta u₀_bar v₀_bar τ₀ τ_bar u_bar v_bar)
    (hsub : IsSubsolution Ω hΩ.isBounded J lam mu p q alpha beta u₀_sub v₀_sub τ₀ τ_sub u_sub v_sub)
    (hinit : ∀ x : closure Ω, u₀_sub x ≤ u₀_bar x ∧ v₀_sub x ≤ v₀_bar x) :
    ∀ t ∈ shiftedTimeInterval τ₀ (min τ_bar τ_sub), ∀ x : closure Ω,
      u_sub t x ≤ u_bar t x ∧ v_sub t x ≤ v_bar t x := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨_, hbar_cd, hbar_init, hbar_pos, hbar_ode⟩ :=
    (isSupersolution_iff Ω hΩ.isBounded J lam mu p q alpha beta
      u₀_bar v₀_bar τ₀ τ_bar u_bar v_bar).mp hbar
  obtain ⟨_, hsub_cd, hsub_init, hsub_pos, hsub_ode⟩ :=
    (isSubsolution_iff Ω hΩ.isBounded J lam mu p q alpha beta
      u₀_sub v₀_sub τ₀ τ_sub u_sub v_sub).mp hsub
  intro t ht x
  have ht_bar : t ∈ shiftedTimeInterval τ₀ τ_bar :=
    shiftedTimeInterval_mono (min_le_left _ _) ht
  have ht_sub : t ∈ shiftedTimeInterval τ₀ τ_sub :=
    shiftedTimeInterval_mono (min_le_right _ _) ht
  obtain ⟨ht_ge, ht_lt_bar⟩ := mem_shiftedTimeInterval_iff.mp ht_bar
  obtain ⟨_, ht_lt_sub⟩ := mem_shiftedTimeInterval_iff.mp ht_sub
  have ht_lt_min : (t : WithTop ℝ) < min τ_bar τ_sub := lt_min ht_lt_bar ht_lt_sub
  obtain ⟨t₁_wt, ht_t₁, ht₁_min⟩ := exists_between ht_lt_min
  have ht₁_ne_top : t₁_wt ≠ ⊤ := ne_top_of_lt ht₁_min
  lift t₁_wt to ℝ using ht₁_ne_top with t₁
  have ht_lt_t₁ : t < t₁ := WithTop.coe_lt_coe.mp ht_t₁
  have hτ₀_lt_t₁ : τ₀ < t₁ := ht_ge.trans_lt ht_lt_t₁
  have hIcc_bar : Set.Icc τ₀ t₁ ⊆ shiftedTimeInterval τ₀ τ_bar := fun s hs ↦
    mem_shiftedTimeInterval_iff.mpr ⟨hs.1,
      (WithTop.coe_le_coe.mpr hs.2).trans_lt (lt_of_lt_of_le ht₁_min (min_le_left _ _))⟩
  have hIcc_sub : Set.Icc τ₀ t₁ ⊆ shiftedTimeInterval τ₀ τ_sub := fun s hs ↦
    mem_shiftedTimeInterval_iff.mpr ⟨hs.1,
      (WithTop.coe_le_coe.mpr hs.2).trans_lt (lt_of_lt_of_le ht₁_min (min_le_right _ _))⟩
  have hcont_ubar : ContinuousOn (fun p : closure Ω × ℝ ↦ u_bar p.2 p.1)
      (Set.univ ×ˢ Set.Icc τ₀ t₁) :=
    continuousOn_eval_continuousMap
      ((continuous_fst.comp_continuousOn hbar_cd.continuousOn).mono hIcc_bar)
  have hcont_vbar : ContinuousOn (fun p : closure Ω × ℝ ↦ v_bar p.2 p.1)
      (Set.univ ×ˢ Set.Icc τ₀ t₁) :=
    continuousOn_eval_continuousMap
      ((continuous_snd.comp_continuousOn hbar_cd.continuousOn).mono hIcc_bar)
  have hcont_usub : ContinuousOn (fun p : closure Ω × ℝ ↦ u_sub p.2 p.1)
      (Set.univ ×ˢ Set.Icc τ₀ t₁) :=
    continuousOn_eval_continuousMap
      ((continuous_fst.comp_continuousOn hsub_cd.continuousOn).mono hIcc_sub)
  have hcont_vsub : ContinuousOn (fun p : closure Ω × ℝ ↦ v_sub p.2 p.1)
      (Set.univ ×ˢ Set.Icc τ₀ t₁) :=
    continuousOn_eval_continuousMap
      ((continuous_snd.comp_continuousOn hsub_cd.continuousOn).mono hIcc_sub)
  let K : Set (closure Ω × ℝ) := Set.univ ×ˢ Set.Icc τ₀ t₁
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty_closure
  have hK_ne : K.Nonempty := ⟨(⟨x₀, hx₀⟩, τ₀), Set.mem_univ _, Set.left_mem_Icc.mpr hτ₀_lt_t₁.le⟩
  obtain ⟨p₁, hp₁, hmin1⟩ := hK_comp.exists_isMinOn hK_ne hcont_ubar
  obtain ⟨p₂, hp₂, hmin2⟩ := hK_comp.exists_isMinOn hK_ne hcont_vbar
  obtain ⟨p₃, hp₃, hmin3⟩ := hK_comp.exists_isMinOn hK_ne hcont_usub
  obtain ⟨p₄, hp₄, hmin4⟩ := hK_comp.exists_isMinOn hK_ne hcont_vsub
  obtain ⟨q₁, hq₁, hmax1⟩ := hK_comp.exists_isMaxOn hK_ne hcont_ubar
  obtain ⟨q₂, _, hmax2⟩ := hK_comp.exists_isMaxOn hK_ne hcont_vbar
  obtain ⟨q₃, _, hmax3⟩ := hK_comp.exists_isMaxOn hK_ne hcont_usub
  obtain ⟨q₄, _, hmax4⟩ := hK_comp.exists_isMaxOn hK_ne hcont_vsub
  let m₀ : ℝ := min (min (u_bar p₁.2 p₁.1) (v_bar p₂.2 p₂.1))
    (min (u_sub p₃.2 p₃.1) (v_sub p₄.2 p₄.1))
  let M₀ : ℝ := max (max (u_bar q₁.2 q₁.1) (v_bar q₂.2 q₂.1))
    (max (u_sub q₃.2 q₃.1) (v_sub q₄.2 q₄.1))
  have hm₀_pos : 0 < m₀ :=
    lt_min (lt_min (hbar_pos _ (hIcc_bar hp₁.2) _).1 (hbar_pos _ (hIcc_bar hp₂.2) _).2)
      (lt_min (hsub_pos _ (hIcc_sub hp₃.2) _).1 (hsub_pos _ (hIcc_sub hp₄.2) _).2)
  have hm₀_le_M₀ : m₀ ≤ M₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans
      ((hmax1 hp₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hbnd : ∀ y : closure Ω, ∀ s ∈ Set.Icc τ₀ t₁,
      u_bar s y ∈ Set.Icc m₀ M₀ ∧ v_bar s y ∈ Set.Icc m₀ M₀ ∧
      u_sub s y ∈ Set.Icc m₀ M₀ ∧ v_sub s y ∈ Set.Icc m₀ M₀ := by
    intro y s hs
    have hy : (y, s) ∈ K := ⟨Set.mem_univ _, hs⟩
    refine ⟨⟨((min_le_left _ _).trans (min_le_left _ _)).trans (hmin1 hy),
             (hmax1 hy).trans ((le_max_left _ _).trans (le_max_left _ _))⟩,
            ⟨((min_le_left _ _).trans (min_le_right _ _)).trans (hmin2 hy),
             (hmax2 hy).trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
            ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (hmin3 hy),
             (hmax3 hy).trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
            ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (hmin4 hy),
             (hmax4 hy).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨L_a, hLa_nn, hLa⟩ := rpow_lipschitzOn_Icc hm₀_pos (-alpha)
  obtain ⟨L_p, hLp_nn, hLp⟩ := rpow_lipschitzOn_Icc hm₀_pos (-p)
  obtain ⟨L_q, hLq_nn, hLq⟩ := rpow_lipschitzOn_Icc hm₀_pos (-q)
  obtain ⟨L_b, hLb_nn, hLb⟩ := rpow_lipschitzOn_Icc hm₀_pos (-beta)
  let B₀ : ℝ := max (m₀ ^ (-alpha)) (max (m₀ ^ (-p)) (max (m₀ ^ (-q)) (m₀ ^ (-beta))))
  let L : ℝ := (lam + mu) * B₀ * (L_a + L_p + L_q + L_b) + 1
  have hB₀_nn : 0 ≤ B₀ := (Real.rpow_nonneg hm₀_pos.le _).trans (le_max_left _ _)
  have hL_pos : 0 < L := by
    have : 0 ≤ (lam + mu) * B₀ * (L_a + L_p + L_q + L_b) := by
      have : 0 ≤ lam + mu := add_nonneg hp.lam_pos.le hp.mu_pos.le
      have : 0 ≤ L_a + L_p + L_q + L_b := by linarith
      positivity
    linarith
  have heps_bound : ∀ ε > 0, ∀ s ∈ Set.Icc τ₀ t₁, ∀ y : closure Ω,
      0 < u_bar s y - u_sub s y + ε * Real.exp ((L + 2) * (s - τ₀)) ∧
      0 < v_bar s y - v_sub s y + ε * Real.exp ((L + 2) * (s - τ₀)) := by
    intro ε hε
    let ϕ : closure Ω → ℝ → ℝ := fun y s ↦
      u_bar s y - u_sub s y + ε * Real.exp ((L + 2) * (s - τ₀))
    let ψ : closure Ω → ℝ → ℝ := fun y s ↦
      v_bar s y - v_sub s y + ε * Real.exp ((L + 2) * (s - τ₀))
    have hcont_exp : Continuous (fun p : closure Ω × ℝ ↦
        ε * Real.exp ((L + 2) * (p.2 - τ₀))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.sub continuous_const)))
    have hϕ_cont : ContinuousOn (fun p : closure Ω × ℝ ↦ ϕ p.1 p.2) K :=
      (hcont_ubar.sub hcont_usub).add hcont_exp.continuousOn
    have hψ_cont : ContinuousOn (fun p : closure Ω × ℝ ↦ ψ p.1 p.2) K :=
      (hcont_vbar.sub hcont_vsub).add hcont_exp.continuousOn
    have hϕψ_init : ∀ y : closure Ω, 0 < ϕ y τ₀ ∧ 0 < ψ y τ₀ := by
      intro y
      have h1 : u_sub τ₀ y ≤ u_bar τ₀ y :=
        (hsub_init y).1.trans ((hinit y).1.trans (hbar_init y).1)
      have h2 : v_sub τ₀ y ≤ v_bar τ₀ y :=
        (hsub_init y).2.trans ((hinit y).2.trans (hbar_init y).2)
      refine ⟨?_, ?_⟩ <;> dsimp [ϕ, ψ] <;>
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one] <;> linarith
    by_contra hbad_not
    push Not at hbad_not
    have hbad : ∃ y : closure Ω, ∃ s ∈ Set.Icc τ₀ t₁, ϕ y s ≤ 0 ∨ ψ y s ≤ 0 := by
      obtain ⟨s, hs, y, hy⟩ := hbad_not
      refine ⟨y, s, hs, ?_⟩
      by_cases h1 : ϕ y s ≤ 0
      · exact Or.inl h1
      · exact Or.inr (hy (lt_of_not_ge h1))
    obtain ⟨t_star, ht_star_rng, hpos_before, hnonneg_at, x_star, hzero⟩ :=
      exists_first_nonpos_time hτ₀_lt_t₁ hϕ_cont hψ_cont hϕψ_init hbad
    have ht_star_icc : t_star ∈ Set.Icc τ₀ t₁ := by
      rcases ht_star_rng with h1 | h1
      · exact ⟨h1.1.le, h1.2.le⟩
      · rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact Set.right_mem_Icc.mpr hτ₀_lt_t₁.le
    have hτ₀_lt_tstar : τ₀ < t_star := by
      rcases ht_star_rng with h1 | h1
      · exact h1.1
      · rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact hτ₀_lt_t₁
    let E : ℝ := ε * Real.exp ((L + 2) * (t_star - τ₀))
    have hE_pos : 0 < E := mul_pos hε (Real.exp_pos _)
    have hsub_Ioo_bar : Set.Ioo τ₀ t_star ⊆ shiftedTimeInterval τ₀ τ_bar := fun s hs ↦
      hIcc_bar ⟨hs.1.le, hs.2.le.trans ht_star_icc.2⟩
    have hsub_Ioo_sub : Set.Ioo τ₀ t_star ⊆ shiftedTimeInterval τ₀ τ_sub := fun s hs ↦
      hIcc_sub ⟨hs.1.le, hs.2.le.trans ht_star_icc.2⟩
    have hd_exp : HasDerivAt (fun s ↦ ε * Real.exp ((L + 2) * (s - τ₀)))
        ((L + 2) * E) t_star := by
      have h1 : HasDerivAt (fun s ↦ (L + 2) * (s - τ₀)) (L + 2) t_star := by
        simpa using ((hasDerivAt_id t_star).sub_const τ₀).const_mul (L + 2)
      have h2 : HasDerivAt (fun s ↦ ε * Real.exp ((L + 2) * (s - τ₀)))
          (ε * (Real.exp ((L + 2) * (t_star - τ₀)) * (L + 2))) t_star :=
        ((Real.hasDerivAt_exp _).comp t_star h1).const_mul ε
      have h3 : ε * (Real.exp ((L + 2) * (t_star - τ₀)) * (L + 2)) = (L + 2) * E := by
        dsimp [E]
        ring
      rwa [h3] at h2
    obtain ⟨t₂_wt, ht₁_t₂, ht₂_min⟩ := exists_between ht₁_min
    lift t₂_wt to ℝ using ne_top_of_lt ht₂_min with t₂
    have ht₁_lt_t₂ : t₁ < t₂ := WithTop.coe_lt_coe.mp ht₁_t₂
    let U_open : Set ℝ := Set.Ioo τ₀ t₂
    have hU_open : IsOpen U_open := isOpen_Ioo
    have ht_star_U : t_star ∈ U_open :=
      ⟨hτ₀_lt_tstar, ht_star_icc.2.trans_lt ht₁_lt_t₂⟩
    have hU_bar : U_open ⊆ shiftedTimeInterval τ₀ τ_bar := fun s hs ↦
      mem_shiftedTimeInterval_iff.mpr ⟨hs.1.le,
        (WithTop.coe_lt_coe.mpr hs.2).trans (lt_of_lt_of_le ht₂_min (min_le_left _ _))⟩
    have hU_sub : U_open ⊆ shiftedTimeInterval τ₀ τ_sub := fun s hs ↦
      mem_shiftedTimeInterval_iff.mpr ⟨hs.1.le,
        (WithTop.coe_lt_coe.mpr hs.2).trans (lt_of_lt_of_le ht₂_min (min_le_right _ _))⟩
    have hcd_ubar : ContDiffOn ℝ 1 (fun s ↦ u_bar s x_star) (shiftedTimeInterval τ₀ τ_bar) := by
      have h1 : ContDiffOn ℝ 1 ((ContinuousMap.evalCLM ℝ x_star) ∘ Prod.fst ∘
          fun t ↦ (u_bar t, v_bar t)) (shiftedTimeInterval τ₀ τ_bar) :=
        (ContinuousMap.evalCLM ℝ x_star).contDiff.comp_contDiffOn
          (contDiff_fst.comp_contDiffOn hbar_cd)
      exact h1
    have hcd_vbar : ContDiffOn ℝ 1 (fun s ↦ v_bar s x_star) (shiftedTimeInterval τ₀ τ_bar) := by
      have h1 : ContDiffOn ℝ 1 ((ContinuousMap.evalCLM ℝ x_star) ∘ Prod.snd ∘
          fun t ↦ (u_bar t, v_bar t)) (shiftedTimeInterval τ₀ τ_bar) :=
        (ContinuousMap.evalCLM ℝ x_star).contDiff.comp_contDiffOn
          (contDiff_snd.comp_contDiffOn hbar_cd)
      exact h1
    have hcd_usub : ContDiffOn ℝ 1 (fun s ↦ u_sub s x_star) (shiftedTimeInterval τ₀ τ_sub) := by
      have h1 : ContDiffOn ℝ 1 ((ContinuousMap.evalCLM ℝ x_star) ∘ Prod.fst ∘
          fun t ↦ (u_sub t, v_sub t)) (shiftedTimeInterval τ₀ τ_sub) :=
        (ContinuousMap.evalCLM ℝ x_star).contDiff.comp_contDiffOn
          (contDiff_fst.comp_contDiffOn hsub_cd)
      exact h1
    have hcd_vsub : ContDiffOn ℝ 1 (fun s ↦ v_sub s x_star) (shiftedTimeInterval τ₀ τ_sub) := by
      have h1 : ContDiffOn ℝ 1 ((ContinuousMap.evalCLM ℝ x_star) ∘ Prod.snd ∘
          fun t ↦ (u_sub t, v_sub t)) (shiftedTimeInterval τ₀ τ_sub) :=
        (ContinuousMap.evalCLM ℝ x_star).contDiff.comp_contDiffOn
          (contDiff_snd.comp_contDiffOn hsub_cd)
      exact h1
    have hdiff_ubar : DifferentiableAt ℝ (fun s ↦ u_bar s x_star) t_star :=
      ((hcd_ubar.mono hU_bar).contDiffAt (hU_open.mem_nhds ht_star_U)).differentiableAt one_ne_zero
    have hdiff_vbar : DifferentiableAt ℝ (fun s ↦ v_bar s x_star) t_star :=
      ((hcd_vbar.mono hU_bar).contDiffAt (hU_open.mem_nhds ht_star_U)).differentiableAt one_ne_zero
    have hdiff_usub : DifferentiableAt ℝ (fun s ↦ u_sub s x_star) t_star :=
      ((hcd_usub.mono hU_sub).contDiffAt (hU_open.mem_nhds ht_star_U)).differentiableAt one_ne_zero
    have hdiff_vsub : DifferentiableAt ℝ (fun s ↦ v_sub s x_star) t_star :=
      ((hcd_vsub.mono hU_sub).contDiffAt (hU_open.mem_nhds ht_star_U)).differentiableAt one_ne_zero
    obtain ⟨hub_star, hvb_star, hus_star, hvs_star⟩ := hbnd x_star t_star ht_star_icc
    have hsub_Ioo_self : Set.Ioo τ₀ t_star ⊆ Set.Ioo τ₀ t_star := fun _ h ↦ h
    rcases hzero with hu_zero | hv_zero
    · have hu_eq : u_bar t_star x_star - u_sub t_star x_star = -E := by
        dsimp [ϕ, E] at hu_zero
        linarith
      have hv_ge : -E ≤ v_bar t_star x_star - v_sub t_star x_star := by
        have h := (hnonneg_at x_star).2
        dsimp [ψ, E] at h ⊢
        linarith
      let d_ubar := derivWithin (fun s ↦ u_bar s x_star) (shiftedTimeInterval τ₀ τ_bar) t_star
      let d_usub := derivWithin (fun s ↦ u_sub s x_star) (shiftedTimeInterval τ₀ τ_sub) t_star
      have hd_ubar : HasDerivAt (fun s ↦ u_bar s x_star) d_ubar t_star := by
        have h1 : d_ubar = deriv (fun s ↦ u_bar s x_star) t_star :=
          hdiff_ubar.hasDerivAt.hasDerivWithinAt.derivWithin
            ((hU_open.uniqueDiffOn t_star ht_star_U).mono hU_bar)
        rw [h1]
        exact hdiff_ubar.hasDerivAt
      have hd_usub : HasDerivAt (fun s ↦ u_sub s x_star) d_usub t_star := by
        have h1 : d_usub = deriv (fun s ↦ u_sub s x_star) t_star :=
          hdiff_usub.hasDerivAt.hasDerivWithinAt.derivWithin
            ((hU_open.uniqueDiffOn t_star ht_star_U).mono hU_sub)
        rw [h1]
        exact hdiff_usub.hasDerivAt
      have hd_ϕ : HasDerivWithinAt (ϕ x_star) (d_ubar - d_usub + (L + 2) * E)
          (Set.Ioo τ₀ t_star) t_star :=
        ((hd_ubar.sub hd_usub).add hd_exp).hasDerivWithinAt
      have hd_nonpos : d_ubar - d_usub + (L + 2) * E ≤ 0 :=
        derivWithin_nonpos_of_left_min hτ₀_lt_tstar hsub_Ioo_self hd_ϕ
          (fun s hs ↦ (hpos_before s ⟨hs.1.le, hs.2⟩ x_star).1.le) hu_zero
      have hdiff_nn : 0 ≤ nonlocalDiff Ω J (u_bar t_star) x_star -
          nonlocalDiff Ω J (u_sub t_star) x_star := by
        rw [nonlocalDiff_sub_eq hΩ.isBounded hΩ.measurableSet hJ]
        have hnn : kernelOp Ω hΩ.isBounded J hJ.continuous
            (-(u_bar t_star - u_sub t_star)) x_star -
            (-(u_bar t_star - u_sub t_star)) x_star ≤ 0 :=
          kernelOp_sub_le_zero_of_max hΩ hJ hE_pos.le
            (fun y ↦ by
              have h := (hnonneg_at y).1
              dsimp [ϕ, E] at h ⊢
              linarith)
            (by
              change -((u_bar t_star) x_star - (u_sub t_star) x_star) = E
              linarith [hu_eq])
        rw [map_neg, ContinuousMap.neg_apply, ContinuousMap.neg_apply] at hnn
        linarith
      have hreact : -(lam * B₀ * (L_a + L_p)) * E ≤
          -lam * (v_bar t_star x_star) ^ (-p) * (u_bar t_star x_star) ^ (-alpha) -
          (-lam * (v_sub t_star x_star) ^ (-p) * (u_sub t_star x_star) ^ (-alpha)) :=
        cooperative_reaction_lower_bound hp.lam_pos hp.p_pos hp.alpha_pos hm₀_pos
          (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
          hLp_nn hLa hLp hub_star hus_star hvb_star hvs_star hE_pos hu_eq hv_ge
      have h_ineq_bar : nonlocalDiff Ω J (u_bar t_star) x_star -
          lam * (v_bar t_star x_star) ^ (-p) * (u_bar t_star x_star) ^ (-alpha) ≤ d_ubar :=
        (hbar_ode t_star (hIcc_bar ht_star_icc) x_star).1
      have h_ineq_sub : d_usub ≤ nonlocalDiff Ω J (u_sub t_star) x_star -
          lam * (v_sub t_star x_star) ^ (-p) * (u_sub t_star x_star) ^ (-alpha) :=
        (hsub_ode t_star (hIcc_sub ht_star_icc) x_star).1
      have hL_big : lam * B₀ * (L_a + L_p) ≤ L := by
        have hmu : 0 ≤ mu := hp.mu_pos.le
        have h1 : 0 ≤ mu * B₀ * (L_a + L_p) := by
          have : 0 ≤ L_a + L_p := add_nonneg hLa_nn hLp_nn
          positivity
        have h2 : 0 ≤ (lam + mu) * B₀ * (L_q + L_b) := by
          have : 0 ≤ lam + mu := add_nonneg hp.lam_pos.le hmu
          have : 0 ≤ L_q + L_b := add_nonneg hLq_nn hLb_nn
          positivity
        dsimp [L]
        linarith
      nlinarith
    · have hv_eq : v_bar t_star x_star - v_sub t_star x_star = -E := by
        dsimp [ψ, E] at hv_zero
        linarith
      have hu_ge : -E ≤ u_bar t_star x_star - u_sub t_star x_star := by
        have h := (hnonneg_at x_star).1
        dsimp [ϕ, E] at h ⊢
        linarith
      let d_vbar := derivWithin (fun s ↦ v_bar s x_star) (shiftedTimeInterval τ₀ τ_bar) t_star
      let d_vsub := derivWithin (fun s ↦ v_sub s x_star) (shiftedTimeInterval τ₀ τ_sub) t_star
      have hd_vbar : HasDerivAt (fun s ↦ v_bar s x_star) d_vbar t_star := by
        have h1 : d_vbar = deriv (fun s ↦ v_bar s x_star) t_star :=
          hdiff_vbar.hasDerivAt.hasDerivWithinAt.derivWithin
            ((hU_open.uniqueDiffOn t_star ht_star_U).mono hU_bar)
        rw [h1]
        exact hdiff_vbar.hasDerivAt
      have hd_vsub : HasDerivAt (fun s ↦ v_sub s x_star) d_vsub t_star := by
        have h1 : d_vsub = deriv (fun s ↦ v_sub s x_star) t_star :=
          hdiff_vsub.hasDerivAt.hasDerivWithinAt.derivWithin
            ((hU_open.uniqueDiffOn t_star ht_star_U).mono hU_sub)
        rw [h1]
        exact hdiff_vsub.hasDerivAt
      have hd_ψ : HasDerivWithinAt (ψ x_star) (d_vbar - d_vsub + (L + 2) * E)
          (Set.Ioo τ₀ t_star) t_star :=
        ((hd_vbar.sub hd_vsub).add hd_exp).hasDerivWithinAt
      have hd_nonpos : d_vbar - d_vsub + (L + 2) * E ≤ 0 :=
        derivWithin_nonpos_of_left_min hτ₀_lt_tstar hsub_Ioo_self hd_ψ
          (fun s hs ↦ (hpos_before s ⟨hs.1.le, hs.2⟩ x_star).2.le) hv_zero
      have hdiff_nn : 0 ≤ nonlocalDiff Ω J (v_bar t_star) x_star -
          nonlocalDiff Ω J (v_sub t_star) x_star := by
        rw [nonlocalDiff_sub_eq hΩ.isBounded hΩ.measurableSet hJ]
        have hnn : kernelOp Ω hΩ.isBounded J hJ.continuous
            (-(v_bar t_star - v_sub t_star)) x_star -
            (-(v_bar t_star - v_sub t_star)) x_star ≤ 0 :=
          kernelOp_sub_le_zero_of_max hΩ hJ hE_pos.le
            (fun y ↦ by
              have h := (hnonneg_at y).2
              dsimp [ψ, E] at h ⊢
              linarith)
            (by
              change -((v_bar t_star) x_star - (v_sub t_star) x_star) = E
              linarith [hv_eq])
        rw [map_neg, ContinuousMap.neg_apply, ContinuousMap.neg_apply] at hnn
        linarith
      have hreact : -(mu * B₀ * (L_b + L_q)) * E ≤
          -mu * (u_bar t_star x_star) ^ (-q) * (v_bar t_star x_star) ^ (-beta) -
          (-mu * (u_sub t_star x_star) ^ (-q) * (v_sub t_star x_star) ^ (-beta)) :=
        cooperative_reaction_lower_bound hp.mu_pos hp.q_pos hp.beta_pos hm₀_pos
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          hLq_nn hLb hLq hvb_star hvs_star hub_star hus_star hE_pos hv_eq hu_ge
      have h_ineq_bar : nonlocalDiff Ω J (v_bar t_star) x_star -
          mu * (u_bar t_star x_star) ^ (-q) * (v_bar t_star x_star) ^ (-beta) ≤ d_vbar :=
        (hbar_ode t_star (hIcc_bar ht_star_icc) x_star).2
      have h_ineq_sub : d_vsub ≤ nonlocalDiff Ω J (v_sub t_star) x_star -
          mu * (u_sub t_star x_star) ^ (-q) * (v_sub t_star x_star) ^ (-beta) :=
        (hsub_ode t_star (hIcc_sub ht_star_icc) x_star).2
      have hL_big : mu * B₀ * (L_b + L_q) ≤ L := by
        have hlam : 0 ≤ lam := hp.lam_pos.le
        have h1 : 0 ≤ lam * B₀ * (L_b + L_q) := by
          have : 0 ≤ L_b + L_q := add_nonneg hLb_nn hLq_nn
          positivity
        have h2 : 0 ≤ (lam + mu) * B₀ * (L_a + L_p) := by
          have : 0 ≤ lam + mu := add_nonneg hlam hp.mu_pos.le
          have : 0 ≤ L_a + L_p := add_nonneg hLa_nn hLp_nn
          positivity
        dsimp [L]
        linarith
      nlinarith
  have ht_icc : t ∈ Set.Icc τ₀ t₁ := ⟨ht_ge, ht_lt_t₁.le⟩
  refine ⟨le_of_forall_pos_le_add fun δ hδ ↦ ?_, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  · let ε := δ / Real.exp ((L + 2) * (t - τ₀))
    have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
    have h := (heps_bound ε hε t ht_icc x).1
    have heq : ε * Real.exp ((L + 2) * (t - τ₀)) = δ :=
      div_mul_cancel₀ δ (Real.exp_pos _).ne'
    linarith
  · let ε := δ / Real.exp ((L + 2) * (t - τ₀))
    have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
    have h := (heps_bound ε hε t ht_icc x).2
    have heq : ε * Real.exp ((L + 2) * (t - τ₀)) = δ :=
      div_mul_cancel₀ δ (Real.exp_pos _).ne'
    linarith

/-! ### Linear Cooperative Non-Local Comparison (for Corollary 2.3) -/

/-- Comparison principle for linear cooperative non-local systems: if $(\phi, \psi)$ satisfies
$\phi_t \le \mathcal{L}\phi + a\,\phi + b\,\psi$,
$\psi_t \le \mathcal{L}\psi + c\,\phi + d\,\psi$ on $[0, T)$ with $b, c \ge 0$ and
$\phi(\cdot, 0), \psi(\cdot, 0) \le 0$, then $\phi(x, t) \le 0$ and $\psi(x, t) \le 0$ for all
$(x, t) \in \overline{\Omega} \times [0, T)$. -/
theorem linear_cooperative_comparison {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {T : WithTop ℝ}
    {ϕ ψ : ℝ → C(closure Ω, ℝ)}
    {a b c d r₁ r₂ : closure Ω → ℝ → ℝ}
    (hϕ_cont : let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
      ContinuousOn ϕ (timeInterval T))
    (hψ_cont : let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
      ContinuousOn ψ (timeInterval T))
    (ha_cont : ∀ t₁ : ℝ, (t₁ : WithTop ℝ) < T → 0 < t₁ →
      ContinuousOn (fun p : closure Ω × ℝ ↦ a p.1 p.2) (Set.univ ×ˢ Set.Icc 0 t₁))
    (hb_cont : ∀ t₁ : ℝ, (t₁ : WithTop ℝ) < T → 0 < t₁ →
      ContinuousOn (fun p : closure Ω × ℝ ↦ b p.1 p.2) (Set.univ ×ˢ Set.Icc 0 t₁))
    (hc_cont : ∀ t₁ : ℝ, (t₁ : WithTop ℝ) < T → 0 < t₁ →
      ContinuousOn (fun p : closure Ω × ℝ ↦ c p.1 p.2) (Set.univ ×ˢ Set.Icc 0 t₁))
    (hd_cont : ∀ t₁ : ℝ, (t₁ : WithTop ℝ) < T → 0 < t₁ →
      ContinuousOn (fun p : closure Ω × ℝ ↦ d p.1 p.2) (Set.univ ×ˢ Set.Icc 0 t₁))
    (hb_nn : ∀ t ∈ timeInterval T, ∀ x : closure Ω, 0 ≤ b x t)
    (hc_nn : ∀ t ∈ timeInterval T, ∀ x : closure Ω, 0 ≤ c x t)
    (hr₁_nn : ∀ t ∈ timeInterval T, ∀ x : closure Ω, 0 ≤ r₁ x t)
    (hr₂_nn : ∀ t ∈ timeInterval T, ∀ x : closure Ω, 0 ≤ r₂ x t)
    (hinit : ∀ x : closure Ω, ϕ 0 x ≤ 0 ∧ ψ 0 x ≤ 0)
    (hode : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      HasDerivWithinAt (fun s ↦ ϕ s x)
        (kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t) x - ϕ t x - r₁ x t +
          a x t * ϕ t x + b x t * ψ t x)
        (timeInterval T) t ∧
      HasDerivWithinAt (fun s ↦ ψ s x)
        (kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t) x - ψ t x - r₂ x t +
          c x t * ϕ t x + d x t * ψ t x)
        (timeInterval T) t) :
    ∀ t ∈ timeInterval T, ∀ x : closure Ω, ϕ t x ≤ 0 ∧ ψ t x ≤ 0 := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  intro t ht x
  obtain ⟨ht_ge, ht_lt⟩ := mem_timeInterval_iff.mp ht
  obtain ⟨t₁_wt, ht_t₁, ht₁_T⟩ := exists_between ht_lt
  have ht₁_ne_top : t₁_wt ≠ ⊤ := ne_top_of_lt ht₁_T
  lift t₁_wt to ℝ using ht₁_ne_top with t₁
  have ht_lt_t₁ : t < t₁ := WithTop.coe_lt_coe.mp ht_t₁
  have ht₁_pos : 0 < t₁ := ht_ge.trans_lt ht_lt_t₁
  have hIcc : Set.Icc 0 t₁ ⊆ timeInterval T := fun s hs ↦
    mem_timeInterval_iff.mpr ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht₁_T⟩
  let K : Set (closure Ω × ℝ) := Set.univ ×ˢ Set.Icc 0 t₁
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty_closure
  have hK_ne : K.Nonempty := ⟨(⟨x₀, hx₀⟩, 0), Set.mem_univ _, Set.left_mem_Icc.mpr ht₁_pos.le⟩
  have hcoeff_cont : ContinuousOn
      (fun p : closure Ω × ℝ ↦ |a p.1 p.2| + |b p.1 p.2| + |c p.1 p.2| + |d p.1 p.2|) K :=
    (((ha_cont t₁ ht₁_T ht₁_pos).norm.add (hb_cont t₁ ht₁_T ht₁_pos).norm).add
      (hc_cont t₁ ht₁_T ht₁_pos).norm).add (hd_cont t₁ ht₁_T ht₁_pos).norm
  obtain ⟨p_max, _, hmax_coeff⟩ := hK_comp.exists_isMaxOn hK_ne hcoeff_cont
  let M_c : ℝ := |a p_max.1 p_max.2| + |b p_max.1 p_max.2| +
    |c p_max.1 p_max.2| + |d p_max.1 p_max.2|
  let L : ℝ := max M_c 0 + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ max M_c 0 := le_max_right _ _
    linarith
  have hϕ_ev : ContinuousOn (fun p : closure Ω × ℝ ↦ ϕ p.2 p.1) K :=
    continuousOn_eval_continuousMap (hϕ_cont.mono hIcc)
  have hψ_ev : ContinuousOn (fun p : closure Ω × ℝ ↦ ψ p.2 p.1) K :=
    continuousOn_eval_continuousMap (hψ_cont.mono hIcc)
  have heps_bound : ∀ ε > 0, ∀ s ∈ Set.Icc 0 t₁, ∀ y : closure Ω,
      0 < -ϕ s y + ε * Real.exp ((L + 2) * s) ∧
      0 < -ψ s y + ε * Real.exp ((L + 2) * s) := by
    intro ε hε
    let u_bar : closure Ω → ℝ → ℝ := fun y s ↦ -ϕ s y + ε * Real.exp ((L + 2) * s)
    let v_bar : closure Ω → ℝ → ℝ := fun y s ↦ -ψ s y + ε * Real.exp ((L + 2) * s)
    have hcont_exp : Continuous (fun p : closure Ω × ℝ ↦ ε * Real.exp ((L + 2) * p.2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
    have hu_cont : ContinuousOn (fun p : closure Ω × ℝ ↦ u_bar p.1 p.2) K :=
      hϕ_ev.neg.add hcont_exp.continuousOn
    have hv_cont : ContinuousOn (fun p : closure Ω × ℝ ↦ v_bar p.1 p.2) K :=
      hψ_ev.neg.add hcont_exp.continuousOn
    have huv_init : ∀ y : closure Ω, 0 < u_bar y 0 ∧ 0 < v_bar y 0 := by
      intro y
      refine ⟨?_, ?_⟩ <;> dsimp [u_bar, v_bar] <;> simp only [mul_zero, Real.exp_zero, mul_one] <;>
        linarith [(hinit y).1, (hinit y).2]
    by_contra hbad_not
    push Not at hbad_not
    have hbad : ∃ y : closure Ω, ∃ s ∈ Set.Icc 0 t₁, u_bar y s ≤ 0 ∨ v_bar y s ≤ 0 := by
      obtain ⟨s, hs, y, hy⟩ := hbad_not
      refine ⟨y, s, hs, ?_⟩
      by_cases h1 : u_bar y s ≤ 0
      · exact Or.inl h1
      · exact Or.inr (hy (lt_of_not_ge h1))
    obtain ⟨t_star, ht_star_rng, hpos_before, hnonneg_at, x_star, hzero⟩ :=
      exists_first_nonpos_time ht₁_pos hu_cont hv_cont huv_init hbad
    have ht_star_icc : t_star ∈ Set.Icc 0 t₁ := by
      rcases ht_star_rng with h1 | h1
      · exact ⟨h1.1.le, h1.2.le⟩
      · rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact Set.right_mem_Icc.mpr ht₁_pos.le
    have h0_lt_tstar : 0 < t_star := by
      rcases ht_star_rng with h1 | h1
      · exact h1.1
      · rw [Set.mem_singleton_iff] at h1
        rw [h1]
        exact ht₁_pos
    let E : ℝ := ε * Real.exp ((L + 2) * t_star)
    have hE_pos : 0 < E := mul_pos hε (Real.exp_pos _)
    have hsub_Ioo : Set.Ioo 0 t_star ⊆ timeInterval T := fun s hs ↦
      hIcc ⟨hs.1.le, hs.2.le.trans ht_star_icc.2⟩
    have hsub_Ioo_self : Set.Ioo 0 t_star ⊆ Set.Ioo 0 t_star := fun _ h ↦ h
    have hd_exp : HasDerivAt (fun s ↦ ε * Real.exp ((L + 2) * s)) ((L + 2) * E) t_star := by
      have h1 : HasDerivAt (fun s ↦ (L + 2) * s) (L + 2) t_star := by
        simpa using (hasDerivAt_id t_star).const_mul (L + 2)
      have h2 : HasDerivAt (fun s ↦ ε * Real.exp ((L + 2) * s))
          (ε * (Real.exp ((L + 2) * t_star) * (L + 2))) t_star :=
        ((Real.hasDerivAt_exp _).comp t_star h1).const_mul ε
      have h3 : ε * (Real.exp ((L + 2) * t_star) * (L + 2)) = (L + 2) * E := by
        dsimp [E]
        ring
      rwa [h3] at h2
    have hcoeff_star : |a x_star t_star| + |b x_star t_star| +
        |c x_star t_star| + |d x_star t_star| ≤ L := by
      have hm := hmax_coeff (a := (x_star, t_star)) ⟨Set.mem_univ _, ht_star_icc⟩
      dsimp [L, M_c] at hm ⊢
      linarith [le_max_left M_c 0]
    rcases hzero with hu_zero | hv_zero
    · have hϕ_eq : ϕ t_star x_star = E := by
        dsimp [u_bar, E] at hu_zero
        linarith
      have hψ_le : ψ t_star x_star ≤ E := by
        have h := (hnonneg_at x_star).2
        dsimp [v_bar, E] at h ⊢
        linarith
      have hd_u : HasDerivWithinAt (u_bar x_star)
          (-(kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t_star) x_star - ϕ t_star x_star -
            r₁ x_star t_star + a x_star t_star * ϕ t_star x_star +
            b x_star t_star * ψ t_star x_star) + (L + 2) * E)
          (Set.Ioo 0 t_star) t_star :=
        ((hode t_star (hIcc ht_star_icc) x_star).1.mono hsub_Ioo).neg.add hd_exp.hasDerivWithinAt
      have hd_nonpos := derivWithin_nonpos_of_left_min h0_lt_tstar hsub_Ioo_self hd_u
        (fun s hs ↦ (hpos_before s ⟨hs.1.le, hs.2⟩ x_star).1.le) hu_zero
      have hdiff_le :
          kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t_star) x_star - ϕ t_star x_star ≤ 0 :=
        kernelOp_sub_le_zero_of_max hΩ hJ hE_pos.le
          (fun y ↦ by
            have h := (hnonneg_at y).1
            dsimp [u_bar, E] at h ⊢
            linarith)
          hϕ_eq
      have hr1_0 : 0 ≤ r₁ x_star t_star := hr₁_nn t_star (hIcc ht_star_icc) x_star
      have ha_bound : a x_star t_star * ϕ t_star x_star ≤ |a x_star t_star| * E := by
        rw [hϕ_eq]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE_pos.le
      have hb_bound : b x_star t_star * ψ t_star x_star ≤ |b x_star t_star| * E := by
        have hb0 := hb_nn t_star (hIcc ht_star_icc) x_star
        calc b x_star t_star * ψ t_star x_star
            ≤ b x_star t_star * E := mul_le_mul_of_nonneg_left hψ_le hb0
          _ ≤ |b x_star t_star| * E := mul_le_mul_of_nonneg_right (le_abs_self _) hE_pos.le
      have hab_le : |a x_star t_star| + |b x_star t_star| ≤ L := by
        linarith [abs_nonneg (c x_star t_star), abs_nonneg (d x_star t_star)]
      nlinarith
    · have hψ_eq : ψ t_star x_star = E := by
        dsimp [v_bar, E] at hv_zero
        linarith
      have hϕ_le : ϕ t_star x_star ≤ E := by
        have h := (hnonneg_at x_star).1
        dsimp [u_bar, E] at h ⊢
        linarith
      have hd_v : HasDerivWithinAt (v_bar x_star)
          (-(kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t_star) x_star - ψ t_star x_star -
            r₂ x_star t_star + c x_star t_star * ϕ t_star x_star +
            d x_star t_star * ψ t_star x_star) + (L + 2) * E)
          (Set.Ioo 0 t_star) t_star :=
        ((hode t_star (hIcc ht_star_icc) x_star).2.mono hsub_Ioo).neg.add hd_exp.hasDerivWithinAt
      have hd_nonpos := derivWithin_nonpos_of_left_min h0_lt_tstar hsub_Ioo_self hd_v
        (fun s hs ↦ (hpos_before s ⟨hs.1.le, hs.2⟩ x_star).2.le) hv_zero
      have hdiff_le :
          kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t_star) x_star - ψ t_star x_star ≤ 0 :=
        kernelOp_sub_le_zero_of_max hΩ hJ hE_pos.le
          (fun y ↦ by
            have h := (hnonneg_at y).2
            dsimp [v_bar, E] at h ⊢
            linarith)
          hψ_eq
      have hr2_0 : 0 ≤ r₂ x_star t_star := hr₂_nn t_star (hIcc ht_star_icc) x_star
      have hc_bound : c x_star t_star * ϕ t_star x_star ≤ |c x_star t_star| * E := by
        have hc0 := hc_nn t_star (hIcc ht_star_icc) x_star
        calc c x_star t_star * ϕ t_star x_star
            ≤ c x_star t_star * E := mul_le_mul_of_nonneg_left hϕ_le hc0
          _ ≤ |c x_star t_star| * E := mul_le_mul_of_nonneg_right (le_abs_self _) hE_pos.le
      have hd_bound : d x_star t_star * ψ t_star x_star ≤ |d x_star t_star| * E := by
        rw [hψ_eq]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE_pos.le
      have hcd_le : |c x_star t_star| + |d x_star t_star| ≤ L := by
        linarith [abs_nonneg (a x_star t_star), abs_nonneg (b x_star t_star)]
      nlinarith
  have ht_icc : t ∈ Set.Icc 0 t₁ := ⟨ht_ge, ht_lt_t₁.le⟩
  refine ⟨le_of_forall_pos_le_add fun δ hδ ↦ ?_, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  · let ε := δ / Real.exp ((L + 2) * t)
    have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
    have h := (heps_bound ε hε t ht_icc x).1
    have heq : ε * Real.exp ((L + 2) * t) = δ := div_mul_cancel₀ δ (Real.exp_pos _).ne'
    linarith
  · let ε := δ / Real.exp ((L + 2) * t)
    have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
    have h := (heps_bound ε hε t ht_icc x).2
    have heq : ε * Real.exp ((L + 2) * t) = δ := div_mul_cancel₀ δ (Real.exp_pos _).ne'
    linarith

end Papers.arxiv_2512_13291

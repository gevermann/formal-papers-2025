module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.IterativeSchemes

/-!
# Preliminary Common Fixed-Point, Iterative Existence, and Witness Results

Azam–Shakeel common fixed-point theorem (`IsAzamShakeelContractive.existsUnique_commonFixedPt`,
`IsAzamShakeelContractive.exists_commonFixedPt`) with a concrete non-commuting witness on
$\mathbb{R}$, existence of two-map, three-map, and alternating three-map modified Mann and
modified Ishikawa trajectories, and Rhoades's rational weak-contraction witness on $[0, \infty)$
supporting `D_Ratna_Babu.tex` (`arXiv:2510.16268v1`).

## Main declarations

- **Azam–Shakeel common fixed-point theorem and witness**:
  `IsAzamShakeelContractive.existsUnique_commonFixedPt`,
  `IsAzamShakeelContractive.exists_commonFixedPt`,
  `exists_nontrivial_isAzamShakeelContractive_commonFixedPt`.
- **Iterative sequence existence**: `exists_isModifiedMann2`, `exists_isModifiedIshikawa2`,
  `exists_isModifiedMann3`, `exists_isModifiedIshikawa3`, `exists_isAltModifiedMann3`,
  `exists_isAltModifiedIshikawa3`.
- **Rational weak contraction witness (Example 1.3)**: `example13Map`, `example13Map_def`,
  `coe_example13Map`, `example13Map_eq_rhoadesRationalMap`, `dist_example13Map_le`,
  `isWeaklyContractive_example13Map`, `not_isContractionMap_example13Map`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Set
open scoped Topology NNReal

section AzamShakeelFixedPoint

variable {X : Type*}

private lemma exists_subseq_dist_tendsto_ge [PseudoMetricSpace X] {u : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0))
    (hcauchy : ¬ CauchySeq u) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k ≤ m k) ∧ (∀ k, k ≤ n k) ∧
      (∀ k, ε ≤ dist (u (m k)) (u (n k))) ∧
      Tendsto (fun k ↦ dist (u (m k)) (u (n k))) atTop (𝓝 ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (u j) (u (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hex : ∀ k : ℕ, ∃ a p : ℕ, k ≤ a ∧ k ≤ a + p + 1 ∧
      ε ≤ dist (u a) (u (a + p + 1)) ∧ dist (u a) (u (a + p)) < ε := fun k ↦ by
    obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := hbad (k + N₀)
    have hne : a₀ ≠ b₀ := by
      rintro rfl
      rw [dist_self] at hab
      linarith
    let a := min a₀ b₀
    let b := max a₀ b₀
    have ha_ge : k + N₀ ≤ a := le_min ha₀ hb₀
    have ha_lt_b : a < b := min_lt_max.mpr hne
    have hdist_ab : ε ≤ dist (u a) (u b) := by
      rcases le_total a₀ b₀ with hle | hle
      · simpa only [a, b, min_eq_left hle, max_eq_right hle] using hab
      · simpa only [a, b, min_eq_right hle, max_eq_left hle, dist_comm] using hab
    have hex_d : ∃ d : ℕ, ε ≤ dist (u a) (u (a + d)) :=
      ⟨b - a, by rw [Nat.add_sub_of_le ha_lt_b.le]; exact hdist_ab⟩
    let d := Nat.find hex_d
    have hd_spec : ε ≤ dist (u a) (u (a + d)) := Nat.find_spec hex_d
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
      rw [hd0, Nat.add_zero, dist_self] at hd_spec
      linarith
    have hd_gt1 : 1 < d := by
      by_contra hle1
      have hd1 : d = 1 := by omega
      rw [hd1] at hd_spec
      linarith [hstep_lt a (le_trans (Nat.le_add_left N₀ k) ha_ge)]
    refine ⟨a, d - 1, by omega, by omega, ?_, ?_⟩
    · rwa [show a + (d - 1) + 1 = a + d by omega]
    · exact not_le.mp (Nat.find_min hex_d (by omega : d - 1 < d))
  choose a p ha_ge hap_ge hge_eps hlt_prev using hex
  let n : ℕ → ℕ := fun k ↦ a k + p k + 1
  have hprev_top : Tendsto (fun k ↦ a k + p k) atTop atTop :=
    tendsto_atTop_mono (f := id) (g := fun k ↦ a k + p k)
      (fun k ↦ by dsimp; have := ha_ge k; omega) tendsto_id
  have htend : Tendsto (fun k ↦ dist (u (a k)) (u (n k))) atTop (𝓝 ε) := by
    have hup : Tendsto (fun k ↦ ε + dist (u (a k + p k)) (u (a k + p k + 1))) atTop (𝓝 ε) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := ε)).add (hstep.comp hprev_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge_eps fun k ↦ ?_
    exact le_trans (dist_triangle _ _ _) (add_le_add_left (le_of_lt (hlt_prev k)) _)
  exact ⟨ε, hε, a, n, ha_ge, hap_ge, hge_eps, htend⟩

private lemma tendsto_comp_ge {α : Type*} {l : Filter α} {f : ℕ → α}
    (hf : Tendsto f atTop l) {g : ℕ → ℕ} (hg : ∀ n, n ≤ g n) :
    Tendsto (fun n ↦ f (g n)) atTop l :=
  hf.comp (tendsto_atTop_mono (f := id) hg tendsto_id)

namespace IsAzamShakeelContractive

/-- **Theorem 1.7 (Azam–Shakeel Common Fixed-Point Theorem)** (uniqueness form): on a nonempty
metric space, if $T, f, g$ satisfy the Azam–Shakeel contractive condition, $(f, g)$ and $(f, T)$
are weakly compatible, $T(X) \cup g(X) \subseteq f(X)$, and $f(X)$ is complete, then $T, f, g$
admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt [MetricSpace X] [Nonempty X] {T f g : X → X}
    (h : IsAzamShakeelContractive T f g) (hfg : Function.WeaklyCompatible f g)
    (hfT : Function.WeaklyCompatible f T) (hrange : range T ∪ range g ⊆ range f)
    (hcomp : IsComplete (range f)) :
    ∃! z : X, T z = z ∧ f z = z ∧ g z = z := by
  classical
  obtain ⟨ψ, hψ, hdist⟩ := isAzamShakeelContractive_iff.mp h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hliftG : ∀ u : X, ∃ v : X, f v = g u := fun u ↦ hrange (Or.inr ⟨u, rfl⟩)
  have hliftT : ∀ u : X, ∃ v : X, f v = T u := fun u ↦ hrange (Or.inl ⟨u, rfl⟩)
  choose liftG hliftG_eq using hliftG
  choose liftT hliftT_eq using hliftT
  let x : ℕ → X := Nat.rec x₀ fun k prev ↦ if Even k then liftG prev else liftT prev
  have hx_even : ∀ n : ℕ, f (x (2 * n + 1)) = g (x (2 * n)) := fun n ↦ by
    change f (if Even (2 * n) then liftG (x (2 * n)) else liftT (x (2 * n))) = g (x (2 * n))
    simp only [even_two_mul, ↓reduceIte]
    exact hliftG_eq (x (2 * n))
  have hx_odd : ∀ n : ℕ, f (x (2 * n + 2)) = T (x (2 * n + 1)) := fun n ↦ by
    change f (if Even (2 * n + 1) then liftG (x (2 * n + 1)) else liftT (x (2 * n + 1))) =
      T (x (2 * n + 1))
    simp only [Nat.not_even_iff_odd.mpr ⟨n, rfl⟩, ↓reduceIte]
    exact hliftT_eq (x (2 * n + 1))
  let z : ℕ → X := fun n ↦ f (x n)
  have hz_step_sub : ∀ k : ℕ,
      dist (z (k + 1)) (z (k + 2)) ≤ dist (z k) (z (k + 1)) - ψ (dist (z k) (z (k + 1))) := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]
      calc dist (z (2 * m + 1)) (z (2 * m + 2))
          = dist (g (x (2 * m))) (T (x (2 * m + 1))) := by simp only [z, hx_even, hx_odd]
        _ ≤ dist (f (x (2 * m))) (f (x (2 * m + 1))) -
              ψ (dist (f (x (2 * m))) (f (x (2 * m + 1)))) := hdist _ _
        _ = dist (z (2 * m)) (z (2 * m + 1)) - ψ (dist (z (2 * m)) (z (2 * m + 1))) := rfl
    · calc dist (z (2 * m + 1 + 1)) (z (2 * m + 1 + 2))
          = dist (T (x (2 * m + 1))) (g (x (2 * m + 2))) := by
              rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
                show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
              simp only [z, hx_odd]
              rw [hx_even (m + 1), show 2 * (m + 1) = 2 * m + 2 by omega]
        _ = dist (g (x (2 * m + 2))) (T (x (2 * m + 1))) := dist_comm _ _
        _ ≤ dist (f (x (2 * m + 2))) (f (x (2 * m + 1))) -
              ψ (dist (f (x (2 * m + 2))) (f (x (2 * m + 1)))) := hdist _ _
        _ = dist (z (2 * m + 1)) (z (2 * m + 2)) - ψ (dist (z (2 * m + 1)) (z (2 * m + 2))) := by
              simp only [z, dist_comm]
  have hz_step : Tendsto (fun k ↦ dist (z k) (z (k + 1))) atTop (𝓝 0) :=
    (hψ.antitone_and_tendsto_zero_of_le_sub (fun _ ↦ dist_nonneg) hz_step_sub).2
  have hz_cauchy : CauchySeq z := by
    let u : ℕ → X := fun n ↦ z (2 * n)
    have hu_step : Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ dist (z (2 * n)) (z (2 * n + 1))) atTop (𝓝 0) :=
        tendsto_comp_ge hz_step (g := fun n ↦ 2 * n) (fun n ↦ by omega)
      have h2 : Tendsto (fun n ↦ dist (z (2 * n + 1)) (z (2 * n + 2))) atTop (𝓝 0) :=
        tendsto_comp_ge hz_step (g := fun n ↦ 2 * n + 1) (fun n ↦ by omega)
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_triangle (z (2 * n)) (z (2 * n + 1)) (z (2 * n + 2))) ?_
      simpa only [Function.comp_apply, add_zero] using h1.add h2
    have hu_cauchy : CauchySeq u := by
      by_contra hnot
      obtain ⟨ε, hε, m, n, hm_ge, hn_ge, _, htend_u⟩ :=
        exists_subseq_dist_tendsto_ge hu_step hnot
      have hm_step : Tendsto (fun k ↦ dist (z (2 * m k)) (z (2 * m k + 1))) atTop (𝓝 0) :=
        tendsto_comp_ge hz_step (g := fun k ↦ 2 * m k) (fun k ↦ by have := hm_ge k; omega)
      have hn_step1 : Tendsto (fun k ↦ dist (z (2 * n k)) (z (2 * n k + 1))) atTop (𝓝 0) :=
        tendsto_comp_ge hz_step (g := fun k ↦ 2 * n k) (fun k ↦ by have := hn_ge k; omega)
      have hn_step2 :
          Tendsto (fun k ↦ dist (z (2 * n k + 1)) (z (2 * n k + 2))) atTop (𝓝 0) :=
        tendsto_comp_ge hz_step (g := fun k ↦ 2 * n k + 1) (fun k ↦ by have := hn_ge k; omega)
      let v : ℕ → ℝ := fun k ↦ dist (z (2 * m k)) (z (2 * n k + 1))
      have hv_tend : Tendsto v atTop (𝓝 ε) := by
        have hlow : Tendsto (fun k ↦ dist (u (m k)) (u (n k)) -
            dist (z (2 * n k)) (z (2 * n k + 1))) atTop (𝓝 ε) := by
          simpa only [Function.comp_apply, sub_zero] using htend_u.sub hn_step1
        have hup : Tendsto (fun k ↦ dist (u (m k)) (u (n k)) +
            dist (z (2 * n k)) (z (2 * n k + 1))) atTop (𝓝 ε) := by
          simpa only [Function.comp_apply, add_zero] using htend_u.add hn_step1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
        · have htri := dist_triangle (z (2 * m k)) (z (2 * n k + 1)) (z (2 * n k))
          rw [dist_comm (z (2 * n k + 1)) (z (2 * n k))] at htri
          linarith
        · exact dist_triangle (z (2 * m k)) (z (2 * n k)) (z (2 * n k + 1))
      have hlhs_tend :
          Tendsto (fun k ↦ dist (z (2 * m k + 1)) (z (2 * n k + 2))) atTop (𝓝 ε) := by
        have hlow : Tendsto (fun k ↦ v k - dist (z (2 * m k)) (z (2 * m k + 1)) -
            dist (z (2 * n k + 1)) (z (2 * n k + 2))) atTop (𝓝 ε) := by
          simpa only [Function.comp_apply, sub_zero] using (hv_tend.sub hm_step).sub hn_step2
        have hup : Tendsto (fun k ↦ v k + dist (z (2 * m k)) (z (2 * m k + 1)) +
            dist (z (2 * n k + 1)) (z (2 * n k + 2))) atTop (𝓝 ε) := by
          simpa only [Function.comp_apply, add_zero] using (hv_tend.add hm_step).add hn_step2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
        · have h1 := dist_triangle (z (2 * m k)) (z (2 * m k + 1)) (z (2 * n k + 2))
          have h2 := dist_triangle (z (2 * m k)) (z (2 * n k + 2)) (z (2 * n k + 1))
          rw [dist_comm (z (2 * n k + 2)) (z (2 * n k + 1))] at h2
          linarith
        · have h1 := dist_triangle (z (2 * m k + 1)) (z (2 * m k)) (z (2 * n k + 2))
          have h2 := dist_triangle (z (2 * m k)) (z (2 * n k + 1)) (z (2 * n k + 2))
          rw [dist_comm (z (2 * m k + 1)) (z (2 * m k))] at h1
          linarith
      have hψ_tend : Tendsto (fun k ↦ ψ (v k)) atTop (𝓝 (ψ ε)) :=
        (hψ.continuousOn ε hε.le).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
            (Eventually.of_forall fun _ ↦ dist_nonneg))
      have hle_lim : ε ≤ ε - ψ ε := by
        refine le_of_tendsto_of_tendsto' hlhs_tend (hv_tend.sub hψ_tend) fun k ↦ ?_
        calc dist (z (2 * m k + 1)) (z (2 * n k + 2))
            = dist (g (x (2 * m k))) (T (x (2 * n k + 1))) := by
                simp only [z, hx_even, hx_odd]
          _ ≤ v k - ψ (v k) := hdist (x (2 * m k)) (x (2 * n k + 1))
      linarith [hψ.map_pos hε]
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hu_cauchy (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hz_step (ε / 3) (by positivity)
    refine ⟨max (2 * N₁) (N₂ + 1), fun a ha b hb ↦ ?_⟩
    have half_ge : ∀ j, max (2 * N₁) (N₂ + 1) ≤ j → N₁ ≤ j / 2 := fun j hj ↦ by omega
    have div_ge : ∀ j, max (2 * N₁) (N₂ + 1) ≤ j → N₂ ≤ 2 * (j / 2) := fun j hj ↦ by omega
    have hclose : ∀ j, max (2 * N₁) (N₂ + 1) ≤ j → dist (z j) (u (j / 2)) < ε / 3 :=
      fun j hj ↦ by
        rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hjeq : 2 * (j / 2) = j := by omega
          simp only [u, hjeq, dist_self]
          positivity
        · have hjeq : j = 2 * (j / 2) + 1 := by omega
          have hstep_j := hN₂ (2 * (j / 2)) (div_ge j hj)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hstep_j
          rw [dist_comm] at hstep_j
          simpa only [u, ← hjeq] using hstep_j
    have h1 := hclose a ha
    have h2 := hN₁ (a / 2) (half_ge a ha) (b / 2) (half_ge b hb)
    have h3 := hclose b hb
    rw [dist_comm (z b) (u (b / 2))] at h3
    calc dist (z a) (z b)
        ≤ dist (z a) (u (a / 2)) + dist (u (a / 2)) (z b) := dist_triangle _ _ _
      _ ≤ dist (z a) (u (a / 2)) + (dist (u (a / 2)) (u (b / 2)) + dist (u (b / 2)) (z b)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε := by linarith
  obtain ⟨w, hw_mem, hw_tend⟩ :=
    cauchySeq_tendsto_of_isComplete hcomp (fun n ↦ ⟨x n, rfl⟩) hz_cauchy
  obtain ⟨u, hu⟩ := hw_mem
  have hzeven_tend : Tendsto (fun n ↦ z (2 * n)) atTop (𝓝 w) :=
    tendsto_comp_ge hw_tend (g := fun n ↦ 2 * n) (fun n ↦ by omega)
  have hzodd_tend : Tendsto (fun n ↦ z (2 * n + 1)) atTop (𝓝 w) :=
    tendsto_comp_ge hw_tend (g := fun n ↦ 2 * n + 1) (fun n ↦ by omega)
  have hzeven2_tend : Tendsto (fun n ↦ z (2 * n + 2)) atTop (𝓝 w) :=
    tendsto_comp_ge hw_tend (g := fun n ↦ 2 * n + 2) (fun n ↦ by omega)
  have hTu_tend : Tendsto (fun n ↦ z (2 * n + 1)) atTop (𝓝 (T u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hzeven_tend)
    calc dist (z (2 * n + 1)) (T u)
        = dist (g (x (2 * n))) (T u) := by simp only [z, hx_even]
      _ ≤ dist (f (x (2 * n))) (f u) - ψ (dist (f (x (2 * n))) (f u)) := hdist _ _
      _ ≤ dist (f (x (2 * n))) (f u) := sub_le_self _ (hψ.map_nonneg dist_nonneg)
      _ = dist (z (2 * n)) w := by rw [hu]
  have hTu : T u = w := tendsto_nhds_unique hTu_tend hzodd_tend
  have hgu_tend : Tendsto (fun n ↦ z (2 * n + 2)) atTop (𝓝 (g u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hzodd_tend)
    calc dist (z (2 * n + 2)) (g u)
        = dist (g u) (T (x (2 * n + 1))) := by rw [dist_comm]; simp only [z, hx_odd]
      _ ≤ dist (f u) (f (x (2 * n + 1))) - ψ (dist (f u) (f (x (2 * n + 1)))) := hdist _ _
      _ ≤ dist (f u) (f (x (2 * n + 1))) := sub_le_self _ (hψ.map_nonneg dist_nonneg)
      _ = dist (z (2 * n + 1)) w := by rw [hu, dist_comm]
  have hgu : g u = w := tendsto_nhds_unique hgu_tend hzeven2_tend
  have hfw_eq_gw : f w = g w := by
    simpa only [hu, hgu] using hfg.commute_of_eq (hu.trans hgu.symm)
  have hfw_eq_Tw : f w = T w := by
    simpa only [hu, hTu] using hfT.commute_of_eq (hu.trans hTu.symm)
  have hle_w : dist (f w) w ≤ dist (f w) w - ψ (dist (f w) w) := by
    calc dist (f w) w
        = dist (g w) (T u) := by rw [hfw_eq_gw, hTu]
      _ ≤ dist (f w) (f u) - ψ (dist (f w) (f u)) := hdist w u
      _ = dist (f w) w - ψ (dist (f w) w) := by rw [hu]
  have hfw_dist : dist (f w) w = 0 :=
    (hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg))
  have hfw : f w = w := dist_eq_zero.mp hfw_dist
  have hTw : T w = w := hfw_eq_Tw.symm.trans hfw
  have hgw : g w = w := hfw_eq_gw.symm.trans hfw
  exact ⟨w, ⟨hTw, hfw, hgw⟩, fun p hp ↦ h.eq_of_commonFixedPt hp ⟨hTw, hfw, hgw⟩⟩

/-- **Theorem 1.7 (Azam–Shakeel Common Fixed-Point Theorem)** (existence form): under the
hypotheses of `IsAzamShakeelContractive.existsUnique_commonFixedPt`, $T, f, g$ admit a common fixed
point. -/
theorem exists_commonFixedPt [MetricSpace X] [Nonempty X] {T f g : X → X}
    (h : IsAzamShakeelContractive T f g) (hfg : Function.WeaklyCompatible f g)
    (hfT : Function.WeaklyCompatible f T) (hrange : range T ∪ range g ⊆ range f)
    (hcomp : IsComplete (range f)) :
    ∃ z : X, T z = z ∧ f z = z ∧ g z = z :=
  let ⟨z, hz, _⟩ := h.existsUnique_commonFixedPt hfg hfT hrange hcomp
  ⟨z, hz⟩

end IsAzamShakeelContractive

/-- Joint non-degenerate witness on $\mathbb{R}$ for the Azam–Shakeel common fixed-point theorem
using `absDivDoubleMap` (for $T$ and $g$) and `doubleAbsMap` (for $f$). -/
theorem exists_nontrivial_isAzamShakeelContractive_commonFixedPt :
    doubleAbsMap ≠ id ∧
      ¬ Function.Commute doubleAbsMap absDivDoubleMap ∧
      IsAzamShakeelContractive absDivDoubleMap doubleAbsMap absDivDoubleMap ∧
      Function.WeaklyCompatible doubleAbsMap absDivDoubleMap ∧
      range absDivDoubleMap ∪ range absDivDoubleMap ⊆ range doubleAbsMap ∧
      IsComplete (range doubleAbsMap) ∧
      ∃! z : ℝ, absDivDoubleMap z = z ∧ doubleAbsMap z = z ∧ absDivDoubleMap z = z := by
  have hf_ne : doubleAbsMap ≠ id := fun h ↦ by
    have h1 := congr_fun h 1
    norm_num at h1
  have hnc : ¬ Function.Commute doubleAbsMap absDivDoubleMap := fun h ↦
    not_commute_absDivDoubleMap_doubleAbsMap h.symm
  have hazam : IsAzamShakeelContractive absDivDoubleMap doubleAbsMap absDivDoubleMap :=
    isAzamShakeelContractive_iff.mpr
      (isWeaklyContractiveWrt_iff.mp isWeaklyContractiveWrt_absDivDoubleMap_doubleAbsMap)
  have hcompat : Function.WeaklyCompatible doubleAbsMap absDivDoubleMap :=
    weaklyCompatible_absDivDoubleMap_doubleAbsMap.symm
  have hrange : range absDivDoubleMap ∪ range absDivDoubleMap ⊆ range doubleAbsMap :=
    union_subset range_absDivDoubleMap_subset range_absDivDoubleMap_subset
  have hcomp : IsComplete (range doubleAbsMap) := by
    rw [range_doubleAbsMap]
    exact isClosed_Ici.isComplete
  exact ⟨hf_ne, hnc, hazam, hcompat, hrange, hcomp,
    hazam.existsUnique_commonFixedPt hcompat hcompat hrange hcomp⟩

end AzamShakeelFixedPoint

section IterativeExistence

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private lemma convex_combo_mem_range {h : X → X} (hh : Convex ℝ (range h))
    {a b : X} (ha : a ∈ range h) (hb : b ∈ range h) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ x : X, h x = (1 - t) • a + t • b :=
  hh ha hb (sub_nonneg.mpr ht1) ht0 (by ring)

/-- Existence of a two-map modified Mann sequence starting at $x_0$ when $T(X) \subseteq f(X)$
and $f(X)$ is convex. -/
theorem exists_isModifiedMann2 {T f : X → X} {α : ℕ → ℝ}
    (hTf : range T ⊆ range f) (hfconv : Convex ℝ (range f))
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (x₀ : X) :
    ∃ x y : ℕ → X, x 0 = x₀ ∧ IsModifiedMann2 T f α x y := by
  classical
  have hstep : ∀ (n : ℕ) (u : X), ∃ u' : X, f u' = (1 - α n) • f u + α n • T u := fun n u ↦
    convex_combo_mem_range hfconv ⟨u, rfl⟩ (hTf ⟨u, rfl⟩) (hα n).1 (hα n).2
  choose next hnext using hstep
  let x : ℕ → X := Nat.rec x₀ fun n prev ↦ next n prev
  let y : ℕ → X := fun n ↦ f (x (n + 1))
  exact ⟨x, y, rfl, isModifiedMann2_iff.mpr fun n ↦ ⟨rfl, hnext n (x n)⟩⟩

/-- Existence of a two-map modified Ishikawa sequence starting at $x_0$ when $T(X) \subseteq f(X)$
and $f(X)$ is convex. -/
theorem exists_isModifiedIshikawa2 {T f : X → X} {α β : ℕ → ℝ}
    (hTf : range T ⊆ range f) (hfconv : Convex ℝ (range f))
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x₀ : X) :
    ∃ x y z v : ℕ → X, x 0 = x₀ ∧ IsModifiedIshikawa2 T f α β x y z v := by
  classical
  have hstepV : ∀ (n : ℕ) (u : X), ∃ w : X, f w = (1 - β n) • f u + β n • T u := fun n u ↦
    convex_combo_mem_range hfconv ⟨u, rfl⟩ (hTf ⟨u, rfl⟩) (hβ n).1 (hβ n).2
  choose pickV hpickV using hstepV
  have hstepX : ∀ (n : ℕ) (u w : X), ∃ u' : X, f u' = (1 - α n) • f u + α n • T w :=
    fun n u w ↦ convex_combo_mem_range hfconv ⟨u, rfl⟩ (hTf ⟨w, rfl⟩) (hα n).1 (hα n).2
  choose pickX hpickX using hstepX
  let x : ℕ → X := Nat.rec x₀ fun n prev ↦ pickX n prev (pickV n prev)
  let v : ℕ → X := fun n ↦ pickV n (x n)
  let y : ℕ → X := fun n ↦ f (v n)
  let z : ℕ → X := fun n ↦ f (x (n + 1))
  exact ⟨x, y, z, v, rfl,
    isModifiedIshikawa2_iff.mpr fun n ↦ ⟨rfl, hpickV n (x n), rfl, hpickX n (x n) (v n)⟩⟩

/-- Existence of a three-map modified Mann sequence starting at $x_0$ when
$T(X) \subseteq f(X) \cap g(X)$ and $f(X), g(X)$ are convex. -/
theorem exists_isModifiedMann3 {T f g : X → X} {α : ℕ → ℝ}
    (hTf : range T ⊆ range f) (hTg : range T ⊆ range g)
    (hfconv : Convex ℝ (range f)) (hgconv : Convex ℝ (range g))
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (x₀ : X) :
    ∃ x y : ℕ → X, x 0 = x₀ ∧ IsModifiedMann3 T f g α x y := by
  classical
  have hstepF : ∀ (k : ℕ) (u : X), ∃ u' : X, f u' = (1 - α k) • f u + α k • T u := fun k u ↦
    convex_combo_mem_range hfconv ⟨u, rfl⟩ (hTf ⟨u, rfl⟩) (hα k).1 (hα k).2
  have hstepG : ∀ (k : ℕ) (u : X), ∃ u' : X, g u' = (1 - α k) • g u + α k • T u := fun k u ↦
    convex_combo_mem_range hgconv ⟨u, rfl⟩ (hTg ⟨u, rfl⟩) (hα k).1 (hα k).2
  choose nextF hnextF using hstepF
  choose nextG hnextG using hstepG
  let x : ℕ → X := Nat.rec x₀ fun k prev ↦ if Even k then nextF k prev else nextG k prev
  let y : ℕ → X := fun k ↦ if Even k then f (x (k + 1)) else g (x (k + 1))
  refine ⟨x, y, rfl, isModifiedMann3_iff.mpr fun n ↦ ?_⟩
  have he : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have hye : y (2 * n) = f (x (2 * n + 1)) := by simp only [y, he, ↓reduceIte]
  have hyo : y (2 * n + 1) = g (x (2 * n + 2)) := by simp only [y, ho, ↓reduceIte]
  have hxe : x (2 * n + 1) = nextF (2 * n) (x (2 * n)) := by
    change (if Even (2 * n) then nextF (2 * n) (x (2 * n)) else nextG (2 * n) (x (2 * n))) = _
    simp only [he, ↓reduceIte]
  have hxo : x (2 * n + 2) = nextG (2 * n + 1) (x (2 * n + 1)) := by
    change (if Even (2 * n + 1) then nextF (2 * n + 1) (x (2 * n + 1))
      else nextG (2 * n + 1) (x (2 * n + 1))) = _
    simp only [ho, ↓reduceIte]
  exact ⟨hye, hye.trans (hxe ▸ hnextF (2 * n) (x (2 * n))),
    hyo, hyo.trans (hxo ▸ hnextG (2 * n + 1) (x (2 * n + 1)))⟩

/-- Existence of a three-map modified Ishikawa sequence starting at $x_0$ when
$T(X) \subseteq f(X) \cap g(X)$ and $f(X), g(X)$ are convex. -/
theorem exists_isModifiedIshikawa3 {T f g : X → X} {α β : ℕ → ℝ}
    (hTf : range T ⊆ range f) (hTg : range T ⊆ range g)
    (hfconv : Convex ℝ (range f)) (hgconv : Convex ℝ (range g))
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x₀ : X) :
    ∃ x y z v : ℕ → X, x 0 = x₀ ∧ IsModifiedIshikawa3 T f g α β x y z v := by
  classical
  have hVF : ∀ (k : ℕ) (u : X), ∃ w : X, f w = (1 - β k) • f u + β k • T u := fun k u ↦
    convex_combo_mem_range hfconv ⟨u, rfl⟩ (hTf ⟨u, rfl⟩) (hβ k).1 (hβ k).2
  have hVG : ∀ (k : ℕ) (u : X), ∃ w : X, g w = (1 - β k) • g u + β k • T u := fun k u ↦
    convex_combo_mem_range hgconv ⟨u, rfl⟩ (hTg ⟨u, rfl⟩) (hβ k).1 (hβ k).2
  choose pickVF hpickVF using hVF
  choose pickVG hpickVG using hVG
  have hXF : ∀ (k : ℕ) (u w : X), ∃ u' : X, f u' = (1 - α k) • f u + α k • T w := fun k u w ↦
    convex_combo_mem_range hfconv ⟨u, rfl⟩ (hTf ⟨w, rfl⟩) (hα k).1 (hα k).2
  have hXG : ∀ (k : ℕ) (u w : X), ∃ u' : X, g u' = (1 - α k) • g u + α k • T w := fun k u w ↦
    convex_combo_mem_range hgconv ⟨u, rfl⟩ (hTg ⟨w, rfl⟩) (hα k).1 (hα k).2
  choose pickXF hpickXF using hXF
  choose pickXG hpickXG using hXG
  let vFn : ℕ → X → X := fun k u ↦ if Even k then pickVF k u else pickVG k u
  let x : ℕ → X := Nat.rec x₀ fun k prev ↦
    if Even k then pickXF k prev (vFn k prev) else pickXG k prev (vFn k prev)
  let v : ℕ → X := fun k ↦ vFn k (x k)
  let y : ℕ → X := fun k ↦ if Even k then f (v k) else g (v k)
  let z : ℕ → X := fun k ↦ if Even k then f (x (k + 1)) else g (x (k + 1))
  refine ⟨x, y, z, v, rfl, isModifiedIshikawa3_iff.mpr fun n ↦ ?_⟩
  have he : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have hye : y (2 * n) = f (v (2 * n)) := by simp only [y, he, ↓reduceIte]
  have hze : z (2 * n) = f (x (2 * n + 1)) := by simp only [z, he, ↓reduceIte]
  have hyo : y (2 * n + 1) = g (v (2 * n + 1)) := by simp only [y, ho, ↓reduceIte]
  have hzo : z (2 * n + 1) = g (x (2 * n + 2)) := by simp only [z, ho, ↓reduceIte]
  have hve : v (2 * n) = pickVF (2 * n) (x (2 * n)) := by simp only [v, vFn, he, ↓reduceIte]
  have hvo : v (2 * n + 1) = pickVG (2 * n + 1) (x (2 * n + 1)) := by
    simp only [v, vFn, ho, ↓reduceIte]
  have hxe : x (2 * n + 1) = pickXF (2 * n) (x (2 * n)) (v (2 * n)) := by
    change (if Even (2 * n) then pickXF (2 * n) (x (2 * n)) (vFn (2 * n) (x (2 * n)))
      else pickXG (2 * n) (x (2 * n)) (vFn (2 * n) (x (2 * n)))) = _
    simp only [he, ↓reduceIte]
    rfl
  have hxo : x (2 * n + 2) = pickXG (2 * n + 1) (x (2 * n + 1)) (v (2 * n + 1)) := by
    change (if Even (2 * n + 1)
      then pickXF (2 * n + 1) (x (2 * n + 1)) (vFn (2 * n + 1) (x (2 * n + 1)))
      else pickXG (2 * n + 1) (x (2 * n + 1)) (vFn (2 * n + 1) (x (2 * n + 1)))) = _
    simp only [ho, ↓reduceIte]
    rfl
  exact ⟨hye, hye.trans (hve ▸ hpickVF (2 * n) (x (2 * n))),
    hze, hze.trans (hxe ▸ hpickXF (2 * n) (x (2 * n)) (v (2 * n))),
    hyo, hyo.trans (hvo ▸ hpickVG (2 * n + 1) (x (2 * n + 1))),
    hzo, hzo.trans (hxo ▸ hpickXG (2 * n + 1) (x (2 * n + 1)) (v (2 * n + 1)))⟩

/-- Existence of a repaired alternating three-map modified Mann sequence starting at $x_0$ when
$T(X) \subseteq g(X) \subseteq f(X)$ and $g(X)$ is convex. -/
theorem exists_isAltModifiedMann3 {T f g : X → X} {α : ℕ → ℝ}
    (hTg : range T ⊆ range g) (hgf : range g ⊆ range f) (hgconv : Convex ℝ (range g))
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (x₀ : X) :
    ∃ x y : ℕ → X, x 0 = x₀ ∧ IsAltModifiedMann3 T f g α x y := by
  classical
  have stepEven : ∀ n : ℕ, ∀ u : X,
      ∃ u' : X, f u' = (1 - α (2 * n)) • g u + α (2 * n) • T u ∧ f u' ∈ range g := by
    intro n u
    have hmem : (1 - α (2 * n)) • g u + α (2 * n) • T u ∈ range g :=
      hgconv ⟨u, rfl⟩ (hTg ⟨u, rfl⟩) (sub_nonneg.mpr (hα (2 * n)).2) (hα (2 * n)).1 (by ring)
    obtain ⟨u', hu'⟩ := hgf hmem
    exact ⟨u', hu', hu'.symm ▸ hmem⟩
  have stepOdd : ∀ n : ℕ, ∀ u' : X, f u' ∈ range g →
      ∃ u'' : X, g u'' = (1 - α (2 * n + 1)) • f u' + α (2 * n + 1) • T u' := fun n u' hu' ↦
    convex_combo_mem_range hgconv hu' (hTg ⟨u', rfl⟩) (hα (2 * n + 1)).1 (hα (2 * n + 1)).2
  let State := { p : X × X // f p.2 ∈ range g }
  let step : ℕ → State → State := fun n s ↦
    let hu'' := stepOdd n s.1.2 s.2
    let hu1 := stepEven (n + 1) hu''.choose
    ⟨(hu''.choose, hu1.choose), hu1.choose_spec.2⟩
  let s0 : State :=
    let h0 := stepEven 0 x₀
    ⟨(x₀, h0.choose), h0.choose_spec.2⟩
  let seq : ℕ → State := Nat.rec s0 step
  let x : ℕ → X := fun k ↦ if k % 2 = 0 then (seq (k / 2)).1.1 else (seq (k / 2)).1.2
  let y : ℕ → X := fun k ↦ if k % 2 = 0 then f (x (k + 1)) else g (x (k + 1))
  have hx0 : x 0 = x₀ := by simp [x, seq, s0]
  have hx_even : ∀ n, x (2 * n) = (seq n).1.1 := fun n ↦ by
    simp [x, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hx_odd : ∀ n, x (2 * n + 1) = (seq n).1.2 := fun n ↦ by
    simp [x, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  have hx_next : ∀ n, x (2 * n + 2) = (seq (n + 1)).1.1 := fun n ↦ by
    simpa only [show 2 * n + 2 = 2 * (n + 1) by omega] using hx_even (n + 1)
  have hfeq : ∀ n,
      f (x (2 * n + 1)) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (x (2 * n)) := by
    intro n; rw [hx_odd, hx_even]
    cases n with
    | zero => exact (stepEven 0 x₀).choose_spec.1
    | succ m => change f (stepEven (m + 1) _).choose = _; exact (stepEven (m + 1) _).choose_spec.1
  have hgeq : ∀ n,
      g (x (2 * n + 2)) =
        (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1)) := by
    intro n; rw [hx_next, hx_odd]; exact (stepOdd n (seq n).1.2 (seq n).2).choose_spec
  refine ⟨x, y, hx0, isAltModifiedMann3_iff.mpr fun n ↦ ?_⟩
  have hye : y (2 * n) = f (x (2 * n + 1)) := by simp [y, Nat.mul_mod_right]
  have hyo : y (2 * n + 1) = g (x (2 * n + 2)) := by
    simp [y, show (2 * n + 1) % 2 = 1 by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega]
  exact ⟨hye, hye.trans (hfeq n), hyo, hyo.trans (hgeq n)⟩

/-- Existence of a repaired alternating three-map modified Ishikawa sequence starting at $x_0$
when $T(X) \subseteq g(X) \subseteq f(X)$ and $g(X)$ is convex. -/
theorem exists_isAltModifiedIshikawa3 {T f g : X → X} {α β : ℕ → ℝ}
    (hTg : range T ⊆ range g) (hgf : range g ⊆ range f) (hgconv : Convex ℝ (range g))
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x₀ : X) :
    ∃ x y z v : ℕ → X, x 0 = x₀ ∧ IsAltModifiedIshikawa3 T f g α β x y z v := by
  classical
  have stepEven : ∀ n : ℕ, ∀ u : X,
      ∃ w u' : X,
        f w = (1 - β (2 * n)) • g u + β (2 * n) • T u ∧
        f u' = (1 - α (2 * n)) • g u + α (2 * n) • T w ∧
        f u' ∈ range g := by
    intro n u
    have hmemW : (1 - β (2 * n)) • g u + β (2 * n) • T u ∈ range g :=
      hgconv ⟨u, rfl⟩ (hTg ⟨u, rfl⟩) (sub_nonneg.mpr (hβ (2 * n)).2) (hβ (2 * n)).1 (by ring)
    obtain ⟨w, hw⟩ := hgf hmemW
    have hmemU : (1 - α (2 * n)) • g u + α (2 * n) • T w ∈ range g :=
      hgconv ⟨u, rfl⟩ (hTg ⟨w, rfl⟩) (sub_nonneg.mpr (hα (2 * n)).2) (hα (2 * n)).1 (by ring)
    obtain ⟨u', hu'⟩ := hgf hmemU
    exact ⟨w, u', hw, hu', hu'.symm ▸ hmemU⟩
  have stepOdd : ∀ n : ℕ, ∀ u' : X, f u' ∈ range g →
      ∃ w' u'' : X,
        g w' = (1 - β (2 * n + 1)) • f u' + β (2 * n + 1) • T u' ∧
        g u'' = (1 - α (2 * n + 1)) • f u' + α (2 * n + 1) • T w' := by
    intro n u' hu'
    obtain ⟨w', hw'⟩ :=
      convex_combo_mem_range hgconv hu' (hTg ⟨u', rfl⟩) (hβ (2 * n + 1)).1 (hβ (2 * n + 1)).2
    obtain ⟨u'', hu''⟩ :=
      convex_combo_mem_range hgconv hu' (hTg ⟨w', rfl⟩) (hα (2 * n + 1)).1 (hα (2 * n + 1)).2
    exact ⟨w', u'', hw', hu''⟩
  let State := { p : (X × X) × (X × X) // f p.1.2 ∈ range g }
  let step : ℕ → State → State := fun n s ↦
    let hodd := stepOdd n s.1.1.2 s.2
    let heven := stepEven (n + 1) hodd.choose_spec.choose
    ⟨((hodd.choose_spec.choose, heven.choose_spec.choose), (heven.choose, hodd.choose)),
      heven.choose_spec.choose_spec.2.2⟩
  let s0 : State :=
    let h0 := stepEven 0 x₀
    ⟨((x₀, h0.choose_spec.choose), (h0.choose, x₀)), h0.choose_spec.choose_spec.2.2⟩
  let seq : ℕ → State := Nat.rec s0 step
  let x : ℕ → X := fun k ↦ if k % 2 = 0 then (seq (k / 2)).1.1.1 else (seq (k / 2)).1.1.2
  let v : ℕ → X := fun k ↦ if k % 2 = 0 then (seq (k / 2)).1.2.1 else (seq (k / 2 + 1)).1.2.2
  let y : ℕ → X := fun k ↦ if k % 2 = 0 then f (v k) else g (v k)
  let z : ℕ → X := fun k ↦ if k % 2 = 0 then f (x (k + 1)) else g (x (k + 1))
  have hx0 : x 0 = x₀ := by simp [x, seq, s0]
  have hx_even : ∀ n, x (2 * n) = (seq n).1.1.1 := fun n ↦ by
    simp [x, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hx_odd : ∀ n, x (2 * n + 1) = (seq n).1.1.2 := fun n ↦ by
    simp [x, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  have hx_next : ∀ n, x (2 * n + 2) = (seq (n + 1)).1.1.1 := fun n ↦ by
    simpa only [show 2 * n + 2 = 2 * (n + 1) by omega] using hx_even (n + 1)
  have hv_even : ∀ n, v (2 * n) = (seq n).1.2.1 := fun n ↦ by
    simp [v, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hv_odd : ∀ n, v (2 * n + 1) = (seq (n + 1)).1.2.2 := fun n ↦ by
    simp [v, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  have heven_eq : ∀ n,
      f (v (2 * n)) = (1 - β (2 * n)) • g (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
      f (x (2 * n + 1)) =
        (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (v (2 * n)) := by
    intro n; rw [hv_even, hx_odd, hx_even]
    cases n with
    | zero =>
      exact ⟨(stepEven 0 x₀).choose_spec.choose_spec.1, (stepEven 0 x₀).choose_spec.choose_spec.2.1⟩
    | succ m =>
      let h := stepEven (m + 1) (stepOdd m (seq m).1.1.2 (seq m).2).choose_spec.choose
      exact ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩
  have hodd_eq : ∀ n,
      g (v (2 * n + 1)) =
        (1 - β (2 * n + 1)) • f (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
      g (x (2 * n + 2)) =
        (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1)) := by
    intro n; rw [hv_odd, hx_next, hx_odd]
    let h := stepOdd n (seq n).1.1.2 (seq n).2
    exact ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩
  refine ⟨x, y, z, v, hx0, isAltModifiedIshikawa3_iff.mpr fun n ↦ ?_⟩
  have hye : y (2 * n) = f (v (2 * n)) := by simp [y, Nat.mul_mod_right]
  have hze : z (2 * n) = f (x (2 * n + 1)) := by simp [z, Nat.mul_mod_right]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hyo : y (2 * n + 1) = g (v (2 * n + 1)) := by simp [y, hm]
  have hzo : z (2 * n + 1) = g (x (2 * n + 2)) := by
    simp [z, hm, show 2 * n + 1 + 1 = 2 * n + 2 by omega]
  exact ⟨hye, hye.trans (heven_eq n).1, hze, hze.trans (heven_eq n).2,
    hyo, hyo.trans (hodd_eq n).1, hzo, hzo.trans (hodd_eq n).2⟩

end IterativeExistence

section Example13

/-- The rational self-mapping $T(x) = x / (1 + x)$ on $[0, \infty)$ (Example 1.3). -/
noncomputable def example13Map (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨x.1 / (1 + x.1), mem_Ici.mpr (by have hx : 0 ≤ x.1 := x.2; positivity)⟩

/-- Unfolding identity for `example13Map`. -/
lemma example13Map_def :
    example13Map = fun x : Ici (0 : ℝ) ↦
      ⟨x.1 / (1 + x.1), mem_Ici.mpr (by have hx : 0 ≤ x.1 := x.2; positivity)⟩ := by
  rfl

/-- Underlying real value of `example13Map x`. -/
@[simp, grind =]
lemma coe_example13Map (x : Ici (0 : ℝ)) : (example13Map x : ℝ) = x.1 / (1 + x.1) := by
  rfl

/-- `example13Map` agrees with `rhoadesRationalMap` on $[0, \infty)$. -/
theorem example13Map_eq_rhoadesRationalMap : example13Map = rhoadesRationalMap :=
  funext fun x ↦ Subtype.ext (by rw [coe_example13Map, coe_rhoadesRationalMap])

/-- Explicit rational weak-contraction bound for `example13Map` with $\psi(t) = t^2 / (1 + t)$. -/
theorem dist_example13Map_le (x y : Ici (0 : ℝ)) :
    dist (example13Map x) (example13Map y) ≤ dist x y - dist x y ^ 2 / (1 + dist x y) := by
  rw [example13Map_eq_rhoadesRationalMap]
  exact dist_rhoadesRationalMap_le x y

/-- `example13Map` is Rhoades weakly contractive on $[0, \infty)$. -/
theorem isWeaklyContractive_example13Map : IsWeaklyContractive example13Map := by
  rw [example13Map_eq_rhoadesRationalMap]
  exact isWeaklyContractive_rhoadesRationalMap

/-- `example13Map` is not a Banach contraction map on $[0, \infty)$. -/
theorem not_isContractionMap_example13Map : ¬ IsContractionMap example13Map := by
  rw [example13Map_eq_rhoadesRationalMap, isContractionMap_iff_exists_contractingWith]
  rintro ⟨K, hK⟩
  exact not_contractingWith_rhoadesRationalMap K hK

end Example13

end Papers.arxiv_2510_16268

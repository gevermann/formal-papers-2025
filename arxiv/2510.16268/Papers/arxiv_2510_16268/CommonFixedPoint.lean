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

public import Papers.arxiv_2510_16268.Prelims
public import Mathlib.Data.PNat.Defs

/-!
# Common Fixed Point Theorems for $(f, g)$-Weak Contractions

Main common fixed-point theorem (Theorem 2.1), Beg–Abbas closure specialization, and
sequence/family corollaries (Corollary 2.2) for weakly compatible mappings satisfying the
$(f, g)$-weakly contractive condition, formalizing Section 2 (Theorem 2.1 and Corollary 2.2) of
Babu, Ratna Babu, and Negash (*Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying
$(f, g)$-Weakly Contractive Condition And Invariant Approximation Results*, `arXiv:2510.16268v1`,
`D_Ratna_Babu.tex`).

## Main declarations

- **Alternating orbit Cauchy lemma**: `cauchySeq_fg_orbit`.
- **Main common fixed-point theorem and corollaries**:
  `IsFGWeaklyContractive.existsUnique_commonFixedPt`,
  `IsFGWeaklyContractive.exists_commonFixedPt`,
  `existsUnique_commonFixedPt_of_isWeaklyContractiveWrt_closure`,
  `existsUnique_commonFixedPt_seq_of_isFGWeaklyContractive`,
  `existsUnique_commonFixedPt_pnat_of_isFGWeaklyContractive`.
- **Non-degenerate witness**: `exists_nontrivial_commonFixedPt_pnat`.

## Source correspondence

- `D_Ratna_Babu.tex` (`arXiv:2510.16268v1`), Section 2:
  - Theorem 2.1: `IsFGWeaklyContractive.existsUnique_commonFixedPt`,
    `IsFGWeaklyContractive.exists_commonFixedPt`,
    `existsUnique_commonFixedPt_of_isWeaklyContractiveWrt_closure`.
  - Corollary 2.2: `existsUnique_commonFixedPt_seq_of_isFGWeaklyContractive`,
    `existsUnique_commonFixedPt_pnat_of_isFGWeaklyContractive`,
    `exists_nontrivial_commonFixedPt_pnat`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Set
open scoped Topology NNReal

section MainFixedPoint

variable {X : Type*}

private lemma exists_subseq_dist_tendsto_ge_succ [PseudoMetricSpace X] {u : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0))
    (hcauchy : ¬ CauchySeq u) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k ≤ m k) ∧ (∀ k, k ≤ n k) ∧
      (∀ k, ε ≤ dist (u (m k + 1)) (u (n k))) ∧
      Tendsto (fun k ↦ dist (u (m k + 1)) (u (n k))) atTop (𝓝 ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (u j) (u (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hex : ∀ k : ℕ, ∃ m₀ p : ℕ, k ≤ m₀ ∧ k ≤ m₀ + 1 + p + 1 ∧
      ε ≤ dist (u (m₀ + 1)) (u (m₀ + 1 + p + 1)) ∧
      dist (u (m₀ + 1)) (u (m₀ + 1 + p)) < ε := fun k ↦ by
    obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := hbad (k + 1 + N₀)
    have hne : a₀ ≠ b₀ := by
      rintro rfl
      rw [dist_self] at hab
      linarith
    let a := min a₀ b₀
    let b := max a₀ b₀
    have ha_ge : k + 1 + N₀ ≤ a := le_min ha₀ hb₀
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
      linarith [hstep_lt a (by omega)]
    have ha_eq : a = (a - 1) + 1 := by omega
    refine ⟨a - 1, d - 1, by omega, by omega, ?_, ?_⟩
    · rwa [← ha_eq, show a + (d - 1) + 1 = a + d by omega]
    · rw [← ha_eq]
      exact not_le.mp (Nat.find_min hex_d (by omega : d - 1 < d))
  choose m p hm_ge hmp_ge hge_eps hlt_prev using hex
  let n : ℕ → ℕ := fun k ↦ m k + 1 + p k + 1
  have hprev_top : Tendsto (fun k ↦ m k + 1 + p k) atTop atTop :=
    tendsto_atTop_mono (f := id) (g := fun k ↦ m k + 1 + p k)
      (fun k ↦ by dsimp; have := hm_ge k; omega) tendsto_id
  have htend : Tendsto (fun k ↦ dist (u (m k + 1)) (u (n k))) atTop (𝓝 ε) := by
    have hup : Tendsto
        (fun k ↦ ε + dist (u (m k + 1 + p k)) (u (m k + 1 + p k + 1))) atTop (𝓝 ε) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := ε)).add (hstep.comp hprev_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge_eps fun k ↦ ?_
    exact le_trans (dist_triangle _ _ _) (add_le_add_left (le_of_lt (hlt_prev k)) _)
  exact ⟨ε, hε, m, n, hm_ge, hmp_ge, hge_eps, htend⟩

private lemma cauchySeq_of_even_and_step [PseudoMetricSpace X] {y : ℕ → X}
    (heven : CauchySeq (fun n ↦ y (2 * n)))
    (hstep : Tendsto (fun k ↦ dist (y k) (y (k + 1))) atTop (𝓝 0)) :
    CauchySeq y := by
  rw [Metric.cauchySeq_iff] at heven ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep (ε / 3) (by positivity)
  refine ⟨max (2 * N₁) (N₂ + 1), fun a ha b hb ↦ ?_⟩
  have half_ge : ∀ j, max (2 * N₁) (N₂ + 1) ≤ j → N₁ ≤ j / 2 := fun j hj ↦ by omega
  have div_ge : ∀ j, max (2 * N₁) (N₂ + 1) ≤ j → N₂ ≤ 2 * (j / 2) := fun j hj ↦ by omega
  have hclose : ∀ j, max (2 * N₁) (N₂ + 1) ≤ j → dist (y j) (y (2 * (j / 2))) < ε / 3 :=
    fun j hj ↦ by
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hjeq : 2 * (j / 2) = j := by omega
        rw [hjeq, dist_self]
        positivity
      · have hjeq : j = 2 * (j / 2) + 1 := by omega
        have hstep_j := hN₂ (2 * (j / 2)) (div_ge j hj)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at hstep_j
        simpa only [← hjeq] using hstep_j
  have h1 := hclose a ha
  have h2 := hN₁ (a / 2) (half_ge a ha) (b / 2) (half_ge b hb)
  have h3 := hclose b hb
  rw [dist_comm (y b) (y (2 * (b / 2)))] at h3
  calc dist (y a) (y b)
      ≤ dist (y a) (y (2 * (a / 2))) + dist (y (2 * (a / 2))) (y b) := dist_triangle _ _ _
    _ ≤ dist (y a) (y (2 * (a / 2))) +
          (dist (y (2 * (a / 2))) (y (2 * (b / 2))) + dist (y (2 * (b / 2))) (y b)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith

/-- Cauchy criterion for an alternating $(f, g)$-weakly contractive orbit $T(x_k)$ satisfying
$f(x_{2n+1}) = T(x_{2n})$ and $g(x_{2n+2}) = T(x_{2n+1})$. -/
theorem cauchySeq_fg_orbit [MetricSpace X] {T f g : X → X} {ψ : ℝ → ℝ}
    (hψ : IsWeakContractionFun ψ)
    (hdist : ∀ x y, dist (T x) (T y) ≤
      min (dist (f x) (g y) - ψ (dist (f x) (g y))) (dist (g x) (f y) - ψ (dist (g x) (f y))))
    {x : ℕ → X} (hx_even : ∀ n, f (x (2 * n + 1)) = T (x (2 * n)))
    (hx_odd : ∀ n, g (x (2 * n + 2)) = T (x (2 * n + 1))) :
    CauchySeq (fun k ↦ T (x k)) := by
  let y : ℕ → X := fun k ↦ T (x k)
  have hy_step_sub : ∀ k : ℕ,
      dist (y (k + 1)) (y (k + 2)) ≤ dist (y k) (y (k + 1)) - ψ (dist (y k) (y (k + 1))) := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]
      simpa only [y, hx_even, hx_odd] using
        (hdist (x (2 * m + 1)) (x (2 * m + 2))).trans (min_le_left _ _)
    · have h := (hdist (x (2 * (m + 1))) (x (2 * (m + 1) + 1))).trans (min_le_right _ _)
      rw [hx_even (m + 1)] at h
      simpa only [y, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega, hx_odd m] using h
  have hy_step : Tendsto (fun k ↦ dist (y k) (y (k + 1))) atTop (𝓝 0) :=
    (hψ.antitone_and_tendsto_zero_of_le_sub (fun _ ↦ dist_nonneg) hy_step_sub).2
  let u : ℕ → X := fun n ↦ y (2 * n)
  have hu_step : Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ dist (y (2 * n)) (y (2 * n + 1))) atTop (𝓝 0) :=
      hy_step.comp (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n)
        (fun n ↦ by dsimp; omega) tendsto_id)
    have h2 : Tendsto (fun n ↦ dist (y (2 * n + 1)) (y (2 * n + 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, show ∀ n, 2 * n + 1 + 1 = 2 * n + 2 by intro; omega] using
        hy_step.comp (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n + 1)
          (fun n ↦ by dsimp; omega) tendsto_id)
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle (y (2 * n)) (y (2 * n + 1)) (y (2 * n + 2))) ?_
    simpa only [Function.comp_apply, add_zero] using h1.add h2
  have hu_cauchy : CauchySeq u := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hm_ge, hn_ge, _, htend_u⟩ :=
      exists_subseq_dist_tendsto_ge_succ hu_step hnot
    have hm_step : Tendsto (fun k ↦ dist (y (2 * m k + 1)) (y (2 * m k + 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, show ∀ k, 2 * m k + 1 + 1 = 2 * m k + 2 by intro; omega] using
        hy_step.comp (tendsto_atTop_mono (f := id) (g := fun k ↦ 2 * m k + 1)
          (fun k ↦ by dsimp; have := hm_ge k; omega) tendsto_id)
    have hn_step : Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * n k + 1))) atTop (𝓝 0) :=
      hy_step.comp (tendsto_atTop_mono (f := id) (g := fun k ↦ 2 * n k)
        (fun k ↦ by dsimp; have := hn_ge k; omega) tendsto_id)
    have hu_eq : ∀ k, dist (u (m k + 1)) (u (n k)) = dist (y (2 * m k + 2)) (y (2 * n k)) :=
      fun k ↦ by simp only [u, show 2 * (m k + 1) = 2 * m k + 2 by omega]
    let v : ℕ → ℝ := fun k ↦ dist (y (2 * m k + 1)) (y (2 * n k))
    have hv_tend : Tendsto v atTop (𝓝 ε) := by
      have hlow : Tendsto (fun k ↦ dist (u (m k + 1)) (u (n k)) -
          dist (y (2 * m k + 1)) (y (2 * m k + 2))) atTop (𝓝 ε) := by
        simpa only [Function.comp_apply, sub_zero] using htend_u.sub hm_step
      have hup : Tendsto (fun k ↦ dist (u (m k + 1)) (u (n k)) +
          dist (y (2 * m k + 1)) (y (2 * m k + 2))) atTop (𝓝 ε) := by
        simpa only [Function.comp_apply, add_zero] using htend_u.add hm_step
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
      · have htri := dist_triangle (y (2 * m k + 2)) (y (2 * m k + 1)) (y (2 * n k))
        rw [dist_comm (y (2 * m k + 2)) (y (2 * m k + 1)), ← hu_eq k] at htri
        linarith
      · have htri := dist_triangle (y (2 * m k + 1)) (y (2 * m k + 2)) (y (2 * n k))
        rw [← hu_eq k] at htri
        linarith
    have hψ_tend : Tendsto (fun k ↦ ψ (v k)) atTop (𝓝 (ψ ε)) :=
      (hψ.continuousOn ε hε.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
          (Eventually.of_forall fun _ ↦ dist_nonneg))
    have hrhs_tend : Tendsto
        (fun k ↦ v k - ψ (v k) + dist (y (2 * n k)) (y (2 * n k + 1))) atTop (𝓝 (ε - ψ ε)) := by
      simpa only [add_zero] using (hv_tend.sub hψ_tend).add hn_step
    have hle_lim : ε ≤ ε - ψ ε := by
      refine le_of_tendsto_of_tendsto' htend_u hrhs_tend fun k ↦ ?_
      rw [hu_eq k]
      calc dist (y (2 * m k + 2)) (y (2 * n k))
          ≤ dist (y (2 * m k + 2)) (y (2 * n k + 1)) + dist (y (2 * n k + 1)) (y (2 * n k)) :=
            dist_triangle _ _ _
        _ ≤ (dist (g (x (2 * m k + 2))) (f (x (2 * n k + 1))) -
              ψ (dist (g (x (2 * m k + 2))) (f (x (2 * n k + 1))))) +
              dist (y (2 * n k)) (y (2 * n k + 1)) := by
            rw [dist_comm (y (2 * n k + 1))]
            exact add_le_add ((hdist _ _).trans (min_le_right _ _)) le_rfl
        _ = v k - ψ (v k) + dist (y (2 * n k)) (y (2 * n k + 1)) := by
            simp only [y, v, hx_odd, hx_even]
    linarith [hψ.map_pos hε]
  exact cauchySeq_of_even_and_step hu_cauchy hy_step

namespace IsFGWeaklyContractive

/-- **Common Fixed-Point Theorem for $(f, g)$-Weak Contractions** (uniqueness form): on a nonempty
metric space $X$, if $T$ is $(f, g)$-weakly contractive, $(T, f)$ and $(T, g)$ are weakly
compatible, $\overline{T(X)} \subseteq f(X)$, $\overline{T(X)} \subseteq g(X)$, and
$\overline{T(X)}$ is complete, then $T, f, g$ admit a unique common fixed point in $X$. -/
theorem existsUnique_commonFixedPt [MetricSpace X] [Nonempty X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) (hTf : Function.WeaklyCompatible T f)
    (hTg : Function.WeaklyCompatible T g)
    (hrf : closure (range T) ⊆ range f) (hrg : closure (range T) ⊆ range g)
    (hcomp : IsComplete (closure (range T))) :
    ∃! z : X, T z = z ∧ f z = z ∧ g z = z := by
  classical
  obtain ⟨ψ, hψ, hdist⟩ := isFGWeaklyContractive_iff.mp h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hliftF : ∀ u : X, ∃ v : X, f v = T u := fun u ↦ hrf (subset_closure ⟨u, rfl⟩)
  have hliftG : ∀ u : X, ∃ v : X, g v = T u := fun u ↦ hrg (subset_closure ⟨u, rfl⟩)
  choose liftF hliftF_eq using hliftF
  choose liftG hliftG_eq using hliftG
  let x : ℕ → X := Nat.rec x₀ fun k prev ↦ if Even k then liftF prev else liftG prev
  let y : ℕ → X := fun k ↦ T (x k)
  have hx_even : ∀ n : ℕ, f (x (2 * n + 1)) = y (2 * n) := fun n ↦ by
    change f (if Even (2 * n) then liftF (x (2 * n)) else liftG (x (2 * n))) = T (x (2 * n))
    simp only [even_two_mul, ↓reduceIte]
    exact hliftF_eq (x (2 * n))
  have hx_odd : ∀ n : ℕ, g (x (2 * n + 2)) = y (2 * n + 1) := fun n ↦ by
    change g (if Even (2 * n + 1) then liftF (x (2 * n + 1)) else liftG (x (2 * n + 1))) =
      T (x (2 * n + 1))
    simp only [Nat.not_even_iff_odd.mpr ⟨n, rfl⟩, ↓reduceIte]
    exact hliftG_eq (x (2 * n + 1))
  have hy_cauchy : CauchySeq y := cauchySeq_fg_orbit hψ hdist hx_even hx_odd
  obtain ⟨z, hz_mem, hz_tend⟩ :=
    cauchySeq_tendsto_of_isComplete hcomp (fun k ↦ subset_closure ⟨x k, rfl⟩) hy_cauchy
  obtain ⟨u₀, hfu₀⟩ := hrf hz_mem
  obtain ⟨v₀, hgv₀⟩ := hrg hz_mem
  have hy_even : Tendsto (fun n ↦ y (2 * n)) atTop (𝓝 z) := by
    simpa only [y, Function.comp_def] using hz_tend.comp
      (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n) (fun n ↦ by dsimp; omega) tendsto_id)
  have hy_odd : Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 z) := by
    simpa only [y, Function.comp_def] using hz_tend.comp
      (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n + 1) (fun n ↦ by dsimp; omega) tendsto_id)
  have hy_even2 : Tendsto (fun n ↦ y (2 * n + 2)) atTop (𝓝 z) := by
    simpa only [y, Function.comp_def] using hz_tend.comp
      (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n + 2) (fun n ↦ by dsimp; omega) tendsto_id)
  have hTu₀_tend : Tendsto (fun n ↦ y (2 * n + 2)) atTop (𝓝 (T u₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hy_odd)
    calc dist (y (2 * n + 2)) (T u₀)
        = dist (T u₀) (T (x (2 * n + 2))) := dist_comm _ _
      _ ≤ dist (f u₀) (g (x (2 * n + 2))) := h.dist_le_left _ _
      _ = dist (y (2 * n + 1)) z := by rw [hfu₀, hx_odd, dist_comm]
  have hTu₀ : T u₀ = z := tendsto_nhds_unique hTu₀_tend hy_even2
  have hTv₀_tend : Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 (T v₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hy_even)
    calc dist (y (2 * n + 1)) (T v₀)
        = dist (T v₀) (T (x (2 * n + 1))) := dist_comm _ _
      _ ≤ dist (g v₀) (f (x (2 * n + 1))) := h.dist_le_right _ _
      _ = dist (y (2 * n)) z := by rw [hgv₀, hx_even, dist_comm]
  have hTv₀ : T v₀ = z := tendsto_nhds_unique hTv₀_tend hy_odd
  have hTz_eq_fz : T z = f z := by
    simpa only [hfu₀, hTu₀] using hTf.commute_of_eq (hTu₀.trans hfu₀.symm)
  have hTz_eq_gz : T z = g z := by
    simpa only [hgv₀, hTv₀] using hTg.commute_of_eq (hTv₀.trans hgv₀.symm)
  have hle_z : dist (T z) z ≤ dist (T z) z - ψ (dist (T z) z) := by
    calc dist (T z) z
        = dist (T z) (T u₀) := by rw [hTu₀]
      _ ≤ dist (g z) (f u₀) - ψ (dist (g z) (f u₀)) := (hdist z u₀).trans (min_le_right _ _)
      _ = dist (T z) z - ψ (dist (T z) z) := by rw [← hTz_eq_gz, hfu₀]
  have hTz : T z = z := dist_eq_zero.mp
    ((hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg)))
  exact ⟨z, ⟨hTz, hTz_eq_fz.symm.trans hTz, hTz_eq_gz.symm.trans hTz⟩,
    fun p hp ↦ h.eq_of_commonFixedPt hp ⟨hTz, hTz_eq_fz.symm.trans hTz, hTz_eq_gz.symm.trans hTz⟩⟩

/-- **Common Fixed-Point Theorem for $(f, g)$-Weak Contractions** (existence form): under the
hypotheses of `IsFGWeaklyContractive.existsUnique_commonFixedPt`, $T, f, g$ admit a common fixed
point in $X$. -/
theorem exists_commonFixedPt [MetricSpace X] [Nonempty X] {T f g : X → X}
    (h : IsFGWeaklyContractive T f g) (hTf : Function.WeaklyCompatible T f)
    (hTg : Function.WeaklyCompatible T g)
    (hrf : closure (range T) ⊆ range f) (hrg : closure (range T) ⊆ range g)
    (hcomp : IsComplete (closure (range T))) :
    ∃ z : X, T z = z ∧ f z = z ∧ g z = z :=
  let ⟨z, hz, _⟩ := h.existsUnique_commonFixedPt hTf hTg hrf hrg hcomp
  ⟨z, hz⟩

end IsFGWeaklyContractive

/-- Two-map Beg–Abbas specialization under closure completeness: on a nonempty metric space, if $T$
is weakly contractive with respect to $f$, $(T, f)$ is weakly compatible, $\overline{T(X)} \subseteq
f(X)$, and $\overline{T(X)}$ is complete, then $T$ and $f$ admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_isWeaklyContractiveWrt_closure
    [MetricSpace X] [Nonempty X] {T f : X → X}
    (h : IsWeaklyContractiveWrt T f) (hTf : Function.WeaklyCompatible T f)
    (hrf : closure (range T) ⊆ range f) (hcomp : IsComplete (closure (range T))) :
    ∃! z : X, T z = z ∧ f z = z := by
  have hfg : IsFGWeaklyContractive T f f := isFGWeaklyContractive_self_iff.mpr h
  obtain ⟨z, ⟨hTz, hfz, _⟩, huniq⟩ := hfg.existsUnique_commonFixedPt hTf hTf hrf hrf hcomp
  exact ⟨z, ⟨hTz, hfz⟩, fun w ⟨hTw, hfw⟩ ↦ huniq w ⟨hTw, hfw, hfw⟩⟩

/-- Common fixed-point corollary for a $\mathbb{N}$-indexed family of self-mappings: if
$\overline{T_0(X)} \subseteq f(X) \cap g(X)$ is complete, $(T_0, f)$ and $(T_0, g)$ are weakly
compatible, and a single $\psi \in \Psi$ witnesses the $(f, g)$-weak contractive bound between
$T_0 x$ and $T_j y$ for every $j \in \mathbb{N}$, then the family $(T_j)_{j \in \mathbb{N}}$, $f$,
and $g$ admits a unique common fixed point. -/
theorem existsUnique_commonFixedPt_seq_of_isFGWeaklyContractive
    [MetricSpace X] [Nonempty X] {T : ℕ → X → X} {f g : X → X}
    (hrf : closure (range (T 0)) ⊆ range f) (hrg : closure (range (T 0)) ⊆ range g)
    (hcomp : IsComplete (closure (range (T 0))))
    (hdist : ∃ ψ, IsWeakContractionFun ψ ∧
      ∀ j x y, dist (T 0 x) (T j y) ≤
        min (dist (f x) (g y) - ψ (dist (f x) (g y)))
          (dist (g x) (f y) - ψ (dist (g x) (f y))))
    (hTf : Function.WeaklyCompatible (T 0) f) (hTg : Function.WeaklyCompatible (T 0) g) :
    ∃! z : X, (∀ j, T j z = z) ∧ f z = z ∧ g z = z := by
  obtain ⟨ψ, hψ, hT⟩ := hdist
  have h0 : IsFGWeaklyContractive (T 0) f g := isFGWeaklyContractive_iff.mpr ⟨ψ, hψ, hT 0⟩
  obtain ⟨z, ⟨hT0z, hfz, hgz⟩, huniq⟩ := h0.existsUnique_commonFixedPt hTf hTg hrf hrg hcomp
  have hTjz : ∀ j, T j z = z := fun j ↦ by
    have hle : dist z (T j z) ≤ 0 := by
      calc dist z (T j z)
          = dist (T 0 z) (T j z) := by rw [hT0z]
        _ ≤ dist (f z) (g z) - ψ (dist (f z) (g z)) := (hT j z z).trans (min_le_left _ _)
        _ = 0 := by rw [hfz, hgz, dist_self, hψ.map_zero, sub_zero]
    exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
  exact ⟨z, ⟨hTjz, hfz, hgz⟩, fun w ⟨hTw, hfw, hgw⟩ ↦ huniq w ⟨hTw 0, hfw, hgw⟩⟩

/-- Positive-integer-indexed common fixed-point corollary: if $\overline{T_1(X)} \subseteq
f(X) \cap g(X)$ is complete, $(T_1, f)$ and $(T_1, g)$ are weakly compatible, and a single
$\psi \in \Psi$ witnesses the $(f, g)$-weak contractive bound between $T_1 x$ and $T_j y$ for every
$j \in \mathbb{N}_+$, then $(T_j)_{j \in \mathbb{N}_+}$, $f$, and $g$ admit a unique common fixed
point. -/
theorem existsUnique_commonFixedPt_pnat_of_isFGWeaklyContractive
    [MetricSpace X] [Nonempty X] {T : ℕ+ → X → X} {f g : X → X}
    (hrf : closure (range (T 1)) ⊆ range f) (hrg : closure (range (T 1)) ⊆ range g)
    (hcomp : IsComplete (closure (range (T 1))))
    (hdist : ∃ ψ, IsWeakContractionFun ψ ∧
      ∀ j x y, dist (T 1 x) (T j y) ≤
        min (dist (f x) (g y) - ψ (dist (f x) (g y)))
          (dist (g x) (f y) - ψ (dist (g x) (f y))))
    (hTf : Function.WeaklyCompatible (T 1) f) (hTg : Function.WeaklyCompatible (T 1) g) :
    ∃! z : X, (∀ j, T j z = z) ∧ f z = z ∧ g z = z := by
  let T' : ℕ → X → X := fun n ↦ T ⟨n + 1, Nat.succ_pos n⟩
  have h1 : T' 0 = T 1 := rfl
  obtain ⟨ψ, hψ, hT⟩ := hdist
  obtain ⟨z, ⟨hT'z, hfz, hgz⟩, huniq⟩ :=
    existsUnique_commonFixedPt_seq_of_isFGWeaklyContractive (T := T')
      (h1 ▸ hrf) (h1 ▸ hrg) (h1 ▸ hcomp)
      ⟨ψ, hψ, fun n x y ↦ hT ⟨n + 1, Nat.succ_pos n⟩ x y⟩ (h1 ▸ hTf) (h1 ▸ hTg)
  have hTjz : ∀ j : ℕ+, T j z = z := fun j ↦ by
    have hj : j = ⟨(j : ℕ) - 1 + 1, Nat.succ_pos _⟩ := PNat.eq (Nat.sub_add_cancel j.pos).symm
    rw [hj]
    exact hT'z ((j : ℕ) - 1)
  exact ⟨z, ⟨hTjz, hfz, hgz⟩, fun w ⟨hTw, hfw, hgw⟩ ↦
    huniq w ⟨fun n ↦ hTw ⟨n + 1, Nat.succ_pos n⟩, hfw, hgw⟩⟩

/-- Non-degenerate joint-hypothesis witness for
`existsUnique_commonFixedPt_pnat_of_isFGWeaklyContractive` on $\mathbb{R}$, exercising all
hypotheses simultaneously with distinct non-constant mappings and $\psi(t) = t / 2$. -/
theorem exists_nontrivial_commonFixedPt_pnat :
    ∃ (T : ℕ+ → ℝ → ℝ) (f g : ℝ → ℝ),
      f ≠ g ∧
      T 1 ≠ T 2 ∧
      closure (range (T 1)) ⊆ range f ∧
      closure (range (T 1)) ⊆ range g ∧
      IsComplete (closure (range (T 1))) ∧
      (∃ ψ, IsWeakContractionFun ψ ∧
        ∀ j x y, dist (T 1 x) (T j y) ≤
          min (dist (f x) (g y) - ψ (dist (f x) (g y)))
            (dist (g x) (f y) - ψ (dist (g x) (f y)))) ∧
      Function.WeaklyCompatible (T 1) f ∧
      Function.WeaklyCompatible (T 1) g ∧
      (∃! z : ℝ, (∀ j : ℕ+, T j z = z) ∧ f z = z ∧ g z = z) := by
  classical
  let T : ℕ+ → ℝ → ℝ := fun j x ↦ if |x| ≤ 1 then 0 else 1 / ((j : ℝ) + 1)
  let f : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then x else 2 * |x|
  let g : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then -x else -2 * |x|
  have hfg : f ≠ g := fun h ↦ by
    have h1 := congrFun h 1
    simp only [f, g, abs_one, le_refl, ↓reduceIte] at h1
    linarith
  have hT12 : T 1 ≠ T 2 := fun h ↦ by
    have h2 := congrFun h 2
    simp only [T, PNat.val_ofNat, Nat.cast_one, Nat.cast_ofNat] at h2
    norm_num at h2
  have hT1_range : range (T 1) ⊆ ({0, 1 / 2} : Set ℝ) := by
    rintro _ ⟨x, rfl⟩
    simp only [T, PNat.val_ofNat, Nat.cast_one, mem_insert_iff, mem_singleton_iff]
    split_ifs <;> norm_num
  have hcl_sub : closure (range (T 1)) ⊆ ({0, 1 / 2} : Set ℝ) :=
    (closure_mono hT1_range).trans (by simp [Set.Finite.isClosed])
  have hrf : closure (range (T 1)) ⊆ range f := fun z hz ↦ by
    rcases hcl_sub hz with rfl | rfl
    · exact ⟨0, by simp [f]⟩
    · exact ⟨1 / 2, by simp only [f]; rw [ite_eq_left_iff.mpr (by rw [abs_le]; norm_num)]⟩
  have hrg : closure (range (T 1)) ⊆ range g := fun z hz ↦ by
    rcases hcl_sub hz with rfl | rfl
    · exact ⟨0, by simp [g]⟩
    · exact ⟨-(1 / 2),
      by simp only [g]; rw [ite_eq_left_iff.mpr (by rw [abs_le]; norm_num)]; norm_num⟩
  have hcomp : IsComplete (closure (range (T 1))) := isClosed_closure.isComplete
  have hψ : IsWeakContractionFun (fun t : ℝ ↦ t / 2) :=
    (isWeakContractionFun_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr fun _ _ ↦ by ring
  have hdist : ∀ (j : ℕ+) (x y : ℝ), dist (T 1 x) (T j y) ≤
      min (dist (f x) (g y) - dist (f x) (g y) / 2)
        (dist (g x) (f y) - dist (g x) (f y) / 2) := by
    intro j x y
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr j.pos
    have hj_pos : 0 < (j : ℝ) + 1 := by linarith
    have hj_le : 1 / ((j : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hj_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hT_le : dist (T 1 x) (T j y) ≤ 1 / 2 := by
      simp only [T, PNat.val_ofNat, Nat.cast_one, Real.dist_eq]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [div_pos zero_lt_one hj_pos]
    by_cases hxy : |x| ≤ 1 ∧ |y| ≤ 1
    · simp only [T, hxy.1, hxy.2, ↓reduceIte, dist_self]
      exact le_min (by have := dist_nonneg (x := f x) (y := g y); linarith)
        (by have := dist_nonneg (x := g x) (y := f y); linarith)
    · have hfg_sep : 1 ≤ f x - g y ∧ 1 ≤ f y - g x := by
        by_cases hx : |x| ≤ 1 <;> by_cases hy : |y| ≤ 1
        · exact False.elim (hxy ⟨hx, hy⟩)
        · have := abs_le.mp hx; have : 1 < |y| := not_le.mp hy
          simp only [f, g, hx, hy, ↓reduceIte]; constructor <;> linarith
        · have : 1 < |x| := not_le.mp hx; have := abs_le.mp hy
          simp only [f, g, hx, hy, ↓reduceIte]; constructor <;> linarith
        · have : 1 < |x| := not_le.mp hx; have : 1 < |y| := not_le.mp hy
          simp only [f, g, hx, hy, ↓reduceIte]; constructor <;> linarith
      have h1 : 1 ≤ dist (f x) (g y) := by
        rw [Real.dist_eq]; exact hfg_sep.1.trans (le_abs_self _)
      have h2 : 1 ≤ dist (g x) (f y) := by
        rw [Real.dist_eq, abs_sub_comm]; exact hfg_sep.2.trans (le_abs_self _)
      exact hT_le.trans (le_min (by linarith) (by linarith))
  have hTf : Function.WeaklyCompatible (T 1) f := fun x hxeq ↦ by
    by_cases hx : |x| ≤ 1
    · simp only [T, f, hx, ↓reduceIte] at hxeq
      subst hxeq
      simp [T, f]
    · simp only [T, f, hx, ↓reduceIte, PNat.val_ofNat, Nat.cast_one] at hxeq
      have hx' : 1 < |x| := not_le.mp hx
      linarith
  have hTg : Function.WeaklyCompatible (T 1) g := fun x hxeq ↦ by
    by_cases hx : |x| ≤ 1
    · simp only [T, g, hx, ↓reduceIte] at hxeq
      have hx0 : x = 0 := by linarith
      subst hx0
      simp [T, g]
    · simp only [T, g, hx, ↓reduceIte, PNat.val_ofNat, Nat.cast_one] at hxeq
      have hx' : 1 < |x| := not_le.mp hx
      linarith
  exact ⟨T, f, g, hfg, hT12, hrf, hrg, hcomp, ⟨_, hψ, hdist⟩, hTf, hTg,
    existsUnique_commonFixedPt_pnat_of_isFGWeaklyContractive hrf hrg hcomp ⟨_, hψ, hdist⟩ hTf hTg⟩

end MainFixedPoint

end Papers.arxiv_2510_16268

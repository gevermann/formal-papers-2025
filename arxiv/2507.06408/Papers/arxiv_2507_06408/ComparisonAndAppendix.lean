module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Stiefenhofer, "A Spectral
   Contraction Framework for Periodic Solutions in Nonsmooth Dynamical Systems",
   arXiv:2507.06408v1, https://arxiv.org/abs/2507.06408v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.ImpulsiveGronwall

import PaperLib.Analysis.ODE.FilippovSignum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Impulsive Jump Comparison and Appendix Contraction Lemmas (`arXiv:2507.06408`)

Formalization of the sound analytical comparison principle and appendix contraction estimates of
Pascal Stiefenhofer, *A Spectral Contraction Framework for Periodic Solutions in Nonsmooth
Dynamical Systems* (`arXiv:2507.06408`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.06408».finite_jump_indices`,
  `Papers.«arxiv-2507.06408».comparison_jumps_fin`,
  `Papers.«arxiv-2507.06408».comparison_jumps`,
  `Papers.«arxiv-2507.06408».comparison_jumps_rightContinuous_sharp`: finite and countable
  impulsive exponential-decay comparison theorems with multiplicative contraction jumps and
  sharpness witness for right-continuity at jump times.
- `Papers.«arxiv-2507.06408».local_to_global_contraction`,
  `Papers.«arxiv-2507.06408».local_to_global_contraction_of_isPathConnected`: local-to-global
  exponential contraction on compact preconnected and compact path-connected domains via a finite
  `δ / 2`-ball cover and chain connectedness (avoiding the unrectifiable Lipschitz-path step).
- `Papers.«arxiv-2507.06408».euclidean_decay_of_weighted`,
  `Papers.«arxiv-2507.06408».euclidean_decay_of_periodic_weight`: Euclidean exponential decay from
  a uniformly bounded or continuous time-periodic scalar weight function on a compact domain.
- `Papers.«arxiv-2507.06408».riemannian_metric_posDef_and_condNum_le`,
  `Papers.«arxiv-2507.06408».euclidean_decay_of_riemannian`,
  `Papers.«arxiv-2507.06408».euclidean_decay_of_const_riemannian`: Euclidean decay from a
  uniformly bounded positive-definite Riemannian metric field via `Matrix.weightedNorm` and
  `Matrix.condNum`.

## Source correspondence

- `special_case_final_archive.tex:144-184` (`\label{lem:comparison_jumps}`):
  `comparison_jumps_fin`, `comparison_jumps`.
- `special_case_final_archive.tex:1101-1144` (`\label{lem:local_to_global_contraction}`):
  `local_to_global_contraction`, `local_to_global_contraction_of_isPathConnected`.
- `special_case_final_archive.tex:1149-1187` (`\label{cor:euclidean_decay}`):
  `euclidean_decay_of_weighted`, `euclidean_decay_of_periodic_weight`.
- `special_case_final_archive.tex:1191-1197` (`\label{rem:contraction_results}`):
  `riemannian_metric_posDef_and_condNum_le`, `euclidean_decay_of_riemannian`,
  `euclidean_decay_of_const_riemannian`.

## Formalization notes

The statement of `\label{lem:local_to_global_contraction}` is true and proved in full here, but
its printed proof (`special_case_final_archive.tex:1118-1144`) assumes every pair of points in a
compact path-connected set is joined by a Lipschitz path with uniformly bounded length-to-chord
ratio; we replace that step with a direct finite `δ / 2`-ball covering and graph reachability
argument valid for any compact preconnected set.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2507_06408

/-! ### 1. Impulsive Exponential Comparison Principle -/

section ComparisonJumps

private lemma exp_neg_mul_sub (ν a b c : ℝ) :
    Real.exp (-ν * b) * (Real.exp (ν * a) * c) = c * Real.exp (-ν * (b - a)) := by
  rw [mul_comm (Real.exp (ν * a)) c, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma ac_interval_bound {A : ℝ → ℝ} {a b ν : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt A (Set.Ici a) a)
    (hAC : ∀ c d : ℝ, a < c → c ≤ d → d < b → ODE.IsAbsolutelyContinuousOn A c d)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), deriv A s ≤ -ν * A s)
    (hnn : ∀ s ∈ Set.Ioo a b, 0 ≤ A s) :
    (∀ t ∈ Set.Ico a b, A t ≤ A a * Real.exp (-ν * (t - a))) ∧
      (Tendsto A (𝓝[<] b) (𝓝 (ODE.leftLimAt A b)) ∧
        0 ≤ ODE.leftLimAt A b ∧
        ODE.leftLimAt A b ≤ A a * Real.exp (-ν * (b - a))) ∧
      (ContinuousWithinAt A (Set.Iic b) b → A b ≤ A a * Real.exp (-ν * (b - a))) := by
  have hsub_le : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      A d ≤ A c * Real.exp (-ν * (d - c)) := fun c d hac hcd hdb ↦
    ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le hcd (hAC c d hac hcd hdb)
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Ioo hac hdb) hderiv)
  have hIco : ∀ t ∈ Set.Ico a b, A t ≤ A a * Real.exp (-ν * (t - a)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hat
    · simp
    have hev : ∀ᶠ c in 𝓝[>] a, A t ≤ A c * Real.exp (-ν * (t - c)) := by
      filter_upwards [Ioo_mem_nhdsGT hat] with c hc
      exact hsub_le c t hc.1 hc.2.le ht.2
    have hlim_exp : Tendsto (fun c : ℝ ↦ Real.exp (-ν * (t - c))) (𝓝[>] a)
        (𝓝 (Real.exp (-ν * (t - a)))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousWithinAt.tendsto
    exact ge_of_tendsto
      ((hcont.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self)).mul hlim_exp) hev
  let z : ℝ → ℝ := fun s ↦ Real.exp (ν * s) * A s
  have hz_anti : AntitoneOn z (Set.Ico a b) := fun s hs t ht hst ↦ by
    have hts : A t ≤ A s * Real.exp (-ν * (t - s)) := by
      rcases hs.1.eq_or_lt with rfl | has
      · exact hIco t ht
      · exact hsub_le s t has hst ht.2
    calc z t = Real.exp (ν * t) * A t := rfl
      _ ≤ Real.exp (ν * t) * (A s * Real.exp (-ν * (t - s))) :=
          mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
      _ = z s := by
          dsimp only [z]; rw [mul_comm (A s), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hbdd : BddBelow (z '' Set.Ioo a b) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact mul_nonneg (Real.exp_pos _).le (hnn s hs)⟩
  have hz_tendsto : Tendsto z (𝓝[<] b) (𝓝 (sInf (z '' Set.Ioo a b))) :=
    (hz_anti.mono Set.Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left
      (Set.nonempty_Ioo.mpr hab) hbdd
  have hexp_tendsto :
      Tendsto (fun s ↦ Real.exp (-ν * s)) (𝓝[<] b) (𝓝 (Real.exp (-ν * b))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.tendsto
  have hy_tendsto :
      Tendsto A (𝓝[<] b) (𝓝 (Real.exp (-ν * b) * sInf (z '' Set.Ioo a b))) := by
    refine (hexp_tendsto.mul hz_tendsto).congr fun s ↦ ?_
    simp only [z, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hlim_eq : ODE.leftLimAt A b = Real.exp (-ν * b) * sInf (z '' Set.Ioo a b) :=
    ODE.leftLimAt_eq_of_tendsto hy_tendsto
  have hLz_nn : 0 ≤ sInf (z '' Set.Ioo a b) := le_csInf ((Set.nonempty_Ioo.mpr hab).image z)
    fun _ ⟨s, hs, hx⟩ ↦ hx ▸ mul_nonneg (Real.exp_pos _).le (hnn s hs)
  have hLz_le : sInf (z '' Set.Ioo a b) ≤ z a := by
    obtain ⟨m, hm⟩ := Set.nonempty_Ioo.mpr hab
    exact (csInf_le hbdd (Set.mem_image_of_mem z hm)).trans
      (hz_anti ⟨le_rfl, hab⟩ (Set.Ioo_subset_Ico_self hm) hm.1.le)
  have hleft_le : ODE.leftLimAt A b ≤ A a * Real.exp (-ν * (b - a)) := by
    rw [hlim_eq]
    calc Real.exp (-ν * b) * sInf (z '' Set.Ioo a b)
        ≤ Real.exp (-ν * b) * (Real.exp (ν * a) * A a) := by gcongr
      _ = A a * Real.exp (-ν * (b - a)) := exp_neg_mul_sub ν a b (A a)
  have hcont_b : ContinuousWithinAt A (Set.Iic b) b →
      A b ≤ A a * Real.exp (-ν * (b - a)) := fun hcb ↦ by
    have hev : ∀ᶠ t in 𝓝[<] b, A t ≤ A a * Real.exp (-ν * (t - a)) := by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      exact hIco t ⟨ht.1.le, ht.2⟩
    have hlim_rhs : Tendsto (fun t : ℝ ↦ A a * Real.exp (-ν * (t - a))) (𝓝[<] b)
        (𝓝 (A a * Real.exp (-ν * (b - a)))) :=
      tendsto_const_nhds.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt.tendsto
    exact le_of_tendsto_of_tendsto
      (hcb.mono_left (nhdsWithin_mono b Set.Iio_subset_Iic_self)) hlim_rhs hev
  exact ⟨hIco, ⟨hlim_eq ▸ hy_tendsto, hlim_eq ▸ mul_nonneg (Real.exp_pos _).le hLz_nn, hleft_le⟩,
    hcont_b⟩

private lemma fin_filter_lt_succ {m r : ℕ} (hr : r < m) :
    Finset.univ.filter (fun i : Fin m ↦ i.1 < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Any jump sequence tending to `+∞` has only finitely many jump times up to `t`. -/
theorem finite_jump_indices {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop)
    (t : ℝ) : Set.Finite {k : ℕ | τ k ≤ t} := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_top.eventually_gt_atTop t)
  exact (Set.finite_lt_nat N).subset fun k hk ↦
    Nat.lt_of_not_ge fun hNk ↦ not_lt_of_ge hk (hN k hNk)

/-- Finite-jump impulsive exponential comparison principle.
Let `A : ℝ → ℝ` be nonnegative on `[0, T]` with strictly increasing jump times
`τ 0 < ... < τ (m - 1)` in `(0, T]`. Suppose `A` is right-continuous at `0` (when `0 < T`) and at
each interior jump time `τ k < T` (matching the identification $A(\tau_k) = A(\tau_k^+)$ in
`A (τ k) ≤ γ k * leftLimAt A (τ k)`), left-continuous at `T` when all jump times satisfy
`τ k < T`, absolutely continuous on every compact `[a, b]` inside each open inter-jump interval
with `deriv A s ≤ -ν * A s` a.e. (for any `ν : ℝ`), and satisfies
`A (τ k) ≤ γ k * ODE.leftLimAt A (τ k)` with `0 ≤ γ k`. Then for every `t ∈ Set.Icc 0 T`,
`A t ≤ A 0 * Real.exp (-ν * t) * ∏ k ∈ Finset.univ.filter (fun k ↦ τ k ≤ t), γ k`. -/
theorem comparison_jumps_fin {T ν : ℝ} {m : ℕ} {τ γ : Fin m → ℝ} {A : ℝ → ℝ}
    (hτ_pos : ∀ k, 0 < τ k)
    (hτ_mono : StrictMono τ)
    (hτ_le : ∀ k, τ k ≤ T)
    (hA_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ A t)
    (hcont0 : 0 < T → ContinuousWithinAt A (Set.Ici 0) 0)
    (hcont : ∀ k, τ k < T → ContinuousWithinAt A (Set.Ici (τ k)) (τ k))
    (hcontT : 0 < T → (∀ k, τ k < T) → ContinuousWithinAt A (Set.Iic T) T)
    (hAC : ∀ j : Fin (m + 1), ∀ a b : ℝ,
      (if hj : j.1 = 0 then 0 else τ ⟨j.1 - 1, by omega⟩) < a → a ≤ b →
        b < (if hj : j.1 < m then τ ⟨j.1, hj⟩ else T) →
          ODE.IsAbsolutelyContinuousOn A a b)
    (hderiv : ∀ j : Fin (m + 1),
      ∀ᵐ s ∂(volume.restrict
        (Set.Ioo (if hj : j.1 = 0 then 0 else τ ⟨j.1 - 1, by omega⟩)
          (if hj : j.1 < m then τ ⟨j.1, hj⟩ else T))),
        deriv A s ≤ -ν * A s)
    (hγ_nn : ∀ k, 0 ≤ γ k)
    (hjump : ∀ k, A (τ k) ≤ γ k * ODE.leftLimAt A (τ k))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    A t ≤ A 0 * Real.exp (-ν * t) * ∏ k ∈ Finset.univ.filter (fun k ↦ τ k ≤ t), γ k := by
  let node : ℕ → ℝ := fun k ↦ if hk : k = 0 then 0 else if hkm : k ≤ m then τ ⟨k - 1, by omega⟩
    else T
  let bnode : ℕ → ℝ := fun k ↦ if hkm : k < m then τ ⟨k, hkm⟩ else T
  have hpiece : ∀ (k : ℕ) (hk_le : k ≤ m) (hab : node k < bnode k),
      (∀ t ∈ Set.Ico (node k) (bnode k), A t ≤ A (node k) * Real.exp (-ν * (t - node k))) ∧
        (Tendsto A (𝓝[<] (bnode k)) (𝓝 (ODE.leftLimAt A (bnode k))) ∧
          0 ≤ ODE.leftLimAt A (bnode k) ∧
          ODE.leftLimAt A (bnode k) ≤ A (node k) * Real.exp (-ν * (bnode k - node k))) ∧
        (ContinuousWithinAt A (Set.Iic (bnode k)) (bnode k) →
          A (bnode k) ≤ A (node k) * Real.exp (-ν * (bnode k - node k))) := by
    intro k hk_le hab
    let j : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    have hleft_eq : (if hj : j.1 = 0 then (0 : ℝ) else τ ⟨j.1 - 1, by omega⟩) = node k := by
      by_cases hk0 : k = 0 <;> simp [j, node, hk0, hk_le]
    have hright_eq : (if hj : j.1 < m then τ ⟨j.1, hj⟩ else T) = bnode k := rfl
    have hb_le_T : bnode k ≤ T := by by_cases hkm : k < m <;> simp [bnode, hkm, hτ_le]
    have hcont_a : ContinuousWithinAt A (Set.Ici (node k)) (node k) := by
      have ha_lt_T : node k < T := hab.trans_le hb_le_T
      by_cases hk0 : k = 0
      · simp only [node, hk0, ↓reduceDIte] at ha_lt_T ⊢; exact hcont0 ha_lt_T
      · simp only [node, hk0, ↓reduceDIte, hk_le] at ha_lt_T ⊢
        exact hcont ⟨k - 1, by omega⟩ ha_lt_T
    have hAC_j : ∀ c d : ℝ, node k < c → c ≤ d → d < bnode k →
        ODE.IsAbsolutelyContinuousOn A c d := fun c d hc hcd hd ↦
      hAC j c d (hleft_eq.symm ▸ hc) hcd (hright_eq.symm ▸ hd)
    have hderiv_j : ∀ᵐ s ∂(volume.restrict (Set.Ioo (node k) (bnode k))),
        deriv A s ≤ -ν * A s := by
      simpa only [hleft_eq, hright_eq] using hderiv j
    have hnn_j : ∀ s ∈ Set.Ioo (node k) (bnode k), 0 ≤ A s := fun s hs ↦ by
      refine hA_nn s ⟨?_, hs.2.le.trans hb_le_T⟩
      by_cases hk0 : k = 0
      · simp only [node, hk0, ↓reduceDIte] at hs; exact hs.1.le
      · simp only [node, hk0, ↓reduceDIte, hk_le] at hs
        exact (hτ_pos ⟨k - 1, by omega⟩).le.trans hs.1.le
    exact ac_interval_bound hab hcont_a hAC_j hderiv_j hnn_j
  have hnode_step : ∀ k ≤ m,
      A (node k) ≤ A 0 * Real.exp (-ν * node k) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i := by
    intro k hk
    induction k with
    | zero => simp [node]
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hkm : k < m := hk
      have hbnode_k : bnode k = τ ⟨k, hkm⟩ := by simp [bnode, hkm]
      have hab : node k < τ ⟨k, hkm⟩ := by
        by_cases hk0 : k = 0
        · subst hk0; simp [node, hτ_pos]
        · simp only [node, hk0, ↓reduceDIte, hk_le]
          exact hτ_mono (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one)
      have hbd_k := hpiece k hk_le (by simpa [hbnode_k] using hab)
      rw [hbnode_k] at hbd_k
      have hstep1 : A (τ ⟨k, hkm⟩) ≤
          γ ⟨k, hkm⟩ * (A (node k) * Real.exp (-ν * (τ ⟨k, hkm⟩ - node k))) :=
        (hjump ⟨k, hkm⟩).trans (mul_le_mul_of_nonneg_left hbd_k.2.1.2.2 (hγ_nn ⟨k, hkm⟩))
      have hstep2 := mul_le_mul_of_nonneg_right (ih hk_le)
        (Real.exp_pos (-ν * (τ ⟨k, hkm⟩ - node k))).le
      have hnode_succ : node (k + 1) = τ ⟨k, hkm⟩ := by simp [node, hkm]
      rw [hnode_succ, fin_filter_lt_succ hkm, Finset.prod_insert (by simp)]
      calc A (τ ⟨k, hkm⟩)
          ≤ γ ⟨k, hkm⟩ * ((A 0 * Real.exp (-ν * node k) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i) *
              Real.exp (-ν * (τ ⟨k, hkm⟩ - node k))) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (hγ_nn ⟨k, hkm⟩))
        _ = A 0 * (Real.exp (-ν * node k) * Real.exp (-ν * (τ ⟨k, hkm⟩ - node k))) *
              (γ ⟨k, hkm⟩ * ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i) := by
            ring
        _ = A 0 * Real.exp (-ν * τ ⟨k, hkm⟩) *
              (γ ⟨k, hkm⟩ * ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i) := by
            rw [← Real.exp_add, show -ν * node k + -ν * (τ ⟨k, hkm⟩ - node k) =
              -ν * τ ⟨k, hkm⟩ by ring]
  have hcard_lt : ∀ r ≤ m, (Finset.univ.filter (fun j : Fin m ↦ j.1 < r)).card = r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [fin_filter_lt_succ hr, Finset.card_insert_of_notMem (by simp),
        ih (Nat.le_of_succ_le hr)]
  let S : Finset (Fin m) := Finset.univ.filter (fun k ↦ τ k ≤ t)
  let k : ℕ := S.card
  have hk_le : k ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  have hS_iff : ∀ i : Fin m, τ i ≤ t ↔ i.1 < k := fun i ↦ by
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1) ⊆ S := fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hτ_mono.monotone (Nat.lt_succ_iff.mp hj)).trans hi
      have hle := Finset.card_le_card hsub
      rwa [hcard_lt (i.1 + 1) i.2] at hle
    · intro hi
      by_contra! hti
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra! hij
        rcases hij.eq_or_lt with h_eq | h_lt
        · exact not_lt_of_ge hj (Fin.ext h_eq.symm ▸ hti)
        · exact not_lt_of_ge (hj.trans hti.le) (hτ_mono h_lt)
      have hle := Finset.card_le_card hsub
      rw [hcard_lt i.1 i.2.le] at hle
      change i.1 < S.card at hi; omega
  have hS_eq : Finset.univ.filter (fun k ↦ τ k ≤ t) =
      Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hS_iff i
  have ha_le_t : node k ≤ t := by
    by_cases hk0 : k = 0
    · simpa [node, hk0] using ht.1
    · simp only [node, hk0, ↓reduceDIte, hk_le]
      exact (hS_iff ⟨k - 1, by omega⟩).mpr (by dsimp only; omega)
  rcases ha_le_t.eq_or_lt with hat | hat
  · rw [hS_eq, ← hat]; exact hnode_step k hk_le
  have hT_pos : 0 < T := by
    have h0a : 0 ≤ node k := by
      by_cases hk0 : k = 0
      · simp [node, hk0]
      · simp only [node, hk0, ↓reduceDIte, hk_le]; exact (hτ_pos ⟨k - 1, by omega⟩).le
    linarith [ht.2]
  have htb : t ≤ bnode k := by
    by_cases hkm : k < m
    · simp only [bnode, hkm, ↓reduceDIte]
      exact (lt_of_not_ge fun hle ↦ by
        have hlt := (hS_iff ⟨k, hkm⟩).mp hle; dsimp only at hlt; omega).le
    · simp only [bnode, hkm, ↓reduceDIte]; exact ht.2
  have hbd := hpiece k hk_le (hat.trans_le htb)
  have ht_le : A t ≤ A (node k) * Real.exp (-ν * (t - node k)) := by
    rcases htb.eq_or_lt with heq | hlt
    · by_cases hkm : k < m
      · have hnot : ¬ (τ ⟨k, hkm⟩ ≤ t) := fun hle ↦ by
          have hlt := (hS_iff ⟨k, hkm⟩).mp hle; dsimp only at hlt; omega
        have hbt : bnode k = τ ⟨k, hkm⟩ := by simp [bnode, hkm]
        exact False.elim (hnot (heq.trans hbt).ge)
      · have hb_eq : bnode k = T := by simp [bnode, hkm]
        have hcb : ContinuousWithinAt A (Set.Iic (bnode k)) (bnode k) := by
          rw [hb_eq]
          refine hcontT hT_pos fun i ↦ ?_
          have hk0 : k ≠ 0 := fun h0 ↦ by have := i.2; omega
          have hi_le : i ≤ ⟨k - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
          have ha_eq : node k = τ ⟨k - 1, by omega⟩ := by simp [node, hk0, hk_le]
          exact (hτ_mono.monotone hi_le).trans_lt (ha_eq ▸ hat.trans_eq (heq.trans hb_eq))
        rw [heq]; exact hbd.2.2 hcb
    · exact hbd.1 t ⟨hat.le, hlt⟩
  have hexp_eq : Real.exp (-ν * node k) * Real.exp (-ν * (t - node k)) = Real.exp (-ν * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hS_eq]
  calc A t ≤ A (node k) * Real.exp (-ν * (t - node k)) := ht_le
    _ ≤ (A 0 * Real.exp (-ν * node k) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i) *
          Real.exp (-ν * (t - node k)) :=
        mul_le_mul_of_nonneg_right (hnode_step k hk_le) (Real.exp_pos _).le
    _ = A 0 * (Real.exp (-ν * node k) * Real.exp (-ν * (t - node k))) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i := by ring
    _ = A 0 * Real.exp (-ν * t) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), γ i := by rw [hexp_eq]

/-- Countable-jump impulsive exponential comparison principle.
For a strictly increasing sequence of jump times `0 < τ 0 < τ 1 < ...` tending to `+∞`, if
`A : ℝ → ℝ` is nonnegative on `[0, ∞)`, right-continuous at `0` and each `τ k`, absolutely
continuous on every compact subinterval of each open piece `(u j, τ j)` (where `u 0 = 0` and
`u (j + 1) = τ j`) with `deriv A s ≤ -ν * A s` a.e. (for any `ν : ℝ`), and satisfies
`A (τ k) ≤ γ k * leftLimAt A (τ k)` with `0 ≤ γ k`, then for every `t ≥ 0`,
`A t ≤ A 0 * Real.exp (-ν * t) * ∏ k ∈ (finite_jump_indices hτ_top t).toFinset, γ k`. -/
theorem comparison_jumps {ν : ℝ} {τ γ : ℕ → ℝ} {A : ℝ → ℝ}
    (hτ_pos : 0 < τ 0)
    (hτ_mono : StrictMono τ)
    (hτ_top : Tendsto τ atTop atTop)
    (hA_nn : ∀ t ≥ 0, 0 ≤ A t)
    (hcont0 : ContinuousWithinAt A (Set.Ici 0) 0)
    (hcont : ∀ k, ContinuousWithinAt A (Set.Ici (τ k)) (τ k))
    (hAC : ∀ j : ℕ, ∀ a b : ℝ,
      (if j = 0 then 0 else τ (j - 1)) < a → a ≤ b → b < τ j →
        ODE.IsAbsolutelyContinuousOn A a b)
    (hderiv : ∀ j : ℕ,
      ∀ᵐ s ∂(volume.restrict (Set.Ioo (if j = 0 then 0 else τ (j - 1)) (τ j))),
        deriv A s ≤ -ν * A s)
    (hγ_nn : ∀ k, 0 ≤ γ k)
    (hjump : ∀ k, A (τ k) ≤ γ k * ODE.leftLimAt A (τ k))
    {t : ℝ} (ht : 0 ≤ t) :
    A t ≤ A 0 * Real.exp (-ν * t) * ∏ k ∈ (finite_jump_indices hτ_top t).toFinset, γ k := by
  classical
  have hex : ∃ n : ℕ, t < τ n := (hτ_top.eventually_gt_atTop t).exists
  let m : ℕ := Nat.find hex
  have hm_spec : t < τ m := Nat.find_spec hex
  have hm_iff : ∀ k : ℕ, τ k ≤ t ↔ k < m := fun k ↦
    ⟨fun hle ↦ by
      by_contra! hmk
      exact not_lt_of_ge hle (hm_spec.trans_le (hτ_mono.monotone hmk)),
     fun hkm ↦ not_lt.mp (Nat.find_min hex hkm)⟩
  have hfin_eq : (finite_jump_indices hτ_top t).toFinset = Finset.range m := by
    ext k
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range]
    exact hm_iff k
  have hmain := comparison_jumps_fin (T := t) (ν := ν) (m := m)
    (τ := fun k : Fin m ↦ τ k.1) (γ := fun k : Fin m ↦ γ k.1) (A := A)
    (fun k ↦ hτ_pos.trans_le (hτ_mono.monotone (Nat.zero_le k.1)))
    (fun _ _ h ↦ hτ_mono h)
    (fun k ↦ (hm_iff k.1).mpr k.2)
    (fun s hs ↦ hA_nn s hs.1)
    (fun _ ↦ hcont0)
    (fun k _ ↦ hcont k.1)
    (fun ht_pos hlt ↦ by
      have hum_lt : (if m = 0 then 0 else τ (m - 1)) < t := by
        by_cases hm0 : m = 0
        · simpa [hm0] using ht_pos
        · simp only [hm0, ↓reduceIte]
          exact hlt ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one⟩
      let u_m : ℝ := if m = 0 then 0 else τ (m - 1)
      let a : ℝ := (u_m + t) / 2
      let b : ℝ := (t + τ m) / 2
      have hcont_ab := (hAC m a b (by dsimp [a, u_m]; linarith) (by dsimp [a, b, u_m]; linarith)
        (by dsimp [b]; linarith)).continuousOn (by dsimp [a, b, u_m]; linarith)
      exact (hcont_ab.continuousAt
        (Icc_mem_nhds (by dsimp [a, u_m]; linarith) (by dsimp [b]; linarith))).continuousWithinAt)
    (fun j a b ha hab hb ↦ hAC j.1 a b
      (by by_cases hj0 : j.1 = 0 <;> simpa [hj0] using ha) hab
      (by by_cases hjm : j.1 < m
          · simpa [hjm] using hb
          · have hj_eq : j.1 = m := by omega
            simp only [hjm, ↓reduceDIte] at hb; rw [hj_eq]; exact hb.trans hm_spec))
    (fun j ↦ by
      have hleft : (if hj : j.1 = 0 then (0 : ℝ) else τ (j.1 - 1)) =
          if j.1 = 0 then 0 else τ (j.1 - 1) := by by_cases hj0 : j.1 = 0 <;> simp [hj0]
      have hright_le : (if hj : j.1 < m then τ j.1 else t) ≤ τ j.1 := by
        by_cases hjm : j.1 < m
        · simp [hjm]
        · have hj_eq : j.1 = m := by omega
          simp only [hjm, ↓reduceDIte]; rw [hj_eq]; exact hm_spec.le
      rw [hleft]
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right hright_le) (hderiv j.1))
    (fun k ↦ hγ_nn k.1) (fun k ↦ hjump k.1) ⟨ht, le_rfl⟩
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ τ k.1 ≤ t) = Finset.univ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hm_iff k.1).mpr k.2
  rwa [hfilt, Fin.prod_univ_eq_prod_range (fun i ↦ γ i) m, ← hfin_eq] at hmain

/-- Sharpness witness for right-continuity in `comparison_jumps_fin`: on `[0, 2]` with a
single jump at `τ 0 = 1`, `ν = 1`, and `γ 0 = 1`, modifying `A` only at `t = 1` preserves
`A ≥ 0`, right-continuity at `0`, left-continuity at `2`, `HasDerivAt A (-A t) t` on
`(0, 1) ∪ (1, 2)`, and the one-sided limit inequality `lim_{s → 1⁺} A s ≤ 1 * leftLimAt A 1`,
while violating `A 1 ≤ A 0 * Real.exp (-1) * 1`. -/
theorem comparison_jumps_rightContinuous_sharp :
    ∃ A : ℝ → ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 2, 0 ≤ A t) ∧
      ContinuousWithinAt A (Set.Ici 0) 0 ∧
      ContinuousWithinAt A (Set.Iic 2) 2 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2, HasDerivAt A (-A t) t) ∧
      Tendsto A (𝓝[<] 1) (𝓝 (Real.exp (-1))) ∧
      Tendsto A (𝓝[>] 1) (𝓝 (Real.exp (-1))) ∧
      Real.exp (-1) ≤ 1 * ODE.leftLimAt A 1 ∧
      ¬ (A 1 ≤ A 0 * Real.exp (-1) * 1) := by
  let A : ℝ → ℝ := fun t ↦ if t = 1 then 1 else Real.exp (-t)
  have hAe_ne : ∀ t : ℝ, t ≠ 1 → A =ᶠ[𝓝 t] fun s ↦ Real.exp (-s) := fun t ht ↦ by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs; simp [A, hs]
  have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (-s) := Real.continuous_exp.comp continuous_neg
  have hleft : Tendsto A (𝓝[<] 1) (𝓝 (Real.exp (-1))) := by
    refine Tendsto.congr' ?_ ((hexp_cont.continuousAt (x := 1)).tendsto.mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1); simp [A, hs.ne]
  have hright : Tendsto A (𝓝[>] 1) (𝓝 (Real.exp (-1))) := by
    refine Tendsto.congr' ?_ ((hexp_cont.continuousAt (x := 1)).tendsto.mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s); simp [A, hs.ne']
  refine ⟨A, fun t _ ↦ by dsimp only [A]; split_ifs <;> positivity, ?_, ?_, ?_, hleft, hright,
    ?_, ?_⟩
  · exact ((hexp_cont.continuousAt (x := 0)).congr
      (hAe_ne 0 zero_ne_one).symm).continuousWithinAt
  · exact ((hexp_cont.continuousAt (x := 2)).congr
      (hAe_ne 2 (by norm_num)).symm).continuousWithinAt
  · intro t ht
    have hne : t ≠ 1 := by rcases ht with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    refine (hd.congr_of_eventuallyEq (hAe_ne t hne)).congr_deriv ?_; simp [A, hne]
  · rw [ODE.leftLimAt_eq_of_tendsto hleft, one_mul]
  · have hA1 : A 1 = 1 := by simp [A]
    have hA0 : A 0 = 1 := by simp [A]
    rw [hA1, hA0, one_mul, mul_one]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end ComparisonJumps

/-! ### 2. Local-to-Global Contraction on Compact Preconnected Domains -/

section LocalToGlobal

private noncomputable def ballChainReach {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    (s : Finset E) (δ : ℝ) (a : E) : ℕ → Finset E
  | 0 => {a}
  | k + 1 =>
      ballChainReach s δ a k ∪ s.filter (fun b ↦ ∃ c ∈ ballChainReach s δ a k, dist c b < δ)

private lemma ballChainReach_subset {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {s : Finset E} {δ : ℝ} {a : E} (ha : a ∈ s) : ∀ k, ballChainReach s δ a k ⊆ s
  | 0 => Finset.singleton_subset_iff.mpr ha
  | k + 1 => Finset.union_subset (ballChainReach_subset ha k) (Finset.filter_subset _ _)

private lemma ballChainReach_mono {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {s : Finset E} {δ : ℝ} {a : E} (k : ℕ) :
    ballChainReach s δ a k ⊆ ballChainReach s δ a (k + 1) :=
  Finset.subset_union_left

private lemma ballChainReach_stabilizes {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {s : Finset E} {δ : ℝ} {a : E} (ha : a ∈ s) :
    ∃ k < s.card, ballChainReach s δ a (k + 1) = ballChainReach s δ a k := by
  by_contra! hne
  have hcard : ∀ j ≤ s.card, j + 1 ≤ (ballChainReach s δ a j).card := by
    intro j hj
    induction j with
    | zero => simp [ballChainReach]
    | succ j ih =>
      have hlt : (ballChainReach s δ a j).card < (ballChainReach s δ a (j + 1)).card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨ballChainReach_mono j, (hne j hj).symm⟩)
      have ih' := ih (Nat.le_of_succ_le hj); omega
  have hle_s : (ballChainReach s δ a s.card).card ≤ s.card :=
    Finset.card_le_card (ballChainReach_subset ha s.card)
  have hcard_top := hcard s.card le_rfl; omega

private lemma ballChainReach_eq_self {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {K : Set E} (hK_conn : IsPreconnected K) {s : Finset E} {δ : ℝ}
    (hsK : (↑s : Set E) ⊆ K) (hs_cov : K ⊆ ⋃ c ∈ s, Metric.ball c (δ / 2)) (hδ : 0 < δ)
    {a : E} (ha : a ∈ s) {k : ℕ}
    (hstab : ballChainReach s δ a (k + 1) = ballChainReach s δ a k) :
    ballChainReach s δ a k = s := by
  have haR : a ∈ ballChainReach s δ a k := by
    clear hstab
    induction k with
    | zero => exact Finset.mem_singleton_self a
    | succ k ih => exact ballChainReach_mono k ih
  let R : Finset E := ballChainReach s δ a k
  let U : Set E := ⋃ c ∈ R, Metric.ball c (δ / 2)
  let V : Set E := ⋃ c ∈ s \ R, Metric.ball c (δ / 2)
  have hKUV : K ⊆ U ∪ V := fun x hx ↦ by
    obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    by_cases hcR : c ∈ R
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨c, hcR, hxc⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hcs, hcR⟩, hxc⟩)
  have hKU : (K ∩ U).Nonempty :=
    ⟨a, hsK ha, Set.mem_iUnion₂.mpr ⟨a, haR, Metric.mem_ball_self (half_pos hδ)⟩⟩
  have hUV_empty : U ∩ V = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzU, hzV⟩
    obtain ⟨c₁, hc₁R, hzc₁⟩ := Set.mem_iUnion₂.mp hzU
    obtain ⟨c₂, hc₂s, hzc₂⟩ := Set.mem_iUnion₂.mp hzV
    obtain ⟨hc₂s', hc₂not⟩ := Finset.mem_sdiff.mp hc₂s
    have hdist : dist c₁ c₂ < δ := calc
      dist c₁ c₂ ≤ dist c₁ z + dist z c₂ := dist_triangle c₁ z c₂
      _ = dist z c₁ + dist z c₂ := by rw [dist_comm c₁ z]
      _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hzc₁) (Metric.mem_ball.mp hzc₂)
      _ = δ := add_halves δ
    have hc₂_next : c₂ ∈ ballChainReach s δ a (k + 1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc₂s', c₁, hc₁R, hdist⟩)
    rw [hstab] at hc₂_next; exact hc₂not hc₂_next
  have hKV_empty : ¬ (K ∩ V).Nonempty := fun hKV ↦ by
    obtain ⟨z, _, hzUV⟩ := hK_conn U V (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hKUV hKU hKV
    rw [hUV_empty] at hzUV; exact hzUV
  refine Finset.Subset.antisymm (ballChainReach_subset ha k) fun b hbs ↦ ?_
  have hbU : b ∈ U := by
    rcases hKUV (hsK hbs) with hbU | hbV
    · exact hbU
    · exact False.elim (hKV_empty ⟨b, hsK hbs, hbV⟩)
  obtain ⟨c, hcR, hbc⟩ := Set.mem_iUnion₂.mp hbU
  have hdist : dist c b < δ := by
    rw [dist_comm]; exact (Metric.mem_ball.mp hbc).trans (half_lt_self hδ)
  have hb_next : b ∈ ballChainReach s δ a (k + 1) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbs, c, hcR, hdist⟩)
  rwa [hstab] at hb_next

private lemma ballChainReach_contraction_bound {E : Type*} [NormedAddCommGroup E]
    {K : Set E} {φ : ℝ → E → E} {δ C ν : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hloc : ∀ x₀ ∈ K, ∀ y₀ ∈ K, ‖x₀ - y₀‖ < δ →
      ∀ t ≥ 0, ‖φ t x₀ - φ t y₀‖ ≤ C * Real.exp (-ν * t) * ‖x₀ - y₀‖)
    {s : Finset E} [DecidableEq E] (hsK : (↑s : Set E) ⊆ K) {a : E} (ha : a ∈ s) :
    ∀ k : ℕ, ∀ b ∈ ballChainReach s δ a k, ∀ t ≥ 0,
      ‖φ t a - φ t b‖ ≤ (k : ℝ) * (C * Real.exp (-ν * t) * δ) := by
  intro k
  induction k with
  | zero =>
    intro b hb t _; rw [ballChainReach, Finset.mem_singleton] at hb; subst hb; simp
  | succ k ih =>
    intro b hb t ht
    have hstep_nn : 0 ≤ C * Real.exp (-ν * t) * δ := by positivity
    rw [ballChainReach, Finset.mem_union] at hb
    rcases hb with hb | hb
    · calc ‖φ t a - φ t b‖ ≤ (k : ℝ) * (C * Real.exp (-ν * t) * δ) := ih b hb t ht
        _ ≤ ((k + 1 : ℕ) : ℝ) * (C * Real.exp (-ν * t) * δ) := by
            push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hstep_nn
    · obtain ⟨hbs, c, hc, hcb⟩ := Finset.mem_filter.mp hb
      have hnorm_cb : ‖c - b‖ < δ := by rwa [← dist_eq_norm]
      have hcb_le :=
        (hloc c (hsK (ballChainReach_subset ha k hc)) b (hsK hbs) hnorm_cb t ht).trans
          (mul_le_mul_of_nonneg_left hnorm_cb.le (by positivity))
      calc ‖φ t a - φ t b‖ = ‖(φ t a - φ t c) + (φ t c - φ t b)‖ := by abel_nf
        _ ≤ ‖φ t a - φ t c‖ + ‖φ t c - φ t b‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * (C * Real.exp (-ν * t) * δ) + C * Real.exp (-ν * t) * δ :=
            add_le_add (ih c hc t ht) hcb_le
        _ = ((k + 1 : ℕ) : ℝ) * (C * Real.exp (-ν * t) * δ) := by push_cast; ring

/-- Local-to-global exponential contraction on compact preconnected domains.
If `K` is compact and preconnected in a normed additive group `E`, and `φ : ℝ → E → E` satisfies
a local exponential contraction bound with rate `ν : ℝ` and constant `C > 0` for pairs in `K`
at distance `< δ`, then `φ` satisfies a global exponential contraction bound on `K × K` with the
same rate `ν` and constant `C' = C * (N + 1)`, where `N` is the size of a finite `δ / 2`-net
covering `K` when `K` is nonempty. -/
theorem local_to_global_contraction {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK_comp : IsCompact K) (hK_conn : IsPreconnected K)
    {φ : ℝ → E → E} {δ C : ℝ} (ν : ℝ)
    (hδ : 0 < δ) (hC : 0 < C)
    (hloc : ∀ x₀ ∈ K, ∀ y₀ ∈ K, ‖x₀ - y₀‖ < δ →
      ∀ t ≥ 0, ‖φ t x₀ - φ t y₀‖ ≤ C * Real.exp (-ν * t) * ‖x₀ - y₀‖) :
    ∃ C' > 0, ∀ x₀ ∈ K, ∀ y₀ ∈ K, ∀ t ≥ 0,
      ‖φ t x₀ - φ t y₀‖ ≤ C' * Real.exp (-ν * t) * ‖x₀ - y₀‖ := by
  classical
  by_cases hKne : K.Nonempty
  swap
  · refine ⟨C, hC, fun x₀ hx₀ ↦ False.elim (hKne ⟨x₀, hx₀⟩)⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self
      (half_pos hδ)))
  let sf : Finset E := hs_fin.toFinset
  have hsfK : (↑sf : Set E) ⊆ K := by simpa [sf, Set.Finite.coe_toFinset] using hsK
  have hsf_cov : K ⊆ ⋃ c ∈ sf, Metric.ball c (δ / 2) := by
    simpa [sf, Set.Finite.mem_toFinset] using hs_cov
  refine ⟨C * ((sf.card : ℝ) + 1), by positivity, fun x₀ hx₀ y₀ hy₀ t ht ↦ ?_⟩
  by_cases hnear : ‖x₀ - y₀‖ < δ
  · have h1 : (1 : ℝ) ≤ (sf.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) sf.card]
    calc ‖φ t x₀ - φ t y₀‖ ≤ C * Real.exp (-ν * t) * ‖x₀ - y₀‖ := hloc x₀ hx₀ y₀ hy₀ hnear t ht
      _ = 1 * (C * Real.exp (-ν * t) * ‖x₀ - y₀‖) := (one_mul _).symm
      _ ≤ ((sf.card : ℝ) + 1) * (C * Real.exp (-ν * t) * ‖x₀ - y₀‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C * ((sf.card : ℝ) + 1) * Real.exp (-ν * t) * ‖x₀ - y₀‖ := by ring
  have hfar : δ ≤ ‖x₀ - y₀‖ := le_of_not_gt hnear
  obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hsf_cov hx₀)
  obtain ⟨b, hbs, hyb⟩ := Set.mem_iUnion₂.mp (hsf_cov hy₀)
  obtain ⟨k, hk_lt, hstab⟩ := ballChainReach_stabilizes (δ := δ) has
  have hb_reach : b ∈ ballChainReach sf δ a k := by
    rw [ballChainReach_eq_self hK_conn hsfK hsf_cov hδ has hstab]; exact hbs
  have hxa_lt : ‖x₀ - a‖ < δ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hxa
  have hby_lt : ‖b - y₀‖ < δ / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hyb
  have h1' : ‖φ t x₀ - φ t a‖ ≤ C * Real.exp (-ν * t) * (δ / 2) :=
    (hloc x₀ hx₀ a (hsfK has) (hxa_lt.trans (half_lt_self hδ)) t ht).trans
      (mul_le_mul_of_nonneg_left hxa_lt.le (by positivity))
  have h2 := ballChainReach_contraction_bound hδ hC hloc hsfK has k b hb_reach t ht
  have h3' : ‖φ t b - φ t y₀‖ ≤ C * Real.exp (-ν * t) * (δ / 2) :=
    (hloc b (hsfK hbs) y₀ hy₀ (hby_lt.trans (half_lt_self hδ)) t ht).trans
      (mul_le_mul_of_nonneg_left hby_lt.le (by positivity))
  have hk_le_s : ((k : ℝ) + 1) ≤ (sf.card : ℝ) + 1 := by
    have : (k : ℝ) ≤ sf.card := by exact_mod_cast hk_lt.le
    linarith
  calc ‖φ t x₀ - φ t y₀‖
      = ‖(φ t x₀ - φ t a) + ((φ t a - φ t b) + (φ t b - φ t y₀))‖ := by abel_nf
    _ ≤ ‖φ t x₀ - φ t a‖ + ‖(φ t a - φ t b) + (φ t b - φ t y₀)‖ := norm_add_le _ _
    _ ≤ ‖φ t x₀ - φ t a‖ + (‖φ t a - φ t b‖ + ‖φ t b - φ t y₀‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ C * Real.exp (-ν * t) * (δ / 2) +
          ((k : ℝ) * (C * Real.exp (-ν * t) * δ) + C * Real.exp (-ν * t) * (δ / 2)) :=
        add_le_add h1' (add_le_add h2 h3')
    _ = ((k : ℝ) + 1) * (C * Real.exp (-ν * t) * δ) := by ring
    _ ≤ ((sf.card : ℝ) + 1) * (C * Real.exp (-ν * t) * δ) :=
        mul_le_mul_of_nonneg_right hk_le_s (by positivity)
    _ ≤ ((sf.card : ℝ) + 1) * (C * Real.exp (-ν * t) * ‖x₀ - y₀‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfar (by positivity)) (by positivity)
    _ = C * ((sf.card : ℝ) + 1) * Real.exp (-ν * t) * ‖x₀ - y₀‖ := by ring

/-- Local-to-global exponential contraction on compact path-connected domains:
specialization of `local_to_global_contraction` to compact path-connected sets. -/
theorem local_to_global_contraction_of_isPathConnected {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK_comp : IsCompact K) (hK_path : IsPathConnected K)
    {φ : ℝ → E → E} {δ C : ℝ} (ν : ℝ)
    (hδ : 0 < δ) (hC : 0 < C)
    (hloc : ∀ x₀ ∈ K, ∀ y₀ ∈ K, ‖x₀ - y₀‖ < δ →
      ∀ t ≥ 0, ‖φ t x₀ - φ t y₀‖ ≤ C * Real.exp (-ν * t) * ‖x₀ - y₀‖) :
    ∃ C' > 0, ∀ x₀ ∈ K, ∀ y₀ ∈ K, ∀ t ≥ 0,
      ‖φ t x₀ - φ t y₀‖ ≤ C' * Real.exp (-ν * t) * ‖x₀ - y₀‖ :=
  local_to_global_contraction hK_comp (IsPathConnected.isConnected hK_path).isPreconnected
    ν hδ hC hloc

end LocalToGlobal

/-! ### 3. Exponential Decay in Euclidean Norm from Scalar Weights -/

section EuclideanDecay

/-- Euclidean decay from a uniformly bounded scalar weight:
if `x` remains in `K` for `t ≥ 0`, `|W t z| ≤ M` on `[0, ∞) × K`, and the weighted distance
`Real.exp (W t (x t)) * ‖x t - y t‖` decays at exponential rate `ν : ℝ`, then
`‖x t - y t‖ ≤ Real.exp (2 * M) * ‖x 0 - y 0‖ * Real.exp (-ν * t)` for all `t ≥ 0`. -/
theorem euclidean_decay_of_weighted {E : Type*} [NormedAddCommGroup E] {K : Set E}
    {W : ℝ → E → ℝ} {x y : ℝ → E} {M ν : ℝ}
    (hx : ∀ t ≥ 0, x t ∈ K)
    (hW_bd : ∀ t ≥ 0, ∀ z ∈ K, |W t z| ≤ M)
    (hA : ∀ t ≥ 0,
      Real.exp (W t (x t)) * ‖x t - y t‖ ≤
        Real.exp (W 0 (x 0)) * ‖x 0 - y 0‖ * Real.exp (-ν * t)) :
    ∀ t ≥ 0, ‖x t - y t‖ ≤ Real.exp (2 * M) * ‖x 0 - y 0‖ * Real.exp (-ν * t) := by
  intro t ht
  have h0 : W 0 (x 0) ≤ M := (abs_le.mp (hW_bd 0 le_rfl (x 0) (hx 0 le_rfl))).2
  have ht_lo : -M ≤ W t (x t) := (abs_le.mp (hW_bd t ht (x t) (hx t ht))).1
  have hstep : Real.exp (-M) * ‖x t - y t‖ ≤ Real.exp M * ‖x 0 - y 0‖ * Real.exp (-ν * t) := calc
    Real.exp (-M) * ‖x t - y t‖
        ≤ Real.exp (W t (x t)) * ‖x t - y t‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht_lo) (norm_nonneg _)
    _ ≤ Real.exp (W 0 (x 0)) * ‖x 0 - y 0‖ * Real.exp (-ν * t) := hA t ht
    _ ≤ Real.exp M * ‖x 0 - y 0‖ * Real.exp (-ν * t) := by gcongr
  calc ‖x t - y t‖ = Real.exp M * (Real.exp (-M) * ‖x t - y t‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp M * (Real.exp M * ‖x 0 - y 0‖ * Real.exp (-ν * t)) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos M).le
    _ = Real.exp (2 * M) * ‖x 0 - y 0‖ * Real.exp (-ν * t) := by
        rw [← mul_assoc (Real.exp M), ← mul_assoc (Real.exp M), ← Real.exp_add, two_mul]

/-- Euclidean decay from a continuous time-periodic scalar weight on a compact domain:
derives `M := sSup ((fun p : ℝ × E ↦ |W p.1 p.2|) '' (Set.Icc 0 T ×ˢ K))` from compactness of
`[0, T] × K` and `T`-periodicity of `W`, then applies `euclidean_decay_of_weighted`. -/
theorem euclidean_decay_of_periodic_weight {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK : IsCompact K) {W : ℝ → E → ℝ} {x y : ℝ → E} {T ν : ℝ}
    (hT : 0 < T)
    (hW_cont : Continuous (Function.uncurry W))
    (hW_per : ∀ t : ℝ, ∀ z : E, W (t + T) z = W t z)
    (hx : ∀ t ≥ 0, x t ∈ K)
    (hA : ∀ t ≥ 0,
      Real.exp (W t (x t)) * ‖x t - y t‖ ≤
        Real.exp (W 0 (x 0)) * ‖x 0 - y 0‖ * Real.exp (-ν * t)) :
    let M := sSup ((fun p : ℝ × E ↦ |W p.1 p.2|) '' (Set.Icc 0 T ×ˢ K))
    ∀ t ≥ 0, ‖x t - y t‖ ≤ Real.exp (2 * M) * ‖x 0 - y 0‖ * Real.exp (-ν * t) := by
  intro M
  have hbdd : BddAbove ((fun p : ℝ × E ↦ |W p.1 p.2|) '' (Set.Icc 0 T ×ˢ K)) :=
    ((isCompact_Icc.prod hK).image hW_cont.abs).bddAbove
  have hW_bd : ∀ t ≥ 0, ∀ z ∈ K, |W t z| ≤ M := by
    intro t _ z hz
    let k : ℤ := ⌊t / T⌋
    let s : ℝ := t - (k : ℝ) * T
    have hs_ge : 0 ≤ s := by
      have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at hmul; dsimp only [s]; linarith
    have hs_lt : s < T := by
      have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
      rw [div_mul_cancel₀ _ hT.ne'] at hmul; dsimp only [s]; linarith
    have hW_eq : W t z = W s z := calc
      W t z = W (s + k • T) z := by congr 1; simp only [s, zsmul_eq_mul]; ring
      _ = W s z := Function.Periodic.zsmul (f := fun u ↦ W u z) (fun u ↦ hW_per u z) k s
    rw [hW_eq]
    exact le_csSup hbdd ⟨(s, z), ⟨⟨hs_ge, hs_lt.le⟩, hz⟩, rfl⟩
  exact euclidean_decay_of_weighted hx hW_bd hA

end EuclideanDecay

/-! ### 4. Euclidean Decay under Time-Varying Riemannian Metrics -/

section RiemannianDecay

/-- Uniform Loewner lower and spectral-norm upper bounds on a real symmetric matrix `M` imply
positive definiteness, a Rayleigh minimum-eigenvalue lower bound, and an explicit upper bound on
`Matrix.condNum M`. -/
theorem riemannian_metric_posDef_and_condNum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} {c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (hM_symm : M.IsSymm)
    (hM_lo : c_lo • (1 : Matrix ι ι ℝ) ≤ M) (hM_hi : ‖M‖ ≤ c_hi) :
    M.PosDef ∧ c_lo ≤ Matrix.minEig M ∧ Matrix.condNum M ≤ c_hi / c_lo := by
  have hmin : c_lo ≤ Matrix.minEig M :=
    (Matrix.le_minEig_iff_smul_one_le (Matrix.isHermitian_iff_isSymm.mpr hM_symm)).mpr hM_lo
  refine ⟨by simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hc_lo).add_posSemidef (Matrix.le_iff.mp hM_lo),
    hmin, ?_⟩
  rw [Matrix.condNum_def]
  exact div_le_div₀ ((norm_nonneg M).trans hM_hi) hM_hi hc_lo hmin

/-- Euclidean decay under a time-varying Riemannian metric:
if `M t z` is symmetric, uniformly positive definite (`c_lo • 1 ≤ M t z` with `0 < c_lo`), and
bounded (`‖M t z‖ ≤ c_hi`) on `K`, and `Matrix.weightedNorm (M t (x t)) (x t - y t)` decays
exponentially at rate `ν : ℝ`, then
`‖x t - y t‖ ≤ Real.sqrt (c_hi / c_lo) * Real.exp (-ν * t) * ‖x 0 - y 0‖` for all `t ≥ 0`. -/
theorem euclidean_decay_of_riemannian {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ ι)} {M : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x y : ℝ → EuclideanSpace ℝ ι} {c_lo c_hi ν : ℝ}
    (hc_lo : 0 < c_lo)
    (hx : ∀ t ≥ 0, x t ∈ K)
    (hM_symm : ∀ t ≥ 0, ∀ z ∈ K, (M t z).IsSymm)
    (hM_lo : ∀ t ≥ 0, ∀ z ∈ K, c_lo • (1 : Matrix ι ι ℝ) ≤ M t z)
    (hM_hi : ∀ t ≥ 0, ∀ z ∈ K, ‖M t z‖ ≤ c_hi)
    (hA : ∀ t ≥ 0,
      Matrix.weightedNorm (M t (x t)) (x t - y t) ≤
        Matrix.weightedNorm (M 0 (x 0)) (x 0 - y 0) * Real.exp (-ν * t)) :
    ∀ t ≥ 0, ‖x t - y t‖ ≤ Real.sqrt (c_hi / c_lo) * Real.exp (-ν * t) * ‖x 0 - y 0‖ := by
  intro t ht
  have h0_info := riemannian_metric_posDef_and_condNum_le hc_lo
    (hM_symm 0 le_rfl (x 0) (hx 0 le_rfl)) (hM_lo 0 le_rfl (x 0) (hx 0 le_rfl))
    (hM_hi 0 le_rfl (x 0) (hx 0 le_rfl))
  have ht_info := riemannian_metric_posDef_and_condNum_le hc_lo
    (hM_symm t ht (x t) (hx t ht)) (hM_lo t ht (x t) (hx t ht))
    (hM_hi t ht (x t) (hx t ht))
  have hc_hi_nn : 0 ≤ c_hi := (norm_nonneg _).trans (hM_hi 0 le_rfl (x 0) (hx 0 le_rfl))
  have hlo_sq : c_lo * ‖x t - y t‖ ^ 2 ≤ Matrix.weightedNorm (M t (x t)) (x t - y t) ^ 2 :=
    (mul_le_mul_of_nonneg_right ht_info.2.1 (sq_nonneg _)).trans
      (Matrix.minEig_mul_norm_sq_le_weightedNorm_sq ht_info.1.posSemidef (x t - y t))
  have hlo : Real.sqrt c_lo * ‖x t - y t‖ ≤ Matrix.weightedNorm (M t (x t)) (x t - y t) := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt hc_lo.le]
    exact Real.sqrt_le_sqrt hlo_sq |>.trans_eq (Real.sqrt_sq (Matrix.weightedNorm_nonneg _ _))
  have hhi_sq : Matrix.weightedNorm (M 0 (x 0)) (x 0 - y 0) ^ 2 ≤ c_hi * ‖x 0 - y 0‖ ^ 2 :=
    (Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq h0_info.1.posSemidef (x 0 - y 0)).trans
      (mul_le_mul_of_nonneg_right (hM_hi 0 le_rfl (x 0) (hx 0 le_rfl)) (sq_nonneg _))
  have hhi : Matrix.weightedNorm (M 0 (x 0)) (x 0 - y 0) ≤ Real.sqrt c_hi * ‖x 0 - y 0‖ := by
    rw [← Real.sqrt_sq (Matrix.weightedNorm_nonneg _ _)]
    exact (Real.sqrt_le_sqrt hhi_sq).trans_eq
      (by rw [Real.sqrt_mul hc_hi_nn, Real.sqrt_sq (norm_nonneg _)])
  have hchain : Real.sqrt c_lo * ‖x t - y t‖ ≤ Real.sqrt c_hi * ‖x 0 - y 0‖ * Real.exp (-ν * t) :=
    hlo.trans ((hA t ht).trans (mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le))
  calc ‖x t - y t‖
      ≤ (Real.sqrt c_hi * ‖x 0 - y 0‖ * Real.exp (-ν * t)) / Real.sqrt c_lo :=
        (le_div_iff₀' (Real.sqrt_pos.mpr hc_lo)).mpr hchain
    _ = (Real.sqrt c_hi / Real.sqrt c_lo) * Real.exp (-ν * t) * ‖x 0 - y 0‖ := by ring
    _ = Real.sqrt (c_hi / c_lo) * Real.exp (-ν * t) * ‖x 0 - y 0‖ := by
        rw [Real.sqrt_div hc_hi_nn]

/-- Euclidean decay under a constant positive-definite Riemannian metric:
specialization of `euclidean_decay_of_riemannian` to a constant metric `M₀.PosDef`, showing the
distortion factor is explicitly `Real.sqrt (Matrix.condNum M₀)`. -/
theorem euclidean_decay_of_const_riemannian {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M₀ : Matrix ι ι ℝ} {x y : ℝ → EuclideanSpace ℝ ι} {ν : ℝ}
    (hM₀ : M₀.PosDef)
    (hA : ∀ t ≥ 0,
      Matrix.weightedNorm M₀ (x t - y t) ≤
        Matrix.weightedNorm M₀ (x 0 - y 0) * Real.exp (-ν * t)) :
    ∀ t ≥ 0,
      ‖x t - y t‖ ≤ Real.sqrt (Matrix.condNum M₀) * Real.exp (-ν * t) * ‖x 0 - y 0‖ := by
  have hcond_eq : ‖M₀‖ / Matrix.minEig M₀ = Matrix.condNum M₀ := (Matrix.condNum_def M₀).symm
  rw [← hcond_eq]
  exact euclidean_decay_of_riemannian (K := Set.univ) (M := fun _ _ ↦ M₀)
    (Matrix.minEig_pos hM₀) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ ↦ Matrix.isHermitian_iff_isSymm.mp hM₀.isHermitian)
    (fun _ _ _ _ ↦ Matrix.minEig_smul_one_le hM₀.isHermitian)
    (fun _ _ _ _ ↦ le_rfl) hA

end RiemannianDecay

end Papers.arxiv_2507_06408

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08347.Variational

import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Constrained Approximation Theorem on $L^p(T, E)$ (Theorem 1)

This module proves **Theorem 1** (`Papers.«arxiv-2512.08347».constrained_approximation_lp`) of
Biagio Ricceri's *A constrained approximation theorem for integral functionals on $L^p$*
(`arXiv:2512.08347`): for any $\sigma$-finite atomless measure space $(T, \mathcal{F}, \mu)$,
separable real Banach space $E$, $p \ge 1$, Carathéodory integrands $f_n \to f$ pointwise with
$|f_n(t, x)| \le M(t) + c\lVert x \rVert^p$ and $|f(t, x)| \le M(t)$ ($M \in L^1(T)$, $c \ge 0$),
if $D = \{t \in T : f(t, \cdot) \text{ has no global extrema}\}$ has positive $\mu$-measure,
then for every $V \in \mathcal{V}(L^p(T, E))$, $u \in V$, and $\lambda_n \to J_f(u)$, there exist
$u_n \in V$ converging to $u$ in $L^p(T, E)$ and $\nu \in \mathbb{N}$ such that
$\int_T f_n(t, u_n(t))\,\mathrm{d}\mu = \lambda_n$ for all $n \ge \nu$.

## Source correspondence

- `approx.tex` (lines 50–108):
  - Theorem 1: `Papers.«arxiv-2512.08347».constrained_approximation_lp`
-/

@[expose] public section

namespace Papers.arxiv_2512_08347

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- **Theorem 1** (`approx.tex`, lines 50–65):
Let $\{f_n\}$ be a sequence of real-valued Carathéodory functions on $T \times E$ such that, for
each $n \in \mathbb{N}$, $|f_n(t, x)| \le M(t) + c\lVert x \rVert^p$ for $\mu$-a.e. $t \in T$ and
all $x \in E$, where $M \in L^1(T)$ and $c \ge 0$. Assume $\{f_n\}$ converges pointwise in
$T \times E$ to a Carathéodory function $f$ such that $|f(t, x)| \le M(t)$ for $\mu$-a.e.
$t \in T$ and all $x \in E$, and that the set
$$D = \{t \in T : f(t, \cdot) \text{ has no global extrema}\}$$
has positive measure. Then, for each $V \in \mathcal{V}(L^p(T, E))$, each $u \in V$, and each
sequence $\{\lambda_n\}$ converging to $\int_T f(t, u(t))\,\mathrm{d}\mu$, there exist a sequence
$\{u_n\}$ in $V$ converging to $u$ and $\nu \in \mathbb{N}$ such that
$$\int_T f_n(t, u_n(t))\,\mathrm{d}\mu = \lambda_n$$
for all $n \ge \nu$. -/
theorem constrained_approximation_lp {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] [IsAtomless μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] {p : ℝ} (hp : 1 ≤ p)
    {f_seq : ℕ → T → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {M : T → ℝ} (hM : Integrable M μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound_seq : ∀ n, ∀ᵐ t ∂μ, ∀ x : E, |f_seq n t x| ≤ M t + c * ‖x‖ ^ p)
    {f : T → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (hlim : ∀ t : T, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (hbound_lim : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < μ (noGlobalExtremaSet f))
    {V : Set (Lp E (ENNReal.ofReal p) μ)} (hV : V ∈ subLipschitzLevelFamily μ p hp E)
    {u : Lp E (ENNReal.ofReal p) μ} (hu : u ∈ V)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (integralFunctional μ p f u))) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∃ (u_seq : ℕ → Lp E (ENNReal.ofReal p) μ) (N : ℕ),
      (∀ n, u_seq n ∈ V) ∧
      Tendsto u_seq atTop (𝓝 u) ∧
      ∀ n ≥ N, integralFunctional μ p (f_seq n) (u_seq n) = lam n := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  obtain ⟨R, C_R, hCR_pos, hR_cont, hR_mem, hR_fix, hR_lip⟩ :=
    exists_lipschitz_retraction_onto_subLipschitzLevelFamily hp hV
  obtain ⟨Ψ, g, L, hg_mem, hLΨ, hLip, rfl⟩ := hV
  have hf_mem : f ∈ caratheodoryIntegrableClass μ p E :=
    caratheodory_mem_caratheodoryIntegrableClass_of_bound hp hf hM
      (hbound_lim.mono fun t ht x ↦
        (ht x).trans (le_add_of_nonneg_right (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg x) p))))
  have h_noext := hasNoGlobalExtrema_integralFunctional hp hf hM hbound_lim hD
  obtain ⟨⟨w_lo, hw_lo⟩, ⟨w_hi, hw_hi⟩⟩ :=
    (hasNoGlobalExtrema_iff_forall_exists_lt_and_gt (integralFunctional μ p f)).mp h_noext u
  let η_lo : ℝ := (integralFunctional μ p f u - integralFunctional μ p f w_lo) / 2
  let η_hi : ℝ := (integralFunctional μ p f w_hi - integralFunctional μ p f u) / 2
  obtain ⟨w_loV, hw_loV, h_abs_lo⟩ :=
    exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt hp
      ⟨Ψ, g, L, hg_mem, hLΨ, hLip, rfl⟩ hf_mem.2 hM hbound_lim w_lo (by positivity : 0 < η_lo)
  obtain ⟨w_hiV, hw_hiV, h_abs_hi⟩ :=
    exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt hp
      ⟨Ψ, g, L, hg_mem, hLΨ, hLip, rfl⟩ hf_mem.2 hM hbound_lim w_hi (by positivity : 0 < η_hi)
  have hJ_loV : integralFunctional μ p f w_loV < integralFunctional μ p f u := by
    dsimp only [η_lo] at h_abs_lo
    linarith [(abs_lt.mp h_abs_lo).2]
  have hJ_hiV : integralFunctional μ p f u < integralFunctional μ p f w_hiV := by
    dsimp only [η_hi] at h_abs_hi
    linarith [(abs_lt.mp h_abs_hi).1]
  have h_stage : ∀ k : ℕ, ∃ N_k : ℕ,
      ∀ n ≥ N_k, ∃ v : Lp E (ENNReal.ofReal p) μ,
        Ψ v = integralFunctional μ p g v ∧
        ‖v - u‖ < (1 : ℝ) / (k + 1) ∧
        integralFunctional μ p (f_seq n) v = lam n := by
    intro k
    let δ_k : ℝ := (1 : ℝ) / ((k + 1 : ℕ) * C_R)
    have hδ_k : 0 < δ_k := by positivity
    obtain ⟨v_lo, hv_lo_mem, hv_lo_norm, hv_lo_J⟩ :=
      exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt hp
        Ψ g hg_mem hf_mem.2 hu hw_loV hJ_loV hδ_k
    obtain ⟨v_hi, hv_hi_mem, hv_hi_norm, hv_hi_J⟩ :=
      exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_gt hp
        Ψ g hg_mem hf_mem.2 hu hw_hiV hJ_hiV hδ_k
    have htend_lo : Tendsto (fun n ↦ integralFunctional μ p (f_seq n) v_lo)
        atTop (𝓝 (integralFunctional μ p f v_lo)) :=
      tendsto_integralFunctional_of_pointwise hp hf_seq hM hbound_seq hlim v_lo
    have htend_hi : Tendsto (fun n ↦ integralFunctional μ p (f_seq n) v_hi)
        atTop (𝓝 (integralFunctional μ p f v_hi)) :=
      tendsto_integralFunctional_of_pointwise hp hf_seq hM hbound_seq hlim v_hi
    have hev_lo : ∀ᶠ n in atTop, integralFunctional μ p (f_seq n) v_lo ≤ lam n :=
      (htend_lo.eventually_lt hlam hv_lo_J).mono fun _ h ↦ h.le
    have hev_hi : ∀ᶠ n in atTop, lam n ≤ integralFunctional μ p (f_seq n) v_hi :=
      (hlam.eventually_lt htend_hi hv_hi_J).mono fun _ h ↦ h.le
    obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
    refine ⟨N_k, fun n hn ↦ ?_⟩
    obtain ⟨h_lo_le, h_hi_ge⟩ := hN_k n hn
    let γ : ℝ → Lp E (ENNReal.ofReal p) μ :=
      fun s ↦ R ((1 - s) • v_lo + s • v_hi)
    have hγ_cont : Continuous γ :=
      hR_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hfn_cont : Continuous (integralFunctional μ p (f_seq n)) :=
      continuous_integralFunctional_of_bound hp (hf_seq n) hM (hbound_seq n)
    have h_comp_cont : Continuous (fun s ↦ integralFunctional μ p (f_seq n) (γ s)) :=
      hfn_cont.comp hγ_cont
    have hγ0 : γ 0 = v_lo := by
      dsimp only [γ]
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact hR_fix v_lo hv_lo_mem
    have hγ1 : γ 1 = v_hi := by
      dsimp only [γ]
      rw [sub_self, zero_smul, one_smul, zero_add]
      exact hR_fix v_hi hv_hi_mem
    have hiv : lam n ∈ (fun s ↦ integralFunctional μ p (f_seq n) (γ s)) '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one (h_comp_cont.continuousOn.mono (subset_univ _))
        ⟨by rw [hγ0]; exact h_lo_le, by rw [hγ1]; exact h_hi_ge⟩
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hiv
    refine ⟨γ s₀, hR_mem _, ?_, hs₀_eq⟩
    have hu_fix : R u = u := hR_fix u hu
    have h_seg_norm : ‖((1 - s₀) • v_lo + s₀ • v_hi) - u‖ < δ_k := by
      have hs0 : 0 ≤ s₀ := hs₀_mem.1
      have hs1 : 0 ≤ 1 - s₀ := sub_nonneg.mpr hs₀_mem.2
      have h_eq : ((1 - s₀) • v_lo + s₀ • v_hi) - u =
          (1 - s₀) • (v_lo - u) + s₀ • (v_hi - u) := by
        module
      rw [h_eq]
      calc ‖(1 - s₀) • (v_lo - u) + s₀ • (v_hi - u)‖
          ≤ ‖(1 - s₀) • (v_lo - u)‖ + ‖s₀ • (v_hi - u)‖ := norm_add_le _ _
        _ = (1 - s₀) * ‖v_lo - u‖ + s₀ * ‖v_hi - u‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hs1, abs_of_nonneg hs0]
        _ < (1 - s₀) * δ_k + s₀ * δ_k := by
            rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
            · simp [hv_lo_norm]
            · rcases eq_or_lt_of_le hs₀_mem.2 with rfl | hs1_lt
              · simp [hv_hi_norm]
              · exact add_lt_add (mul_lt_mul_of_pos_left hv_lo_norm (sub_pos.mpr hs1_lt))
                  (mul_lt_mul_of_pos_left hv_hi_norm hs0_pos)
        _ = δ_k := by ring
    calc ‖γ s₀ - u‖ = ‖R ((1 - s₀) • v_lo + s₀ • v_hi) - R u‖ := by rw [hu_fix]
      _ ≤ C_R * ‖((1 - s₀) • v_lo + s₀ • v_hi) - u‖ := hR_lip _ _
      _ < C_R * δ_k := mul_lt_mul_of_pos_left h_seg_norm hCR_pos
      _ = (1 : ℝ) / (k + 1) := by
          dsimp only [δ_k]
          push_cast
          field_simp [hCR_pos.ne']
  choose N_raw hN_raw using h_stage
  let M_seq : ℕ → ℕ := Nat.rec (N_raw 0) (fun k prev ↦ max (prev + 1) (N_raw (k + 1)))
  have hM_strict : StrictMono M_seq := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [M_seq]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k, N_raw k ≤ M_seq k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let choice_fn : ℕ → ℕ → Lp E (ENNReal.ofReal p) μ := fun k n ↦
    @dite _ (M_seq k ≤ n) (Nat.decLe _ _)
      (fun hn ↦ Classical.choose (hN_raw k n ((hM_ge k).trans hn))) (fun _ ↦ u)
  have hchoice_spec : ∀ k n, M_seq k ≤ n →
      Ψ (choice_fn k n) = integralFunctional μ p g (choice_fn k n) ∧
      ‖choice_fn k n - u‖ < (1 : ℝ) / (k + 1) ∧
      integralFunctional μ p (f_seq n) (choice_fn k n) = lam n := fun k n hn ↦ by
    dsimp only [choice_fn]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (hN_raw k n ((hM_ge k).trans hn))
  let stage : ℕ → ℕ := fun n ↦
    sSup {k : ℕ | M_seq k ≤ n}
  have h_stage_le : ∀ n, M_seq 0 ≤ n →
      M_seq (stage n) ≤ n ∧ ∀ k, M_seq k ≤ n → k ≤ stage n := by
    intro n hn0
    let S : Set ℕ := {k : ℕ | M_seq k ≤ n}
    have hS_ne : S.Nonempty := ⟨0, hn0⟩
    have hS_bdd : BddAbove S := ⟨n, fun k (hk : M_seq k ≤ n) ↦
      (hM_strict.id_le k).trans hk⟩
    exact ⟨Nat.sSup_mem hS_ne hS_bdd, fun k hk ↦ le_csSup hS_bdd hk⟩
  let u_seq : ℕ → Lp E (ENNReal.ofReal p) μ := fun n ↦
    @dite _ (M_seq 0 ≤ n) (Nat.decLe _ _) (fun _ ↦ choice_fn (stage n) n) (fun _ ↦ u)
  refine ⟨u_seq, M_seq 0, fun n ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp only [u_seq]
    rcases le_or_gt (M_seq 0) n with hn0 | hn0
    · rw [dite_eq_left hn0]
      exact (hchoice_spec (stage n) n (h_stage_le n hn0).1).1
    · rw [dite_eq_right hn0.not_ge]
      exact hu
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Metric.tendsto_atTop] at htend0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := htend0 ε hε
    refine ⟨M_seq K, fun n hn ↦ ?_⟩
    have hn0 : M_seq 0 ≤ n := (hM_strict.monotone (Nat.zero_le K)).trans hn
    have hst := h_stage_le n hn0
    have hK_le : K ≤ stage n := hst.2 K hn
    have h_norm : ‖u_seq n - u‖ < (1 : ℝ) / (stage n + 1) := by
      dsimp only [u_seq]
      rw [dite_eq_left hn0]
      exact (hchoice_spec (stage n) n hst.1).2.1
    have h_small : (1 : ℝ) / (stage n + 1) < ε := by
      have hK_dist := hK (stage n) hK_le
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hK_dist
      exact hK_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact h_norm.trans h_small
  · dsimp only [u_seq]
    rw [dite_eq_left hn]
    exact (hchoice_spec (stage n) n (h_stage_le n hn).1).2.2

end Papers.arxiv_2512_08347

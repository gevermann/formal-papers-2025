module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemayehu Negash, Meaza Bogale, "Weakly
   Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions",
   arXiv:2507.00035 (v1), https://arxiv.org/abs/2507.00035v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00035.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Section 2 & 3 Control-Function Lemmas and Master Hybrid Contraction Engine

This module formalizes the control-function majorization lemmas from Section 2 (Lemmas 2.8, 2.9,
and 2.10, pp. 4–5) together with the reusable alternating Picard-sequence and hybrid-contraction
fixed-point engine underlying Sections 2, 3, and 4 of Alemayehu Negash and Meaza Bogale,
*"Weakly Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions"*
(`arXiv:2507.00035v1`):

* **Lemma 2.8** (`lemma_2_8_usc_lt_continuous`, Sastry et al. 2003, Remark 1, p. 18): any upper
  semicontinuous function $\alpha : (0, \infty) \to [0, 1)$ is majorized on $(0, \infty)$ by a
  continuous function $\beta : (0, \infty) \to [0, 1)$.
* **Lemma 2.9** (`lemma_2_9_continuous_control`, Sastry et al. 2003): any continuous function
  $\varphi : [0, \infty) \to [0, \infty)$ satisfying $\varphi(t) < t$ for all $t > 0$ is majorized
  on $[0, \infty)$ by a continuous monotone control function $\psi : [0, \infty) \to [0, \infty)$
  (`IsControlFunction ψ`).
* **Lemma 2.10** (`lemma_2_10_usc_control_pos`, `lemma_2_10_usc_control`, Krishna Murthy 2006)
  and its $t = 0$ boundary analysis (`errata_lemma_2_10_counterexample_at_zero`): any upper
  semicontinuous control function $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ with
  $\varphi(t) < t$ for all $t > 0$ is majorized on $(0, \infty)$ by a continuous monotone control
  function $\psi$, and on all of $[0, \infty)$ whenever $\varphi(0) = 0$; whereas if
  $\varphi(0) > 0$, no continuous control function $\psi$ with $\psi(t) < t$ ($t > 0$) can satisfy
  $\varphi(0) \le \psi(0)$ because continuity forces $\psi(0) = 0$.
* **Master Hybrid Contraction Engine** (`IsControlFunction.antitone_and_tendsto_zero`,
  `exists_alternating_picard_seq`, `cauchySeq_alternating_picard_of_hybridMax_control`,
  `exists_coincidence_of_hybridMax_control`, `unique_commonFixedPt_of_hybridMax_control`,
  `unique_commonFixedPt_of_pairMax_control`,
  `unique_commonFixedPt_of_pairMax_control_image_subset`): alternating sequence construction,
  consecutive step decay, Cauchy extraction, coincidence points in $K$, and existence and
  uniqueness of a common fixed point under weak compatibility.
-/

public noncomputable section

namespace Papers.arxiv_2507_00035

open Filter Topology Set Function

variable {X : Type*}

/-! ## Section 2: Control-Function Majorization Lemmas (Lemmas 2.8, 2.9, 2.10) -/

/-- Lemma 2.8 (Sastry et al. 2003, Remark 1, p. 18; Section 2, p. 4, l. 241):
if $\alpha : (0, \infty) \to [0, 1)$ is upper semicontinuous on $(0, \infty)$, then there exists a
continuous function $\beta : (0, \infty) \to [0, 1)$ such that $\alpha(t) \le \beta(t)$ for all
$t \in (0, \infty)$. -/
theorem lemma_2_8_usc_lt_continuous {α : ℝ → ℝ}
    (hα_maps : MapsTo α (Ioi 0) (Ico 0 1))
    (hα_usc : UpperSemicontinuousOn α (Ioi 0)) :
    ∃ β : ℝ → ℝ,
      MapsTo β (Ioi 0) (Ico 0 1) ∧
      ContinuousOn β (Ioi 0) ∧
      ∀ t > 0, α t ≤ β t := by
  classical
  let J : ℕ → Set ℝ := fun n ↦ Icc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)
  have hJ_pos : ∀ n : ℕ, 0 < (n : ℝ) + 2 := fun n ↦ by positivity
  have hJ_sub : ∀ n : ℕ, J n ⊆ Ioi 0 := by
    intro n t ht
    have hinv : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr (hJ_pos n)
    exact lt_of_lt_of_le hinv ht.1
  have hJ_ne : ∀ n : ℕ, (J n).Nonempty := by
    intro n
    refine ⟨1, ?_, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_of_lt (hJ_pos n))
  have hmax : ∀ n : ℕ, ∃ x ∈ J n, IsMaxOn α (J n) x := fun n ↦
    (hα_usc.mono (hJ_sub n)).exists_isMaxOn (hJ_ne n) isCompact_Icc
  choose x hx_mem hx_max using hmax
  let m : ℕ → ℝ := fun n ↦ α (x n)
  have hm_mem : ∀ n : ℕ, m n ∈ Ico (0 : ℝ) 1 := fun n ↦ hα_maps (hJ_sub n (hx_mem n))
  have hm_nonneg : ∀ n : ℕ, 0 ≤ m n := fun n ↦ (hm_mem n).1
  have hm_lt_one : ∀ n : ℕ, m n < 1 := fun n ↦ (hm_mem n).2
  have hm_ge : ∀ n : ℕ, ∀ t ∈ J n, α t ≤ m n := fun n t ht ↦ hx_max n ht
  let d : ℕ → ℝ := Nat.rec (1 - m 0) (fun k dk ↦ min dk (1 - m (k + 1)))
  have hd_pos : ∀ k : ℕ, 0 < d k := by
    intro k
    induction k with
    | zero => exact sub_pos.mpr (hm_lt_one 0)
    | succ k ih => exact lt_min ih (sub_pos.mpr (hm_lt_one (k + 1)))
  have hd_le_one : ∀ k : ℕ, d k ≤ 1 := by
    intro k
    induction k with
    | zero =>
      change 1 - m 0 ≤ 1
      linarith [hm_nonneg 0]
    | succ k ih => exact le_trans (min_le_left _ _) ih
  have hd_anti : Antitone d :=
    antitone_nat_of_succ_le fun _ ↦ min_le_left _ _
  have hd_le_self : ∀ k : ℕ, d k ≤ 1 - m k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hd_le_of_le : ∀ {n k : ℕ}, n ≤ k → d k ≤ 1 - m n := fun {n k} hnk ↦
    le_trans (hd_anti hnk) (hd_le_self n)
  let cutoff : ℕ → ℝ → ℝ := fun k s ↦ min 1 (max 0 ((k : ℝ) - s))
  have hcut_nonneg : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ cutoff k s :=
    fun _ _ ↦ le_min zero_le_one (le_max_left 0 _)
  have hcut_le_one : ∀ k : ℕ, ∀ s : ℝ, cutoff k s ≤ 1 :=
    fun _ _ ↦ min_le_left 1 _
  have hcut_cont : ∀ k : ℕ, Continuous (cutoff k) := fun k ↦
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
  let u : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun _ ↦ by positivity
  have hu_pos : ∀ k : ℕ, 0 < u k := fun _ ↦ by positivity
  have hu_hasSum : HasSum u (1 / 2 : ℝ) := by
    have h1 := hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ 2)
    have h2 : (2 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    have hfun : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2) = u :=
      funext fun k ↦ by simp only [u, pow_add]
    rwa [hfun, h2] at h1
  have hu_summable : Summable u := hu_hasSum.summable
  have hu_tsum : ∑' k : ℕ, u k = 1 / 2 := hu_hasSum.tsum_eq
  let w : ℕ → ℝ → ℝ := fun k s ↦ d k * u k * cutoff k s
  have hw_nonneg : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ w k s := fun k s ↦
    mul_nonneg (mul_nonneg (le_of_lt (hd_pos k)) (hu_nonneg k)) (hcut_nonneg k s)
  have hw_le_u : ∀ k : ℕ, ∀ s : ℝ, w k s ≤ u k := fun k s ↦ by
    calc d k * u k * cutoff k s
        ≤ 1 * u k * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hd_le_one k) (hu_nonneg k))
            (hcut_le_one k s) (hcut_nonneg k s) (by positivity)
      _ = u k := by ring
  have hw_norm : ∀ k : ℕ, ∀ s : ℝ, ‖w k s‖ ≤ u k := fun k s ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg k s)]
    exact hw_le_u k s
  have hw_cont : ∀ k : ℕ, Continuous (w k) := fun k ↦
    continuous_const.mul (hcut_cont k)
  let δ : ℝ → ℝ := fun s ↦ ∑' k : ℕ, w k s
  have hδ_cont : Continuous δ :=
    continuous_tsum hw_cont hu_summable hw_norm
  have hw_summable : ∀ s : ℝ, Summable (fun k ↦ w k s) := fun s ↦
    Summable.of_nonneg_of_le (fun k ↦ hw_nonneg k s) (fun k ↦ hw_le_u k s) hu_summable
  have hδ_pos : ∀ {s : ℝ}, 0 ≤ s → 0 < δ s := by
    intro s hs
    let n := Nat.floor s
    have hlt : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
    have hcut_eq : cutoff (n + 2) s = 1 := by
      have hge : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - s := by
        push_cast
        linarith
      exact min_eq_left (le_trans hge (le_max_right 0 _))
    have hw_pos : 0 < w (n + 2) s := by
      simp only [w, hcut_eq, mul_one]
      exact mul_pos (hd_pos (n + 2)) (hu_pos (n + 2))
    exact lt_of_lt_of_le hw_pos
      ((hw_summable s).le_tsum (n + 2) fun k _ ↦ hw_nonneg k s)
  have hδ_le : ∀ {s : ℝ}, 0 ≤ s → δ s ≤ 1 - m (Nat.floor s) := by
    intro s hs
    let n := Nat.floor s
    have h1m_nonneg : 0 ≤ 1 - m n := sub_nonneg.mpr (le_of_lt (hm_lt_one n))
    have hterm : ∀ k : ℕ, w k s ≤ (1 - m n) * u k := by
      intro k
      by_cases hkn : k ≤ n
      · have hks : (k : ℝ) ≤ s :=
          le_trans (Nat.cast_le.mpr hkn) (Nat.floor_le hs)
        have hcut0 : cutoff k s = 0 := by
          simp only [cutoff, max_eq_left (sub_nonpos.mpr hks), min_eq_right zero_le_one]
        simp only [w, hcut0, mul_zero]
        exact mul_nonneg h1m_nonneg (hu_nonneg k)
      · have hnk : n ≤ k := le_of_not_ge hkn
        calc d k * u k * cutoff k s
            ≤ (1 - m n) * u k * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hd_le_of_le hnk) (hu_nonneg k))
                (hcut_le_one k s) (hcut_nonneg k s) (mul_nonneg h1m_nonneg (hu_nonneg k))
          _ = (1 - m n) * u k := mul_one _
    calc δ s
        ≤ ∑' k : ℕ, (1 - m n) * u k :=
          (hw_summable s).tsum_le_tsum hterm (hu_summable.mul_left (1 - m n))
      _ = (1 - m n) * ∑' k : ℕ, u k := tsum_mul_left
      _ = (1 - m n) * (1 / 2) := by rw [hu_tsum]
      _ ≤ 1 - m n := by linarith
  let β : ℝ → ℝ := fun t ↦ 1 - δ (t + 1 / t)
  have hβ_cont : ContinuousOn β (Ioi 0) := by
    have harg : ContinuousOn (fun t : ℝ ↦ t + 1 / t) (Ioi 0) :=
      continuousOn_id.add (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht)
    exact continuousOn_const.sub (hδ_cont.comp_continuousOn harg)
  have hβ_bound : ∀ t > 0, α t ≤ β t ∧ β t < 1 := by
    intro t ht
    let s : ℝ := t + 1 / t
    have hs_pos : 0 < s := by positivity
    let n : ℕ := Nat.floor s
    have hs_lt : s < (n : ℝ) + 2 := by
      have h1 : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
      linarith
    have ht_le : t ≤ (n : ℝ) + 2 := by
      have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht
      linarith
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ t := by
      have h1 : 1 / t ≤ (n : ℝ) + 2 := by linarith
      have h2 : 1 ≤ ((n : ℝ) + 2) * t := (div_le_iff₀ ht).mp h1
      exact (div_le_iff₀ (hJ_pos n)).mpr (by linarith)
    have ht_mem : t ∈ J n := ⟨hinv_le, ht_le⟩
    have hα_le_m : α t ≤ m n := hm_ge n t ht_mem
    have hδ_le_m : δ s ≤ 1 - m n := hδ_le (le_of_lt hs_pos)
    have hδ_pos_s : 0 < δ s := hδ_pos (le_of_lt hs_pos)
    refine ⟨?_, ?_⟩
    · dsimp only [β, s, n] at hδ_le_m ⊢
      linarith
    · dsimp only [β, s]
      linarith
  refine ⟨β, ?_, hβ_cont, fun t ht ↦ (hβ_bound t ht).1⟩
  intro t ht
  exact ⟨le_trans (hα_maps ht).1 (hβ_bound t ht).1, (hβ_bound t ht).2⟩

/-- Lemma 2.9 (Sastry et al. 2003; Section 2, p. 4, l. 245):
if $\varphi : [0, \infty) \to [0, \infty)$ is continuous on $[0, \infty)$ and satisfies
$\varphi(t) < t$ for all $t \in (0, \infty)$, then there exists a monotonically increasing
continuous control function $\psi : [0, \infty) \to [0, \infty)$ (`IsControlFunction ψ`) such that
$\varphi(t) \le \psi(t)$ for all $t \ge 0$ and $\psi(t) < t$ for all $t > 0$. -/
theorem lemma_2_9_continuous_control {φ : ℝ → ℝ}
    (hφ_maps : MapsTo φ (Ici 0) (Ici 0))
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_lt : ∀ t > 0, φ t < t) :
    ∃ ψ : ℝ → ℝ, IsControlFunction ψ ∧ ∀ t ≥ 0, φ t ≤ ψ t := by
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hφ0 : φ 0 = 0 := by
    have h0_nn : 0 ≤ φ 0 := hφ_maps h0_mem
    by_contra hne
    have hpos : 0 < φ 0 := lt_of_le_of_ne h0_nn (Ne.symm hne)
    have hε : 0 < φ 0 / 2 := half_pos hpos
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hφ_cont 0 h0_mem) (φ 0 / 2) hε
    let t : ℝ := min (δ / 2) (φ 0 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) hε
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hφt_dist : dist (φ t) (φ 0) < φ 0 / 2 := hδ (le_of_lt ht_pos) ht_dist
    rw [Real.dist_eq] at hφt_dist
    have hlow : φ 0 / 2 < φ t := by linarith [(abs_lt.mp hφt_dist).1]
    have hlt_t : φ t < t := hφ_lt t ht_pos
    have ht_le : t ≤ φ 0 / 2 := min_le_right _ _
    linarith
  let ψ : ℝ → ℝ := fun t ↦ sSup (φ '' Icc 0 (max 0 t))
  have hIcc_ne : ∀ t : ℝ, (φ '' Icc 0 (max 0 t)).Nonempty :=
    fun t ↦ ⟨φ 0, mem_image_of_mem φ ⟨le_rfl, le_max_left 0 t⟩⟩
  have hIcc_comp : ∀ t : ℝ, IsCompact (φ '' Icc 0 (max 0 t)) := fun t ↦
    isCompact_Icc.image_of_continuousOn (hφ_cont.mono Icc_subset_Ici_self)
  have hIcc_bdd : ∀ t : ℝ, BddAbove (φ '' Icc 0 (max 0 t)) :=
    fun t ↦ (hIcc_comp t).bddAbove
  have hψ_attains : ∀ {t : ℝ}, 0 ≤ t → ∃ x ∈ Icc 0 t, ψ t = φ x := by
    intro t ht
    have hmem : ψ t ∈ φ '' Icc 0 (max 0 t) := (hIcc_comp t).sSup_mem (hIcc_ne t)
    rw [max_eq_right ht] at hmem
    rcases hmem with ⟨x, hx, hφx⟩
    exact ⟨x, hx, hφx.symm⟩
  have hφ_le_ψ : ∀ {t : ℝ}, 0 ≤ t → φ t ≤ ψ t := by
    intro t ht
    exact le_csSup (hIcc_bdd t) (mem_image_of_mem φ ⟨ht, le_max_right 0 t⟩)
  have hψ_maps : MapsTo ψ (Ici 0) (Ici 0) := by
    intro t ht
    exact le_trans (hφ_maps ht) (hφ_le_ψ ht)
  have hψ_mono : MonotoneOn ψ (Ici 0) := by
    intro a ha b hb hab
    exact csSup_le_csSup (hIcc_bdd b) (hIcc_ne a)
      (image_mono (Icc_subset_Icc_right (max_le_max_left 0 hab)))
  have hψ_lt : ∀ t > 0, ψ t < t := by
    intro t ht
    obtain ⟨x, ⟨hx0, hxt⟩, hψx⟩ := hψ_attains (le_of_lt ht)
    rw [hψx]
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simpa only [hφ0] using ht
    · exact lt_of_lt_of_le (hφ_lt x hx_pos) hxt
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    intro t₀ (ht₀ : 0 ≤ t₀)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hu : UniformContinuousOn φ (Icc 0 (t₀ + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hφ_cont.mono Icc_subset_Ici_self)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, ?_⟩
    intro t (ht : 0 ≤ t) hdist
    have hdist_δ₁ : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist_one : dist t t₀ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
    have ht_le_top : t ≤ t₀ + 1 := by
      rw [Real.dist_eq] at hdist_one
      linarith [(abs_lt.mp hdist_one).2]
    have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ + 1 → b - a < δ₁ →
        ψ b - ψ a < ε := by
      intro a b ha hab hb hba
      obtain ⟨x, ⟨hx0, hxb⟩, hψb⟩ := hψ_attains (le_trans ha hab)
      by_cases hxa : x ≤ a
      · have hφx_le : φ x ≤ ψ a :=
          le_csSup (hIcc_bdd a) (mem_image_of_mem φ ⟨hx0, le_trans hxa (le_max_right 0 a)⟩)
        linarith
      · push Not at hxa
        have hx_mem : x ∈ Icc 0 (t₀ + 1) := ⟨hx0, le_trans hxb hb⟩
        have ha_mem : a ∈ Icc 0 (t₀ + 1) := ⟨ha, le_trans hab hb⟩
        have hxa_dist : dist x a < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxa)]
          linarith
        have hφ_close : dist (φ x) (φ a) < ε := hδ₁ x hx_mem a ha_mem hxa_dist
        rw [Real.dist_eq] at hφ_close
        have hφa_le : φ a ≤ ψ a := hφ_le_ψ ha
        linarith [(abs_lt.mp hφ_close).2]
    rcases le_total t t₀ with htt₀ | ht₀t
    · have hle : ψ t ≤ ψ t₀ := hψ_mono ht ht₀ htt₀
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hba : t₀ - t < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htt₀)] at hdist_δ₁
        exact hdist_δ₁
      exact hstep ht htt₀ (by linarith) hba
    · have hle : ψ t₀ ≤ ψ t := hψ_mono ht₀ ht ht₀t
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hba : t - t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀t)] at hdist_δ₁
        exact hdist_δ₁
      exact hstep ht₀ ht₀t ht_le_top hba
  exact ⟨ψ, isControlFunction_iff.mpr ⟨hψ_maps, hψ_mono, hψ_cont, hψ_lt⟩, fun t ht ↦ hφ_le_ψ ht⟩

/-- Lemma 2.10 on $(0, \infty)$ (Krishna Murthy 2006; Section 2, p. 4, ll. 249–255):
for any upper semicontinuous control function $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ with
$\varphi(t) < t$ for all $t > 0$, following the paper's proof via Lemmas 2.8 and 2.9 yields a
continuous monotone control function $\psi : \mathbb{R}_+ \to \mathbb{R}_+$ (`IsControlFunction ψ`)
such that $\varphi(t) \le \psi(t)$ for all $t > 0$. -/
theorem lemma_2_10_usc_control_pos {φ : ℝ → ℝ} (hφ : IsUSCControlFunction φ) :
    ∃ ψ : ℝ → ℝ, IsControlFunction ψ ∧ ∀ t > 0, φ t ≤ ψ t := by
  rcases isUSCControlFunction_iff.mp hφ with ⟨hφ_maps, hφ_usc, hφ_lt⟩
  let α : ℝ → ℝ := fun t ↦ φ t / t
  have hα_maps : MapsTo α (Ioi 0) (Ico 0 1) := by
    intro t (ht : 0 < t)
    refine ⟨div_nonneg (hφ_maps (le_of_lt ht)) (le_of_lt ht), ?_⟩
    exact (div_lt_one ht).mpr (hφ_lt t ht)
  have hα_usc : UpperSemicontinuousOn α (Ioi 0) := by
    intro t (ht : 0 < t) y hy
    have hφt_nn : 0 ≤ φ t := hφ_maps (le_of_lt ht)
    have hφt_lt : φ t < y * t := (div_lt_iff₀ ht).mp hy
    let m : ℝ := (φ t + y * t) / 2
    have hφt_lt_m : φ t < m := by dsimp only [m]; linarith
    have hm_div_lt : m / t < y := (div_lt_iff₀ ht).mpr (by dsimp only [m]; linarith)
    have hev_φ : ∀ᶠ t' in 𝓝[Ioi 0] t, φ t' < m :=
      nhdsWithin_mono t Ioi_subset_Ici_self (hφ_usc t (le_of_lt ht) m hφt_lt_m)
    have hcont_div : ContinuousAt (fun t' : ℝ ↦ m / t') t :=
      continuousAt_const.div continuousAt_id (ne_of_gt ht)
    have hev_div : ∀ᶠ t' in 𝓝[Ioi 0] t, m / t' < y :=
      eventually_nhdsWithin_of_eventually_nhds
        (hcont_div.eventually (isOpen_Iio.mem_nhds hm_div_lt))
    filter_upwards [hev_φ, hev_div, self_mem_nhdsWithin] with t' h1 h2 (ht' : 0 < t')
    exact lt_trans ((div_lt_div_iff_of_pos_right ht').mpr h1) h2
  obtain ⟨β, hβ_maps, hβ_cont, hαβ⟩ := lemma_2_8_usc_lt_continuous hα_maps hα_usc
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t * β t
  have hg_maps : MapsTo g (Ici 0) (Ici 0) := by
    intro t (ht : 0 ≤ t)
    dsimp only [g]
    split_ifs with hle
    · exact le_rfl
    · push Not at hle
      exact mul_nonneg ht (hβ_maps hle).1
  have hg_lt : ∀ t > 0, g t < t := by
    intro t ht
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    simp only [g, hnot, ↓reduceIte]
    calc t * β t < t * 1 := mul_lt_mul_of_pos_left (hβ_maps ht).2 ht
      _ = t := mul_one t
  have hg_cont : ContinuousOn g (Ici 0) := by
    intro t₀ (ht₀ : 0 ≤ t₀)
    rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun t (ht : 0 ≤ t) hdist ↦ ?_⟩
      have hg0 : g 0 = 0 := by simp [g]
      have hgt_le : g t ≤ t := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp [g]
        · exact le_of_lt (hg_lt t hpos)
      have hgt_nn : 0 ≤ g t := hg_maps ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
      rw [Real.dist_eq, hg0, sub_zero, abs_of_nonneg hgt_nn]
      exact lt_of_le_of_lt hgt_le hdist
    · have hcont_mul : ContinuousWithinAt (fun t : ℝ ↦ t * β t) (Ioi 0) t₀ :=
        (continuousWithinAt_id.mul (hβ_cont t₀ ht₀_pos))
      have hcont_at : ContinuousAt (fun t : ℝ ↦ t * β t) t₀ :=
        hcont_mul.continuousAt (isOpen_Ioi.mem_nhds ht₀_pos)
      have heq : g =ᶠ[𝓝 t₀] fun t : ℝ ↦ t * β t := by
        filter_upwards [isOpen_Ioi.mem_nhds ht₀_pos] with t (ht : 0 < t)
        simp [g, not_le.mpr ht]
      exact (hcont_at.congr heq.symm).continuousWithinAt
  obtain ⟨ψ, hψ, hgψ⟩ := lemma_2_9_continuous_control hg_maps hg_cont hg_lt
  refine ⟨ψ, hψ, fun t ht ↦ ?_⟩
  have hφ_le_g : φ t ≤ g t := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    simp only [g, hnot, ↓reduceIte]
    have h1 := (div_le_iff₀ ht).mp (hαβ t ht)
    linarith
  exact le_trans hφ_le_g (hgψ t (le_of_lt ht))

/-- Lemma 2.10 on $[0, \infty)$ (Krishna Murthy 2006; Section 2, p. 4, l. 249):
if $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ is an upper semicontinuous control function with
$\varphi(0) = 0$ and $\varphi(t) < t$ for all $t > 0$, then there exists a continuous monotone
control function $\psi : \mathbb{R}_+ \to \mathbb{R}_+$ (`IsControlFunction ψ`) such that
$\varphi(t) \le \psi(t)$ for all $t \ge 0$. -/
theorem lemma_2_10_usc_control {φ : ℝ → ℝ} (hφ : IsUSCControlFunction φ) (hφ0 : φ 0 = 0) :
    ∃ ψ : ℝ → ℝ, IsControlFunction ψ ∧ ∀ t ≥ 0, φ t ≤ ψ t := by
  obtain ⟨ψ, hψ, hle_pos⟩ := lemma_2_10_usc_control_pos hφ
  refine ⟨ψ, hψ, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hφ0]
    exact hψ.nonneg le_rfl
  · exact hle_pos t hpos

/-- Boundary counterexample at $t = 0$ for Lemma 2.10 (documented in
`README.md#formalization-notes`):
the function $\varphi(t) = 1$ for $t = 0$ and $\varphi(t) = 0$ for $t \ne 0$ satisfies
`IsUSCControlFunction φ` (it maps $[0, \infty)$ into $[0, \infty)$, is upper semicontinuous on
$[0, \infty)$, and satisfies $\varphi(t) = 0 < t$ for all $t > 0$), yet no control function $\psi$
(`IsControlFunction ψ`) can satisfy $\varphi(t) \le \psi(t)$ at $t = 0$ because any such $\psi$ has
$\psi(0) = 0 < 1 = \varphi(0)$. -/
theorem errata_lemma_2_10_counterexample_at_zero :
    ∃ φ : ℝ → ℝ, IsUSCControlFunction φ ∧
      ¬ ∃ ψ : ℝ → ℝ, IsControlFunction ψ ∧ ∀ t ≥ 0, φ t ≤ ψ t := by
  let φ : ℝ → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ_pos : ∀ {t : ℝ}, 0 < t → φ t = 0 := fun {t} ht ↦
    indicator_of_notMem (mem_singleton_iff.not.mpr (ne_of_gt ht)) _
  refine ⟨φ, isUSCControlFunction_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t (ht : 0 ≤ t)
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [hφ0]
    · simp [hφ_pos hpos]
  · intro t (ht : 0 ≤ t) y hy
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hφ0] at hy
      refine Filter.Eventually.of_forall fun t' ↦ ?_
      by_cases ht'0 : t' = 0
      · subst ht'0; rwa [hφ0]
      · have h0 : φ t' = 0 := indicator_of_notMem (mem_singleton_iff.not.mpr ht'0) _
        linarith
    · rw [hφ_pos hpos] at hy
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (isOpen_Ioi.mem_nhds hpos)] with t' (ht' : 0 < t')
      rwa [hφ_pos ht']
  · intro t ht
    rwa [hφ_pos ht]
  · rintro ⟨ψ, hψ, hle⟩
    have h0 := hle 0 le_rfl
    rw [hφ0, hψ.map_zero] at h0
    linarith

/-! ## Master Hybrid Contraction Engine (Sections 2, 3, and 4) -/

/-- If a nonnegative real sequence $(\alpha_n)$ satisfies $\alpha_{n+1} \le \psi(\alpha_n)$ for all
$n \in \mathbb{N}$ where $\psi$ is a control function (`IsControlFunction ψ`), then $(\alpha_n)$ is
antitone and converges to $0$ (Section 3, Equations (3.1.3)–(3.1.5), p. 6, ll. 316–326). -/
theorem IsControlFunction.antitone_and_tendsto_zero {ψ : ℝ → ℝ} (hψ : IsControlFunction ψ)
    {α : ℕ → ℝ} (hα_nonneg : ∀ n, 0 ≤ α n) (hα_step : ∀ n, α (n + 1) ≤ ψ (α n)) :
    Antitone α ∧ Tendsto α atTop (𝓝 0) := by
  have hanti : Antitone α := antitone_nat_of_succ_le fun n ↦
    le_trans (hα_step n) (hψ.le_self (hα_nonneg n))
  have hbdd : BddBelow (range α) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hα_nonneg n⟩
  let r : ℝ := ⨅ n, α n
  have htend : Tendsto α atTop (𝓝 r) := tendsto_atTop_ciInf hanti hbdd
  have hr_nn : 0 ≤ r := le_ciInf hα_nonneg
  have hψ_tend : Tendsto (fun n ↦ ψ (α n)) atTop (𝓝 (ψ r)) :=
    (hψ.continuousOn r hr_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Filter.Eventually.of_forall hα_nonneg))
  have hsucc_tend : Tendsto (fun n ↦ α (n + 1)) atTop (𝓝 r) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hr_le : r ≤ ψ r := le_of_tendsto_of_tendsto' hsucc_tend hψ_tend hα_step
  have hr0 : r = 0 := hψ.eq_zero_of_le hr_nn hr_le
  exact ⟨hanti, hr0 ▸ htend⟩

/-- Construction of the alternating Jungck–Picard sequence (Section 3, Equation (3.1.2), p. 5,
ll. 281–284): when $K$ is nonempty, $T(K) \subseteq K$, and
$\overline{T(K)} \subseteq f(K) \cap g(K)$, there exist sequences $(x_n)$ in $K$ and $(y_n)$ in
$X$ such that $y_n = Tx_n$, $y_{2n} = fx_{2n+1}$, and $y_{2n+1} = gx_{2n+2}$ for all
$n \in \mathbb{N}$. -/
theorem exists_alternating_picard_seq [TopologicalSpace X] {K : Set X} {T f g : X → X}
    (hK : K.Nonempty) (hTK : MapsTo T K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K) :
    ∃ x y : ℕ → X,
      (∀ n, x n ∈ K) ∧
      (∀ n, y n = T (x n)) ∧
      (∀ n, y (2 * n) = f (x (2 * n + 1))) ∧
      (∀ n, y (2 * n + 1) = g (x (2 * n + 2))) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hK
  have hx₀ : T w₀ ∈ K := hTK hw₀
  have hTF : ∀ a ∈ K, ∃ b ∈ K, f b = T a := fun a ha ↦
    (hsub (subset_closure (mem_image_of_mem T ha))).1
  have hTG : ∀ a ∈ K, ∃ c ∈ K, g c = T a := fun a ha ↦
    (hsub (subset_closure (mem_image_of_mem T ha))).2
  choose nextF hnextF_mem hnextF_eq using hTF
  choose nextG hnextG_mem hnextG_eq using hTG
  let u : ℕ → K := Nat.rec ⟨T w₀, hx₀⟩ fun n un ↦
    if Even n then ⟨nextF un.1 un.2, hnextF_mem un.1 un.2⟩
    else ⟨nextG un.1 un.2, hnextG_mem un.1 un.2⟩
  let x : ℕ → X := fun n ↦ (u n).1
  let y : ℕ → X := fun n ↦ T (x n)
  refine ⟨x, y, fun n ↦ (u n).2, fun _ ↦ rfl, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hev : Even (2 * n) := even_two_mul n
    change T (u (2 * n)).1 = f (u (2 * n + 1)).1
    simp only [u, hev, ↓reduceIte]
    exact (hnextF_eq (u (2 * n)).1 (u (2 * n)).2).symm
  · have hodd : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    change T (u (2 * n + 1)).1 = g (u (2 * n + 2)).1
    simp only [u, hodd, ↓reduceIte]
    exact (hnextG_eq (u (2 * n + 1)).1 (u (2 * n + 1)).2).symm

section HybridContractionEngine

variable [MetricSpace X]

/-- Consecutive step decay for an alternating Jungck–Picard sequence under a `hybridMax` control
inequality (Section 3, Equations (3.1.3)–(3.1.4), p. 6, ll. 293–322):
$d(y_{n+1}, y_{n+2}) \le \psi(d(y_n, y_{n+1}))$ for all $n \in \mathbb{N}$. -/
theorem dist_succ_le_of_hybridMax_control {K : Set X} {T f g : X → X} {ψ : ℝ → ℝ}
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f g x y))
    {x y : ℕ → X} (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n = T (x n))
    (heven : ∀ n, y (2 * n) = f (x (2 * n + 1)))
    (hodd : ∀ n, y (2 * n + 1) = g (x (2 * n + 2))) (n : ℕ) :
    dist (y (n + 1)) (y (n + 2)) ≤ ψ (dist (y n) (y (n + 1))) := by
  have hmax_step : ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → 0 ≤ d₂ → d₂ ≤ ψ (max d₁ d₂) → d₂ ≤ ψ d₁ := by
    intro d₁ d₂ _ hd₂ hle
    by_cases h : d₂ ≤ d₁
    · rwa [max_eq_left h] at hle
    · push Not at h
      rw [max_eq_right (le_of_lt h)] at hle
      have hd₂_pos : 0 < d₂ := lt_of_le_of_lt (by linarith) h
      exact absurd (lt_of_le_of_lt hle (hψ.lt_self hd₂_pos)) (lt_irrefl d₂)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · set d₁ := dist (y (2 * k)) (y (2 * k + 1))
    set d₂ := dist (y (2 * k + 1)) (y (2 * k + 2))
    have hstep := hcontr (x (2 * k + 1)) (hx (2 * k + 1)) (x (2 * k + 2)) (hx (2 * k + 2))
    rw [← hy (2 * k + 1), ← hy (2 * k + 2)] at hstep
    have hM_le : hybridMax T f g (x (2 * k + 1)) (x (2 * k + 2)) ≤ max d₁ d₂ := by
      rw [hybridMax_apply, ← hy (2 * k + 1), ← hy (2 * k + 2), ← heven k, ← hodd k,
        dist_self, zero_add, dist_comm (y (2 * k + 1)) (y (2 * k)),
        dist_comm (y (2 * k + 2)) (y (2 * k + 1))]
      have htri : dist (y (2 * k + 2)) (y (2 * k)) / 2 ≤ max d₁ d₂ := by
        have h1 : dist (y (2 * k + 2)) (y (2 * k)) ≤ d₂ + d₁ := by
          simpa only [d₁, d₂, dist_comm] using
            dist_triangle (y (2 * k + 2)) (y (2 * k + 1)) (y (2 * k))
        linarith [le_max_left d₁ d₂, le_max_right d₁ d₂]
      exact max_le (le_max_left d₁ d₂) (max_le (le_max_left d₁ d₂)
        (max_le (le_max_right d₁ d₂) htri))
    have hd₂_le : d₂ ≤ ψ (max d₁ d₂) :=
      le_trans hstep (hψ.monotoneOn (hybridMax_nonneg _ _ _ _ _)
        (le_trans dist_nonneg (le_max_left d₁ d₂)) hM_le)
    exact hmax_step dist_nonneg dist_nonneg hd₂_le
  · set d₁ := dist (y (2 * k + 1)) (y (2 * k + 2))
    set d₂ := dist (y (2 * k + 2)) (y (2 * k + 3))
    have hstep := hcontr (x (2 * k + 3)) (hx (2 * k + 3)) (x (2 * k + 2)) (hx (2 * k + 2))
    have heven_succ : y (2 * k + 2) = f (x (2 * k + 3)) := heven (k + 1)
    rw [← hy (2 * k + 3), ← hy (2 * k + 2), dist_comm (y (2 * k + 3)) (y (2 * k + 2))] at hstep
    have hM_le : hybridMax T f g (x (2 * k + 3)) (x (2 * k + 2)) ≤ max d₁ d₂ := by
      rw [hybridMax_apply, ← hy (2 * k + 3), ← hy (2 * k + 2), ← heven_succ, ← hodd k,
        dist_self, add_zero, dist_comm (y (2 * k + 2)) (y (2 * k + 1)),
        dist_comm (y (2 * k + 3)) (y (2 * k + 2))]
      have htri : dist (y (2 * k + 3)) (y (2 * k + 1)) / 2 ≤ max d₁ d₂ := by
        have h1 : dist (y (2 * k + 3)) (y (2 * k + 1)) ≤ d₂ + d₁ := by
          simpa only [d₁, d₂, dist_comm] using
            dist_triangle (y (2 * k + 3)) (y (2 * k + 2)) (y (2 * k + 1))
        linarith [le_max_left d₁ d₂, le_max_right d₁ d₂]
      exact max_le (le_max_left d₁ d₂) (max_le (le_max_right d₁ d₂)
        (max_le (le_max_left d₁ d₂) htri))
    have hd₂_le : d₂ ≤ ψ (max d₁ d₂) :=
      le_trans hstep (hψ.monotoneOn (hybridMax_nonneg _ _ _ _ _)
        (le_trans dist_nonneg (le_max_left d₁ d₂)) hM_le)
    exact hmax_step dist_nonneg dist_nonneg hd₂_le

private lemma tendsto_dist_of_step_zero {a b a' b' : ℕ → X} {ε : ℝ}
    (hab : Tendsto (fun k ↦ dist (a k) (b k)) atTop (𝓝 ε))
    (ha : Tendsto (fun k ↦ dist (a k) (a' k)) atTop (𝓝 0))
    (hb : Tendsto (fun k ↦ dist (b k) (b' k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (a' k) (b' k)) atTop (𝓝 ε) := by
  have hlow : Tendsto (fun k ↦ dist (a k) (b k) - dist (a k) (a' k) - dist (b k) (b' k))
      atTop (𝓝 ε) := by
    simpa using (hab.sub ha).sub hb
  have hup : Tendsto (fun k ↦ dist (a k) (b k) + dist (a k) (a' k) + dist (b k) (b' k))
      atTop (𝓝 ε) := by
    simpa using (hab.add ha).add hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
  · have h1 := dist_triangle (a k) (a' k) (b' k)
    have h2 := dist_triangle (a k) (b' k) (b k)
    rw [dist_comm (b' k) (b k)] at h2
    linarith
  · have h1 := dist_triangle (a' k) (a k) (b' k)
    have h2 := dist_triangle (a k) (b k) (b' k)
    rw [dist_comm (a' k) (a k)] at h1
    linarith

private lemma exists_even_subseq_of_not_cauchySeq {y : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (𝓝 0))
    (hcauchy : ¬ CauchySeq y) :
    ∃ ε > 0, ∃ n p : ℕ → ℕ,
      (∀ k, k ≤ n k) ∧ (∀ k, k ≤ p k) ∧
      Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * p k + 2))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (y (2 * n k + 1)) (y (2 * p k + 2))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * p k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ dist (y (2 * n k + 1)) (y (2 * p k + 1))) atTop (𝓝 ε) := by
  classical
  let z : ℕ → X := fun r ↦ y (2 * r)
  have h2r_top : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ by dsimp only [id]; omega) tendsto_id
  have h2r1_top : Tendsto (fun r : ℕ ↦ 2 * r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r ↦ by dsimp only [id]; omega) tendsto_id
  have hstep_z : Tendsto (fun r ↦ dist (z r) (z (r + 1))) atTop (𝓝 0) := by
    have hup : Tendsto (fun r ↦ dist (y (2 * r)) (y (2 * r + 1)) +
        dist (y (2 * r + 1)) (y (2 * r + 2))) atTop (𝓝 0) := by
      simpa using (hstep.comp h2r_top).add (hstep.comp h2r1_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ dist_nonneg) (fun r ↦ ?_)
    simpa only [z, Nat.mul_add] using dist_triangle (y (2 * r)) (y (2 * r + 1)) (y (2 * r + 2))
  have hnot_z : ¬ CauchySeq z := by
    intro hz_cauchy
    apply hcauchy
    rw [Metric.cauchySeq_iff] at hz_cauchy ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hz_cauchy (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep (ε / 3) (by linarith)
    refine ⟨max (2 * N₁) (N₂ + 1), fun a ha b hb ↦ ?_⟩
    have ha_div : N₁ ≤ a / 2 := by omega
    have hb_div : N₁ ≤ b / 2 := by omega
    have hnear : ∀ m ≥ N₂ + 1, dist (y m) (z (m / 2)) < ε / 3 := by
      intro m hm
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · have heq : 2 * (m / 2) = m := by omega
        simp only [z, heq, dist_self]
        linarith
      · have heq : m = 2 * (m / 2) + 1 := by omega
        have hge : N₂ ≤ 2 * (m / 2) := by omega
        have hlt := hN₂ (2 * (m / 2)) hge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
        simpa only [z, ← heq, dist_comm] using hlt
    have hda : dist (y a) (z (a / 2)) < ε / 3 := hnear a (le_trans (le_max_right _ _) ha)
    have hdb : dist (y b) (z (b / 2)) < ε / 3 := hnear b (le_trans (le_max_right _ _) hb)
    have hdz : dist (z (a / 2)) (z (b / 2)) < ε / 3 := hN₁ (a / 2) ha_div (b / 2) hb_div
    have h1 := dist_triangle (y a) (z (a / 2)) (y b)
    have h2 := dist_triangle (z (a / 2)) (z (b / 2)) (y b)
    rw [dist_comm (z (b / 2)) (y b)] at h2
    linarith
  rw [Metric.cauchySeq_iff] at hnot_z
  push Not at hnot_z
  obtain ⟨ε, hε, hbad⟩ := hnot_z
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep_z (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (z j) (z (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hmin_nat : ∀ {P : ℕ → Prop}, (∃ d, P d) → ∃ d, P d ∧ ∀ j < d, ¬ P j := by
    intro P ⟨d₀, hd₀⟩
    induction d₀ using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hlt : ∃ j < d, P j
      · obtain ⟨j, hjd, hj⟩ := hlt
        exact ih j hjd hj
      · push Not at hlt
        exact ⟨d, hd₀, hlt⟩
  have hex : ∀ k : ℕ, ∃ n p : ℕ, k ≤ n ∧ k ≤ p ∧
      ε ≤ dist (z n) (z (p + 1)) ∧ dist (z n) (z p) < ε := fun k ↦ by
    obtain ⟨a, ha, b, hb, hab_dist⟩ := hbad (k + N₀)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab_dist
      linarith
    have hmin_lt : min a b < max a b := min_lt_max.mpr hab_ne
    have hdist_mm : ε ≤ dist (z (min a b)) (z (max a b)) := by
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hab_dist
      · simpa [min_eq_right hle, max_eq_left hle, dist_comm] using hab_dist
    have hmin_ge : k + N₀ ≤ min a b := le_min ha hb
    obtain ⟨d, hd, hmin_d⟩ := hmin_nat
      (P := fun d ↦ ε ≤ dist (z (min a b)) (z (min a b + d + 1)))
      ⟨max a b - min a b - 1, by
        have heq : min a b + (max a b - min a b - 1) + 1 = max a b := by omega
        rwa [heq]⟩
    rcases d with _ | e
    · exfalso
      simp only [Nat.add_zero] at hd
      linarith [hstep_lt (min a b) (le_trans (Nat.le_add_left N₀ k) hmin_ge)]
    · exact ⟨min a b, min a b + e + 1, by omega, by omega, hd, not_le.mp (hmin_d e (by omega))⟩
  choose n p hn_ge hp_ge hge_eps hlt_p using hex
  have hp_top : Tendsto p atTop atTop := tendsto_atTop_mono hp_ge tendsto_id
  have h2n_top : Tendsto (fun k ↦ 2 * n k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; have := hn_ge k; omega) tendsto_id
  have h2p1_top : Tendsto (fun k ↦ 2 * p k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; have := hp_ge k; omega) tendsto_id
  have htend1 : Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * p k + 2))) atTop (𝓝 ε) := by
    have hup : Tendsto (fun k ↦ ε + dist (z (p k)) (z (p k + 1))) atTop (𝓝 ε) := by
      simpa using (tendsto_const_nhds (x := ε)).add (hstep_z.comp hp_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge_eps fun k ↦ ?_
    simpa only [z, Nat.mul_add] using
      le_trans (dist_triangle (z (n k)) (z (p k)) (z (p k + 1)))
        (add_le_add_left (le_of_lt (hlt_p k)) _)
  have hstep_n : Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * n k + 1))) atTop (𝓝 0) :=
    hstep.comp h2n_top
  have hstep_p : Tendsto (fun k ↦ dist (y (2 * p k + 2)) (y (2 * p k + 1))) atTop (𝓝 0) := by
    have h := hstep.comp h2p1_top
    simpa only [Function.comp_def, dist_comm] using h
  have hstep_zero_p : Tendsto (fun k ↦ dist (y (2 * p k + 2)) (y (2 * p k + 2))) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hstep_zero_n : Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * n k))) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := (0 : ℝ)))
  have htend2 : Tendsto (fun k ↦ dist (y (2 * n k + 1)) (y (2 * p k + 2))) atTop (𝓝 ε) :=
    tendsto_dist_of_step_zero htend1 hstep_n hstep_zero_p
  have htend3 : Tendsto (fun k ↦ dist (y (2 * n k)) (y (2 * p k + 1))) atTop (𝓝 ε) :=
    tendsto_dist_of_step_zero htend1 hstep_zero_n hstep_p
  have htend4 : Tendsto (fun k ↦ dist (y (2 * n k + 1)) (y (2 * p k + 1))) atTop (𝓝 ε) :=
    tendsto_dist_of_step_zero htend1 hstep_n hstep_p
  exact ⟨ε, hε, n, p, hn_ge, hp_ge, htend1, htend2, htend3, htend4⟩

/-- Every alternating Jungck–Picard sequence under a `hybridMax` control inequality is a Cauchy
sequence (Section 3, Equations (3.1.6)–(3.1.12), p. 6, ll. 328–357). -/
theorem cauchySeq_alternating_picard_of_hybridMax_control {K : Set X} {T f g : X → X} {ψ : ℝ → ℝ}
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f g x y))
    {x y : ℕ → X} (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n = T (x n))
    (heven : ∀ n, y (2 * n) = f (x (2 * n + 1)))
    (hodd : ∀ n, y (2 * n + 1) = g (x (2 * n + 2))) :
    CauchySeq y := by
  have hstep : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (𝓝 0) :=
    (hψ.antitone_and_tendsto_zero (fun _ ↦ dist_nonneg)
      (dist_succ_le_of_hybridMax_control hψ hcontr hx hy heven hodd)).2
  by_contra hnot
  obtain ⟨ε, hε, n, p, hn_ge, hp_ge, ht1, ht2, ht3, ht4⟩ :=
    exists_even_subseq_of_not_cauchySeq hstep hnot
  have h2n_top : Tendsto (fun k ↦ 2 * n k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; have := hn_ge k; omega) tendsto_id
  have h2p1_top : Tendsto (fun k ↦ 2 * p k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; have := hp_ge k; omega) tendsto_id
  let M : ℕ → ℝ := fun k ↦ hybridMax T f g (x (2 * n k + 1)) (x (2 * p k + 2))
  have hM_nn : ∀ k, M k ∈ Ici (0 : ℝ) := fun k ↦ hybridMax_nonneg T f g _ _
  have hM_eq : ∀ k, M k = max (dist (y (2 * n k)) (y (2 * p k + 1)))
      (max (dist (y (2 * n k)) (y (2 * n k + 1)))
        (max (dist (y (2 * p k + 1)) (y (2 * p k + 2)))
          ((dist (y (2 * n k + 1)) (y (2 * p k + 1)) +
            dist (y (2 * n k)) (y (2 * p k + 2))) / 2))) := by
    intro k
    dsimp only [M]
    rw [hybridMax_apply, ← hy (2 * n k + 1), ← hy (2 * p k + 2), ← heven (n k), ← hodd (p k),
      dist_comm (y (2 * n k + 1)) (y (2 * n k)),
      dist_comm (y (2 * p k + 2)) (y (2 * p k + 1)),
      dist_comm (y (2 * p k + 2)) (y (2 * n k))]
  have hM_tend : Tendsto M atTop (𝓝 ε) := by
    have h4 : Tendsto (fun k ↦ (dist (y (2 * n k + 1)) (y (2 * p k + 1)) +
        dist (y (2 * n k)) (y (2 * p k + 2))) / 2) atTop (𝓝 ε) := by
      have hhalf : (ε + ε) / 2 = ε := by ring
      rw [← hhalf]
      exact (ht4.add ht1).div_const 2
    have hmax_eq : max ε (max 0 (max 0 ε)) = ε := by
      simp [le_of_lt hε]
    have hcomb := ht3.max ((hstep.comp h2n_top).max ((hstep.comp h2p1_top).max h4))
    simpa only [Function.comp_def, ← hM_eq, hmax_eq] using hcomb
  have hψM_tend : Tendsto (fun k ↦ ψ (M k)) atTop (𝓝 (ψ ε)) :=
    (hψ.continuousOn ε (le_of_lt hε)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_tend
        (Filter.Eventually.of_forall hM_nn))
  have hle_k : ∀ k, dist (y (2 * n k + 1)) (y (2 * p k + 2)) ≤ ψ (M k) := by
    intro k
    rw [hy (2 * n k + 1), hy (2 * p k + 2)]
    exact hcontr (x (2 * n k + 1)) (hx (2 * n k + 1)) (x (2 * p k + 2)) (hx (2 * p k + 2))
  have hε_le : ε ≤ ψ ε := le_of_tendsto_of_tendsto' ht2 hψM_tend hle_k
  exact absurd (hψ.lt_self hε) (not_lt_of_ge hε_le)

/-- Stage 1 of the hybrid fixed-point proof (Section 3, Cases (i)–(iii), pp. 6–7, ll. 359–387,
414–420): under a `hybridMax` control inequality and completeness of $\overline{T(K)}$, $f(K)$, or
$g(K)$, there exist a limit $z \in K \cap \overline{T(K)}$ and coincidence points $u, v \in K$
such that $fu = Tu = z = Tv = gv$. -/
theorem exists_coincidence_of_hybridMax_control {K : Set X} {T f g : X → X} {ψ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f g x y))
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (g '' K)) :
    ∃ z u v : X,
      z ∈ K ∧ z ∈ closure (T '' K) ∧ u ∈ K ∧ v ∈ K ∧
      f u = z ∧ T u = z ∧ T v = z ∧ g v = z := by
  have hK' : K.Nonempty := by
    obtain ⟨w, hw⟩ := hK
    exact ⟨f (g w), hfK (hgK hw)⟩
  obtain ⟨x, y, hx, hy, heven, hodd⟩ := exists_alternating_picard_seq hK' hTK hsub
  have hcauchy : CauchySeq y :=
    cauchySeq_alternating_picard_of_hybridMax_control hψ hcontr hx hy heven hodd
  have hy_mem_cl : ∀ n, y n ∈ closure (T '' K) :=
    fun n ↦ subset_closure ⟨x n, hx n, (hy n).symm⟩
  have hlim : ∃ z ∈ closure (T '' K), Tendsto y atTop (𝓝 z) := by
    rcases hcomp with hcomp_T | hcomp_f | hcomp_g
    · exact cauchySeq_tendsto_of_isComplete hcomp_T hy_mem_cl hcauchy
    · have h2n_mono : StrictMono (fun n : ℕ ↦ 2 * n) :=
        fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h zero_lt_two
      have h2n_top : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := h2n_mono.tendsto_atTop
      have hcauchy_even : CauchySeq (fun n ↦ y (2 * n)) := hcauchy.comp_tendsto h2n_top
      have hmem_f : ∀ n, y (2 * n) ∈ f '' K :=
        fun n ↦ ⟨x (2 * n + 1), hx (2 * n + 1), (heven n).symm⟩
      obtain ⟨z, _, hz_even⟩ := cauchySeq_tendsto_of_isComplete hcomp_f hmem_f hcauchy_even
      have hz_tend : Tendsto y atTop (𝓝 z) :=
        tendsto_nhds_of_cauchySeq_of_subseq hcauchy h2n_top hz_even
      exact ⟨z, isClosed_closure.mem_of_tendsto hz_tend
        (Filter.Eventually.of_forall hy_mem_cl), hz_tend⟩
    · have h2n1_mono : StrictMono (fun n : ℕ ↦ 2 * n + 1) :=
        fun _ _ h ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h zero_lt_two) 1
      have h2n1_top : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop := h2n1_mono.tendsto_atTop
      have hcauchy_odd : CauchySeq (fun n ↦ y (2 * n + 1)) := hcauchy.comp_tendsto h2n1_top
      have hmem_g : ∀ n, y (2 * n + 1) ∈ g '' K :=
        fun n ↦ ⟨x (2 * n + 2), hx (2 * n + 2), (hodd n).symm⟩
      obtain ⟨z, _, hz_odd⟩ := cauchySeq_tendsto_of_isComplete hcomp_g hmem_g hcauchy_odd
      have hz_tend : Tendsto y atTop (𝓝 z) :=
        tendsto_nhds_of_cauchySeq_of_subseq hcauchy h2n1_top hz_odd
      exact ⟨z, isClosed_closure.mem_of_tendsto hz_tend
        (Filter.Eventually.of_forall hy_mem_cl), hz_tend⟩
  obtain ⟨z, hz_cl, hz_tend⟩ := hlim
  obtain ⟨u, hu_mem, hfu⟩ := (hsub hz_cl).1
  obtain ⟨v, hv_mem, hgv⟩ := (hsub hz_cl).2
  have h2n_top : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [id]; omega) tendsto_id
  have h2n1_top : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [id]; omega) tendsto_id
  have h2n2_top : Tendsto (fun n : ℕ ↦ 2 * n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [id]; omega) tendsto_id
  have hy_even_tend : Tendsto (fun n ↦ y (2 * n)) atTop (𝓝 z) := hz_tend.comp h2n_top
  have hy_odd_tend : Tendsto (fun n ↦ y (2 * n + 1)) atTop (𝓝 z) := hz_tend.comp h2n1_top
  have hy_even2_tend : Tendsto (fun n ↦ y (2 * n + 2)) atTop (𝓝 z) := hz_tend.comp h2n2_top
  have hTv : T v = z := by
    let Mv : ℕ → ℝ := fun n ↦ hybridMax T f g (x (2 * n + 1)) v
    have hMv_nn : ∀ n, Mv n ∈ Ici (0 : ℝ) := fun n ↦ hybridMax_nonneg T f g _ _
    have hMv_eq : ∀ n, Mv n = max (dist (y (2 * n)) z)
        (max (dist (y (2 * n + 1)) (y (2 * n)))
          (max (dist (T v) z)
            ((dist (y (2 * n + 1)) z + dist (T v) (y (2 * n))) / 2))) := by
      intro n
      dsimp only [Mv]
      rw [hybridMax_apply, ← hy (2 * n + 1), ← heven n, hgv]
    have hMv_tend : Tendsto Mv atTop (𝓝 (dist (T v) z)) := by
      have h1 : Tendsto (fun n ↦ dist (y (2 * n)) z) atTop (𝓝 0) := by
        simpa only [dist_self] using hy_even_tend.dist (tendsto_const_nhds (x := z))
      have h2 : Tendsto (fun n ↦ dist (y (2 * n + 1)) (y (2 * n))) atTop (𝓝 0) := by
        simpa only [dist_self] using hy_odd_tend.dist hy_even_tend
      have h3 : Tendsto (fun _ : ℕ ↦ dist (T v) z) atTop (𝓝 (dist (T v) z)) :=
        tendsto_const_nhds
      have h4 : Tendsto (fun n ↦ (dist (y (2 * n + 1)) z + dist (T v) (y (2 * n))) / 2)
          atTop (𝓝 (dist (T v) z / 2)) := by
        have h4a : Tendsto (fun n ↦ dist (y (2 * n + 1)) z) atTop (𝓝 0) := by
          simpa only [dist_self] using hy_odd_tend.dist (tendsto_const_nhds (x := z))
        have h4b : Tendsto (fun n ↦ dist (T v) (y (2 * n))) atTop (𝓝 (dist (T v) z)) :=
          (tendsto_const_nhds (x := T v)).dist hy_even_tend
        simpa only [zero_add] using (h4a.add h4b).div_const 2
      have hmax_eq : max (0 : ℝ) (max 0 (max (dist (T v) z) (dist (T v) z / 2))) =
          dist (T v) z := by
        have hhalf : dist (T v) z / 2 ≤ dist (T v) z := by
          linarith [dist_nonneg (x := T v) (y := z)]
        simp [hhalf, dist_nonneg]
      have hcomb := h1.max (h2.max (h3.max h4))
      rwa [← funext hMv_eq, hmax_eq] at hcomb
    have hψMv_tend : Tendsto (fun n ↦ ψ (Mv n)) atTop (𝓝 (ψ (dist (T v) z))) :=
      (hψ.continuousOn (dist (T v) z) dist_nonneg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hMv_tend
          (Filter.Eventually.of_forall hMv_nn))
    have hlhs_tend : Tendsto (fun n ↦ dist (y (2 * n + 1)) (T v)) atTop (𝓝 (dist (T v) z)) := by
      simpa only [dist_comm z (T v)] using hy_odd_tend.dist (tendsto_const_nhds (x := T v))
    have hle_n : ∀ n, dist (y (2 * n + 1)) (T v) ≤ ψ (Mv n) := by
      intro n
      rw [hy (2 * n + 1)]
      exact hcontr (x (2 * n + 1)) (hx (2 * n + 1)) v hv_mem
    have hle : dist (T v) z ≤ ψ (dist (T v) z) :=
      le_of_tendsto_of_tendsto' hlhs_tend hψMv_tend hle_n
    exact dist_eq_zero.mp (hψ.eq_zero_of_le dist_nonneg hle)
  have hTu : T u = z := by
    let Mu : ℕ → ℝ := fun n ↦ hybridMax T f g u (x (2 * n + 2))
    have hMu_nn : ∀ n, Mu n ∈ Ici (0 : ℝ) := fun n ↦ hybridMax_nonneg T f g _ _
    have hMu_eq : ∀ n, Mu n = max (dist z (y (2 * n + 1)))
        (max (dist (T u) z)
          (max (dist (y (2 * n + 2)) (y (2 * n + 1)))
            ((dist (T u) (y (2 * n + 1)) + dist (y (2 * n + 2)) z) / 2))) := by
      intro n
      dsimp only [Mu]
      rw [hybridMax_apply, ← hy (2 * n + 2), ← hodd n, hfu]
    have hMu_tend : Tendsto Mu atTop (𝓝 (dist (T u) z)) := by
      have h1 : Tendsto (fun n ↦ dist z (y (2 * n + 1))) atTop (𝓝 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := z)).dist hy_odd_tend
      have h2 : Tendsto (fun _ : ℕ ↦ dist (T u) z) atTop (𝓝 (dist (T u) z)) :=
        tendsto_const_nhds
      have h3 : Tendsto (fun n ↦ dist (y (2 * n + 2)) (y (2 * n + 1))) atTop (𝓝 0) := by
        simpa only [dist_self] using hy_even2_tend.dist hy_odd_tend
      have h4 : Tendsto (fun n ↦ (dist (T u) (y (2 * n + 1)) + dist (y (2 * n + 2)) z) / 2)
          atTop (𝓝 (dist (T u) z / 2)) := by
        have h4a : Tendsto (fun n ↦ dist (T u) (y (2 * n + 1))) atTop (𝓝 (dist (T u) z)) :=
          (tendsto_const_nhds (x := T u)).dist hy_odd_tend
        have h4b : Tendsto (fun n ↦ dist (y (2 * n + 2)) z) atTop (𝓝 0) := by
          simpa only [dist_self] using hy_even2_tend.dist (tendsto_const_nhds (x := z))
        simpa only [add_zero] using (h4a.add h4b).div_const 2
      have hmax_eq : max (0 : ℝ) (max (dist (T u) z) (max 0 (dist (T u) z / 2))) =
          dist (T u) z := by
        have hhalf : dist (T u) z / 2 ≤ dist (T u) z := by
          linarith [dist_nonneg (x := T u) (y := z)]
        simp [hhalf, dist_nonneg]
      have hcomb := h1.max (h2.max (h3.max h4))
      rwa [← funext hMu_eq, hmax_eq] at hcomb
    have hψMu_tend : Tendsto (fun n ↦ ψ (Mu n)) atTop (𝓝 (ψ (dist (T u) z))) :=
      (hψ.continuousOn (dist (T u) z) dist_nonneg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hMu_tend
          (Filter.Eventually.of_forall hMu_nn))
    have hlhs_tend : Tendsto (fun n ↦ dist (T u) (y (2 * n + 2))) atTop (𝓝 (dist (T u) z)) :=
      (tendsto_const_nhds (x := T u)).dist hy_even2_tend
    have hle_n : ∀ n, dist (T u) (y (2 * n + 2)) ≤ ψ (Mu n) := by
      intro n
      rw [hy (2 * n + 2)]
      exact hcontr u hu_mem (x (2 * n + 2)) (hx (2 * n + 2))
    have hle : dist (T u) z ≤ ψ (dist (T u) z) :=
      le_of_tendsto_of_tendsto' hlhs_tend hψMu_tend hle_n
    exact dist_eq_zero.mp (hψ.eq_zero_of_le dist_nonneg hle)
  exact ⟨z, u, v, hTu ▸ hTK hu_mem, hz_cl, hu_mem, hv_mem, hfu, hTu, hTv, hgv⟩

/-- Stage 2 of the hybrid fixed-point proof (Section 3, Equations (3.1.13)–(3.1.14), p. 7,
ll. 388–420): under a `hybridMax` control inequality, completeness of $\overline{T(K)}$, $f(K)$, or
$g(K)$, and weak compatibility of $(T, f)$ and $(T, g)$ on $K$, there exists a unique $z \in K$
such that $F(T) \cap F(f) \cap F(g) = \{z\}$. -/
theorem unique_commonFixedPt_of_hybridMax_control {K : Set X} {T f g : X → X} {ψ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f g x y))
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (g '' K))
    (hwf : WeaklyCompatibleOn K T f) (hwg : WeaklyCompatibleOn K T g) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = {z} := by
  obtain ⟨z, u, v, hzK, _, huK, hvK, hfu, hTu, hTv, hgv⟩ :=
    exists_coincidence_of_hybridMax_control hK hTK hfK hgK hsub hψ hcontr hcomp
  rw [weaklyCompatibleOn_iff] at hwf hwg
  have hfz : f z = T z := by
    have hcomm := hwf u huK (hTu.trans hfu.symm)
    rw [hTu, hfu] at hcomm
    exact hcomm.symm
  have hgz : g z = T z := by
    have hcomm := hwg v hvK (hTv.trans hgv.symm)
    rw [hTv, hgv] at hcomm
    exact hcomm.symm
  have hTz : T z = z := by
    have hstep := hcontr u huK z hzK
    simp only [hybridMax_apply, hTu, hfu, hgz, dist_self, dist_comm (T z) z] at hstep
    have hhalf : (dist z (T z) + dist z (T z)) / 2 = dist z (T z) := by ring
    have hmax : max (dist z (T z)) (max 0 (max 0 ((dist z (T z) + dist z (T z)) / 2))) =
        dist z (T z) := by
      rw [hhalf]
      simp [dist_nonneg]
    rw [hmax] at hstep
    exact Eq.symm (dist_eq_zero.mp (hψ.eq_zero_of_le dist_nonneg hstep))
  have hset_eq : fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = {z} := by
    ext w
    simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_singleton_iff]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨⟨⟨hwK, hTw⟩, ⟨_, hfw⟩⟩, ⟨_, _⟩⟩
      have hstep := hcontr w hwK z hzK
      simp only [hybridMax_apply, hTw, hTz, hfw, hgz, dist_self, dist_comm z w] at hstep
      have hhalf : (dist w z + dist w z) / 2 = dist w z := by ring
      have hmax : max (dist w z) (max 0 (max 0 ((dist w z + dist w z) / 2))) = dist w z := by
        rw [hhalf]
        simp [dist_nonneg]
      rw [hmax] at hstep
      exact dist_eq_zero.mp (hψ.eq_zero_of_le dist_nonneg hstep)
    · subst hw
      exact ⟨⟨⟨hzK, hTz⟩, ⟨hzK, hfz.trans hTz⟩⟩, ⟨hzK, hgz.trans hTz⟩⟩
  refine ⟨z, ⟨hzK, hset_eq⟩, ?_⟩
  rintro w ⟨_, hw_eq⟩
  have hw_mem : w ∈ ({w} : Set X) := mem_singleton w
  rw [← hw_eq, hset_eq, mem_singleton_iff] at hw_mem
  exact hw_mem

/-- Two-map specialization of `unique_commonFixedPt_of_hybridMax_control` (used in Corollary 3.4,
p. 9, ll. 476–485): under a `pairMax` control inequality, $\overline{T(K)} \subseteq f(K)$,
completeness of $\overline{T(K)}$ or $f(K)$, and weak compatibility of $(T, f)$ on $K$, there exists
a unique $z \in K$ such that $F(T) \cap F(f) = \{z\}$. -/
theorem unique_commonFixedPt_of_pairMax_control {K : Set X} {T f : X → X} {ψ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : closure (T '' K) ⊆ f '' K)
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (pairMax T f x y))
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K))
    (hwf : WeaklyCompatibleOn K T f) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f = {z} := by
  have hsub' : closure (T '' K) ⊆ f '' K ∩ f '' K := by
    rwa [inter_self]
  have hcomp' : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (f '' K) :=
    hcomp.imp_right Or.inl
  have hcontr' : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f f x y) := by
    simpa only [pairMax_def] using hcontr
  obtain ⟨z, ⟨hzK, hset⟩, huniq⟩ :=
    unique_commonFixedPt_of_hybridMax_control hK hTK hfK hfK hsub' hψ hcontr' hcomp' hwf hwf
  rw [inter_assoc, inter_self] at hset
  refine ⟨z, ⟨hzK, hset⟩, fun w ⟨hwK, hw_set⟩ ↦ huniq w ⟨hwK, ?_⟩⟩
  rwa [inter_assoc, inter_self]

/-- Image-inclusion variant of `unique_commonFixedPt_of_pairMax_control` (Remark 3.5, p. 9,
ll. 487–489, Theorem 2.3, and Theorem 4.1): assuming $T(K) \subseteq f(K)$ and completeness of
either $T(K)$ or $f(K)$, since any complete subset of a metric space is closed, one obtains
$\overline{T(K)} \subseteq f(K)$ and completeness of $\overline{T(K)}$ or $f(K)$, yielding a unique
$z \in K$ with $F(T) \cap F(f) = \{z\}$. -/
theorem unique_commonFixedPt_of_pairMax_control_image_subset {K : Set X} {T f : X → X} {ψ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : T '' K ⊆ f '' K)
    (hψ : IsControlFunction ψ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (pairMax T f x y))
    (hcomp : IsComplete (T '' K) ∨ IsComplete (f '' K))
    (hwf : WeaklyCompatibleOn K T f) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f = {z} := by
  have hcl : closure (T '' K) ⊆ f '' K ∧
      (IsComplete (closure (T '' K)) ∨ IsComplete (f '' K)) := by
    rcases hcomp with hT_comp | hf_comp
    · have hclosed : IsClosed (T '' K) := hT_comp.isClosed
      rw [hclosed.closure_eq]
      exact ⟨hsub, Or.inl hT_comp⟩
    · exact ⟨closure_minimal hsub hf_comp.isClosed, Or.inr hf_comp⟩
  exact unique_commonFixedPt_of_pairMax_control hK hTK hfK hcl.1 hψ hcontr hcl.2 hwf

end HybridContractionEngine

end Papers.arxiv_2507_00035

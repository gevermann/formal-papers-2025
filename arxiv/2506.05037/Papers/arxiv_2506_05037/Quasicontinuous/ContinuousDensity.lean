module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.HajlaszSpaces

import PaperLib.Topology.MetricSpace.HolderExtension

/-!
# Density of Continuous `s`-Hölder Functions in `M^{s,p}(X)`

This module establishes the density of continuous functions (constructed as bounded McShane–Whitney
$s$-Hölder extensions from Lusin truncation sets) in the Hajłasz–Sobolev space $M^{s,p}(X)$ for
$0 < s \le 1$ and $0 < p < \infty$, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».exists_continuous_memHajlasz_tendsto`:
  every `u ∈ M^{s,p}(X)` (`0 < s ≤ 1`, `0 < p < ∞`) can be approximated arbitrarily closely in the
  `M^{s,p}` quasi-norm by continuous functions belonging to `M^{s,p}(X)`.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 4 part 2 (continuous density
  step for `thm:quasicont repesent`).
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped NNReal Topology

noncomputable section

section ContinuousDensity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private lemma two_rpow_lt_top_cd (x : ℝ) : (2 : ℝ≥0∞) ^ x < ⊤ := by
  rcases le_or_gt 0 x with hx | hx
  · exact ENNReal.rpow_lt_top_of_nonneg hx ofNat_ne_top
  · exact (ENNReal.rpow_le_one_of_one_le_of_neg one_le_two hx).trans_lt one_lt_top

/-- Every `u ∈ M^{s,p}(X)` (`0 < s ≤ 1`, `0 < p < ∞`) can be approximated arbitrarily closely in the
`M^{s,p}` quasi-norm by globally `s`-Hölder continuous functions belonging to `M^{s,p}(X)`. -/
theorem exists_continuous_memHajlasz_tendsto [OpensMeasurableSpace X] {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) {μ : Measure X} {u : X → EReal} (hu : MemHajlasz s p μ u) :
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ v : X → ℝ, Continuous v ∧ MemHajlasz s p μ (fun x ↦ (v x : EReal)) ∧
        hajlaszNorm s p μ (fun x ↦ u x - (v x : EReal)) < ε := by
  classical
  obtain ⟨⟨huL0, g, hg_grad, hg_lp⟩, hu_lp⟩ := hu
  rcases hg_grad with ⟨_, hg_meas, N, hN, hpt⟩
  let N_m : Set X := toMeasurable μ N
  have hNm_zero : μ N_m = 0 := by rw [measure_toMeasurable, hN]
  let bad_u : Set X := {x | u x = ⊥ ∨ u x = ⊤}
  let bad_g : Set X := {x | g x = ⊤}
  have hbad_u_zero : μ bad_u = 0 := by
    rw [show bad_u = {x | ¬ (u x ≠ ⊥ ∧ u x ≠ ⊤)} by ext x; simp [bad_u]; tauto]
    exact ae_iff.mp huL0.ae_finite
  have hbad_g_zero : μ bad_g = 0 := by
    have hae_top := ae_lt_top (hg_meas.pow_const p) ((lpQuasiNorm_lt_top_iff hp).mp hg_lp).ne
    have hae_g : ∀ᵐ x ∂μ, g x ≠ ⊤ := hae_top.mono fun x hx htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos hp] at hx; exact (lt_irrefl ⊤) hx
    rw [show bad_g = {x | ¬ g x ≠ ⊤} by ext x; simp [bad_g]]; exact ae_iff.mp hae_g
  let M : Set X := N_m ∪ bad_u ∪ bad_g
  have hM_meas : MeasurableSet M :=
    ((measurableSet_toMeasurable μ N).union ((huL0.measurable (measurableSet_singleton ⊥)).union
      (huL0.measurable (measurableSet_singleton ⊤)))).union (hg_meas (measurableSet_singleton ⊤))
  have hM_zero : μ M = 0 := measure_union_null (measure_union_null hNm_zero hbad_u_zero) hbad_g_zero
  let F : ℕ → Set X := fun n ↦
    {x | x ∉ M ∧ |(u x).toReal| ≤ (n : ℝ) ∧ g x ≤ ENNReal.ofReal (n : ℝ)}
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n ↦
    hM_meas.compl.inter ((measurableSet_le
      (continuous_abs.measurable.comp huL0.measurable.ereal_toReal) measurable_const).inter
      (measurableSet_le hg_meas measurable_const))
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨2 * (n : ℝ), by positivity⟩
  let s' : ℝ≥0 := ⟨s, hs0.le⟩
  have h_hold : ∀ n : ℕ, HolderOnWith (c n) s' (fun x ↦ (u x).toReal) (F n) := fun n x hx y hy ↦ by
    obtain ⟨_, _, _, _, hdiff⟩ := hpt (fun h ↦ hx.1 (Or.inl (Or.inl (subset_toMeasurable μ N h))))
      (fun h ↦ hy.1 (Or.inl (Or.inl (subset_toMeasurable μ N h))))
    have hsum_eq : g x + g y = ENNReal.ofReal ((g x).toReal + (g y).toReal) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (fun h ↦ hx.1 (Or.inr h)),
        ENNReal.ofReal_toReal (fun h ↦ hy.1 (Or.inr h))]
    rw [hsum_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg s)] at hdiff
    have hdiff_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg dist_nonneg s)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).mp hdiff
    have hgx_le := ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) hx.2.2
    have hgy_le := ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) hy.2.2
    rw [edist_dist, Real.dist_eq, edist_dist]
    calc ENNReal.ofReal |(u x).toReal - (u y).toReal|
        ≤ ENNReal.ofReal (dist x y ^ s * (2 * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (hdiff_real.trans
            (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg dist_nonneg s)))
      _ = (c n : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (s' : ℝ) := by
          rw [mul_comm, ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hs0.le]
          exact congrArg₂ (· * ·) (ENNReal.ofReal_coe_nnreal (p := c n)) rfl
  let ext_v : ℕ → (X → ℝ) := fun n ↦
    ((h_hold n).exists_extension_real_mem_Icc hs0 hs1
      (neg_le_self (Nat.cast_nonneg n)) fun x hx ↦ abs_le.mp hx.2.1).choose
  have hext_spec : ∀ n : ℕ, HolderWith (c n) s' (ext_v n) ∧
      EqOn (ext_v n) (fun x ↦ (u x).toReal) (F n) ∧
      ∀ x, ext_v n x ∈ Icc (-(n : ℝ)) (n : ℝ) := fun n ↦
    Classical.choose_spec ((h_hold n).exists_extension_real_mem_Icc hs0 hs1
      (neg_le_self (Nat.cast_nonneg n)) fun x hx ↦ abs_le.mp hx.2.1)
  have hcont_v : ∀ n : ℕ, Continuous (ext_v n) := fun n ↦ (hext_spec n).1.continuous hs0
  have h_w_grad : ∀ n : ℕ, IsSGradient s μ (fun x ↦ u x - (ext_v n x : EReal))
      ((F n)ᶜ.indicator fun z ↦ g z + ENNReal.ofReal (3 * (n : ℝ))) := fun n ↦ by
    let h_n : X → ℝ≥0∞ := (F n)ᶜ.indicator fun z ↦ g z + ENNReal.ofReal (3 * (n : ℝ))
    refine ⟨huL0.sub (InL0.of_continuous μ (hcont_v n)),
      (hg_meas.add measurable_const).indicator (hF_meas n).compl, M, hM_zero, fun x hx y hy ↦ ?_⟩
    have hM_sub : ∀ {z}, z ∉ M → z ∉ N ∧ u z ≠ ⊥ ∧ u z ≠ ⊤ := fun {z} hz ↦
      ⟨fun h ↦ hz (Or.inl (Or.inl (subset_toMeasurable μ N h))),
        fun h ↦ hz (Or.inl (Or.inr (Or.inl h))), fun h ↦ hz (Or.inl (Or.inr (Or.inr h)))⟩
    have hwx : ∀ {z}, z ∉ M → u z - (ext_v n z : EReal) =
        (((u z).toReal - ext_v n z : ℝ) : EReal) := fun {z} hz ↦ by
      conv_lhs => rw [← EReal.coe_toReal (hM_sub hz).2.2 (hM_sub hz).2.1, ← EReal.coe_sub]
    refine ⟨by dsimp only; rw [hwx hx]; exact EReal.coe_ne_bot _,
      by dsimp only; rw [hwx hx]; exact EReal.coe_ne_top _,
      by dsimp only; rw [hwx hy]; exact EReal.coe_ne_bot _,
      by dsimp only; rw [hwx hy]; exact EReal.coe_ne_top _, ?_⟩
    dsimp only; rw [hwx hx, hwx hy, EReal.toReal_coe, EReal.toReal_coe]
    obtain ⟨_, _, _, _, hdiff⟩ := hpt (hM_sub hx).1 (hM_sub hy).1
    have hhold_v : ∀ a b, ENNReal.ofReal |ext_v n a - ext_v n b| ≤
        ENNReal.ofReal (dist a b ^ s) * ENNReal.ofReal (2 * (n : ℝ)) := fun a b ↦ by
      have hv := (hext_spec n).1 a b
      rw [edist_dist, Real.dist_eq, edist_dist] at hv
      refine hv.trans_eq ?_
      rw [mul_comm, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hs0.le]
      exact congrArg₂ (· * ·) rfl (ENNReal.ofReal_coe_nnreal (p := c n)).symm
    have h_one : ∀ ⦃a b : X⦄, a ∈ F n → b ∉ F n →
        ENNReal.ofReal |(u a).toReal - (u b).toReal| ≤ ENNReal.ofReal (dist a b ^ s) * (g a + g b) →
        ENNReal.ofReal |((u a).toReal - ext_v n a) - ((u b).toReal - ext_v n b)| ≤
          ENNReal.ofReal (dist a b ^ s) * (h_n a + h_n b) := fun a b haF hbF hdiff_ab ↦ by
      rw [(hext_spec n).2.1 haF, sub_self, zero_sub, abs_neg]
      have htri : |(u b).toReal - ext_v n b| ≤
          |(u a).toReal - (u b).toReal| + |ext_v n a - ext_v n b| := by
        rw [show (u b).toReal - ext_v n b =
            ((u b).toReal - (u a).toReal) + (ext_v n a - ext_v n b) by
          rw [(hext_spec n).2.1 haF]; ring, abs_sub_comm (u a).toReal (u b).toReal]
        exact abs_add_le _ _
      refine (ENNReal.ofReal_le_ofReal htri).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine (add_le_add hdiff_ab (hhold_v a b)).trans ?_
      rw [← mul_add, add_assoc]
      refine mul_le_mul_right ?_ _
      have h2n : g a + ENNReal.ofReal (2 * (n : ℝ)) ≤ ENNReal.ofReal (3 * (n : ℝ)) :=
        (add_le_add haF.2.2 le_rfl).trans_eq (by
          rw [← ENNReal.ofReal_add (Nat.cast_nonneg n) (by positivity)]; ring_nf)
      change g a + (g b + ENNReal.ofReal (2 * (n : ℝ))) ≤ h_n a + h_n b
      calc g a + (g b + ENNReal.ofReal (2 * (n : ℝ)))
          = g b + (g a + ENNReal.ofReal (2 * (n : ℝ))) := by ring
        _ ≤ g b + ENNReal.ofReal (3 * (n : ℝ)) := add_le_add le_rfl h2n
        _ = h_n b := (indicator_of_mem hbF (fun z ↦ g z + ENNReal.ofReal (3 * (n : ℝ)))).symm
        _ ≤ h_n a + h_n b := le_add_self
    by_cases hxF : x ∈ F n <;> by_cases hyF : y ∈ F n
    · rw [(hext_spec n).2.1 hxF, (hext_spec n).2.1 hyF, sub_self, sub_self, sub_self, abs_zero,
        ENNReal.ofReal_zero]; exact bot_le
    · exact h_one hxF hyF hdiff
    · rw [abs_sub_comm ((u x).toReal - ext_v n x), dist_comm x y, add_comm (h_n x) (h_n y)]
      rw [abs_sub_comm (u x).toReal (u y).toReal, add_comm (g x) (g y), dist_comm x y] at hdiff
      exact h_one hyF hxF hdiff
    · have htri : |((u x).toReal - ext_v n x) - ((u y).toReal - ext_v n y)| ≤
          |(u x).toReal - (u y).toReal| + |ext_v n x - ext_v n y| := by
        rw [show ((u x).toReal - ext_v n x) - ((u y).toReal - ext_v n y) =
            ((u x).toReal - (u y).toReal) - (ext_v n x - ext_v n y) by ring]; exact abs_sub _ _
      refine (ENNReal.ofReal_le_ofReal htri).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine (add_le_add hdiff (hhold_v x y)).trans ?_
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      change g x + g y + ENNReal.ofReal (2 * (n : ℝ)) ≤ h_n x + h_n y
      dsimp only [h_n]; rw [indicator_of_mem hxF, indicator_of_mem hyF]
      calc g x + g y + ENNReal.ofReal (2 * (n : ℝ))
          ≤ g x + g y + ENNReal.ofReal (3 * (n : ℝ)) :=
            add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
        _ ≤ (g x + ENNReal.ofReal (3 * (n : ℝ))) + (g y + ENNReal.ofReal (3 * (n : ℝ))) := by
            rw [add_assoc (g x)]; exact add_le_add le_self_add le_rfl
  have hae_g_ne_top : ∀ᵐ x ∂μ, g x ≠ ⊤ := by
    rw [ae_iff, show {x | ¬ g x ≠ ⊤} = bad_g by ext x; simp [bad_g]]; exact hbad_g_zero
  let A₁ : ℕ → Set X := fun n ↦ {x | (n : ℝ) < |(u x).toReal|}
  let A₂ : ℕ → Set X := fun n ↦ {x | ENNReal.ofReal (n : ℝ) < g x}
  have hFc_sub : ∀ n, (F n)ᶜ ⊆ M ∪ A₁ n ∪ A₂ n := fun n x hx ↦ by
    by_cases hxM : x ∈ M; · exact Or.inl (Or.inl hxM)
    · by_cases hxu : |(u x).toReal| ≤ (n : ℝ)
      · by_cases hxg : g x ≤ ENNReal.ofReal (n : ℝ)
        · exact (hx ⟨hxM, hxu, hxg⟩).elim
        · exact Or.inr (lt_of_not_ge hxg)
      · exact Or.inl (Or.inr (lt_of_not_ge hxu))
  have hA₁_meas : ∀ n, MeasurableSet (A₁ n) := fun n ↦
    (continuous_abs.measurable.comp huL0.measurable.ereal_toReal) measurableSet_Ioi
  have hA₂_meas : ∀ n, MeasurableSet (A₂ n) := fun n ↦ hg_meas measurableSet_Ioi
  have hrpow_tend : ∀ {f : ℕ → ℝ≥0∞}, Tendsto f atTop (𝓝 0) →
      Tendsto (fun n ↦ f n ^ (1 / p)) atTop (𝓝 0) := fun hf ↦ by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using
      (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hf
  have h_sub_tend : ∀ {f : X → ℝ≥0∞} {S T : ℕ → Set X},
      (∀ n, S n ⊆ T n ∪ M) →
      Tendsto (fun n ↦ ∫⁻ x in T n, f x ^ p ∂μ) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫⁻ x in S n, f x ^ p ∂μ) atTop (𝓝 0) := by
    intro f S T hsub hft
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hft (fun _ ↦ bot_le) fun n ↦
      calc ∫⁻ x in S n, f x ^ p ∂μ ≤ ∫⁻ x in T n ∪ M, f x ^ p ∂μ := lintegral_mono_set (hsub n)
        _ ≤ ∫⁻ x in T n, f x ^ p ∂μ + ∫⁻ x in M, f x ^ p ∂μ := lintegral_union_le _ _ _
        _ = ∫⁻ x in T n, f x ^ p ∂μ := by rw [setLIntegral_measure_zero M _ hM_zero, add_zero]
  have htend_tail : ∀ (f : X → ℝ≥0∞), Measurable f → lpQuasiNorm p μ f < ⊤ →
      Tendsto (fun n : ℕ ↦ ∫⁻ x in (F n)ᶜ, f x ^ p ∂μ) atTop (𝓝 0) := fun f hf_meas hf_lp ↦ by
    refine h_sub_tend (T := fun n ↦ A₁ n ∪ A₂ n)
      (fun n ↦ (hFc_sub n).trans_eq (by rw [union_assoc, union_comm M])) ?_
    · simp_rw [← lintegral_indicator ((hA₁_meas _).union (hA₂_meas _))]
      rw [← lintegral_zero (μ := μ)]
      refine tendsto_lintegral_of_dominated_convergence (fun x ↦ f x ^ p)
        (fun n ↦ ((hf_meas.pow_const p).indicator ((hA₁_meas n).union (hA₂_meas n))))
        (fun n ↦ ae_of_all _ fun x ↦ Set.indicator_le_self _ _ x)
        ((lpQuasiNorm_lt_top_iff hp).mp hf_lp).ne ?_
      filter_upwards [huL0.ae_finite, hae_g_ne_top] with x _ hgx
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt |(u x).toReal|
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (g x).toReal
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
      have hx1 : x ∉ A₁ n := fun h ↦
        (h.trans (hN₁.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))).false
      have hx2 : x ∉ A₂ n := fun (h : ENNReal.ofReal (n : ℝ) < g x) ↦ h.not_ge (by
        rw [← ENNReal.ofReal_toReal hgx]
        exact ENNReal.ofReal_le_ofReal
          (hN₂.le.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))))
      dsimp only; rw [indicator_of_notMem (not_or.mpr ⟨hx1, hx2⟩)]
  have htend_u := htend_tail (fun x ↦ (u x).abs) (measurable_ereal_abs.comp huL0.measurable) hu_lp
  have htend_g := htend_tail g hg_meas hg_lp
  have htend_nμ : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ) ^ p * μ (F n)ᶜ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∫⁻ x in A₁ n, (u x).abs ^ p ∂μ) atTop (𝓝 0) :=
      h_sub_tend (fun n x hx ↦
        if hxM : x ∈ M then Or.inr hxM else Or.inl fun hF ↦ hx.not_ge hF.2.1) htend_u
    have h2 : Tendsto (fun n : ℕ ↦ ∫⁻ x in A₂ n, g x ^ p ∂μ) atTop (𝓝 0) :=
      h_sub_tend (fun n x hx ↦
        if hxM : x ∈ M then Or.inr hxM else Or.inl fun hF ↦ hx.not_ge hF.2.2) htend_g
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ ↦ bot_le) fun n ↦ ?_
    have hμ_le : μ (F n)ᶜ ≤ μ (A₁ n) + μ (A₂ n) := calc
      μ (F n)ᶜ ≤ μ (M ∪ (A₁ n ∪ A₂ n)) :=
        measure_mono (fun x hx ↦ by rcases hFc_sub n hx with (h | h) | h <;> tauto)
      _ ≤ μ M + (μ (A₁ n) + μ (A₂ n)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = μ (A₁ n) + μ (A₂ n) := by rw [hM_zero, zero_add]
    have hA1 : ENNReal.ofReal (n : ℝ) ^ p * μ (A₁ n) ≤ ∫⁻ x in A₁ n, (u x).abs ^ p ∂μ := by
      rw [← setLIntegral_const]; refine setLIntegral_mono' (hA₁_meas n) fun x hx ↦ ?_
      cases hux : u x with
      | bot => simp [ENNReal.top_rpow_of_pos hp]
      | top => simp [ENNReal.top_rpow_of_pos hp]
      | coe r =>
        rw [EReal.abs_def]; refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
        have hx' : (n : ℝ) < |r| := by simpa [A₁, hux] using hx
        exact le_of_lt hx'
    have hA2 : ENNReal.ofReal (n : ℝ) ^ p * μ (A₂ n) ≤ ∫⁻ x in A₂ n, g x ^ p ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hA₂_meas n) fun x hx ↦ ENNReal.rpow_le_rpow (le_of_lt hx) hp.le
    exact (mul_le_mul_right hμ_le _).trans ((mul_add _ _ _).le.trans (add_le_add hA1 hA2))
  have htend_lp : Tendsto (fun n : ℕ ↦
      lpQuasiNorm p μ (fun x ↦ (u x - (ext_v n x : EReal)).abs)) atTop (𝓝 0) := by
    simp_rw [lpQuasiNorm_def]; refine hrpow_tend ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using
        ENNReal.Tendsto.const_mul (htend_u.add htend_nμ) (Or.inr (two_rpow_lt_top_cd p).ne))
      (fun _ ↦ bot_le) fun n ↦ ?_
    have hm_w : Measurable (fun x ↦ (u x - (ext_v n x : EReal)).abs ^ p) :=
      (measurable_ereal_abs.comp (huL0.measurable.sub
        (continuous_coe_real_ereal.measurable.comp (hcont_v n).measurable))).pow_const p
    have hsub_zero : ∫⁻ x in F n, (u x - (ext_v n x : EReal)).abs ^ p ∂μ = 0 := by
      rw [setLIntegral_eq_zero_iff' (hF_meas n) hm_w.aemeasurable]
      refine ae_of_all _ fun x hxF ↦ ?_
      have hx_bot : u x ≠ ⊥ := fun h ↦ hxF.1 (Or.inl (Or.inr (Or.inl h)))
      have hx_top : u x ≠ ⊤ := fun h ↦ hxF.1 (Or.inl (Or.inr (Or.inr h)))
      rw [(hext_spec n).2.1 hxF]
      conv_lhs => arg 1; arg 1; arg 1; rw [← EReal.coe_toReal hx_top hx_bot]
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.abs_zero, ENNReal.zero_rpow_of_pos hp]
    rw [← lintegral_add_compl _ (hF_meas n), hsub_zero, zero_add]
    have hm₁ : Measurable (fun x ↦ (u x).abs ^ p) :=
      (measurable_ereal_abs.comp huL0.measurable).pow_const p
    refine (lintegral_mono (μ := μ.restrict (F n)ᶜ) fun x ↦
      (ENNReal.rpow_le_rpow (abs_add_le_ereal (u x) (-(ext_v n x : EReal))) hp.le).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)).trans ?_
    rw [lintegral_const_mul' _ _ (two_rpow_lt_top_cd p).ne, lintegral_add_left hm₁]
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    exact (lintegral_mono (μ := μ.restrict (F n)ᶜ) fun x ↦ by
      rw [EReal.abs_neg, EReal.abs_def]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_le.mpr ((hext_spec n).2.2 x)))
        hp.le).trans_eq (setLIntegral_const _ _)
  have htend_dot : Tendsto (fun n : ℕ ↦
      hajlaszDotSeminorm s p μ (fun x ↦ u x - (ext_v n x : EReal))) atTop (𝓝 0) := by
    have h_g_ind :
        Tendsto (fun n ↦ lpQuasiNorm p μ (fun z ↦ (F n)ᶜ.indicator g z)) atTop (𝓝 0) := by
      simp_rw [lpQuasiNorm_def]; refine hrpow_tend ?_
      refine htend_g.congr fun n ↦ ?_
      rw [← lintegral_indicator (hF_meas n).compl]
      congr 1; ext z; by_cases hz : z ∈ (F n)ᶜ <;> simp [hz, ENNReal.zero_rpow_of_pos hp]
    have h_dom : Tendsto (fun n : ℕ ↦ max 1 ((2 : ℝ≥0∞) ^ (1 / p - 1)) *
        (lpQuasiNorm p μ (fun z ↦ (F n)ᶜ.indicator g z) +
          ENNReal.ofReal (3 : ℝ) * (ENNReal.ofReal (n : ℝ) ^ p * μ (F n)ᶜ) ^ (1 / p)))
        atTop (𝓝 0) := by
      have h_n_ind : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (3 : ℝ) * (ENNReal.ofReal (n : ℝ) ^ p * μ (F n)ᶜ) ^ (1 / p))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul
          (a := ENNReal.ofReal (3 : ℝ)) (hrpow_tend htend_nμ) (Or.inr ENNReal.ofReal_ne_top)
      simpa only [add_zero, mul_zero] using ENNReal.Tendsto.const_mul (h_g_ind.add h_n_ind)
        (Or.inr (max_lt ENNReal.one_lt_top (two_rpow_lt_top_cd (1 / p - 1))).ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_dom
      (fun _ ↦ bot_le) fun n ↦ ?_
    refine (hajlaszDotSeminorm_le (h_w_grad n)).trans ?_
    rw [show ((F n)ᶜ.indicator fun z ↦ g z + ENNReal.ofReal (3 * (n : ℝ))) =
        ((F n)ᶜ.indicator g) + ((F n)ᶜ.indicator fun _ ↦ ENNReal.ofReal (3 * (n : ℝ))) by
      ext z; by_cases hz : z ∈ (F n)ᶜ <;> simp [hz]]
    refine (lpQuasiNorm_add_le hp (hg_meas.indicator (hF_meas n).compl).aemeasurable
      (measurable_const.indicator (hF_meas n).compl).aemeasurable).trans ?_
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    rw [lpQuasiNorm_def,
      show (fun x ↦ ((F n)ᶜ.indicator (fun _ ↦ ENNReal.ofReal (3 * (n : ℝ))) x) ^ p) =
        (F n)ᶜ.indicator fun _ ↦ ENNReal.ofReal (3 : ℝ) ^ p * ENNReal.ofReal (n : ℝ) ^ p by
      ext x; by_cases hx : x ∈ (F n)ᶜ
      · simp only [indicator_of_mem hx, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      · simp [hx, ENNReal.zero_rpow_of_pos hp],
      lintegral_indicator (hF_meas n).compl, setLIntegral_const, mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  have htend_norm : Tendsto (fun n : ℕ ↦
      hajlaszNorm s p μ (fun x ↦ u x - (ext_v n x : EReal))) atTop (𝓝 0) := by
    simpa only [hajlaszNorm_def, add_zero] using htend_lp.add htend_dot
  intro ε hε
  set δ : ℝ≥0∞ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.mp htend_norm) (δ / 2)
    (ENNReal.div_pos hδ_pos.ne' ofNat_ne_top)).exists
  have hlt : hajlaszNorm s p μ (fun x ↦ u x - (ext_v n x : EReal)) < ε :=
    hn.trans_lt ((ENNReal.half_lt_self hδ_pos.ne'
      (min_le_right ε 1 |>.trans_lt one_lt_top).ne).trans_le (min_le_left ε 1))
  have hw_mem := memHajlasz_iff_hajlaszNorm_lt_top.mpr (hlt.trans_le le_top)
  let w : X → EReal := fun x ↦ u x - (ext_v n x : EReal)
  have hv_lp : lpQuasiNorm p μ (fun x ↦ ((ext_v n x : EReal)).abs) < ⊤ := by
    have hle_abs : ∀ x, ((ext_v n x : EReal)).abs ≤ (u x).abs + (w x).abs := fun x ↦ by
      cases hx : u x with
      | bot => simp
      | top => simp
      | coe rx =>
        dsimp only [w]; rw [hx, ← EReal.coe_sub, EReal.abs_def, EReal.abs_def, EReal.abs_def,
          ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by simpa using abs_sub rx (rx - ext_v n x))
    exact (lpQuasiNorm_mono hp.le hle_abs).trans_lt
      ((lpQuasiNorm_add_le hp (measurable_ereal_abs.comp huL0.measurable).aemeasurable
        (measurable_ereal_abs.comp hw_mem.inL0.measurable).aemeasurable).trans_lt
        (ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top (two_rpow_lt_top_cd _))
          (ENNReal.add_lt_top.mpr ⟨hu_lp, hw_mem.2⟩)))
  obtain ⟨_, gw, hgw_grad, hgw_lp⟩ := hw_mem.memDotHajlasz
  have hv_grad : IsSGradient s μ (fun x ↦ (ext_v n x : EReal)) (fun x ↦ g x + gw x) := by
    obtain ⟨_, hgw_meas, Nw, hNw, hpt_w⟩ := hgw_grad
    refine ⟨InL0.of_continuous μ (hcont_v n), hg_meas.add hgw_meas,
      M ∪ Nw, measure_union_null hM_zero hNw, fun x hx y hy ↦ ?_⟩
    have hM_sub : ∀ {z}, z ∉ M → z ∉ N ∧ u z ≠ ⊥ ∧ u z ≠ ⊤ := fun {z} hz ↦
      ⟨fun h ↦ hz (Or.inl (Or.inl (subset_toMeasurable μ N h))),
        fun h ↦ hz (Or.inl (Or.inr (Or.inl h))), fun h ↦ hz (Or.inl (Or.inr (Or.inr h)))⟩
    have hx' := hM_sub (fun h ↦ hx (Or.inl h))
    have hy' := hM_sub (fun h ↦ hy (Or.inl h))
    obtain ⟨_, _, _, _, hu_diff⟩ := hpt hx'.1 hy'.1
    obtain ⟨_, _, _, _, hw_diff⟩ := hpt_w (fun h ↦ hx (Or.inr h)) (fun h ↦ hy (Or.inr h))
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    rw [EReal.toReal_coe, EReal.toReal_coe]
    have hwx : ∀ {z}, z ∉ M → (w z).toReal = (u z).toReal - ext_v n z := fun {z} hz ↦ by
      dsimp only [w]
      conv_lhs => rw [← EReal.coe_toReal (hM_sub hz).2.2 (hM_sub hz).2.1, ← EReal.coe_sub]
      exact EReal.toReal_coe _
    rw [hwx (fun h ↦ hx (Or.inl h)), hwx (fun h ↦ hy (Or.inl h))] at hw_diff
    have htri : |ext_v n x - ext_v n y| ≤ |(u x).toReal - (u y).toReal| +
        |((u x).toReal - ext_v n x) - ((u y).toReal - ext_v n y)| := by
      rw [show ext_v n x - ext_v n y = ((u x).toReal - (u y).toReal) -
          (((u x).toReal - ext_v n x) - ((u y).toReal - ext_v n y)) by ring]; exact abs_sub _ _
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact (add_le_add hu_diff hw_diff).trans_eq (by rw [← mul_add]; ring)
  have hggw_lp :=
    (lpQuasiNorm_add_le hp hg_meas.aemeasurable hgw_grad.measurable.aemeasurable).trans_lt
      (ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top (two_rpow_lt_top_cd _))
        (ENNReal.add_lt_top.mpr ⟨hg_lp, hgw_lp⟩))
  exact ⟨ext_v n, hcont_v n, ⟨⟨InL0.of_continuous μ (hcont_v n), _, hv_grad, hggw_lp⟩, hv_lp⟩, hlt⟩

end ContinuousDensity

end

end Papers.arxiv_2506_05037

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.RadonCrossing

/-!
# 4-Quadrant Crossing Smoothness Theorems and Uniform Time Bonus (`arXiv:2510.16613`)

Formalization of the 4-quadrant crossing theorems (`\eqref{cond1}`, `\eqref{cond2}`, and
Theorem 1's ODE core `\eqref{condn}`) and the bounded-`|e₀|` uniform time bonus from Section 3 of
Rozanova & Chizhonkov (`arXiv:2510.16613v1`).
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

/-! ### Section 3.3: 4-Quadrant Smoothness Theorems and Bounded-`|e₀|` Time Bonus -/

/-- **Theorem 1 ODE Core (`\eqref{condn}`), nonstrict margin form**: for `n ≥ 1`, if
`K_-^{n-1} (1 - e₀)² - e₀² / K_- - p₀² ≥ m > 0`, then `e₀ < 1` and `q θ > 0` for all
`θ ∈ [0, n π]`. -/
theorem pos_of_sufficientCondition_ge {n : ℕ} (hn : 1 ≤ n) {KMin m p₀ e₀ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (hm : 0 < m)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : m ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi), 0 < q θ := by
  simpa only [add_zero] using no_crossing_Icc_pi_mul_add hn hKMin_pos hKMin_le hm hK h hq₀ hp₀
    he₀ hcond le_rfl (by norm_num) (by norm_num) (by norm_num) (by linarith)

/-- **Theorem 1 ODE Core (`\eqref{condn}`), strict pointwise form**: for `n ≥ 1`, if
`K_-^{n-1} (1 - e₀)² - e₀² / K_- - p₀² > 0`, then `e₀ < 1` and `q θ > 0` for all
`θ ∈ [0, n π]`. -/
theorem pos_of_sufficientCondition_gt {n : ℕ} (hn : 1 ≤ n) {KMin p₀ e₀ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : 0 < KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi), 0 < q θ :=
  pos_of_sufficientCondition_ge hn hKMin_pos hKMin_le hcond hK h hq₀ hp₀ he₀ le_rfl

/-- **First-turn condition `\eqref{cond1}`**: if `p₀² + 2 e₀ - 1 < (1 - 1 / K_-) e₀²`, then
`e₀ < 1` and `q θ > 0` for all `θ ∈ [0, π]`. -/
theorem pos_of_cond1 {KMin p₀ e₀ : ℝ} (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : p₀ ^ 2 + 2 * e₀ - 1 < (1 - 1 / KMin) * e₀ ^ 2) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 < q θ := by
  have h1 : 0 < KMin ^ (1 - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2 := by
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [one_div] at hcond
    have hdiv : e₀ ^ 2 / KMin = KMin⁻¹ * e₀ ^ 2 := div_eq_inv_mul _ _
    linarith
  simpa only [Nat.cast_one, one_mul] using
    pos_of_sufficientCondition_gt (n := 1) le_rfl hKMin_pos hKMin_le hK h hq₀ hp₀ he₀ h1

/-- **First-turn condition `\eqref{cond1}` for `p₀ = 0`**: if `2 e₀ - 1 < (1 - 1 / K_-) e₀²`,
then `e₀ < 1` and `q θ > 0` for all `θ ∈ [0, π]`. -/
theorem pos_of_cond1_p0_zero {KMin e₀ : ℝ} (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = 0) (he₀ : eBar 0 = e₀)
    (hcond : 2 * e₀ - 1 < (1 - 1 / KMin) * e₀ ^ 2) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) Real.pi, 0 < q θ :=
  pos_of_cond1 hKMin_pos hKMin_le hK h hq₀ hp₀ he₀
    (by simpa only [sq, mul_zero, zero_add] using hcond)

/-- **Extended first-turn condition `\eqref{cond1}` for `p₀ = 0` and `0 ≤ e₀`**: when `p₀ = 0`,
`0 ≤ e₀`, and `2 e₀ - 1 < (1 - 1 / K_-) e₀²`, positivity holds on `[0, 2π]`. -/
theorem pos_of_cond1_p0_zero_nonneg_e0 {KMin e₀ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (he₀_nn : 0 ≤ e₀)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = 0) (he₀ : eBar 0 = e₀)
    (hcond : 2 * e₀ - 1 < (1 - 1 / KMin) * e₀ ^ 2) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < q θ := by
  have hcond' : 0 < KMin ^ (1 - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - 0 ^ 2 := by
    simp only [Nat.sub_self, pow_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    rw [one_div] at hcond
    have hdiv : e₀ ^ 2 / KMin = KMin⁻¹ * e₀ ^ 2 := div_eq_inv_mul _ _
    linarith
  obtain ⟨_, he1, h1e_pos, habs, _, _, _⟩ :=
    initial_cond_bounds (n := 1) hKMin_pos hKMin_le hcond' le_rfl
  refine ⟨he1, ?_⟩
  rcases he₀_nn.eq_or_lt with rfl | he₀_pos
  · intro θ hθ
    rw [(eq_const_of_isExtLinCharSolOn_zero_init h hq₀ hp₀ he₀ θ hθ.1).1]
    exact zero_lt_one
  · have hpos0 : 0 < e₀ ^ 2 + 0 ^ 2 := by positivity
    by_contra hnot; push Not at hnot
    obtain ⟨θStar, hθStar_mem, hq_le⟩ := hnot
    set u : ℝ → ℝ := fun θ ↦ q θ - (1 - e₀)
    set v : ℝ → ℝ := pBar
    set r : ℝ → ℝ := pruferRadius u v
    have hSL := isSturmLiouvilleSolOn_shifted_of_isExtLinCharSolOn (convex_Ici 0)
      (le_rfl : (0 : ℝ) ∈ Ici 0) h hq₀ he₀
    rw [ODE.isSturmLiouvilleSolOn_iff] at hSL
    have hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ :=
      fun θ hθ ↦ by simpa only [div_inv_eq_mul, mul_comm] using (hSL θ hθ).2.1
    have hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ :=
      fun θ hθ ↦ by simpa only [one_mul] using (hSL θ hθ).2.2
    obtain ⟨φ₀, hφ₀_mem, φ, hφ₀, hrecon, _, hφ_deriv⟩ :=
      exists_prufer_lift_of_isExtLinCharSolOn h hq₀ hp₀ he₀ hpos0
    obtain ⟨hφ_mono, hsub_mono⟩ :=
      prufer_phase_strictMono_and_theta_sub_phase_mono hKMin_pos hK hφ_deriv
    have hφ_cont : ContinuousOn φ (Ici 0) :=
      fun θ hθ ↦ (hφ_deriv θ hθ).continuousAt.continuousWithinAt
    have hu0 : u 0 = e₀ := by simp [u, hq₀]
    have hφ₀_eq : φ₀ = Real.pi / 2 := by
      have h0 := hrecon 0 le_rfl
      have hcos0 : Real.cos φ₀ = 0 := by
        have hv0 : v 0 = 0 := hp₀
        rw [h0.2.2, hφ₀] at hv0
        exact (mul_eq_zero.1 hv0).resolve_left h0.1.ne'
      have hsin_pos : 0 < Real.sin φ₀ := by
        have : e₀ = r 0 * Real.sin φ₀ := by rw [← hu0, ← hφ₀]; exact h0.2.1
        nlinarith [h0.1]
      rw [Real.cos_eq_zero_iff] at hcos0
      obtain ⟨k, hk⟩ := hcos0
      have hk0 : k = 0 := by
        have hlo : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := hk ▸ hφ₀_mem.1
          nlinarith [Real.pi_pos]
        have hhi : 2 * (k : ℝ) + 1 < 4 := by
          have : (2 * (k : ℝ) + 1) * Real.pi / 2 < 2 * Real.pi := hk ▸ hφ₀_mem.2
          nlinarith [Real.pi_pos]
        have hlo' : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hlo
        have hhi' : 2 * k + 1 < (4 : ℤ) := by exact_mod_cast hhi
        have hk_int : k = 0 ∨ k = 1 := by omega
        rcases hk_int with rfl | rfl
        · rfl
        · exfalso
          have hpi32 : φ₀ = Real.pi + Real.pi / 2 := by rw [hk]; push_cast; ring
          rw [hpi32, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two] at hsin_pos
          linarith
      rw [hk, hk0]; simp
    obtain ⟨θ', hθ'_mem, j, γ, hγ_mem, hφθ', hcross⟩ :=
      qiii_crossing_reduction habs hθStar_mem.1 hu hrecon (hφ₀ ▸ hφ₀_mem) hφ_cont hφ_mono hu0
        (by dsimp [u]; linarith)
    have hφθ'_end : φ θ' ≤ Real.pi / 2 + 2 * Real.pi := by
      have := hsub_mono le_rfl hθ'_mem.1 hθ'_mem.1
      dsimp only at this
      rw [hφ₀, hφ₀_eq] at this
      linarith [hθ'_mem.2.trans hθStar_mem.2]
    have hj0 : j = 0 := by
      by_contra hj_ne
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj_ne
      have h1 : 3 * Real.pi ≤ (2 * j + 1 : ℕ) * Real.pi := by
        have : (3 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
        nlinarith [Real.pi_pos]
      rw [hφθ'] at hφθ'_end; linarith [hγ_mem.1, Real.pi_pos]
    subst hj0
    have hpi_mem : Real.pi ∈ Icc (φ 0) (φ θ') := by
      rw [hφ₀, hφ₀_eq, hφθ']; push_cast
      exact ⟨by linarith [Real.pi_pos], by linarith [hγ_mem.1]⟩
    obtain ⟨t₁, ht₁_mem, hφt₁⟩ := intermediate_value_Icc hθ'_mem.1
      (hφ_cont.mono Icc_subset_Ici_self) hpi_mem
    have hq2 := radius_bound_odd_quarter (m := 0) hKMin_pos hKMin_le le_rfl ht₁_mem.1
      (fun θ hθ ↦ (hK θ hθ).1) hu hv hrecon hφ_mono
      (by rw [hφ₀, hφ₀_eq, Nat.cast_zero, zero_mul, zero_add]) (by simpa using hφt₁.le)
    have hq3 := radius_antitone_even_quarter (m := 1) ht₁_mem.1 ht₁_mem.2
      (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono
      (by simpa using hφt₁.symm.le) (by rw [hφθ']; push_cast; linarith [hγ_mem.2])
    have hr0_sq : r 0 ^ 2 = e₀ ^ 2 := by
      have h0 : u 0 = r 0 * Real.sin (φ 0) ∧ v 0 = r 0 * Real.cos (φ 0) := (hrecon 0 le_rfl).2
      rw [← prufer_radius_sq_eq_u_sq_add_v_sq h0, hu0, hp₀, zero_pow two_ne_zero, add_zero]
    have hlt_sq : r θ' ^ 2 < (1 - e₀) ^ 2 := by
      calc r θ' ^ 2 ≤ r t₁ ^ 2 := hq3.1
        _ ≤ KMin⁻¹ * r 0 ^ 2 := hq2.2
        _ = e₀ ^ 2 / KMin := by rw [hr0_sq, inv_mul_eq_div]
        _ < (1 - e₀) ^ 2 := by linarith [hcond']
    have hsin_le : Real.sin γ ≤ 1 := Real.sin_le_one γ
    have hrθ'_pos : 0 < r θ' := (hrecon θ' hθ'_mem.1).1
    have hcross' : 1 - e₀ ≤ r θ' * Real.sin γ := hcross
    have hle_r : 1 - e₀ ≤ r θ' := hcross'.trans (mul_le_of_le_one_right hrθ'_pos.le hsin_le)
    exact absurd (pow_le_pow_left₀ h1e_pos.le hle_r 2) hlt_sq.not_ge

/-- **Second-turn condition `\eqref{cond2}`**: if `p₀² < K_- (1 - e₀)² - e₀² / K_-`, then
`e₀ < 1` and `q θ > 0` for all `θ ∈ [0, 2π]`. -/
theorem pos_of_cond2 {KMin p₀ e₀ : ℝ} (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Ici 0) P pBar eBar q)
    (hq₀ : q 0 = 1) (hp₀ : pBar 0 = p₀) (he₀ : eBar 0 = e₀)
    (hcond : p₀ ^ 2 < KMin * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin) :
    e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < q θ := by
  have h1 : 0 < KMin ^ (2 - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2 := by
    simp only [Nat.add_one_sub_one, pow_one]
    linarith
  simpa only [Nat.cast_ofNat] using
    pos_of_sufficientCondition_gt (n := 2) (by decide) hKMin_pos hKMin_le hK h hq₀ hp₀ he₀ h1

/-- **Bounded-`|e₀|` Uniform Time Bonus**: given `1 ≤ n`, `m > 0`, and `M₀ > 0`, for the
explicit uniform bonus `δ := m / (12 * 5 ^ n * (1 + M₀) ^ 2) > 0`, every trajectory with
`|e₀| ≤ M₀` satisfying `K_-^{n-1} (1 - e₀)² - e₀² / K_- - p₀² ≥ m` satisfies `q θ > 0`
on `[0, n π + δ]`. -/
theorem pos_uniform_time_bonus_of_sufficientCondition_ge {n : ℕ} (hn : 1 ≤ n)
    {m M₀ : ℝ} (hm : 0 < m) (hM₀ : 0 < M₀) :
    let δ := m / (12 * 5 ^ n * (1 + M₀) ^ 2)
    0 < δ ∧
    ∀ {KMin p₀ e₀ : ℝ} {P pBar eBar q : ℝ → ℝ},
      0 < KMin → KMin ≤ 1 → |e₀| ≤ M₀ →
      (∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1) →
      IsExtLinCharSolOn (Ici 0) P pBar eBar q →
      q 0 = 1 → pBar 0 = p₀ → eBar 0 = e₀ →
      m ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2 →
      e₀ < 1 ∧ ∀ θ ∈ Icc (0 : ℝ) (n * Real.pi + δ), 0 < q θ := by
  dsimp only
  set δ : ℝ := m / (12 * 5 ^ n * (1 + M₀) ^ 2)
  have hM_pos : 0 < 1 + M₀ := by linarith
  have hδ_pos : 0 < δ := by positivity
  refine ⟨hδ_pos, ?_⟩
  intro KMin p₀ e₀ P pBar eBar q hKMin_pos hKMin_le he_bd hK h hq₀ hp₀ he₀ hcond
  obtain ⟨_, he1, h1e_pos, _, hm_le, _, _⟩ :=
    initial_cond_bounds (n := n) hKMin_pos hKMin_le hm hcond
  have h1e_le : 1 - e₀ ≤ 1 + M₀ := by linarith [(abs_le.1 he_bd).1]
  have h1e_sq_le : (1 - e₀) ^ 2 ≤ (1 + M₀) ^ 2 := by nlinarith
  have hm_bd : m ≤ (1 + M₀) ^ 2 := hm_le.trans h1e_sq_le
  have h5n_pos : (0 : ℝ) < 5 ^ n := by positivity
  have h5_ge : (5 : ℝ) ≤ 5 ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hn
  have hδ_lt1 : δ < 1 / 5 := by
    have h1 : δ ≤ 1 / (12 * 5 ^ n) := by
      calc δ = (m / (1 + M₀) ^ 2) / (12 * 5 ^ n) := by
            dsimp [δ]; field_simp [h5n_pos.ne', hM_pos.ne']
        _ ≤ 1 / (12 * 5 ^ n) := by
            gcongr; exact (div_le_one (sq_pos_of_pos hM_pos)).2 hm_bd
    have h60 : (60 : ℝ) ≤ 12 * 5 ^ n := by linarith
    have h2 : (1 : ℝ) / (12 * 5 ^ n) ≤ 1 / 60 := one_div_le_one_div_of_le (by norm_num) h60
    linarith
  have hδ_4n : 4 ^ n * δ < 1 / 5 := by
    have h45 : (4 / 5 : ℝ) ^ n ≤ 4 / 5 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    calc 4 ^ n * δ = (m / (1 + M₀) ^ 2) * ((4 / 5 : ℝ) ^ n / 12) := by
          dsimp [δ]; rw [div_pow]; field_simp [h5n_pos.ne', hM_pos.ne']
      _ ≤ 1 * ((4 / 5) / 12) := by
          apply mul_le_mul ((div_le_one (sq_pos_of_pos hM_pos)).2 hm_bd)
          · linarith
          · positivity
          · norm_num
      _ < 1 / 5 := by norm_num
  have hδ_4n1 : 4 ^ (n + 1) * δ < 1 := by
    calc 4 ^ (n + 1) * δ = 4 * (4 ^ n * δ) := by rw [pow_succ', mul_assoc]
      _ < 4 * (1 / 5) := by linarith
      _ < 1 := by norm_num
  have hδ_5n : 5 ^ n * (1 - e₀) ^ 2 * δ < m / 2 := by
    calc 5 ^ n * (1 - e₀) ^ 2 * δ ≤ 5 ^ n * (1 + M₀) ^ 2 * δ := by gcongr
      _ = m / 12 := by dsimp [δ]; field_simp [h5n_pos.ne', hM_pos.ne']
      _ < m / 2 := by linarith
  exact no_crossing_Icc_pi_mul_add hn hKMin_pos hKMin_le hm hK h hq₀ hp₀ he₀ hcond
    hδ_pos.le hδ_lt1 hδ_4n hδ_4n1 hδ_5n

end

end

end Papers.arxiv_2510_16613

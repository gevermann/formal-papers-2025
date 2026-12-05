module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.TwoBladesRegimes

/-! # Two-Blade Friendship Graph ($m = 2$): Examples 1 and 2

Formalizes Examples 1 and 2 of Saber Jafarizadeh (arXiv:2501.02117v1, Section 3.1) under standard
Lean axioms: curved Pareto-optimal fronts in $[0, t_*]$, strict anti-monotonicity, global lower
bounds (`ex2Disc_pos`), and the flat Regime I / Regime II fronts above $t_*$.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

private lemma bL0 : bladeLeft (0 : Fin 2) = 1 := Fin.ext (by norm_num [bladeLeft_val])
private lemma bR0 : bladeRight (0 : Fin 2) = 2 := Fin.ext (by norm_num [bladeRight_val])
private lemma bL1 : bladeLeft (1 : Fin 2) = 3 := Fin.ext (by norm_num [bladeLeft_val])
private lemma bR1 : bladeRight (1 : Fin 2) = 4 := Fin.ext (by norm_num [bladeRight_val])

private lemma ray_ge {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) π q) (v : Fin 5 → ℝ)
    (h0 : ∑ k : Fin 5, π k * v k = 0) :
    0 ≤ dotProduct v (symmLaplacian q *ᵥ v) - (1 - slem π q) * ∑ k : Fin 5, π k * v k ^ 2 :=
  sub_nonneg.mpr (((slem_le_iff_rayleigh hπ hq.isSymm (slem_nonneg π q)).mp le_rfl v h0).1)
private lemma ray_le {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) π q) (v : Fin 5 → ℝ)
    (h0 : ∑ k : Fin 5, π k * v k = 0) :
    0 ≤ (1 + slem π q) * ∑ k : Fin 5, π k * v k ^ 2 - dotProduct v (symmLaplacian q *ᵥ v) :=
  sub_nonneg.mpr (((slem_le_iff_rayleigh hπ hq.isSymm (slem_nonneg π q)).mp le_rfl v h0).2)
private lemma quad_twoBlade_w {π : Fin 5 → ℝ} {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) π q) (w a b c : ℝ) :
    ![w, w - a, w - a, w + b, w + c] ⬝ᵥ symmLaplacian q *ᵥ ![w, w - a, w - a, w + b, w + c] =
      (q 0 1 + q 0 2) * a ^ 2 + q 0 3 * b ^ 2 + q 0 4 * c ^ 2 + q 3 4 * (b - c) ^ 2 := by
  rw [quad_symmLaplacian_twoBlade hq.isSymm hq.zero_of_not_adj]; norm_num; ring
private lemma quad_twoBlade_ua {π : Fin 5 → ℝ} {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) π q) (b c : ℝ) :
    ![0, 0, 0, b, c] ⬝ᵥ symmLaplacian q *ᵥ ![0, 0, 0, b, c] =
      q 0 3 * b ^ 2 + q 0 4 * c ^ 2 + q 3 4 * (b - c) ^ 2 := by
  rw [quad_symmLaplacian_twoBlade hq.isSymm hq.zero_of_not_adj]; norm_num
private lemma sqrt_diff_lt_of_quad {r₁ r₂ t₁ t₂ : ℝ} (Ah B k : ℝ) (hr1 : 0 < r₁) (hr2 : 0 < r₂)
    (hlt : t₁ < t₂) (hdiff : r₁ ^ 2 - r₂ ^ 2 = (t₂ - t₁) * (2 * Ah - B * (t₁ + t₂)))
    (h1 : Ah - B * t₁ < k * r₁) (h2 : Ah - B * t₂ ≤ k * r₂) : r₁ - r₂ < k * (t₂ - t₁) := by
  have hsum : 2 * Ah - B * (t₁ + t₂) < k * (r₁ + r₂) := by linarith
  exact lt_of_mul_lt_mul_right (by
    rw [show (r₁ - r₂) * (r₁ + r₂) = r₁ ^ 2 - r₂ ^ 2 by ring, hdiff]; nlinarith) (by positivity)
private lemma dual_finish {s s' H U V N E : ℝ}
    (h1 : 0 ≤ (1 + s') * H - U + (V - (1 - s') * N)) (h2 : U - V = E)
    (h3 : (1 + s) * H - (1 - s) * N - E = 0) (hd : 0 < H + N) : s ≤ s' := by
  have heq : (s' - s) * (H + N) = ((1 + s') * H - U + (V - (1 - s') * N)) + (U - V - E) -
      ((1 + s) * H - (1 - s) * N - E) := by ring
  rw [h2, h3, sub_self, sub_zero, add_zero] at heq
  exact le_of_sub_nonneg (nonneg_of_mul_nonneg_left (heq ▸ h1) hd)
private lemma twoBlade_schur_lower {π : Fin 5 → ℝ} (hπ : IsPositiveDist π) {p0 k : ℝ}
    (hpi : π = ![p0, 1, 1, 1, k]) (hk : 1 ≤ k) {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) π q) {H1 H2 l1 l2 : ℝ} (hH1 : 0 < H1)
    (hH2 : 0 ≤ H2) (hl1 : 0 < l1) (hl2 : 0 < l2) (h12 : H1 * l2 ≤ H2 * l1)
    (hk12 : (k - 1) * H2 * l1 ≤ (k + 1) * H1 * l2) :
    let w0l := (2 * l1 - (k + 1) * l2) / (p0 + 3 + k)
    let c := (H2 ^ 2 - (H1 ^ 2 / l1 ^ 2) * l2 ^ 2) / k
    ∃ V N : ℝ, 0 ≤ V - (1 - slem π q) * N ∧ 0 < N ∧
      V = (q 0 1 + q 0 2) * H1 ^ 2 + (q 0 3 + q 0 4) * H2 ^ 2 + (k + 1) ^ 2 * c * q 3 4 ∧
      l1 ^ 2 * N = H1 ^ 2 * (p0 * w0l ^ 2 + 2 * (w0l - l1) ^ 2 + (1 + k) * (w0l + l2) ^ 2) +
        (l1 ^ 2 * H2 ^ 2 - H1 ^ 2 * l2 ^ 2) * (k + 1) := by
  intro w0l c
  have ⟨hk0, hp0⟩ : (0 : ℝ) < k ∧ 0 < p0 := ⟨by linarith, by simpa [hpi] using hπ.pos 0⟩
  let a := H1 ^ 2 / l1 ^ 2; let b := -((k - 1) * c / (2 * l2)); let r := b / a
  let ua : Fin 5 → ℝ := ![0, 0, 0, k, -1]
  let v1 : Fin 5 → ℝ := ![w0l, w0l - l1, w0l - l1, w0l + (l2 + k * r), w0l + (l2 - r)]
  have ha : 0 < a := div_pos (sq_pos_of_pos hH1) (sq_pos_of_pos hl1)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hl1), ← mul_pow, ← mul_pow]
    exact sq_le_sq' (by nlinarith) h12)) hk0.le
  have hcb : 0 ≤ c - b ^ 2 / a := by
    rw [show c - b ^ 2 / a = c * ((k + 1) * H1 * l2 - (k - 1) * H2 * l1) *
        ((k + 1) * H1 * l2 + (k - 1) * H2 * l1) / (4 * k * H1 ^ 2 * l2 ^ 2) by
      dsimp [c, b, a]; field_simp [hH1.ne', hl1.ne', hl2.ne', hk0.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg hc (by linarith)) (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by linarith) hH2) hl1.le))) (by positivity)
  have hv0 : ∑ i : Fin 5, π i * v1 i = 0 := by
    rw [Fin.sum_univ_five, hpi]; norm_num [v1]; dsimp [w0l]; field_simp; ring
  have hua0 : ∑ i : Fin 5, π i * ua i = 0 := by rw [Fin.sum_univ_five, hpi]; norm_num [ua]
  have hN_eq : l1 ^ 2 * (a * (∑ i : Fin 5, π i * v1 i ^ 2) + (c - b ^ 2 / a) *
      (∑ i : Fin 5, π i * ua i ^ 2)) = H1 ^ 2 * (p0 * w0l ^ 2 + 2 * (w0l - l1) ^ 2 +
      (1 + k) * (w0l + l2) ^ 2) + (l1 ^ 2 * H2 ^ 2 - H1 ^ 2 * l2 ^ 2) * (k + 1) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five, hpi]; norm_num [v1, ua]
    dsimp [r, b, c, a]; field_simp [hH1.ne', hl1.ne', hk0.ne']; ring
  have hwl : w0l - l1 ≠ 0 := sub_ne_zero.mpr
    ((div_lt_iff₀ (by linarith : 0 < p0 + 3 + k)).mpr (by nlinarith) : w0l < l1).ne
  have hN_pos : 0 < a * (∑ i : Fin 5, π i * v1 i ^ 2) +
      (c - b ^ 2 / a) * (∑ i : Fin 5, π i * ua i ^ 2) := by
    have hdiff : 0 ≤ l1 ^ 2 * H2 ^ 2 - H1 ^ 2 * l2 ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h12) (add_nonneg (mul_nonneg hH2 hl1.le)
        (mul_nonneg hH1.le hl2.le))]
    refine pos_of_mul_pos_right ?_ (sq_nonneg l1); rw [hN_eq]; positivity
  refine ⟨a * (v1 ⬝ᵥ symmLaplacian q *ᵥ v1) + (c - b ^ 2 / a) * (ua ⬝ᵥ symmLaplacian q *ᵥ ua),
    a * (∑ i : Fin 5, π i * v1 i ^ 2) + (c - b ^ 2 / a) * (∑ i : Fin 5, π i * ua i ^ 2), ?_,
    hN_pos, ?_, hN_eq⟩
  · have := ray_ge hπ hq v1 hv0; have := ray_ge hπ hq ua hua0; nlinarith [ha.le, hcb]
  · rw [quad_twoBlade_w hq, quad_twoBlade_ua hq]
    dsimp [r, b, c, a]; field_simp [hH1.ne', hl1.ne', hl2.ne', hk0.ne']; ring

private lemma twoBlade_isParetoOptimal_of_curved {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {T t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ T) {Slem : ℝ → ℝ} {W : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hf : IsFeasibleGivenFriends π ![0, t] (W t)) (hs : slem π (W t) = Slem t)
    (hq0 : W t 1 2 = 0) (hq1 : W t 3 4 = t) (hanti : StrictAntiOn Slem (Set.Icc 0 T))
    (hlb : ∀ ⦃t' : ℝ⦄, 0 ≤ t' → t' ≤ T → ∀ ⦃q : Matrix (Fin 5) (Fin 5) ℝ⦄,
      IsFeasibleFriendshipWeights (m := 2) π q → q 3 4 = t' → Slem t' ≤ slem π q) :
    IsParetoOptimal (m := 2) π (W t) := by
  rw [isParetoOptimal_def]
  refine ⟨((isFeasibleGivenFriends_def _ _ _).mp hf).1, fun q hq hle ↦ ?_⟩
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff] at hle
  have h0 := hle.2 0; rw [bL0, bR0, hq0, zero_div, div_le_iff₀ (hπ.pos 1), zero_mul] at h0
  have hq12 : q 1 2 = 0 := le_antisymm h0 (hq.nonneg 1 2)
  have h1 := hle.2 1; rw [bL1, bR1, hq1] at h1
  have ht'le : q 3 4 ≤ t := (div_le_div_iff_of_pos_right (hπ.pos 3)).mp h1
  have ht'eq : q 3 4 = t := by_contra fun hne ↦ by
    linarith [hle.1, hanti ⟨hq.nonneg 3 4, ht'le.trans ht1⟩ ⟨ht0, ht1⟩ (lt_of_le_of_ne ht'le hne),
      hlb (hq.nonneg 3 4) (ht'le.trans ht1) hq rfl]
  rw [fmrmcWeightObj_def, fmrmcWeightObj_def, show slem π q = slem π (W t) by
    linarith [hle.1, ht'eq ▸ hlb (hq.nonneg 3 4) (ht'le.trans ht1) hq rfl]]
  congr 1; ext i; fin_cases i <;>
    simp [Fin.zero_eta, Fin.mk_one, bL0, bR0, bL1, bR1, hq0, hq1, hq12, ht'eq]

private lemma twoBlade_not_isParetoOptimal_of_gt {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    {t₀ s₀ : ℝ} {q₀ q : Matrix (Fin 5) (Fin 5) ℝ}
    (hf : IsFeasibleGivenFriends π ![0, t₀] q₀) (hs : slem π q₀ = s₀) (hmin : s₀ ≤ slem π q)
    (hq0 : q₀ 1 2 = 0) (hq1 : q₀ 3 4 = t₀) (hq : IsFeasibleFriendshipWeights (m := 2) π q)
    (hgt : t₀ < q 3 4) : ¬ IsParetoOptimal (m := 2) π q := by
  intro hp
  have hle : fmrmcWeightObj (m := 2) π q₀ ≤ fmrmcWeightObj (m := 2) π q := by
    rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff]
    exact ⟨by linarith, Fin.forall_fin_two.mpr ⟨by
      rw [bL0, bR0, hq0, zero_div]; exact div_nonneg (hq.nonneg 1 2) (hπ.pos 1).le,
      by rw [bL1, bR1, hq1]; exact div_le_div_of_nonneg_right hgt.le (hπ.pos 3).le⟩⟩
  have h1 := congr_fun (((isParetoOptimal_def _ _).mp hp).2 _
    ((isFeasibleGivenFriends_def _ _ _).mp hf).1 hle) (Fin.succ 1)
  rw [fmrmcWeightObj_succ, fmrmcWeightObj_succ, bL1, bR1, hq1] at h1
  linarith [(div_left_inj₀ (hπ.pos 3).ne').mp h1]

private lemma twoBlade_image_paretoOptimal_of_curved {π : Fin 5 → ℝ} (hπ : IsPositiveDist π)
    (hpi3 : π 3 = 1) {T : ℝ} {Slem : ℝ → ℝ} {W : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hq0 : ∀ t, W t 1 2 = 0) (hq1 : ∀ t, W t 3 4 = t)
    (hpo : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → IsParetoOptimal (m := 2) π (W t))
    (hs : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → slem π (W t) = Slem t)
    (hlb : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → ∀ ⦃q : Matrix (Fin 5) (Fin 5) ℝ⦄,
      IsFeasibleFriendshipWeights (m := 2) π q → q 3 4 = t → Slem t ≤ slem π q)
    (hnot : ∀ ⦃q : Matrix (Fin 5) (Fin 5) ℝ⦄, IsFeasibleFriendshipWeights (m := 2) π q →
      T < q 3 4 → ¬ IsParetoOptimal (m := 2) π q) :
    fmrmcWeightObj (m := 2) π '' {q | IsParetoOptimal (m := 2) π q} =
      (fun t ↦ fmrmcObjVec (Slem t) ![0, t]) '' Set.Icc 0 T := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]; constructor
  · rintro ⟨q, hp, rfl⟩
    have hq := ((isParetoOptimal_def (m := 2) π q).mp hp).1
    have ht0 : 0 ≤ q 3 4 := hq.nonneg 3 4
    have ht1 : q 3 4 ≤ T := by_contra fun h ↦ hnot hq (lt_of_not_ge h) hp
    have hqW := ((isParetoOptimal_def (m := 2) π (W (q 3 4))).mp (hpo ht0 ht1)).1
    have hle : fmrmcWeightObj (m := 2) π (W (q 3 4)) ≤ fmrmcWeightObj (m := 2) π q := by
      rw [fmrmcWeightObj_def, fmrmcWeightObj_def, fmrmcObjVec_le_iff]
      refine ⟨by rw [hs ht0 ht1]; exact hlb ht0 ht1 hq rfl, Fin.forall_fin_two.mpr ⟨by
        rw [bL0, bR0, hq0, zero_div]; exact div_nonneg (hq.nonneg 1 2) (hπ.pos 1).le,
        by rw [bL1, bR1, hq1]⟩⟩
    have heq := ((isParetoOptimal_def (m := 2) π q).mp hp).2 _ hqW hle
    refine ⟨q 3 4, ⟨ht0, ht1⟩, ?_⟩
    rw [← heq, fmrmcWeightObj_def, hs ht0 ht1]
    congr 1; ext i; fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, bL0, bR0, bL1, bR1, hq0, hq1, hpi3]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨W t, hpo ht0 ht1, ?_⟩
    rw [fmrmcWeightObj_def, hs ht0 ht1]
    congr 1; ext i; fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, bL0, bR0, bL1, bR1, hq0, hq1, hpi3]

/-! ### Example 1: $\pi = [3, 1, 1, 1, 3]$ -/

/-- Stationary distribution for Example 1 ($\pi = [3, 1, 1, 1, 3]$). -/
def ex1Pi : Fin 5 → ℝ := ![3, 1, 1, 1, 3]
theorem ex1Pi_def : ex1Pi = ![3, 1, 1, 1, 3] := by rfl
theorem isPositiveDist_ex1Pi : IsPositiveDist ex1Pi := by
  rw [isPositiveDist_def]; intro i; fin_cases i <;> norm_num [ex1Pi_def]
theorem twoBladeS_ex1Pi_zero : twoBladeS ex1Pi 0 = 2 := by norm_num [twoBladeS_zero, ex1Pi_def]
theorem twoBladeS_ex1Pi_one : twoBladeS ex1Pi 1 = 4 := by norm_num [twoBladeS_one, ex1Pi_def]
theorem twoBladeB_ex1Pi_zero : twoBladeB ex1Pi 0 = 1 / 2 := by
  rw [twoBladeB_def, bL0, bR0, ex1Pi_def]; norm_num
theorem twoBladeB_ex1Pi_one : twoBladeB ex1Pi 1 = 3 / 4 := by
  rw [twoBladeB_def, bL1, bR1, ex1Pi_def]; norm_num
theorem twoBladeSlemI_ex1Pi : twoBladeSlemI ex1Pi = Real.sqrt (8 / 35) := by
  rw [twoBladeSlemI_def, twoBladeA_def, twoBladeA_def, twoBladeS_ex1Pi_zero, twoBladeS_ex1Pi_one,
    ex1Pi_def]; norm_num

/-- Threshold $t_* = 3/7 - 3/\sqrt{70}$ separating the curved front and Regime I in Example 1. -/
noncomputable def ex1Threshold : ℝ := 3 / 7 - 3 / Real.sqrt 70
theorem ex1Threshold_def : ex1Threshold = 3 / 7 - 3 / Real.sqrt 70 := by rfl
theorem ex1Threshold_pos : 0 < ex1Threshold := by
  rw [ex1Threshold_def, sub_pos, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 70 by norm_num), Real.sqrt_nonneg 70]
theorem ex1Threshold_lt_two_div_21 : ex1Threshold < 2 / 21 := by
  have h9 : Real.sqrt 70 < 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [ex1Threshold_def]; linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3)
    (Real.sqrt_pos.mpr (by norm_num)) h9]
private theorem ex1Threshold_poly {t : ℝ} (ht : t ≤ ex1Threshold) :
    0 ≤ 490 * t ^ 2 - 420 * t + 27 := by
  rw [ex1Threshold_def] at ht
  have h2 := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp
    (by linarith : 3 / Real.sqrt 70 ≤ 3 / 7 - t)
  have h3 := sq_le_sq' (by linarith) h2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h3; linarith
theorem ex1Threshold_eq_lowerBound : ex1Threshold = twoBladeRegimeILowerBound ex1Pi 1 := by
  rw [twoBladeRegimeILowerBound_def, twoBladeB_ex1Pi_one, twoBladeA_def, twoBladeS_ex1Pi_one,
    twoBladeSlemI_ex1Pi, ex1Threshold_def, ex1Pi_def]; simp only [Matrix.cons_val_zero]
  have heq := (sq_eq_sq₀ (by positivity) (by positivity : 0 ≤ 3 / Real.sqrt 70)).mp (by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num : (3 / 4 * Real.sqrt (8 / 35)) ^ 2 = (3 / Real.sqrt 70) ^ 2)
  rw [show (3 / 4 : ℝ) * (4 / (3 + 4) - Real.sqrt (8 / 35)) = 3 / 7 - 3 / Real.sqrt 70 by
    linarith, max_eq_right (ex1Threshold_def ▸ ex1Threshold_pos.le)]

/-- Optimal curved-front SLEM for Example 1 ($0 \le t \le t_*$). -/
noncomputable def ex1Slem (t : ℝ) : ℝ :=
  (3 - 7 * t) / 4 - Real.sqrt (35 * t ^ 2 - 30 * t + 3) / (4 * Real.sqrt 3)
theorem ex1Slem_def (t : ℝ) : ex1Slem t =
    (3 - 7 * t) / 4 - Real.sqrt (35 * t ^ 2 - 30 * t + 3) / (4 * Real.sqrt 3) := by rfl
/-- Optimal spoke rate $\mu_2(t)$ on blade 2 for Example 1. -/
noncomputable def ex1Mu2 (t : ℝ) : ℝ := 1 - 4 / 3 * t - ex1Slem t
theorem ex1Mu2_def (t : ℝ) : ex1Mu2 t = 1 - 4 / 3 * t - ex1Slem t := by rfl
/-- Optimal spoke rate $\mu_1(t)$ on blade 1 for Example 1. -/
noncomputable def ex1Mu1 (t : ℝ) : ℝ := 7 * ex1Slem t / 5 + 28 * t / 15 - 1 / 5
theorem ex1Mu1_def (t : ℝ) : ex1Mu1 t = 7 * ex1Slem t / 5 + 28 * t / 15 - 1 / 5 := by rfl
/-- Optimal balanced weight matrix for Example 1 at $q_{3,4} = t \in [0, t_*]$. -/
noncomputable def ex1Weights (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  balancedFriendshipWeights ex1Pi ![0, t] ![ex1Mu1 t, ex1Mu2 t]
theorem ex1Weights_def (t : ℝ) :
    ex1Weights t = balancedFriendshipWeights ex1Pi ![0, t] ![ex1Mu1 t, ex1Mu2 t] := by rfl

theorem ex1Disc_pos {t : ℝ} (ht1 : t ≤ ex1Threshold) :
    0 < 35 * t ^ 2 - 30 * t + 3 := by
  have := ht1.trans_lt ex1Threshold_lt_two_div_21; nlinarith [sq_nonneg t]
theorem ex1Slem_sq_eq (t : ℝ) (ht : 0 ≤ 35 * t ^ 2 - 30 * t + 3) :
    6 * ex1Slem t ^ 2 + 21 * ex1Slem t * t - 9 * ex1Slem t + 14 * t ^ 2 - 12 * t + 3 = 0 := by
  rw [ex1Slem_def]; set r := Real.sqrt (35 * t ^ 2 - 30 * t + 3)
  have hr : r ^ 2 = 35 * t ^ 2 - 30 * t + 3 := Real.sq_sqrt ht
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  linear_combination 6 * hr - 2 * (35 * t ^ 2 - 30 * t + 3) * hs3
private lemma ex1_hsr (t : ℝ) :
    Real.sqrt 3 * Real.sqrt (35 * t ^ 2 - 30 * t + 3) = 3 * (3 - 7 * t) - 12 * ex1Slem t := by
  rw [ex1Slem_def]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private theorem ex1Slem_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) :
    47 / 100 < ex1Slem t ∧ ex1Slem t ≤ 1 / 2 ∧ 0 ≤ 18 * ex1Slem t + 14 * t - 9 ∧
      0 ≤ 44 - 35 * ex1Slem t ^ 2 - 63 * ex1Slem t - 84 * t := by
  have h2 := ht1.trans_lt ex1Threshold_lt_two_div_21; have hd := (ex1Disc_pos ht1).le
  set s3 := Real.sqrt 3; set r := Real.sqrt (35 * t ^ 2 - 30 * t + 3)
  have hsq3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); have hsqr : r ^ 2 = _ := Real.sq_sqrt hd
  have hsr := ex1_hsr t
  have hlo : 25 * (s3 * r) < 3 * (28 - 175 * t) := lt_of_pow_lt_pow_left₀ 2 (by linarith)
    (by rw [mul_pow, mul_pow, hsq3, hsqr]; nlinarith)
  have hhi : 3 * (1 - 7 * t) ≤ s3 * r := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [mul_pow, mul_pow, hsq3, hsqr]; nlinarith)
  have hlin : 3 * s3 * r ≤ 9 - 35 * t := le_of_pow_le_pow_left₀ two_ne_zero (by linarith)
    (by rw [mul_pow, mul_pow, hsq3, hsqr]; nlinarith)
  have hmul : 0 ≤ 80 * (6 - 7 * t) * (14 * t + 9) * (490 * t ^ 2 - 420 * t + 27) :=
    mul_nonneg (by nlinarith) (ex1Threshold_poly ht1)
  have hle : 3185 * t ^ 2 - 3360 * t + 603 ≤ (231 - 245 * t) * (s3 * r) :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) (by positivity))
      (by rw [mul_pow, mul_pow, hsq3, hsqr]; linarith)
  have hid : 44 - 35 * ex1Slem t ^ 2 - 63 * ex1Slem t - 84 * t = ((231 - 245 * t) * (s3 * r) -
      (3185 * t ^ 2 - 3360 * t + 603)) / 24 - 35 / 6 * (6 * ex1Slem t ^ 2 +
      21 * ex1Slem t * t - 9 * ex1Slem t + 14 * t ^ 2 - 12 * t + 3) := by rw [hsr]; ring
  exact ⟨by linarith, by linarith, by linarith, by linarith [ex1Slem_sq_eq t hd, hid]⟩

theorem ex1Slem_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) : 0 < ex1Slem t := by
  linarith [(ex1Slem_bounds ht0 ht1).1]
theorem ex1Slem_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) : ex1Slem t < 1 := by
  linarith [(ex1Slem_bounds ht0 ht1).2.1]

theorem ex1Weights_feasible {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) :
    IsFeasibleGivenFriends ex1Pi ![0, t] (ex1Weights t) := by
  obtain ⟨hlo, hhi, hlin, _⟩ := ex1Slem_bounds ht0 ht1
  have h2 := ht1.trans_lt ex1Threshold_lt_two_div_21
  rw [ex1Weights_def, twoBlade_balanced_isFeasibleGivenFriends_iff isPositiveDist_ex1Pi]
  refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, ht0⟩,
    Fin.forall_fin_two.mpr ⟨by simp [ex1Mu1_def]; linarith, by simp [ex1Mu2_def]; linarith⟩,
    Fin.forall_fin_two.mpr ⟨by simp [ex1Mu1_def, ex1Pi_def, bL0, bR0]; linarith,
      by simp [ex1Mu2_def, ex1Pi_def, bL1, bR1]; linarith⟩, by
    rw [twoBladeS_ex1Pi_zero, twoBladeS_ex1Pi_one, ex1Pi_def, ex1Mu1_def, ex1Mu2_def]
    simp; linarith⟩

private lemma ex1_star_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) (d₁ d₂ : ℝ) :
    let s := ex1Slem t; let Q := 3 * 2 * d₁ ^ 2 + 3 * 4 * d₂ ^ 2 + 2 * 4 * (d₁ - d₂) ^ 2
    let L := (3 + 2 + 4) * (ex1Mu1 t * 2 * d₁ ^ 2 + ex1Mu2 t * 4 * d₂ ^ 2)
    (1 - s) * Q ≤ L ∧ L ≤ (1 + s) * Q := by
  intro s Q L; obtain ⟨hlo, hhi, _, _⟩ := ex1Slem_bounds ht0 ht1
  have h2 := ht1.trans_lt ex1Threshold_lt_two_div_21
  have hsq := ex1Slem_sq_eq t (ex1Disc_pos ht1).le
  have hup := (twoBlade_quadForm2_nonneg_of_disc ((-56 * s - 168 * t + 88) / 5) (-16 * (s + 1))
    (56 * s + 48 * t - 16) (by linarith) (by linarith) (by linear_combination 2304 / 5 * hsq)
    d₁ d₂).trans_eq (by dsimp [L, Q, s]; rw [ex1Mu1_def, ex1Mu2_def]; ring : _ = (1 + s) * Q - L)
  have hdn := (twoBlade_quadForm2_nonneg_of_disc ((196 * s + 168 * t - 88) / 5) (16 * (1 - s))
    (-16 * s - 48 * t + 16) (by linarith) (by linarith) (by linear_combination 2304 / 5 * hsq)
    d₁ d₂).trans_eq (by dsimp [L, Q, s]; rw [ex1Mu1_def, ex1Mu2_def]; ring : _ = L - (1 - s) * Q)
  exact ⟨by linarith, by linarith⟩

private lemma ex1_dual_lower {s t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2 / 21) (hlo : 47 / 100 < s)
    (hhi : s ≤ 1 / 2) (hlin : 0 ≤ 18 * s + 14 * t - 9)
    (hc_poly : 0 ≤ 44 - 35 * s ^ 2 - 63 * s - 84 * t)
    (hsq : 6 * s ^ 2 + 21 * s * t - 9 * s + 14 * t ^ 2 - 12 * t + 3 = 0)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) ex1Pi q)
    (hq34 : q 3 4 = t) : s ≤ slem ex1Pi q := by
  let h1 := 5 * (s + 1); let h2_ := 11 - 7 * s - 21 * t; let l1 := 10 * (1 - s)
  let l2 := 49 * s + 42 * t - 22; let w0h := (2 * h1 + 4 * h2_) / 9
  let w0l := (2 * l1 - 4 * l2) / 9; let c := (h2_ ^ 2 - (h1 ^ 2 / l1 ^ 2) * l2 ^ 2) / 3
  have ⟨hh1, hh2, hl1, hl2⟩ : 0 < h1 ∧ 0 < h2_ ∧ 0 < l1 ∧ 0 < l2 := by
    dsimp [h1, h2_, l1, l2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have h12 : h1 * l2 ≤ h2_ * l1 := by
    linarith [show h2_ * l1 - h1 * l2 = 5 * (44 - 35 * s ^ 2 - 63 * s - 84 * t) by
      dsimp [h1, h2_, l1, l2]; ring]
  have hk12 : (3 - 1) * h2_ * l1 ≤ (3 + 1) * h1 * l2 := by
    linarith [mul_nonneg (by linarith : 0 ≤ -(7 * t - 6)) hlin,
      show 2 * h1 * l2 - h2_ * l1 = 10 * (-(7 * t - 6) * (18 * s + 14 * t - 9)) +
      70 * (6 * s ^ 2 + 21 * s * t - 9 * s + 14 * t ^ 2 - 12 * t + 3) by
      dsimp [h1, h2_, l1, l2]; ring]
  obtain ⟨V, N, hVN, hN0, hV, hN⟩ := twoBlade_schur_lower isPositiveDist_ex1Pi ex1Pi_def
    (by norm_num : (1 : ℝ) ≤ 3) hq hh1 hh2.le hl1 hl2 h12 hk12
  let uh : Fin 5 → ℝ := ![w0h, w0h - h1, w0h - h1, w0h + (-h2_), w0h + (-h2_)]
  have h1s : (∑ k : Fin 5, ex1Pi k * uh k ^ 2) =
      3 * w0h ^ 2 + 2 * (w0h - h1) ^ 2 + 4 * (w0h - h2_) ^ 2 := by
    rw [Fin.sum_univ_five, ex1Pi_def]; dsimp [uh]; norm_num; ring
  have hcomb := add_nonneg (ray_le isPositiveDist_ex1Pi hq uh
    (by rw [Fin.sum_univ_five, ex1Pi_def]; norm_num [uh, w0h]; ring)) hVN
  let E := (1 + s) * (∑ k : Fin 5, ex1Pi k * uh k ^ 2) - (1 - s) * N - (-16 * c * t)
  have hid : E = 0 := by
    have hfac : l1 ^ 2 * E = -400 * s * (35 * s ^ 2 + 126 * s + 168 * t - 53) *
        (6 * s ^ 2 + 21 * s * t - 9 * s + 14 * t ^ 2 - 12 * t + 3) := by
      rw [show l1 ^ 2 * E = (1 + s) * (l1 ^ 2 * ∑ k : Fin 5, ex1Pi k * uh k ^ 2) -
        (1 - s) * (l1 ^ 2 * N) + 16 * (l1 ^ 2 * c) * t by dsimp [E]; ring, hN, h1s,
        show l1 ^ 2 * c = (l1 ^ 2 * h2_ ^ 2 - h1 ^ 2 * l2 ^ 2) / 3 by dsimp [c]; field_simp]
      dsimp [w0l, w0h, h1, h2_, l1, l2]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hl1.ne') (by rw [hfac, hsq]; ring)
  exact dual_finish hcomb (by rw [quad_twoBlade_w hq, hV, hq34]; ring) hid
    (add_pos_of_nonneg_of_pos (by rw [h1s]; positivity) hN0)

theorem ex1Slem_le_slem_of_feasible {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) ex1Pi q)
    (hq34 : q 3 4 = t) : ex1Slem t ≤ slem ex1Pi q := by
  obtain ⟨hlo, hhi, hlin, hc⟩ := ex1Slem_bounds ht0 ht1
  exact ex1_dual_lower ht0 (ht1.trans_lt ex1Threshold_lt_two_div_21) hlo hhi hlin hc
    (ex1Slem_sq_eq t (ex1Disc_pos ht1).le) hq hq34

theorem slem_ex1Weights_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) :
    slem ex1Pi (ex1Weights t) = ex1Slem t := by
  obtain ⟨_, _, hlin, _⟩ := ex1Slem_bounds ht0 ht1
  have h2 := ht1.trans_lt ex1Threshold_lt_two_div_21
  refine le_antisymm ?_ (ex1Slem_le_slem_of_feasible ht0 ht1
    ((isFeasibleGivenFriends_def _ _ _).mp (ex1Weights_feasible ht0 ht1)).1
    (ex1Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1))
  rw [ex1Weights_def, slem_balancedFriendshipWeights_le_iff (m := 2) isPositiveDist_ex1Pi]
  refine ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [twoBlade_starSlem_le_iff isPositiveDist_ex1Pi _ (by linarith), twoBladeS_ex1Pi_zero,
      twoBladeS_ex1Pi_one, ex1Pi_def]; intro d₁ d₂
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using ex1_star_quad ht0 ht1 d₁ d₂
  · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff isPositiveDist_ex1Pi, twoBladeB_ex1Pi_zero,
      ex1Mu1_def]; simp only [Matrix.cons_val_zero]; constructor <;> linarith
  · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff isPositiveDist_ex1Pi, twoBladeB_ex1Pi_one,
      ex1Mu2_def]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; constructor <;> linarith

theorem ex1Slem_strictAntiOn : StrictAntiOn ex1Slem (Set.Icc 0 ex1Threshold) := by
  intro t₁ ⟨ht10, ht11⟩ t₂ ⟨ht20, ht21⟩ hlt
  have h2_2 := ht21.trans_lt ex1Threshold_lt_two_div_21
  have hd1 := ex1Disc_pos ht11; have hd2 := ex1Disc_pos ht21
  set s3 := Real.sqrt 3; set r₁ := Real.sqrt (35 * t₁ ^ 2 - 30 * t₁ + 3)
  set r₂ := Real.sqrt (35 * t₂ ^ 2 - 30 * t₂ + 3)
  have hsq3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := ex1Threshold_poly ht21; have hp1 : 0 < 490 * t₁ ^ 2 - 420 * t₁ + 27 := by nlinarith
  have h1lt : 15 - 35 * t₁ < 7 * s3 * r₁ := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    rw [mul_pow, mul_pow, hsq3, Real.sq_sqrt hd1.le]; linarith)
  have h2le : 15 - 35 * t₂ ≤ 7 * s3 * r₂ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [mul_pow, mul_pow, hsq3, Real.sq_sqrt hd2.le]; linarith)
  have hsub := sqrt_diff_lt_of_quad 15 35 (7 * s3) (Real.sqrt_pos.mpr hd1) (Real.sqrt_pos.mpr hd2)
    hlt (by rw [Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le]; ring) h1lt h2le
  change r₁ - r₂ < 7 * s3 * (t₂ - t₁) at hsub; have hs3 : 0 < s3 := by positivity
  have hdiv : (r₁ - r₂) / (4 * s3) < 7 * (t₂ - t₁) / 4 :=
    (div_lt_div_of_pos_right hsub (by positivity)).trans_eq (by field_simp [hs3.ne'])
  rw [ex1Slem_def, ex1Slem_def]
  change (3 - 7 * t₂) / 4 - r₂ / (4 * s3) < (3 - 7 * t₁) / 4 - r₁ / (4 * s3)
  linarith [hdiv, show (r₁ - r₂) / (4 * s3) = r₁ / (4 * s3) - r₂ / (4 * s3) by ring]

theorem isParetoOptimal_ex1Weights {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ ex1Threshold) :
    IsParetoOptimal (m := 2) ex1Pi (ex1Weights t) :=
  twoBlade_isParetoOptimal_of_curved isPositiveDist_ex1Pi ht0 ht1 (ex1Weights_feasible ht0 ht1)
    (slem_ex1Weights_eq ht0 ht1)
    (ex1Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 0)
    (ex1Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1)
    ex1Slem_strictAntiOn (fun _ ht'0 ht'1 _ hq h34 ↦ ex1Slem_le_slem_of_feasible ht'0 ht'1 hq h34)

theorem ex1RegimeI_optimal {t : ℝ} (ht0 : ex1Threshold ≤ t) (ht1 : t ≤ 4 / 7) :
    IsFeasibleGivenFriends ex1Pi ![0, t] (twoBladeRegimeIWeights ex1Pi ![0, t]) ∧
      slem ex1Pi (twoBladeRegimeIWeights ex1Pi ![0, t]) = Real.sqrt (8 / 35) ∧
      twoBladeSlemI ex1Pi = Real.sqrt (8 / 35) := by
  have hreg : twoBladeS ex1Pi 0 * twoBladeS ex1Pi 1 ≤ ex1Pi 0 ^ 2 := by
    rw [twoBladeS_ex1Pi_zero, twoBladeS_ex1Pi_one, ex1Pi_def]; norm_num
  have hlo0 : twoBladeRegimeILowerBound ex1Pi 0 = 0 := by
    rw [twoBladeRegimeILowerBound_def, twoBladeB_ex1Pi_zero, twoBladeA_def, twoBladeS_ex1Pi_zero,
      twoBladeSlemI_ex1Pi, ex1Pi_def]; simp only [Matrix.cons_val_zero]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by
      linarith [Real.le_sqrt_of_sq_le (by norm_num : (2 / 5 : ℝ) ^ 2 ≤ 8 / 35)]))
  have hhi1 : twoBladeRegimeIUpperBound ex1Pi 1 = 4 / 7 := by
    rw [twoBladeRegimeIUpperBound_def, twoBladeB_ex1Pi_one, twoBladeA_def, twoBladeS_ex1Pi_one,
      twoBladeSlemI_ex1Pi, bL1, bR1, show ex1Pi 0 = 3 by rfl, show ex1Pi 3 = 1 by rfl,
      show ex1Pi 4 = 3 by rfl, min_eq_left (by norm_num : (1 : ℝ) ≤ 3), mul_one]
    rw [show (4 : ℝ) / (3 + 4) = 4 / 7 by norm_num]; refine min_eq_right ?_
    linarith [Real.le_sqrt_of_sq_le (by norm_num : (4 / 21 : ℝ) ^ 2 ≤ 8 / 35)]
  obtain ⟨hf, hs, _⟩ := twoBladeRegimeI_optimal isPositiveDist_ex1Pi hreg (qFriend := ![0, t])
    (Fin.forall_fin_two.mpr ⟨⟨hlo0.le, hlo0 ▸ twoBladeRegimeILowerBound_le_upperBound
      isPositiveDist_ex1Pi 0⟩, ⟨ex1Threshold_eq_lowerBound ▸ ht0, hhi1 ▸ ht1⟩⟩)
  exact ⟨hf, hs.trans twoBladeSlemI_ex1Pi, twoBladeSlemI_ex1Pi⟩

theorem ex1_not_isParetoOptimal_of_gt_threshold {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) ex1Pi q) (hgt : ex1Threshold < q 3 4) :
    ¬ IsParetoOptimal (m := 2) ex1Pi q := by
  obtain ⟨hf, hs, _⟩ := ex1RegimeI_optimal le_rfl (by linarith [ex1Threshold_lt_two_div_21])
  exact twoBlade_not_isParetoOptimal_of_gt isPositiveDist_ex1Pi hf hs
    (twoBladeSlemI_ex1Pi ▸ twoBladeSlemI_le_slem_of_feasible isPositiveDist_ex1Pi hq)
    (twoBladeRegimeIWeights_def _ _ ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 0)
    (twoBladeRegimeIWeights_def _ _ ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1)
    hq hgt

/-- Exact Pareto frontier in objective space for Example 1 (`ex1Pi`). -/
theorem image_paretoOptimal_ex1 :
    fmrmcWeightObj (m := 2) ex1Pi '' {q | IsParetoOptimal (m := 2) ex1Pi q} =
      (fun t ↦ fmrmcObjVec (ex1Slem t) ![0, t]) '' Set.Icc 0 ex1Threshold :=
  twoBlade_image_paretoOptimal_of_curved isPositiveDist_ex1Pi (by rw [ex1Pi_def]; norm_num)
    (fun t ↦ ex1Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 0)
    (fun t ↦ ex1Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1)
    (fun _ ht0 ht1 ↦ isParetoOptimal_ex1Weights ht0 ht1)
    (fun _ ht0 ht1 ↦ slem_ex1Weights_eq ht0 ht1)
    (fun _ ht0 ht1 _ hq h34 ↦ ex1Slem_le_slem_of_feasible ht0 ht1 hq h34)
    (fun _ hq hgt ↦ ex1_not_isParetoOptimal_of_gt_threshold hq hgt)

/-! ### Example 2: $\pi = [1, 1, 1, 1, 2]$ -/

/-- Stationary distribution for Example 2 ($\pi = [1, 1, 1, 1, 2]$). -/
def ex2Pi : Fin 5 → ℝ := ![1, 1, 1, 1, 2]
theorem ex2Pi_def : ex2Pi = ![1, 1, 1, 1, 2] := by rfl
theorem isPositiveDist_ex2Pi : IsPositiveDist ex2Pi := by
  rw [isPositiveDist_def]; intro i; fin_cases i <;> norm_num [ex2Pi_def]
theorem twoBladeS_ex2Pi_zero : twoBladeS ex2Pi 0 = 2 := by norm_num [twoBladeS_zero, ex2Pi_def]
theorem twoBladeS_ex2Pi_one : twoBladeS ex2Pi 1 = 3 := by norm_num [twoBladeS_one, ex2Pi_def]
theorem twoBladeB_ex2Pi_zero : twoBladeB ex2Pi 0 = 1 / 2 := by
  rw [twoBladeB_def, bL0, bR0, ex2Pi_def]; norm_num
theorem twoBladeB_ex2Pi_one : twoBladeB ex2Pi 1 = 2 / 3 := by
  rw [twoBladeB_def, bL1, bR1, ex2Pi_def]; norm_num
theorem twoBladeSlemII_ex2Pi : twoBladeSlemII ex2Pi = 23 / 29 := by
  rw [twoBladeSlemII_def, twoBladeA0_def, twoBladeS_ex2Pi_zero, twoBladeS_ex2Pi_one, ex2Pi_def]
  norm_num

/-- Optimal curved-front SLEM for Example 2 ($0 \le t \le 2/87$). -/
noncomputable def ex2Slem (t : ℝ) : ℝ :=
  (18 - 35 * t - Real.sqrt (145 * t ^ 2 - 100 * t + 4)) / 20
theorem ex2Slem_def (t : ℝ) : ex2Slem t =
    (18 - 35 * t - Real.sqrt (145 * t ^ 2 - 100 * t + 4)) / 20 := by rfl
/-- Optimal spoke rate $\mu_2(t)$ on blade 2 for Example 2. -/
noncomputable def ex2Mu2 (t : ℝ) : ℝ := 1 - 3 / 2 * t - ex2Slem t
theorem ex2Mu2_def (t : ℝ) : ex2Mu2 t = 1 - 3 / 2 * t - ex2Slem t := by rfl
/-- Optimal spoke rate $\mu_1(t)$ on blade 1 for Example 2. -/
noncomputable def ex2Mu1 (t : ℝ) : ℝ := 3 * ex2Slem t / 2 + 9 * t / 4 - 1
theorem ex2Mu1_def (t : ℝ) : ex2Mu1 t = 3 * ex2Slem t / 2 + 9 * t / 4 - 1 := by rfl
/-- Optimal balanced weight matrix for Example 2 at $q_{3,4} = t \in [0, 2/87]$. -/
noncomputable def ex2Weights (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  balancedFriendshipWeights ex2Pi ![0, t] ![ex2Mu1 t, ex2Mu2 t]
theorem ex2Weights_def (t : ℝ) :
    ex2Weights t = balancedFriendshipWeights ex2Pi ![0, t] ![ex2Mu1 t, ex2Mu2 t] := by rfl

theorem ex2Disc_pos {t : ℝ} (ht1 : t ≤ 2 / 87) :
    0 < 145 * t ^ 2 - 100 * t + 4 := by nlinarith [sq_nonneg t]
theorem ex2Slem_sq_eq (t : ℝ) (ht : 0 ≤ 145 * t ^ 2 - 100 * t + 4) :
    10 * ex2Slem t ^ 2 + 35 * ex2Slem t * t - 18 * ex2Slem t + 27 * t ^ 2 - 29 * t + 8 = 0 := by
  rw [ex2Slem_def]; have hr := Real.sq_sqrt ht; linear_combination 1 / 40 * hr

private theorem ex2Slem_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) :
    7 / 10 < ex2Slem t ∧ ex2Slem t ≤ 4 / 5 ∧ 0 ≤ 10 * ex2Slem t + 9 * t - 8 ∧
      22 ≤ 28 * ex2Slem t + 27 * t ∧ 32 * ex2Slem t + 27 * t ≤ 26 := by
  set r := Real.sqrt (145 * t ^ 2 - 100 * t + 4)
  have hsqr : r ^ 2 = _ := Real.sq_sqrt (ex2Disc_pos ht1).le
  have hsr : r = 18 - 35 * t - 20 * ex2Slem t := by rw [ex2Slem_def]; dsimp [r]; ring
  have hr_le : r ≤ 2 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [hsqr]; nlinarith)
  have hhi : 2 - 35 * t ≤ r :=
    le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) (by rw [hsqr]; nlinarith)
  have h10 : r ≤ 2 - 17 * t :=
    le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [hsqr]; nlinarith)
  have h22 : 7 * r ≤ 16 - 110 * t :=
    le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [mul_pow, hsqr]; nlinarith)
  have h26 : 14 - 145 * t ≤ 8 * r :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow, hsqr]; nlinarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem ex2Slem_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) : 0 < ex2Slem t := by
  linarith [(ex2Slem_bounds ht0 ht1).1]
theorem ex2Slem_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) : ex2Slem t < 1 := by
  linarith [(ex2Slem_bounds ht0 ht1).2.1]

theorem ex2Weights_feasible {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) :
    IsFeasibleGivenFriends ex2Pi ![0, t] (ex2Weights t) := by
  obtain ⟨hlo, hhi, _⟩ := ex2Slem_bounds ht0 ht1
  rw [ex2Weights_def, twoBlade_balanced_isFeasibleGivenFriends_iff isPositiveDist_ex2Pi]
  refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, ht0⟩,
    Fin.forall_fin_two.mpr ⟨by simp [ex2Mu1_def]; linarith, by simp [ex2Mu2_def]; linarith⟩,
    Fin.forall_fin_two.mpr ⟨by simp [ex2Mu1_def, ex2Pi_def, bL0, bR0]; linarith,
      by simp [ex2Mu2_def, ex2Pi_def, bL1, bR1]; linarith⟩, by
    rw [twoBladeS_ex2Pi_zero, twoBladeS_ex2Pi_one, ex2Pi_def, ex2Mu1_def, ex2Mu2_def]; simp
    linarith⟩

private lemma ex2_star_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) (d₁ d₂ : ℝ) :
    let s := ex2Slem t; let Q := 1 * 2 * d₁ ^ 2 + 1 * 3 * d₂ ^ 2 + 2 * 3 * (d₁ - d₂) ^ 2
    let L := (1 + 2 + 3) * (ex2Mu1 t * 2 * d₁ ^ 2 + ex2Mu2 t * 3 * d₂ ^ 2)
    (1 - s) * Q ≤ L ∧ L ≤ (1 + s) * Q := by
  intro s Q L; obtain ⟨_, hhi, _, h22, _⟩ := ex2Slem_bounds ht0 ht1
  have hsq := ex2Slem_sq_eq t (ex2Disc_pos ht1).le
  have hdisc : (-12 * (s + 1)) ^ 2 ≤ 4 * (20 - 10 * s - 27 * t) * (27 * s + 27 * t - 9) := by
    linarith [hsq, show 0 ≤ 20 * s * t + 2 * s + 27 * t ^ 2 - 29 * t + 8 by nlinarith,
      show (-12 * (s + 1)) ^ 2 - 4 * (20 - 10 * s - 27 * t) * (27 * s + 27 * t - 9) =
      -(72 / 5) * (20 * s * t + 2 * s + 27 * t ^ 2 - 29 * t + 8) + 612 / 5 *
      (10 * s ^ 2 + 35 * s * t - 18 * s + 27 * t ^ 2 - 29 * t + 8) by ring]
  refine ⟨sub_nonneg.mp ((twoBlade_quadForm2_nonneg_of_disc (26 * s + 27 * t - 20) (12 * (1 - s))
      (-9 * s - 27 * t + 9) (by linarith) (by linarith) (by linear_combination 108 * hsq)
      d₁ d₂).trans_eq ?_), sub_nonneg.mp ((twoBlade_quadForm2_nonneg_of_disc
      (20 - 10 * s - 27 * t) (-12 * (s + 1)) (27 * s + 27 * t - 9) (by linarith) (by linarith)
      hdisc d₁ d₂).trans_eq ?_)⟩
    <;> · dsimp [L, Q, s]; rw [ex2Mu1_def, ex2Mu2_def]; ring

private lemma ex2_dual_lower {s t : ℝ} (hhi : s ≤ 4 / 5) (h22 : 22 ≤ 28 * s + 27 * t)
    (h26 : 32 * s + 27 * t ≤ 26)
    (hsq : 10 * s ^ 2 + 35 * s * t - 18 * s + 27 * t ^ 2 - 29 * t + 8 = 0)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) ex2Pi q)
    (hq34 : q 3 4 = t) : s ≤ slem ex2Pi q := by
  let l1 := 6 * (1 - s); let l2 := 26 * s + 27 * t - 20; let w0l := (2 * l1 - 3 * l2) / 6
  let c := (1 ^ 2 - (1 ^ 2 / l1 ^ 2) * l2 ^ 2) / 2
  have ⟨hl1, hl2⟩ : 0 < l1 ∧ 0 < l2 := by dsimp [l1, l2]; constructor <;> linarith
  obtain ⟨V, N, hVN, hN0, hV, hN⟩ := twoBlade_schur_lower isPositiveDist_ex2Pi ex2Pi_def
    (by norm_num : (1 : ℝ) ≤ 2) hq one_pos zero_le_one hl1 hl2
    (by dsimp [l1, l2]; linarith) (by dsimp [l1, l2]; linarith)
  have hsum := sum_spoke_le_center hq
  rw [Fin.sum_univ_two, ex2Pi_def, bL0, bR0, bL1, bR1] at hsum
  have hcomb : 0 ≤ (1 + slem ex2Pi q) * 0 - (q 0 1 + q 0 2 + q 0 3 + q 0 4 - 1) +
      (V - (1 - slem ex2Pi q) * N) := by norm_num at hsum; linarith [hVN, hsum]
  let E := (1 + s) * 0 - (1 - s) * N - (-(9 * c * t + 1))
  have hid : E = 0 := by
    have hfac : l1 ^ 2 * E = -(9 / 2) * (26 * s + 27 * t - 20) *
        (10 * s ^ 2 + 35 * s * t - 18 * s + 27 * t ^ 2 - 29 * t + 8) := by
      rw [show l1 ^ 2 * E = l1 ^ 2 - (1 - s) * (l1 ^ 2 * N) + 9 * (l1 ^ 2 * c) * t by
        dsimp [E]; ring, hN, show l1 ^ 2 * c = (l1 ^ 2 - l2 ^ 2) / 2 by dsimp [c]; field_simp]
      dsimp [w0l, l1, l2]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hl1.ne') (by rw [hfac, hsq]; ring)
  exact dual_finish hcomb (by rw [hV, hq34]; ring) hid (by linarith)

theorem ex2Slem_le_slem_of_feasible {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87)
    {q : Matrix (Fin 5) (Fin 5) ℝ} (hq : IsFeasibleFriendshipWeights (m := 2) ex2Pi q)
    (hq34 : q 3 4 = t) : ex2Slem t ≤ slem ex2Pi q := by
  obtain ⟨_, hhi, _, h22, h26⟩ := ex2Slem_bounds ht0 ht1
  exact ex2_dual_lower hhi h22 h26 (ex2Slem_sq_eq t (ex2Disc_pos ht1).le) hq hq34

theorem slem_ex2Weights_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) :
    slem ex2Pi (ex2Weights t) = ex2Slem t := by
  obtain ⟨_, _, h10, _, _⟩ := ex2Slem_bounds ht0 ht1
  refine le_antisymm ?_ (ex2Slem_le_slem_of_feasible ht0 ht1
    ((isFeasibleGivenFriends_def _ _ _).mp (ex2Weights_feasible ht0 ht1)).1
    (ex2Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1))
  rw [ex2Weights_def, slem_balancedFriendshipWeights_le_iff (m := 2) isPositiveDist_ex2Pi]
  refine ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [twoBlade_starSlem_le_iff isPositiveDist_ex2Pi _ (by linarith), twoBladeS_ex2Pi_zero,
      twoBladeS_ex2Pi_one, ex2Pi_def]; intro d₁ d₂
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using ex2_star_quad ht0 ht1 d₁ d₂
  · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff isPositiveDist_ex2Pi, twoBladeB_ex2Pi_zero,
      ex2Mu1_def]; simp only [Matrix.cons_val_zero]; constructor <;> linarith
  · rw [twoBlade_balanced_friendEigenvalue_abs_le_iff isPositiveDist_ex2Pi, twoBladeB_ex2Pi_one,
      ex2Mu2_def]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; constructor <;> linarith

theorem ex2Slem_strictAntiOn : StrictAntiOn ex2Slem (Set.Icc 0 (2 / 87)) := by
  intro t₁ ⟨ht10, ht11⟩ t₂ ⟨ht20, ht21⟩ hlt
  have hd1 := ex2Disc_pos ht11; have hd2 := ex2Disc_pos ht21
  set r₁ := Real.sqrt (145 * t₁ ^ 2 - 100 * t₁ + 4)
  set r₂ := Real.sqrt (145 * t₂ ^ 2 - 100 * t₂ + 4)
  have h1lt : 50 - 145 * t₁ < 35 * r₁ := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt hd1.le]; nlinarith)
  have h2le : 50 - 145 * t₂ ≤ 35 * r₂ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [mul_pow, Real.sq_sqrt hd2.le]; nlinarith)
  have hsub := sqrt_diff_lt_of_quad 50 145 35 (Real.sqrt_pos.mpr hd1) (Real.sqrt_pos.mpr hd2)
    hlt (by rw [Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le]; ring) h1lt h2le
  rw [ex2Slem_def, ex2Slem_def]
  change (18 - 35 * t₂ - r₂) / 20 < (18 - 35 * t₁ - r₁) / 20; linarith

theorem isParetoOptimal_ex2Weights {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 87) :
    IsParetoOptimal (m := 2) ex2Pi (ex2Weights t) :=
  twoBlade_isParetoOptimal_of_curved isPositiveDist_ex2Pi ht0 ht1 (ex2Weights_feasible ht0 ht1)
    (slem_ex2Weights_eq ht0 ht1)
    (ex2Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 0)
    (ex2Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1)
    ex2Slem_strictAntiOn (fun _ ht'0 ht'1 _ hq h34 ↦ ex2Slem_le_slem_of_feasible ht'0 ht'1 hq h34)

theorem ex2RegimeII_optimal {t : ℝ} (ht0 : 2 / 87 ≤ t) (ht1 : t ≤ 24 / 29) :
    IsFeasibleGivenFriends ex2Pi ![0, t] (twoBladeRegimeIIWeights ex2Pi ![0, t]) ∧
      slem ex2Pi (twoBladeRegimeIIWeights ex2Pi ![0, t]) = 23 / 29 ∧
      twoBladeSlemII ex2Pi = 23 / 29 := by
  have hreg : 2 * ex2Pi 0 ^ 2 + ex2Pi 0 * (twoBladeS ex2Pi 0 + twoBladeS ex2Pi 1) ≤
      4 * twoBladeS ex2Pi 0 * twoBladeS ex2Pi 1 := by
    rw [twoBladeS_ex2Pi_zero, twoBladeS_ex2Pi_one, ex2Pi_def]; norm_num
  have hlo0 : twoBladeRegimeIILowerBound ex2Pi 0 = 0 := by rw [twoBladeRegimeIILowerBound_def,
    twoBladeRegimeIIMu_zero, twoBladeA0_def, twoBladeS_ex2Pi_zero, twoBladeS_ex2Pi_one,
    twoBladeB_ex2Pi_zero, twoBladeSlemII_ex2Pi, ex2Pi_def]; norm_num
  have hlo1 : twoBladeRegimeIILowerBound ex2Pi 1 = 2 / 87 := by
    rw [twoBladeRegimeIILowerBound_def, twoBladeRegimeIIMu_one, twoBladeA0_def,
      twoBladeS_ex2Pi_zero, twoBladeS_ex2Pi_one, twoBladeB_ex2Pi_one, twoBladeSlemII_ex2Pi,
      ex2Pi_def]; norm_num
  have hhi1 : twoBladeRegimeIIUpperBound ex2Pi 1 = 24 / 29 := by
    rw [twoBladeRegimeIIUpperBound_def, twoBladeRegimeIIMu_one, twoBladeA0_def,
      twoBladeS_ex2Pi_zero, twoBladeS_ex2Pi_one, twoBladeB_ex2Pi_one, twoBladeSlemII_ex2Pi,
      ex2Pi_def]; norm_num [bL1, bR1]
  obtain ⟨hf, hs, _⟩ := twoBladeRegimeII_optimal isPositiveDist_ex2Pi hreg (qFriend := ![0, t])
    (Fin.forall_fin_two.mpr ⟨⟨hlo0.le, hlo0 ▸ twoBladeRegimeIILowerBound_le_upperBound
      isPositiveDist_ex2Pi hreg 0⟩, ⟨hlo1 ▸ ht0, hhi1 ▸ ht1⟩⟩)
  exact ⟨hf, hs.trans twoBladeSlemII_ex2Pi, twoBladeSlemII_ex2Pi⟩

theorem ex2_not_isParetoOptimal_of_gt_threshold {q : Matrix (Fin 5) (Fin 5) ℝ}
    (hq : IsFeasibleFriendshipWeights (m := 2) ex2Pi q) (hgt : 2 / 87 < q 3 4) :
    ¬ IsParetoOptimal (m := 2) ex2Pi q := by
  obtain ⟨hf, hs, _⟩ := ex2RegimeII_optimal le_rfl (by norm_num)
  exact twoBlade_not_isParetoOptimal_of_gt isPositiveDist_ex2Pi hf hs
    (twoBladeSlemII_ex2Pi ▸ twoBladeSlemII_le_slem_of_feasible isPositiveDist_ex2Pi hq)
    (twoBladeRegimeIIWeights_def _ _ ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 0)
    (twoBladeRegimeIIWeights_def _ _ ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1)
    hq hgt

/-- Exact Pareto frontier in objective space for Example 2 (`ex2Pi`). -/
theorem image_paretoOptimal_ex2 :
    fmrmcWeightObj (m := 2) ex2Pi '' {q | IsParetoOptimal (m := 2) ex2Pi q} =
      (fun t ↦ fmrmcObjVec (ex2Slem t) ![0, t]) '' Set.Icc 0 (2 / 87) :=
  twoBlade_image_paretoOptimal_of_curved isPositiveDist_ex2Pi (by rw [ex2Pi_def]; norm_num)
    (fun t ↦ ex2Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 0)
    (fun t ↦ ex2Weights_def t ▸ balancedFriendshipWeights_bladeLeft_bladeRight _ _ _ 1)
    (fun _ ht0 ht1 ↦ isParetoOptimal_ex2Weights ht0 ht1)
    (fun _ ht0 ht1 ↦ slem_ex2Weights_eq ht0 ht1)
    (fun _ ht0 ht1 _ hq h34 ↦ ex2Slem_le_slem_of_feasible ht0 ht1 hq h34)
    (fun _ hq hgt ↦ ex2_not_isParetoOptimal_of_gt_threshold hq hgt)

end arxiv_2501_02117
end Papers

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13232.SocialWelfareParadox

/-!
# Equilibrium Blind-Joining Drop Across Reward Thresholds (Section 5.3 & Appendix C.3)

Formalizes Lemma 13 (`prop:equil_prob_cross_threshold`, Section 5.3 and Appendix C.3) of
Clarkson, Avrachenkov, and Altman (`arXiv:2503.13232v1`):
- `noBalkEquilJoinProb_cross_threshold`: shows that under the no-balking regime inequalities
  `C_{I,1}^{1,2}(R) < C_I < C_{I,0}^1(R)`, the positive root `y^*` of the Cyan quadratic
  increases and `noBalkEquilJoinProb` decreases when `R` crosses `x c_w / μ` (`x ≥ 2`) to
  `x c_w / μ + ε` for sufficiently small `ε > 0`;
- `lemma13_equil_prob_cross_threshold`: proves unconditionally (covering Cyan, Blue, and
  Brown transitions at `x c_w / μ + ε`) that when the equilibrium at `R = x c_w / μ` (`x ≥ 2`)
  satisfies `P_B = 0` and `P_I, P_J < 1`, there exists `ε_x > 0` such that `P_J^*(x c_w / μ + ε)
  < P_J^*(x c_w / μ)` for all `ε ∈ (0, ε_x)`.

## Main declarations

- `noBalkEquilJoinProb_cross_threshold`: No-balking quadratic root crossing lemma (`Appendix C.3`).
- `lemma13_equil_prob_cross_threshold`: Unconditional Lemma 13 (`prop:equil_prob_cross_threshold`).

## Source correspondence

- `PriceofInfo.tex`, Section 5.3 (`prop:equil_prob_cross_threshold`)
  and Appendix C.3 (`append:proof:prop:equil_prob_cross_threshold`).

## Formalization Notes

- Appendix C.3 (`PriceofInfo.tex:804–807`) applies the Cyan quadratic `g(y) = 0` at `x c_w / μ + ε`
  assuming `P_B = 0` persists across the threshold, whereas the equilibrium at `x c_w / μ + ε` can
  move into the Blue region (`C_I ≤ s(x)`, `P_I = 1, P_J = 0`) or into the Brown region (`P_B > 0`);
  `lemma13_equil_prob_cross_threshold` handles all three regimes without extra assumptions. See
  `Papers/arxiv_2503_13232/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- No-balking quadratic root comparison across a threshold `R = x c_w / μ` (`x ≥ 2`): under the
Appendix C.3 regime `C_{I,1}^{1,2}(R) < C_I < C_{I,0}^1(R)`, `P_{J,ε}^*(x c_w / μ + ε) <
P_J^*(x c_w / μ)` for all sufficiently small `ε > 0`. -/
lemma noBalkEquilJoinProb_cross_threshold {lam mu c_w C_I : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp : IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I)
    (hCI_lo : costAllInspect12 lam mu ((x : ℝ) * c_w / mu) c_w < C_I)
    (hCI_hi : C_I < costNoInspect1 lam mu ((x : ℝ) * c_w / mu) c_w) :
    ∃ ε_x : ℝ, 0 < ε_x ∧ ∀ ε : ℝ, 0 < ε → ε < ε_x →
      let R := (x : ℝ) * c_w / mu
      let R' := R + ε
      noBalkEquilJoinProb lam mu R' c_w C_I < noBalkEquilJoinProb lam mu R c_w C_I := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hRmu : c_w < ((x : ℝ) * c_w / mu) * mu := (div_lt_iff₀ hmu).1 hR_gt
  set r := trafficIntensity lam mu
  set R := (x : ℝ) * c_w / mu
  have hn_at_R : naorThreshold mu R c_w = x - 1 := by
    have hmul : R * mu = ((x - 1 : ℕ) + 1 : ℕ) * c_w := by
      have : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      rw [this]
      dsimp only [R]
      field_simp [hmu.ne']
    exact (naorThreshold_eq_iff hcw (by omega : 1 ≤ x - 1)).2 ⟨by
      have : ((x - 1 : ℕ) : ℝ) < ((x - 1 : ℕ) + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
      nlinarith, le_of_eq hmul⟩
  have hCI_pos : 0 < C_I := by
    have hnn := (costAllInspect12_nonneg_and_eq_zero_iff hb).1
    linarith only [hnn, hCI_lo]
  have hCI_bound : C_I < r ^ x * c_w / (mu - lam) := by
    have hno1_val : costNoInspect1 lam mu R c_w = r ^ x * c_w / (mu - lam) := by
      rw [costNoInspect1_def, hn_at_R]
      have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      have hr_eq : trafficIntensity lam mu = lam / mu := trafficIntensity_apply lam mu
      have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ x)]; norm_num
      rw [hcast]
      have hdiff : c_w * ((x : ℝ) - 1) / mu + c_w / (mu - lam) - R =
          (lam / mu) * c_w / (mu - lam) := by
        dsimp only [R]; field_simp [hmu.ne', hml.ne']; ring
      rw [hdiff]
      have hpow : r ^ (x - 1) * (lam / mu) = r ^ x := by
        calc r ^ (x - 1) * (lam / mu) = r ^ (x - 1) * r := by rw [← hr_eq]
          _ = r ^ (x - 1 + 1) := (pow_succ r (x - 1)).symm
          _ = r ^ x := by rw [hx1]
      calc r ^ (x - 1) * ((lam / mu) * c_w / (mu - lam))
          = (r ^ (x - 1) * (lam / mu)) * c_w / (mu - lam) := by ring
        _ = r ^ x * c_w / (mu - lam) := by rw [hpow]
    rwa [hno1_val] at hCI_hi
  set a0 := C_I * ((r ^ (x - 1))⁻¹ - 1) / (1 - r)
  set b0 := C_I + c_w / mu
  let f : ℝ → ℝ := fun y ↦ a0 * y ^ 2 + b0 * y - c_w / mu
  let yhat : ℝ → ℝ := fun ε ↦ (r ^ x / C_I) * (c_w / mu - ε)
  have hf_at_0 : 0 < f (yhat 0) := by
    have hfactor : f (yhat 0) =
        c_w * (1 - r ^ x) / mu * (c_w * r ^ x / (C_I * (mu - lam)) - 1) := by
      dsimp only [f, yhat, a0, b0]
      have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      have hpow_x : r ^ x = r ^ (x - 1) * r := by rw [← pow_succ, hx1]
      have hr_def : r = lam / mu := trafficIntensity_apply lam mu
      have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
      have hrx1_ne : r ^ (x - 1) ≠ 0 := (pow_pos hr_pos _).ne'
      rw [hpow_x]
      field_simp [hCI_pos.ne', hmu.ne', hml.ne', h1r_ne, hrx1_ne]
      rw [hr_def]
      field_simp [hmu.ne', hml.ne', hlam.ne']
      ring
    rw [hfactor]
    refine mul_pos
      (div_pos (mul_pos hcw (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (by omega)))) hmu) ?_
    rw [sub_pos, lt_div_iff₀ (mul_pos hCI_pos hml)]
    have hmul_b : C_I * (mu - lam) < r ^ x * c_w := (lt_div_iff₀ hml).1 hCI_bound
    linarith only [hmul_b, show c_w * r ^ x = r ^ x * c_w by ring]
  have hcont_fy : Continuous (fun ε ↦ f (yhat ε)) := by
    dsimp only [f, yhat]
    fun_prop
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.1 hcont_fy.continuousAt
    (f (yhat 0)) hf_at_0
  refine ⟨min δ (c_w / mu), lt_min hδ_pos (div_pos hcw hmu), fun ε hε0 hε_lt ↦ ?_⟩
  dsimp only
  have hε_lt_δ : ε < δ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_cw : ε < c_w / mu := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hnear := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_lt_δ)
  rw [Real.dist_eq, abs_lt] at hnear
  have hfy_pos : 0 < f (yhat ε) := by linarith only [hnear.1]
  have hyhat_pos : 0 < yhat ε :=
    mul_pos (div_pos (pow_pos hr_pos x) hCI_pos) (sub_pos.mpr hε_lt_cw)
  have hR'mu : c_w < (R + ε) * mu := by nlinarith
  have hb' : IsValidBaseParams lam mu (R + ε) c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, hR'mu⟩
  have hp' : IsValidParams lam mu (R + ε) c_w C_I := isValidParams_iff.mpr ⟨hb', hCI_pos.le⟩
  have hn_at_R' : naorThreshold mu (R + ε) c_w = x := by
    refine (naorThreshold_eq_iff hcw (by omega : 1 ≤ x)).2 ⟨?_, ?_⟩
    · dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ hmu.ne']
      nlinarith
    · push_cast
      dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ hmu.ne']
      have hmul : ε * mu < c_w := (lt_div_iff₀ hmu).1 hε_lt_cw
      linarith only [hmul]
  set y0 := noBalkQuadY lam mu R c_w C_I
  set y1 := noBalkQuadY lam mu (R + ε) c_w C_I
  obtain ⟨_, _, hy0_pos, hy0_root, _⟩ := noBalkQuadY_props hp
  obtain ⟨_, _, hy1_pos, hy1_root, _⟩ := noBalkQuadY_props hp'
  have ha0_eq : noBalkQuadCoeffA lam mu R c_w C_I = a0 := by
    rw [noBalkQuadCoeffA_def, hn_at_R]
  have hb0_eq : noBalkQuadCoeffB mu R c_w C_I = b0 := by
    rw [noBalkQuadCoeffB_def, hn_at_R]
    have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ x)]; norm_num
    rw [hcast]
    dsimp only [R, b0]
    field_simp [hmu.ne']
    ring
  have hf_y0 : f y0 = 0 := by
    dsimp only [f]; rw [← ha0_eq, ← hb0_eq]; exact hy0_root
  set a1 := noBalkQuadCoeffA lam mu (R + ε) c_w C_I
  set b1 := noBalkQuadCoeffB mu (R + ε) c_w C_I
  have ha1_eq : a1 = C_I * ((r ^ x)⁻¹ - 1) / (1 - r) := by
    dsimp only [a1]; rw [noBalkQuadCoeffA_def, hn_at_R']
  have hb1_eq : b1 = C_I + ε := by
    dsimp only [b1]; rw [noBalkQuadCoeffB_def, hn_at_R']
    dsimp only [R]; field_simp [hmu.ne']; ring
  have hgf_diff : ∀ y : ℝ,
      (a1 * y ^ 2 + b1 * y - c_w / mu) - f y =
        y ^ 2 * C_I * (r ^ x)⁻¹ - y * (c_w / mu - ε) := by
    intro y
    dsimp only [f]
    rw [ha1_eq, hb1_eq]
    dsimp only [a0, b0]
    have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
    have hpow_x : r ^ x = r ^ (x - 1) * r := by rw [← pow_succ, hx1]
    have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    have hrx1_ne : r ^ (x - 1) ≠ 0 := (pow_pos hr_pos _).ne'
    rw [hpow_x]
    field_simp [h1r_ne, hrx1_ne, hr_pos.ne']
    ring
  have hgy_hat : a1 * (yhat ε) ^ 2 + b1 * (yhat ε) - c_w / mu = f (yhat ε) := by
    have hd := hgf_diff (yhat ε)
    have hzero : (yhat ε) ^ 2 * C_I * (r ^ x)⁻¹ - (yhat ε) * (c_w / mu - ε) = 0 := by
      dsimp only [yhat]
      field_simp [hCI_pos.ne', (pow_pos hr_pos x).ne']
      ring
    linarith only [hd, hzero]
  have hquad_mono : ∀ {a b c u v : ℝ}, 0 < a → 0 < b → 0 ≤ u → u ≤ v →
      a * u ^ 2 + b * u - c ≤ a * v ^ 2 + b * v - c := by
    intro a b c u v ha hb hu huv
    have hdiff : (a * v ^ 2 + b * v - c) - (a * u ^ 2 + b * u - c) =
        (v - u) * (a * (v + u) + b) := by ring
    have hpos_prod : 0 ≤ (v - u) * (a * (v + u) + b) :=
      mul_nonneg (sub_nonneg.mpr huv)
        (add_nonneg (mul_nonneg ha.le (add_nonneg (hu.trans huv) hu)) hb.le)
    linarith only [hdiff, hpos_prod]
  have hy0_lt_yhat : y0 < yhat ε := by
    by_contra hle
    have hyhat_le : yhat ε ≤ y0 := not_lt.mp hle
    have ha0_pos : 0 < a0 := by rw [← ha0_eq]; exact (noBalkQuadY_props hp).2.1 hCI_pos
    have hb0_pos : 0 < b0 := by rw [← hb0_eq]; exact (noBalkQuadY_props hp).1
    have hmono := hquad_mono (c := c_w / mu) ha0_pos hb0_pos hyhat_pos.le hyhat_le
    change f (yhat ε) ≤ f y0 at hmono
    linarith only [hfy_pos, hf_y0, hmono]
  have hgy0_neg : a1 * y0 ^ 2 + b1 * y0 - c_w / mu < 0 := by
    have hd := hgf_diff y0
    have hneg_diff : y0 ^ 2 * C_I * (r ^ x)⁻¹ - y0 * (c_w / mu - ε) < 0 := by
      have h1 : y0 ^ 2 * C_I * (r ^ x)⁻¹ - y0 * (c_w / mu - ε) =
          y0 * C_I * (r ^ x)⁻¹ * (y0 - yhat ε) := by
        dsimp only [yhat]
        field_simp [hCI_pos.ne', (pow_pos hr_pos x).ne']
      rw [h1]
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos hy0_pos hCI_pos) (inv_pos.mpr (pow_pos hr_pos x)))
        (sub_neg.mpr hy0_lt_yhat)
    linarith only [hd, hneg_diff, hf_y0]
  have hy0_lt_y1 : y0 < y1 := by
    by_contra hle
    have hy1_le : y1 ≤ y0 := not_lt.mp hle
    have ha1_pos : 0 < a1 := (noBalkQuadY_props hp').2.1 hCI_pos
    have hb1_pos : 0 < b1 := (noBalkQuadY_props hp').1
    have hmono := hquad_mono (c := c_w / mu) ha1_pos hb1_pos hy1_pos.le hy1_le
    linarith only [hgy0_neg, hy1_root, hmono]
  rw [noBalkEquilJoinProb_def, noBalkEquilJoinProb_def]
  exact div_lt_div_of_pos_right (by linarith only [hy0_lt_y1]) hr_pos

private def brownSumA (x : ℕ) (L : ℝ) : ℝ :=
  ∑ i ∈ Finset.range x, L ^ i

private def brownSumS (x : ℕ) (L : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (x - 1), ((x - 1 - i : ℕ) : ℝ) * L ^ i

private lemma brownSumA_pos {x : ℕ} (hx : 1 ≤ x) {L : ℝ} (hL : 0 < L) :
    0 < brownSumA x L := by
  refine Finset.sum_pos (fun i _ ↦ pow_pos hL i) ⟨0, Finset.mem_range.mpr (by omega)⟩

private lemma brownSumS_pos {x : ℕ} (hx : 2 ≤ x) {L : ℝ} (hL : 0 < L) :
    0 < brownSumS x L := by
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hi
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hL i)

private lemma brownSumA_mul (x : ℕ) (L : ℝ) :
    (1 - L) * brownSumA x L = 1 - L ^ x := by
  have hg := geom_sum_mul L x
  rw [brownSumA]
  linarith only [hg]

private lemma brownSumS_mul {x : ℕ} (hx : 1 ≤ x) (L : ℝ) :
    (1 - L) ^ 2 * brownSumS x L = (x : ℝ) - 1 - (x : ℝ) * L + L ^ x := by
  have hgen : ∀ k : ℕ,
      (1 - L) ^ 2 * ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) * L ^ i =
        (k : ℝ) - ((k : ℝ) + 1) * L + L ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, mul_one, add_comm]
      have hshift :
          ∑ i ∈ Finset.range m, (((m + 1 - (i + 1) : ℕ) : ℝ) * L ^ (i + 1)) =
            L * ∑ i ∈ Finset.range m, ((m - i : ℕ) : ℝ) * L ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.add_sub_add_right, pow_succ']
        ring
      rw [hshift, mul_add, mul_left_comm, ih]
      push_cast
      rw [pow_succ']
      ring
  have hx1 : (x - 1) + 1 = x := Nat.sub_add_cancel hx
  have h := hgen (x - 1)
  rw [hx1, Nat.cast_sub hx, Nat.cast_one] at h
  rw [brownSumS]
  linarith only [h]

private lemma brownSumA_div_brownSumS_strictMonoOn {x : ℕ} (hx : 2 ≤ x) {L1 L2 : ℝ}
    (hL1 : 0 < L1) (h12 : L1 < L2) :
    brownSumA x L1 / brownSumS x L1 < brownSumA x L2 / brownSumS x L2 := by
  have hL2 : 0 < L2 := lt_trans hL1 h12
  have hS1 := brownSumS_pos hx hL1
  have hS2 := brownSumS_pos hx hL2
  have hS_full : ∀ L : ℝ, brownSumS x L =
      ∑ i ∈ Finset.range x, ((x - 1 - i : ℕ) : ℝ) * L ^ i := by
    intro L
    rw [brownSumS]
    have hx1 : x = (x - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_rhs => rw [hx1, Finset.sum_range_succ]
    simp
  set T : ℕ → ℕ → ℝ := fun i j ↦ L1 ^ i * L2 ^ j - L2 ^ i * L1 ^ j
  have h1 : brownSumA x L2 * brownSumS x L1 - brownSumA x L1 * brownSumS x L2 =
      ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, ((x - 1 - j : ℕ) : ℝ) * (-T i j) := by
    rw [brownSumA, brownSumA, hS_full L1, hS_full L2, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [T]; ring
  have h2 : brownSumA x L2 * brownSumS x L1 - brownSumA x L1 * brownSumS x L2 =
      ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, ((x - 1 - i : ℕ) : ℝ) * T i j := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [T]; ring
  let term : ℕ → ℕ → ℝ := fun i j ↦
    (((x - 1 - i : ℕ) : ℝ) - ((x - 1 - j : ℕ) : ℝ)) * T i j
  have hsum2 :
      2 * (brownSumA x L2 * brownSumS x L1 - brownSumA x L1 * brownSumS x L2) =
        ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, term i j := by
    calc 2 * (brownSumA x L2 * brownSumS x L1 - brownSumA x L1 * brownSumS x L2)
        = (∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, ((x - 1 - i : ℕ) : ℝ) * T i j) +
          (∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, ((x - 1 - j : ℕ) : ℝ) * (-T i j)) := by
            linarith only [h1, h2]
      _ = ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, term i j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [term]; ring
  have hT_pos : ∀ {i j : ℕ}, i < j → 0 < T i j := by
    intro i j hij
    have hj_eq : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
    have hfac : T i j = L1 ^ i * L2 ^ i * (L2 ^ (j - i) - L1 ^ (j - i)) := by
      dsimp only [T]
      conv_lhs => rw [hj_eq, pow_add, pow_add]
      ring
    rw [hfac]
    exact mul_pos (mul_pos (pow_pos hL1 i) (pow_pos hL2 i))
      (sub_pos.mpr (pow_lt_pow_left₀ h12 hL1.le (by omega)))
  have hterm_pos : ∀ {i j : ℕ}, i < j → j < x → 0 < term i j := by
    intro i j hij hjx
    refine mul_pos (sub_pos.mpr ?_) (hT_pos hij)
    exact_mod_cast (by omega : x - 1 - j < x - 1 - i)
  have hterm_nn : ∀ i ∈ Finset.range x, ∀ j ∈ Finset.range x, 0 ≤ term i j := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hterm_pos hij hj).le
    · dsimp only [term]; simp
    · have hsym : term i j = term j i := by
        dsimp only [term, T]; ring
      rw [hsym]
      exact (hterm_pos hji hi).le
  have hpos_sum : 0 < ∑ i ∈ Finset.range x, ∑ j ∈ Finset.range x, term i j := by
    refine Finset.sum_pos' (fun i hi ↦ Finset.sum_nonneg (hterm_nn i hi))
      ⟨0, Finset.mem_range.mpr (by omega), Finset.sum_pos' (hterm_nn 0
        (Finset.mem_range.mpr (by omega))) ⟨1, Finset.mem_range.mpr (by omega),
          hterm_pos zero_lt_one (by omega)⟩⟩
  have hcross : brownSumA x L1 * brownSumS x L2 < brownSumA x L2 * brownSumS x L1 := by
    linarith only [hsum2, hpos_sum]
  exact (div_lt_div_iff₀ hS1 hS2).2 hcross

private lemma cyan_R_threshold_ci_bound {lam mu c_w C_I q1 q2 : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp : IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I)
    (hsum1 : q1 + q2 = 1) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hUI_nn : 0 ≤ utilityInspect lam mu ((x : ℝ) * c_w / mu) c_w C_I q1 q2)
    (hUD0 : utilityDiff lam mu ((x : ℝ) * c_w / mu) c_w C_I q1 q2 = 0) :
    let r := trafficIntensity lam mu
    let U0 := q2 * r
    C_I / (c_w / mu) ≤ 1 / (brownSumA x r / brownSumS x r + (1 - U0)) := by
  dsimp only
  have hb := hp.toBase
  obtain ⟨_, _, hcw, hmu, _, hr_pos, hr1⟩ := baseParams_props hb
  set R := (x : ℝ) * c_w / mu
  set r := trafficIntensity lam mu
  set U0 := q2 * r
  have hs : IsValidStrategy q1 q2 := isValidStrategy_iff.mpr ⟨hq1.le, hq2.le, hsum1.le⟩
  have hn_at_R : naorThreshold mu R c_w = x - 1 := by
    have hmul : R * mu = ((x - 1 : ℕ) + 1 : ℕ) * c_w := by
      have : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      rw [this]; dsimp only [R]; field_simp [hmu.ne']
    exact (naorThreshold_eq_iff hcw (by omega : 1 ≤ x - 1)).2 ⟨by
      have : ((x - 1 : ℕ) : ℝ) < ((x - 1 : ℕ) + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
      nlinarith, le_of_eq hmul⟩
  have hU0_pos : 0 < U0 := mul_pos hq2 hr_pos
  have hU0_lt : U0 < r := by
    have : q2 < 1 := by linarith only [hsum1, hq1]
    dsimp only [U0]; exact mul_lt_of_lt_one_left hr_pos this
  have hU0_lt1 : U0 < 1 := lt_trans hU0_lt hr1
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have h1U0 : 1 - U0 ≠ 0 := (sub_pos.mpr hU0_lt1).ne'
  have hA_pos := brownSumA_pos (by omega : 1 ≤ x) hr_pos
  have hS_pos := brownSumS_pos hx hr_pos
  set B0 := brownSumA x r + r ^ (x - 1) * U0 / (1 - U0)
  have hB0_pos : 0 < B0 := by positivity
  have hrx : r ^ x = r ^ (x - 1) * r := by
    have : x = (x - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [this, pow_succ]
  have hden_eq : 1 - U0 - (r - U0) * r ^ (x - 1) = (1 - r) * (1 - U0) * B0 := by
    have hA := brownSumA_mul x r
    have h1 : (1 - r) * (1 - U0) * B0 =
        (1 - U0) * ((1 - r) * brownSumA x r) + (1 - r) * (r ^ (x - 1) * U0) := by
      dsimp only [B0]; field_simp [h1U0]
    rw [h1, hA, hrx]; ring
  have hUI_val := utilityInspect_eq (C_I := C_I) hb hs
  have hUD_val := utilityDiff_eq (C_I := C_I) hb hs
  have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
  have hU0_eq : q2 * r = U0 := rfl
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hsum1, one_mul,
    hn_at_R, hr_eq, hU0_eq] at hUI_val hUD_val
  have hUI_simpl :
      utilityInspect lam mu R c_w C_I q1 q2 = (c_w / mu) * brownSumS x r / B0 - C_I := by
    rw [hUI_val, hden_eq]
    have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ x)]; norm_num
    have hx_eq : ((x - 1 : ℕ) + 1) = x := Nat.sub_add_cancel (by omega)
    rw [hx_eq, hcast]
    have hS : brownSumS x r = ((x : ℝ) - 1 - (x : ℝ) * r + r ^ x) / (1 - r) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 h1r), mul_comm]
      exact brownSumS_mul (by omega : 1 ≤ x) r
    rw [hS, hrx]
    dsimp only [R]
    field_simp [h1r, h1U0, pow_ne_zero 2 h1U0, hB0_pos.ne', hmu.ne']
    ring
  have hUD_simpl :
      utilityDiff lam mu R c_w C_I q1 q2 =
        C_I - (c_w / mu) * (r ^ (x - 1) * U0 / (1 - U0) ^ 2) / B0 := by
    rw [hUD_val, show 1 - U0 + (U0 - r) * r ^ (x - 1) =
        1 - U0 - (r - U0) * r ^ (x - 1) by ring, hden_eq]
    have hcast : ((x - 1 : ℕ) : ℝ) + 1 = (x : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ x)]; ring
    rw [hcast]
    dsimp only [R]
    field_simp [h1r, h1U0, pow_ne_zero 2 h1U0, hB0_pos.ne', hmu.ne']
    ring
  have hcwmu_pos : 0 < c_w / mu := div_pos hcw hmu
  have hCI_eq :
      C_I / (c_w / mu) = (r ^ (x - 1) * U0 / (1 - U0) ^ 2) / B0 := by
    rw [hUD_simpl, sub_eq_zero] at hUD0
    rw [hUD0]
    field_simp [hcw.ne', hmu.ne', h1U0, hB0_pos.ne']
  have htail_le_S : r ^ (x - 1) * U0 / (1 - U0) ^ 2 ≤ brownSumS x r := by
    rw [hUI_simpl] at hUI_nn
    rw [hUD_simpl] at hUD0
    have h1 : C_I ≤ (c_w / mu) * brownSumS x r / B0 := by linarith only [hUI_nn]
    have h2 : (c_w / mu) * (r ^ (x - 1) * U0 / (1 - U0) ^ 2) / B0 = C_I := by
      linarith only [hUD0]
    have h3 : (c_w / mu) * (r ^ (x - 1) * U0 / (1 - U0) ^ 2) / B0 ≤
        (c_w / mu) * brownSumS x r / B0 := by linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right h3 hB0_pos.le
    rw [div_mul_cancel₀ _ hB0_pos.ne', div_mul_cancel₀ _ hB0_pos.ne'] at hmul
    exact le_of_mul_le_mul_left hmul hcwmu_pos
  set E0 := r ^ (x - 1) * U0 / (1 - U0)
  have hE0_pos : 0 < E0 := div_pos (mul_pos (pow_pos hr_pos _) hU0_pos) (sub_pos.mpr hU0_lt1)
  have hE0_le : E0 / (1 - U0) ≤ brownSumS x r := by
    have : E0 / (1 - U0) = r ^ (x - 1) * U0 / (1 - U0) ^ 2 := by
      dsimp only [E0]; field_simp [h1U0]
    linarith only [this, htail_le_S]
  have hB0_recip :
      C_I / (c_w / mu) = 1 / ((1 - U0) * brownSumA x r / E0 + (1 - U0)) := by
    rw [hCI_eq]
    have : B0 = brownSumA x r + E0 := rfl
    rw [this]
    dsimp only [E0]
    field_simp [h1U0, hE0_pos.ne', hB0_pos.ne']
  rw [hB0_recip]
  have hS_le_inv : 1 / brownSumS x r ≤ (1 - U0) / E0 := by
    rw [div_le_div_iff₀ hS_pos hE0_pos]
    have hmul := (div_le_iff₀ (sub_pos.mpr hU0_lt1)).1 hE0_le
    linarith only [hmul]
  have hA_le : brownSumA x r / brownSumS x r ≤ (1 - U0) * brownSumA x r / E0 := by
    calc brownSumA x r / brownSumS x r
        = brownSumA x r * (1 / brownSumS x r) := by ring
      _ ≤ brownSumA x r * ((1 - U0) / E0) := mul_le_mul_of_nonneg_left hS_le_inv hA_pos.le
      _ = (1 - U0) * brownSumA x r / E0 := by ring
  have hden1_pos : 0 < brownSumA x r / brownSumS x r + (1 - U0) := by positivity
  exact one_div_le_one_div_of_le hden1_pos (by linarith only [hA_le])

private lemma brown_R_eps_ci_eq {lam mu c_w C_I ε pI pJ : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp0 : IsValidBaseParams lam mu ((x : ℝ) * c_w / mu) c_w)
    (hε0 : 0 < ε) (hε_cw : ε < c_w / mu)
    (hpI0 : 0 < pI) (hpJ0 : 0 < pJ) (hsum_lt : pI + pJ < 1)
    (hUI0 : utilityInspect lam mu ((x : ℝ) * c_w / mu + ε) c_w C_I pI pJ = 0)
    (hUJ0 : utilityJoin lam mu ((x : ℝ) * c_w / mu + ε) c_w pI pJ = 0) :
    let r := trafficIntensity lam mu
    let L := (pI + pJ) * r
    let U := pJ * r
    let δ := ε * mu / c_w
    0 < 1 - (1 - U) * δ ∧
      C_I / (c_w / mu) =
        1 / (brownSumA x L / (brownSumS x L + δ * brownSumA x L) +
          (1 - U) / (1 - (1 - U) * δ)) := by
  dsimp only
  obtain ⟨hlam, hlmu, hcw, hmu, hR0_gt, hr_pos, hr1⟩ := baseParams_props hp0
  set R := (x : ℝ) * c_w / mu
  set R' := R + ε
  set r := trafficIntensity lam mu
  set L := (pI + pJ) * r
  set U := pJ * r
  set δ := ε * mu / c_w
  have hb' : IsValidBaseParams lam mu R' c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by
      have : c_w < R * mu := (div_lt_iff₀ hmu).1 hR0_gt
      nlinarith only [this, hε0, hmu]⟩
  have hn' : naorThreshold mu R' c_w = x := by
    refine (naorThreshold_eq_iff hcw (by omega : 1 ≤ x)).2 ⟨?_, ?_⟩
    · dsimp only [R', R]
      rw [add_mul, div_mul_cancel₀ _ hmu.ne']
      nlinarith only [hε0, hmu]
    · push_cast
      dsimp only [R', R]
      rw [add_mul, div_mul_cancel₀ _ hmu.ne']
      have hmul : ε * mu < c_w := (lt_div_iff₀ hmu).1 hε_cw
      linarith only [hmul]
  have hs : IsValidStrategy pI pJ := isValidStrategy_iff.mpr ⟨hpI0.le, hpJ0.le, hsum_lt.le⟩
  have hL_pos : 0 < L := mul_pos (add_pos hpI0 hpJ0) hr_pos
  have hL_lt1 : L < 1 := by
    have : L < 1 * r := mul_lt_mul_of_pos_right hsum_lt hr_pos
    linarith only [this, hr1]
  have hU_pos : 0 < U := mul_pos hpJ0 hr_pos
  have hU_lt1 : U < 1 := by
    have : U < L := mul_lt_mul_of_pos_right (by linarith only [hpI0]) hr_pos
    exact lt_trans this hL_lt1
  have h1L : 1 - L ≠ 0 := (sub_pos.mpr hL_lt1).ne'
  have h1U : 1 - U ≠ 0 := (sub_pos.mpr hU_lt1).ne'
  have hA_pos := brownSumA_pos (by omega : 1 ≤ x) hL_pos
  have hS_pos := brownSumS_pos hx hL_pos
  have hδ_pos : 0 < δ := div_pos (mul_pos hε0 hmu) hcw
  set B1 := brownSumA x L + L ^ x / (1 - U)
  have hB1_pos : 0 < B1 := by positivity
  have hden_eq : 1 - U - (L - U) * L ^ x = (1 - L) * (1 - U) * B1 := by
    have hA := brownSumA_mul x L
    have h1 : (1 - L) * (1 - U) * B1 =
        (1 - U) * ((1 - L) * brownSumA x L) + (1 - L) * L ^ x := by
      dsimp only [B1]; field_simp [h1U]
    rw [h1, hA]; ring
  have hR'_eq : R' = ((x : ℝ) + δ) * (c_w / mu) := by
    dsimp only [R', R, δ]; field_simp [hcw.ne', hmu.ne']
  have hUI_val := utilityInspect_eq (C_I := C_I) hb' hs
  have hUD_val := utilityDiff_eq (C_I := C_I) hb' hs
  have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
  have hL_eq : (pI + pJ) * r = L := rfl
  have hU_eq : pJ * r = U := rfl
  simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hn',
    hr_eq, hL_eq, hU_eq] at hUI_val hUD_val
  have hUI_simpl :
      utilityInspect lam mu R' c_w C_I pI pJ =
        (c_w / mu) * (brownSumS x L + δ * brownSumA x L) / B1 - C_I := by
    rw [hUI_val, hden_eq, hR'_eq]
    have hA : brownSumA x L = (1 - L ^ x) / (1 - L) := by
      rw [eq_div_iff h1L, mul_comm]
      exact brownSumA_mul x L
    have hS : brownSumS x L = ((x : ℝ) - 1 - (x : ℝ) * L + L ^ x) / (1 - L) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 h1L), mul_comm]
      exact brownSumS_mul (by omega : 1 ≤ x) L
    rw [hA, hS]
    field_simp [h1L, pow_ne_zero 2 h1L, h1U, hB1_pos.ne', hmu.ne']
    ring
  have hUD_simpl :
      utilityDiff lam mu R' c_w C_I pI pJ =
        C_I - (c_w / mu) * (L ^ x * (1 - (1 - U) * δ) / (1 - U) ^ 2) / B1 := by
    rw [hUD_val, show 1 - U + (U - L) * L ^ x = 1 - U - (L - U) * L ^ x by ring,
      hden_eq, hR'_eq]
    field_simp [h1L, h1U, pow_ne_zero 2 h1U, hB1_pos.ne', hmu.ne']
    ring
  have hUD0 : utilityDiff lam mu R' c_w C_I pI pJ = 0 := by
    rw [utilityDiff_def, hUI0, hUJ0, sub_zero]
  have hcwmu_pos : 0 < c_w / mu := div_pos hcw hmu
  have hCI1 :
      C_I / (c_w / mu) = (brownSumS x L + δ * brownSumA x L) / B1 := by
    rw [hUI_simpl, sub_eq_zero] at hUI0
    rw [← hUI0]
    field_simp [hcw.ne', hmu.ne', hB1_pos.ne']
  have hCI2 :
      C_I / (c_w / mu) = (L ^ x * (1 - (1 - U) * δ) / (1 - U) ^ 2) / B1 := by
    rw [hUD_simpl, sub_eq_zero] at hUD0
    rw [hUD0]
    field_simp [hcw.ne', hmu.ne', h1U, hB1_pos.ne']
  have heq_num : brownSumS x L + δ * brownSumA x L = L ^ x * (1 - (1 - U) * δ) / (1 - U) ^ 2 := by
    have hmul : (brownSumS x L + δ * brownSumA x L) / B1 * B1 =
        (L ^ x * (1 - (1 - U) * δ) / (1 - U) ^ 2) / B1 * B1 := by
      rw [← hCI1, hCI2]
    rwa [div_mul_cancel₀ _ hB1_pos.ne', div_mul_cancel₀ _ hB1_pos.ne'] at hmul
  have hnum_pos : 0 < brownSumS x L + δ * brownSumA x L := by positivity
  have h1Uδ_pos : 0 < 1 - (1 - U) * δ := by
    rw [heq_num] at hnum_pos
    have hden_pos : 0 < L ^ x / (1 - U) ^ 2 :=
      div_pos (pow_pos hL_pos x) (sq_pos_of_pos (sub_pos.mpr hU_lt1))
    have hrew : L ^ x * (1 - (1 - U) * δ) / (1 - U) ^ 2 =
        (L ^ x / (1 - U) ^ 2) * (1 - (1 - U) * δ) := by ring
    rw [hrew] at hnum_pos
    exact pos_of_mul_pos_right hnum_pos hden_pos.le
  refine ⟨h1Uδ_pos, ?_⟩
  have htail_eq : L ^ x / (1 - U) =
      (brownSumS x L + δ * brownSumA x L) * (1 - U) / (1 - (1 - U) * δ) := by
    field_simp [h1U, h1Uδ_pos.ne']
    have hmul := congrArg (· * (1 - U) ^ 2) heq_num
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1U)] at hmul
    linarith only [hmul]
  rw [hCI1]
  have hB1_eq : B1 = brownSumA x L +
      (brownSumS x L + δ * brownSumA x L) * (1 - U) / (1 - (1 - U) * δ) := by
    dsimp only [B1]; rw [htail_eq]
  rw [hB1_eq]
  field_simp [hnum_pos.ne', h1Uδ_pos.ne']

private lemma lemma13_brown_contradiction {lam mu c_w C_I q1 q2 q'1 q'2 c0 ε : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp : IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I)
    (hsum1 : q1 + q2 = 1) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hUI_q_nn : 0 ≤ utilityInspect lam mu ((x : ℝ) * c_w / mu) c_w C_I q1 q2)
    (hUD_q0 : utilityDiff lam mu ((x : ℝ) * c_w / mu) c_w C_I q1 q2 = 0)
    (hc0_pos : 0 < c0)
    (hε0 : 0 < ε) (hε_cw : ε < c_w / mu)
    (hq'1 : 0 < q'1) (hq'2 : 0 < q'2) (hq'sum_lt1 : q'1 + q'2 < 1)
    (hsum'_lt : q'1 + q'2 < 1 - c0) (hq2_le_q'2 : q2 ≤ q'2)
    (hUI'_0 : utilityInspect lam mu ((x : ℝ) * c_w / mu + ε) c_w C_I q'1 q'2 = 0)
    (hUJ'_0 : utilityJoin lam mu ((x : ℝ) * c_w / mu + ε) c_w q'1 q'2 = 0)
    (hε_δ :
      let r := trafficIntensity lam mu
      let η := brownSumA x r / brownSumS x r -
        brownSumA x ((1 - c0) * r) / brownSumS x ((1 - c0) * r)
      ε < c_w / mu * min (1 / 2) (η / 2)) :
    False := by
  have hb := hp.toBase
  obtain ⟨_, _, hcw, hmu, _, hr_pos, hr1⟩ := baseParams_props hb
  set r := trafficIntensity lam mu
  set η := brownSumA x r / brownSumS x r -
    brownSumA x ((1 - c0) * r) / brownSumS x ((1 - c0) * r)
  set L := (q'1 + q'2) * r
  set U := q'2 * r
  set U0 := q2 * r
  set δ := ε * mu / c_w
  have hL_pos : 0 < L := mul_pos (add_pos hq'1 hq'2) hr_pos
  have hL_lt_c0r : L < (1 - c0) * r := mul_lt_mul_of_pos_right hsum'_lt hr_pos
  have hAS_lt : brownSumA x L / brownSumS x L < brownSumA x r / brownSumS x r - η := by
    have h := brownSumA_div_brownSumS_strictMonoOn hx hL_pos hL_lt_c0r
    dsimp only [η]; linarith only [h]
  have hA_pos := brownSumA_pos (by omega : 1 ≤ x) hL_pos
  have hS_pos := brownSumS_pos hx hL_pos
  have hδ_pos : 0 < δ := div_pos (mul_pos hε0 hmu) hcw
  have hδ_lt : δ < min (1 / 2) (η / 2) := by
    dsimp only [δ]
    have h1 : ε < (min (1 / 2) (η / 2) * c_w) / mu := by
      calc ε < c_w / mu * min (1 / 2) (η / 2) := hε_δ
        _ = min (1 / 2) (η / 2) * c_w / mu := by ring
    rw [div_lt_iff₀ hcw]
    exact (lt_div_iff₀ hmu).1 h1
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_eta : δ < η / 2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hAS_δ_le :
      brownSumA x L / (brownSumS x L + δ * brownSumA x L) ≤ brownSumA x L / brownSumS x L :=
    div_le_div_of_nonneg_left hA_pos.le hS_pos
      (le_add_of_nonneg_right (mul_nonneg hδ_pos.le hA_pos.le))
  obtain ⟨h1Uδ_pos, hCI_eq_brown⟩ :=
    brown_R_eps_ci_eq hx hb hε0 hε_cw hq'1 hq'2 hq'sum_lt1 hUI'_0 hUJ'_0
  have hCI_le_cyan := cyan_R_threshold_ci_bound hx hp hsum1 hq1 hq2 hUI_q_nn hUD_q0
  have hU0_pos : 0 < U0 := mul_pos hq2 hr_pos
  have hU_lt1 : U < 1 := by
    have : U < L := mul_lt_mul_of_pos_right (by linarith only [hq'1]) hr_pos
    exact lt_trans this (lt_trans hL_lt_c0r (by nlinarith only [hc0_pos, hr_pos, hr1]))
  have hU0_le_U : U0 ≤ U := mul_le_mul_of_nonneg_right hq2_le_q'2 hr_pos.le
  have h1U_pos : 0 < 1 - U := sub_pos.mpr hU_lt1
  have h1U0_pos : 0 < 1 - U0 := by linarith only [h1U_pos, hU0_le_U]
  have h1U0_lt1 : 1 - U0 < 1 := by linarith only [hU0_pos]
  have h1U0δ_pos : 0 < 1 - (1 - U0) * δ := by
    nlinarith only [h1U0_pos, h1U0_lt1, hδ_half]
  have hU_frac_le : (1 - U) / (1 - (1 - U) * δ) ≤ (1 - U0) / (1 - (1 - U0) * δ) := by
    rw [div_le_div_iff₀ h1Uδ_pos h1U0δ_pos]
    nlinarith only [hU0_le_U, hδ_pos]
  have hU0_frac_lt : (1 - U0) / (1 - (1 - U0) * δ) < (1 - U0) + η := by
    have hdiff : (1 - U0) / (1 - (1 - U0) * δ) - (1 - U0) =
        (1 - U0) ^ 2 * δ / (1 - (1 - U0) * δ) := by
      field_simp [h1U0δ_pos.ne']; ring
    have hden_ge : 1 / 2 < 1 - (1 - U0) * δ := by
      nlinarith only [h1U0_pos, h1U0_lt1, hδ_half]
    have hnum_le : (1 - U0) ^ 2 * δ ≤ δ := by
      have : (1 - U0) ^ 2 ≤ 1 := by nlinarith only [h1U0_pos, h1U0_lt1]
      exact mul_le_of_le_one_left hδ_pos.le this
    have hbound : (1 - U0) ^ 2 * δ / (1 - (1 - U0) * δ) < 2 * δ := by
      rw [div_lt_iff₀ h1U0δ_pos]
      nlinarith only [hnum_le, hden_ge, hδ_pos]
    linarith only [hdiff, hbound, hδ_eta]
  have hden_lt :
      brownSumA x L / (brownSumS x L + δ * brownSumA x L) + (1 - U) / (1 - (1 - U) * δ) <
        brownSumA x r / brownSumS x r + (1 - U0) := by
    linarith only [hAS_δ_le, hAS_lt, hU_frac_le, hU0_frac_lt]
  have hdenL_pos :
      0 < brownSumA x L / (brownSumS x L + δ * brownSumA x L) + (1 - U) / (1 - (1 - U) * δ) :=
    add_pos (div_pos hA_pos (add_pos hS_pos (mul_pos hδ_pos hA_pos)))
      (div_pos h1U_pos h1Uδ_pos)
  have hrecip := one_div_lt_one_div_of_lt hdenL_pos hden_lt
  change C_I / (c_w / mu) ≤ 1 / (brownSumA x r / brownSumS x r + (1 - U0)) at hCI_le_cyan
  change C_I / (c_w / mu) = 1 / (brownSumA x L / (brownSumS x L + δ * brownSumA x L) +
    (1 - U) / (1 - (1 - U) * δ)) at hCI_eq_brown
  linarith only [hCI_le_cyan, hCI_eq_brown, hrecip]

private lemma lemma13_ui_nonpos_branch
    {lam mu c_w C_I q1 q2 pJ1_0 δ_pj : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp : IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I)
    (hsum1 : q1 + q2 = 1) (hq1 : 0 < q1) (hq2 : 0 < q2) (hPJ_lt : q2 < 1)
    (hUI_q_nn : 0 ≤ utilityInspect lam mu ((x : ℝ) * c_w / mu) c_w C_I q1 q2)
    (hUD_q0 : utilityDiff lam mu ((x : ℝ) * c_w / mu) c_w C_I q1 q2 = 0)
    (hCI_pos : 0 < C_I)
    (hpJ1_0_nn : 0 ≤ pJ1_0) (hpJ1_0_lt_q2 : pJ1_0 < q2) (hpJ1_0_lt1 : pJ1_0 < 1)
    (hδpj_pos : 0 < δ_pj) (hδpj_cw : δ_pj ≤ c_w / mu)
    (h_eps : ∀ ε : ℝ, 0 < ε → ε < δ_pj →
      C_I < costNoInspect lam mu ((x : ℝ) * c_w / mu + ε) c_w ∧
        noBalkEquilJoinProb lam mu ((x : ℝ) * c_w / mu + ε) c_w C_I < q2)
    (hb_mid : IsValidBaseParams lam mu ((x : ℝ) * c_w / mu + c_w / (2 * mu)) c_w)
    (hn_mid : naorThreshold mu ((x : ℝ) * c_w / mu + c_w / (2 * mu)) c_w = x)
    (huJ_eq : ∀ {ε pI pJ : ℝ}, 0 < ε → ε < c_w / mu →
      utilityJoin lam mu ((x : ℝ) * c_w / mu + ε) c_w pI pJ =
        (utilityJoin lam mu ((x : ℝ) * c_w / mu + c_w / (2 * mu)) c_w pI pJ -
          c_w / (2 * mu)) + ε)
    (huJ_pJ1 : utilityJoin lam mu ((x : ℝ) * c_w / mu + c_w / (2 * mu)) c_w (1 - pJ1_0) pJ1_0 -
      c_w / (2 * mu) ≤ 0) :
    ∃ ε_x : ℝ, 0 < ε_x ∧ ∀ ε : ℝ, 0 < ε → ε < ε_x →
      let R := (x : ℝ) * c_w / mu
      (equilStrategy lam mu (R + ε) c_w C_I).2 < q2 := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  have hRmu : c_w < ((x : ℝ) * c_w / mu) * mu := (div_lt_iff₀ hmu).1 hR_gt
  have h1r : 1 - trafficIntensity lam mu ≠ 0 := (sub_pos.mpr hr1).ne'
  set R := (x : ℝ) * c_w / mu
  set R_mid := R + c_w / (2 * mu)
  set r := trafficIntensity lam mu
  let uJ_x : ℝ → ℝ → ℝ := fun pI pJ ↦ utilityJoin lam mu R_mid c_w pI pJ - c_w / (2 * mu)
  have hs_pJ1 : IsValidStrategy (1 - pJ1_0) pJ1_0 :=
    isValidStrategy_iff.mpr ⟨by linarith only [hpJ1_0_lt1], hpJ1_0_nn, by linarith only⟩
  have hs_q : IsValidStrategy (1 - q2) q2 :=
    isValidStrategy_iff.mpr ⟨by linarith only [hPJ_lt], hq2.le, by linarith only⟩
  have hm_uJ := (lemma2_utilityJoin_mono hb_mid hs_pJ1 (sub_pos.mpr hpJ1_0_lt_q2)).2.2
    (isValidStrategy_iff.mpr ⟨by linarith only [hPJ_lt],
      by linarith only [hpJ1_0_nn, hpJ1_0_lt_q2], by linarith only⟩)
  rw [show 1 - pJ1_0 - (q2 - pJ1_0) = 1 - q2 by ring,
    show pJ1_0 + (q2 - pJ1_0) = q2 by ring] at hm_uJ
  set M := -uJ_x (1 - q2) q2
  have hM_pos : 0 < M := by
    dsimp only [M, uJ_x] at *; linarith only [huJ_pJ1, hm_uJ]
  let uj_s_fn : ℝ → ℝ := fun s ↦
    let rL := (s + q2) * r
    let rU := q2 * r
    let rD := rL - rU
    let a := 2 - ((x : ℝ) + 2) * rL ^ x + (x : ℝ) * rL ^ (x + 1)
    let b := (1 - ((x : ℝ) + 1) * rL ^ x + (x : ℝ) * rL ^ (x + 1)) / (1 - rL)
    R - c_w * (1 - rL + rD * a + rD ^ 2 * b) / (mu * (1 - rU) * (1 - rU - rD * rL ^ x))
  have huj_s_eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 - q2 → uJ_x s q2 = uj_s_fn s := by
    intro s hs0 hs1
    have hs_sq : IsValidStrategy s q2 :=
      isValidStrategy_iff.mpr ⟨hs0, hq2.le, by linarith only [hs1]⟩
    have hUJ_m := utilityJoin_eq hb_mid hs_sq
    have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
    dsimp only at hUJ_m
    simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hr_eq, hn_mid] at hUJ_m
    dsimp only [uJ_x, uj_s_fn]
    rw [hUJ_m]
    dsimp only [R_mid]; ring
  have huj_cont : ContinuousAt uj_s_fn (1 - q2) := by
    dsimp only [uj_s_fn]
    have h1rL : 1 - (1 - q2 + q2) * r ≠ 0 := by
      rw [sub_add_cancel, one_mul]; exact h1r
    have h1rU : 1 - q2 * r ≠ 0 := by
      have : q2 * r < 1 := lt_trans (mul_lt_of_lt_one_left hr_pos hPJ_lt) hr1
      linarith only [this]
    have hden_at : 1 - q2 * r - ((1 - q2 + q2) * r - q2 * r) * ((1 - q2 + q2) * r) ^ x ≠ 0 := by
      have hd := (denom_pos hb_mid hs_q).ne'
      have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
      simpa only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hr_eq,
        hn_mid] using hd
    have hden_full :
        mu * (1 - q2 * r) *
          (1 - q2 * r - ((1 - q2 + q2) * r - q2 * r) * ((1 - q2 + q2) * r) ^ x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmu.ne' h1rU) hden_at
    fun_prop (disch := first | exact hden_full | exact h1rL)
  obtain ⟨δ_c, hδc_pos, hball_c⟩ := Metric.continuousAt_iff.1 huj_cont
    (M / 2) (by linarith only [hM_pos])
  set c0 := min (δ_c / 2) ((1 - q2) / 2)
  have hc0_pos : 0 < c0 := lt_min (by linarith only [hδc_pos]) (by linarith only [hPJ_lt])
  have hc0_lt_top : c0 < 1 - q2 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hPJ_lt])
  have hc0_lt1 : c0 < 1 := lt_trans hc0_lt_top (by linarith only [hq2])
  have h1c0_pos : 0 < 1 - c0 := sub_pos.mpr hc0_lt1
  have hc0_bound : ∀ s : ℝ, 0 ≤ s → s ≤ 1 - q2 → 1 - q2 - c0 ≤ s → uJ_x s q2 < -M / 2 := by
    intro s hs0 hs1 hs_near
    have hdist : dist s (1 - q2) < δ_c := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [hs1])]
      have : c0 < δ_c := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδc_pos])
      linarith only [hs_near, this]
    have hnear := hball_c hdist
    have h0 : uj_s_fn (1 - q2) = -M := by
      rw [← huj_s_eq (1 - q2) (by linarith only [hPJ_lt]) le_rfl]
      dsimp only [M]; ring
    rw [Real.dist_eq, h0, abs_lt] at hnear
    rw [huj_s_eq s hs0 hs1]
    linarith only [hnear.2]
  set η := brownSumA x r / brownSumS x r -
    brownSumA x ((1 - c0) * r) / brownSumS x ((1 - c0) * r)
  have hη_pos : 0 < η := by
    refine sub_pos.mpr (brownSumA_div_brownSumS_strictMonoOn hx (mul_pos h1c0_pos hr_pos) ?_)
    nlinarith only [hc0_pos, hr_pos]
  set ε_x := min δ_pj (min (M / 2) (c_w / mu * min (1 / 2) (η / 2)))
  have hεx_pos : 0 < ε_x :=
    lt_min hδpj_pos (lt_min (by linarith only [hM_pos])
      (mul_pos (div_pos hcw hmu) (lt_min (by norm_num) (by linarith only [hη_pos]))))
  refine ⟨ε_x, hεx_pos, fun ε hε0 hε_lt ↦ ?_⟩
  dsimp only
  have hε_pj : ε < δ_pj := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_M2 : ε < M / 2 :=
    lt_of_lt_of_le (lt_of_lt_of_le hε_lt (min_le_right _ _)) (min_le_left _ _)
  have hε_δ : ε < c_w / mu * min (1 / 2) (η / 2) :=
    lt_of_lt_of_le (lt_of_lt_of_le hε_lt (min_le_right _ _)) (min_le_right _ _)
  have hε_cw : ε < c_w / mu := lt_of_lt_of_le hε_pj hδpj_cw
  obtain ⟨hno, hPJ_lt_q2⟩ := h_eps ε hε0 hε_pj
  have hb' : IsValidBaseParams lam mu (R + ε) c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by nlinarith only [hRmu, hε0, hmu]⟩
  have hp' : IsValidParams lam mu (R + ε) c_w C_I := isValidParams_iff.mpr ⟨hb', hCI_pos.le⟩
  set q' := equilStrategy lam mu (R + ε) c_w C_I
  have heq' := equilStrategy_spec hp'
  have heq'_raw := (isNashEquilibrium_def lam mu (R + ε) c_w C_I q'.1 q'.2).mp heq'
  have hs' := isValidStrategy_iff.mp heq'_raw.1
  have hq'1_pos : 0 < q'.1 := by
    by_contra hle
    have hq'1_0 : q'.1 = 0 := le_antisymm (not_lt.mp hle) hs'.1
    have hno_le := (proposition7_no_inspect_equilibrium hp').1.2 ⟨q'.2, by rwa [← hq'1_0]⟩
    linarith only [hno, hno_le]
  rcases eq_or_lt_of_le hs'.2.1 with hq'2_0 | hq'2_pos
  · rw [← hq'2_0]; exact hq2
  · by_cases hB'0 : balkProb q'.1 q'.2 = 0
    · have hsum'1 : q'.1 + q'.2 = 1 := by rw [balkProb_apply] at hB'0; linarith only [hB'0]
      have hUD'0 : utilityDiff lam mu (R + ε) c_w C_I (1 - q'.2) q'.2 = 0 := by
        rw [show 1 - q'.2 = q'.1 by linarith only [hsum'1], utilityDiff_def]
        exact sub_eq_zero.mpr
          (le_antisymm (heq'_raw.2.1 hq'1_pos).1 (heq'_raw.2.2.1 hq'2_pos).1)
      have hq'2_eq := (utilityDiff_noBalk_eq_zero_iff hp' hs'.2.1
        (by linarith only [hs'.1, hsum'1])).1 hUD'0
      rw [hq'2_eq]
      exact hPJ_lt_q2
    · have hB'_pos : 0 < balkProb q'.1 q'.2 :=
        lt_of_le_of_ne (by rw [balkProb_apply]; linarith only [hs'.2.2]) (Ne.symm hB'0)
      by_contra hge
      have hq2_le_q'2 : q2 ≤ q'.2 := not_lt.mp hge
      have hUI'_0 : utilityInspect lam mu (R + ε) c_w C_I q'.1 q'.2 = 0 :=
        le_antisymm (heq'_raw.2.2.2 hB'_pos).1 (heq'_raw.2.1 hq'1_pos).2
      have hUJ'_0 : utilityJoin lam mu (R + ε) c_w q'.1 q'.2 = 0 :=
        le_antisymm (heq'_raw.2.2.2 hB'_pos).2 (heq'_raw.2.2.1 hq'2_pos).2
      have huJ_q' : uJ_x q'.1 q'.2 = -ε := by
        have hj := huJ_eq hε0 hε_cw (pI := q'.1) (pJ := q'.2)
        linarith only [hj, hUJ'_0]
      set s' := q'.1 + q'.2 - q2
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith only [hq'1_pos, hq2_le_q'2]
      have hs'1 : s' < 1 - q2 := by
        rw [balkProb_apply] at hB'_pos; dsimp only [s']; linarith only [hB'_pos]
      have hs'_valid : IsValidStrategy s' q2 :=
        isValidStrategy_iff.mpr ⟨hs'0, hq2.le, by linarith only [hs'1]⟩
      have huJ_le : uJ_x q'.1 q'.2 ≤ uJ_x s' q2 := by
        rcases eq_or_lt_of_le hq2_le_q'2 with heq2 | hlt2
        · have : s' = q'.1 := by dsimp only [s']; linarith only [heq2]
          rw [this, heq2]
        · have hm := (lemma2_utilityJoin_mono hb_mid hs'_valid (sub_pos.mpr hlt2)).2.2
            (isValidStrategy_iff.mpr ⟨by dsimp only [s']; linarith only [hs'.1],
              by linarith only [hq2, hlt2], by dsimp only [s']; linarith only [hs'.2.2]⟩)
          rw [show s' - (q'.2 - q2) = q'.1 by dsimp only [s']; ring,
            show q2 + (q'.2 - q2) = q'.2 by ring] at hm
          dsimp only [uJ_x]; linarith only [hm]
      have hs'_lt_bound : s' < 1 - q2 - c0 := by
        by_contra hge_s
        have hbad := hc0_bound s' hs'0 hs'1.le (not_lt.mp hge_s)
        linarith only [huJ_q', hε_M2, huJ_le, hbad]
      have hsum'_lt : q'.1 + q'.2 < 1 - c0 := by
        dsimp only [s'] at hs'_lt_bound; linarith only [hs'_lt_bound]
      have hq'sum_lt1 : q'.1 + q'.2 < 1 := by
        rw [balkProb_apply] at hB'_pos; linarith only [hB'_pos]
      exact lemma13_brown_contradiction hx hp hsum1 hq1 hq2 hUI_q_nn hUD_q0 hc0_pos
        hε0 hε_cw hq'1_pos hq'2_pos hq'sum_lt1 hsum'_lt hq2_le_q'2 hUI'_0 hUJ'_0 hε_δ

private lemma lemma13_sawtooth_ge_case {lam mu c_w C_I δ_no : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp : IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I)
    (hCI_lo : costAllInspect12 lam mu ((x : ℝ) * c_w / mu) c_w < C_I)
    (hCI_hi : C_I < costNoInspect1 lam mu ((x : ℝ) * c_w / mu) c_w)
    (hδ_no : 0 < δ_no) (hδ_cw : δ_no ≤ c_w / mu)
    (hno_lt : ∀ ε : ℝ, 0 < ε → ε < δ_no →
      C_I < costNoInspect lam mu ((x : ℝ) * c_w / mu + ε) c_w ∧
        C_I < costNoInspect1 lam mu ((x : ℝ) * c_w / mu + ε) c_w)
    (hB0 : balkProb (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).1
      (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).2 = 0)
    (hPI_lt : (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).1 < 1)
    (hPJ_lt : (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).2 < 1)
    (hsw_le : sawtoothHeight lam mu c_w x ≤ C_I) :
    ∃ ε_x : ℝ, 0 < ε_x ∧ ∀ ε : ℝ, 0 < ε → ε < ε_x →
      let R := (x : ℝ) * c_w / mu
      (equilStrategy lam mu (R + ε) c_w C_I).2 < (equilStrategy lam mu R c_w C_I).2 := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, hr_pos, hr1⟩ := baseParams_props hb
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hRmu : c_w < ((x : ℝ) * c_w / mu) * mu := (div_lt_iff₀ hmu).1 hR_gt
  set r := trafficIntensity lam mu
  set R := (x : ℝ) * c_w / mu
  set q := equilStrategy lam mu R c_w C_I
  have heq := equilStrategy_spec hp
  have hs := isValidStrategy_iff.mp ((isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq).1
  have hsum1 : q.1 + q.2 = 1 := by rw [balkProb_apply] at hB0; linarith only [hB0]
  have hq1_pos : 0 < q.1 := by linarith only [hsum1, hPJ_lt]
  have hq2_pos : 0 < q.2 := by linarith only [hsum1, hPI_lt]
  have heq_raw := (isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq
  have hUI_q_nn : 0 ≤ utilityInspect lam mu R c_w C_I q.1 q.2 := (heq_raw.2.1 hq1_pos).2
  have hUD_q0 : utilityDiff lam mu R c_w C_I q.1 q.2 = 0 := by
    rw [utilityDiff_def]
    exact sub_eq_zero.mpr (le_antisymm (heq_raw.2.1 hq1_pos).1 (heq_raw.2.2.1 hq2_pos).1)
  have hq2_eq_nb : q.2 = noBalkEquilJoinProb lam mu R c_w C_I :=
    (utilityDiff_noBalk_eq_zero_iff hp hs.2.1 (by linarith only [hs.1, hsum1])).1
      (by rwa [show 1 - q.2 = q.1 by linarith only [hsum1]])
  have hCI_pos : 0 < C_I :=
    lt_of_le_of_lt (costAllInspect12_nonneg_and_eq_zero_iff hb).1 hCI_lo
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hrx_pos : 0 < r ^ x := pow_pos hr_pos x
  have hrx_lt1 : r ^ x < 1 := pow_lt_one₀ hr_pos.le hr1 (by omega)
  have h1rx1 : 1 - r ^ (x + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (Nat.succ_ne_zero x))).ne'
  set a1_0 := C_I * ((r ^ x)⁻¹ - 1) / (1 - r)
  have ha1_pos : 0 < a1_0 :=
    div_pos (mul_pos hCI_pos (sub_pos.mpr ((one_lt_inv₀ hrx_pos).2 hrx_lt1))) (sub_pos.mpr hr1)
  have hc_neg : -c_w / mu < 0 := by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hcw hmu)
  set y1_0 := posQuadRoot a1_0 C_I (-c_w / mu)
  obtain ⟨hy1_pos, hy1_raw, _, _, _⟩ :=
    lemma11_gen_quad ha1_pos hCI_pos hc_neg le_rfl zero_le_one (by norm_num : (0 : ℝ) < 0 + 1)
  have hy1_props : 0 < y1_0 ∧ a1_0 * y1_0 ^ 2 + C_I * y1_0 - c_w / mu = 0 :=
    ⟨hy1_pos, by
      have h : a1_0 * y1_0 ^ 2 + C_I * y1_0 + (-c_w / mu) = 0 := hy1_raw
      rw [neg_div] at h
      linarith only [h]⟩
  have hy1_le1 : y1_0 ≤ 1 := by
    have hf1_nn : 0 ≤ a1_0 * 1 ^ 2 + C_I * 1 - c_w / mu := by
      have hid :
          a1_0 * 1 ^ 2 + C_I * 1 - c_w / mu =
            (1 - r ^ (x + 1)) / ((1 - r) * r ^ x) * (C_I - sawtoothHeight lam mu c_w x) := by
        dsimp only [a1_0]
        rw [sawtoothHeight_def, show trafficIntensity lam mu = r from rfl]
        have : r ^ (x + 1) = r ^ x * r := pow_succ r x
        field_simp [h1r, hrx_pos.ne', hmu.ne', h1rx1]
        rw [this]; ring
      rw [hid]
      exact mul_nonneg (div_nonneg (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1
        (Nat.succ_ne_zero x))).le (mul_pos (sub_pos.mpr hr1) hrx_pos).le) (sub_nonneg.mpr hsw_le)
    by_contra hgt
    have h1_lt := not_le.mp hgt
    have hdiff : (a1_0 * y1_0 ^ 2 + C_I * y1_0 - c_w / mu) - (a1_0 * 1 ^ 2 + C_I * 1 - c_w / mu) =
        (y1_0 - 1) * (a1_0 * (y1_0 + 1) + C_I) := by ring
    have hpos : 0 < (y1_0 - 1) * (a1_0 * (y1_0 + 1) + C_I) :=
      mul_pos (sub_pos.mpr h1_lt) (by nlinarith only [ha1_pos, h1_lt, hCI_pos])
    linarith only [hy1_props.2, hf1_nn, hdiff, hpos]
  have hn_at_R : naorThreshold mu R c_w = x - 1 := by
    have hmul : R * mu = ((x - 1 : ℕ) + 1 : ℕ) * c_w := by
      have : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      rw [this]; dsimp only [R]; field_simp [hmu.ne']
    exact (naorThreshold_eq_iff hcw (by omega : 1 ≤ x - 1)).2 ⟨by
      have : ((x - 1 : ℕ) : ℝ) < ((x - 1 : ℕ) + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
      nlinarith, le_of_eq hmul⟩
  have hy0_lt_y1 : noBalkQuadY lam mu R c_w C_I < y1_0 := by
    set y0 := noBalkQuadY lam mu R c_w C_I
    obtain ⟨_, _, hy0_pos, hy0_root, _⟩ := noBalkQuadY_props hp
    set a0 := noBalkQuadCoeffA lam mu R c_w C_I
    set b0 := noBalkQuadCoeffB mu R c_w C_I
    have ha0_eq : a0 = C_I * ((r ^ (x - 1))⁻¹ - 1) / (1 - r) := by
      dsimp only [a0]; rw [noBalkQuadCoeffA_def, hn_at_R]
    have hb0_eq : b0 = C_I + c_w / mu := by
      dsimp only [b0]; rw [noBalkQuadCoeffB_def, hn_at_R]
      have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ x)]; norm_num
      rw [hcast]; dsimp only [R]; field_simp [hmu.ne']; ring
    set yhat0 := (r ^ x / C_I) * (c_w / mu)
    have hyhat0_pos : 0 < yhat0 := mul_pos (div_pos hrx_pos hCI_pos) (div_pos hcw hmu)
    have hno1_val : costNoInspect1 lam mu R c_w = r ^ x * c_w / (mu - lam) := by
      rw [costNoInspect1_def, hn_at_R]
      have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ x)]; norm_num
      rw [hcast]
      have hdiff : c_w * ((x : ℝ) - 1) / mu + c_w / (mu - lam) - R =
          (lam / mu) * c_w / (mu - lam) := by
        dsimp only [R]; field_simp [hmu.ne', hml.ne']; ring
      rw [hdiff]
      have hpow : r ^ (x - 1) * (lam / mu) = r ^ x := by
        rw [← trafficIntensity_apply lam mu]
        change r ^ (x - 1) * r = r ^ x
        rw [← pow_succ, hx1]
      calc r ^ (x - 1) * (lam / mu * c_w / (mu - lam))
          = (r ^ (x - 1) * (lam / mu)) * c_w / (mu - lam) := by ring
        _ = r ^ x * c_w / (mu - lam) := by rw [hpow]
    have hf_yhat0_pos : 0 < a0 * yhat0 ^ 2 + b0 * yhat0 - c_w / mu := by
      have hfactor : a0 * yhat0 ^ 2 + b0 * yhat0 - c_w / mu =
          c_w * (1 - r ^ x) / mu * (c_w * r ^ x / (C_I * (mu - lam)) - 1) := by
        dsimp only [yhat0]
        rw [ha0_eq, hb0_eq]
        have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
        have hpow_x : r ^ x = r ^ (x - 1) * r := by rw [← pow_succ, hx1]
        have hrx1_ne : r ^ (x - 1) ≠ 0 := (pow_pos hr_pos _).ne'
        have hr_def : r = lam / mu := trafficIntensity_apply lam mu
        rw [hpow_x]
        field_simp [hCI_pos.ne', hmu.ne', hml.ne', h1r, hrx1_ne]
        rw [hr_def]
        field_simp [hmu.ne', hml.ne', hlam.ne']
        ring
      rw [hfactor]
      refine mul_pos (div_pos (mul_pos hcw (sub_pos.mpr hrx_lt1)) hmu) ?_
      rw [sub_pos, lt_div_iff₀ (mul_pos hCI_pos hml)]
      have hmul_b : C_I * (mu - lam) < r ^ x * c_w := (lt_div_iff₀ hml).1 (hno1_val ▸ hCI_hi)
      linarith only [hmul_b]
    have hy0_lt_yhat0 : y0 < yhat0 := by
      by_contra hle
      have hyhat_le := not_lt.mp hle
      have ha0_pos : 0 < a0 := (noBalkQuadY_props hp).2.1 hCI_pos
      have hb0_pos : 0 < b0 := (noBalkQuadY_props hp).1
      have hdiff : (a0 * y0 ^ 2 + b0 * y0 - c_w / mu) -
          (a0 * yhat0 ^ 2 + b0 * yhat0 - c_w / mu) =
          (y0 - yhat0) * (a0 * (y0 + yhat0) + b0) := by ring
      have hsum_pos : 0 < a0 * (y0 + yhat0) + b0 :=
        by nlinarith only [ha0_pos, hb0_pos, hy0_pos, hyhat0_pos]
      have hnn : 0 ≤ (y0 - yhat0) * (a0 * (y0 + yhat0) + b0) :=
        mul_nonneg (sub_nonneg.mpr hyhat_le) hsum_pos.le
      linarith only [hy0_root, hf_yhat0_pos, hdiff, hnn]
    have hdiff_y0 :
        (a1_0 * y0 ^ 2 + C_I * y0 - c_w / mu) - (a0 * y0 ^ 2 + b0 * y0 - c_w / mu) =
          y0 * C_I * (r ^ x)⁻¹ * (y0 - yhat0) := by
      dsimp only [a1_0, yhat0]; rw [ha0_eq, hb0_eq]
      have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
      have hpow_x : r ^ x = r ^ (x - 1) * r := by rw [← pow_succ, hx1]
      have hrx1_ne : r ^ (x - 1) ≠ 0 := (pow_pos hr_pos _).ne'
      rw [hpow_x]
      field_simp [h1r, hrx1_ne, hr_pos.ne', hCI_pos.ne', hmu.ne']
      ring
    have hneg_at_y0 : a1_0 * y0 ^ 2 + C_I * y0 - c_w / mu < 0 := by
      have hneg_rhs : y0 * C_I * (r ^ x)⁻¹ * (y0 - yhat0) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos hy0_pos hCI_pos) (inv_pos.mpr hrx_pos))
          (sub_neg.mpr hy0_lt_yhat0)
      linarith only [hy0_root, hdiff_y0, hneg_rhs]
    by_contra hle
    have hy1_le := not_lt.mp hle
    have hdiff : (a1_0 * y0 ^ 2 + C_I * y0 - c_w / mu) -
        (a1_0 * y1_0 ^ 2 + C_I * y1_0 - c_w / mu) =
        (y0 - y1_0) * (a1_0 * (y0 + y1_0) + C_I) := by ring
    have hnn : 0 ≤ (y0 - y1_0) * (a1_0 * (y0 + y1_0) + C_I) :=
      mul_nonneg (sub_nonneg.mpr hy1_le)
        (by nlinarith only [ha1_pos, hCI_pos, hy0_pos, hy1_props.1])
    linarith only [hneg_at_y0, hy1_props.2, hdiff, hnn]
  set pJ1_0 := (1 - y1_0) / r
  have hpJ1_0_nn : 0 ≤ pJ1_0 := div_nonneg (sub_nonneg.mpr hy1_le1) hr_pos.le
  have hpJ1_0_lt_q2 : pJ1_0 < q.2 := by
    rw [hq2_eq_nb, noBalkEquilJoinProb_def]
    exact div_lt_div_of_pos_right (by linarith only [hy0_lt_y1]) hr_pos
  have hpJ1_0_lt1 : pJ1_0 < 1 := lt_trans hpJ1_0_lt_q2 hPJ_lt
  let pJ1_fn : ℝ → ℝ := fun ε ↦ (1 - posQuadRoot a1_0 (C_I + ε) (-c_w / mu)) / r
  have hpJ1_fn_at_0 : pJ1_fn 0 = pJ1_0 := by
    dsimp only [pJ1_fn, pJ1_0, y1_0]; rw [add_zero]
  have hpJ1_cont : ContinuousAt pJ1_fn 0 := by
    have hpJ1_eq : pJ1_fn = fun ε ↦
        (1 - (-(C_I + ε) + Real.sqrt ((C_I + ε) ^ 2 - 4 * a1_0 * (-c_w / mu))) /
          (2 * a1_0)) / r := by
      ext ε; dsimp only [pJ1_fn]; rw [posQuadRoot_def]
    rw [hpJ1_eq]
    have hrad0 : (C_I + 0) ^ 2 - 4 * a1_0 * (-c_w / mu) ≠ 0 := by
      nlinarith only [hCI_pos, ha1_pos, hc_neg]
    fun_prop (disch := first | exact hrad0 | exact (by linarith only [ha1_pos] : 2 * a1_0 ≠ 0) |
      exact hr_pos.ne')
  obtain ⟨δ_p, hδp_pos, hball_p⟩ := Metric.continuousAt_iff.1 hpJ1_cont (q.2 - pJ1_0)
    (sub_pos.mpr hpJ1_0_lt_q2)
  set δ_pj := min δ_no δ_p
  have hδpj_pos : 0 < δ_pj := lt_min hδ_no hδp_pos
  have hδpj_cw : δ_pj ≤ c_w / mu := le_trans (min_le_left _ _) hδ_cw
  have h_eps_props : ∀ ε : ℝ, 0 < ε → ε < δ_pj →
      naorThreshold mu (R + ε) c_w = x ∧
        costAllInspect12 lam mu (R + ε) c_w < C_I ∧
        C_I < costNoInspect lam mu (R + ε) c_w ∧
        C_I < costNoInspect1 lam mu (R + ε) c_w ∧
        noBalkEquilJoinProb lam mu (R + ε) c_w C_I = pJ1_fn ε ∧
        0 < noBalkEquilJoinProb lam mu (R + ε) c_w C_I ∧
        noBalkEquilJoinProb lam mu (R + ε) c_w C_I < q.2 := by
    intro ε hε0 hε_lt
    have hε_no : ε < δ_no := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_p : ε < δ_p := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hε_cw : ε < c_w / mu := lt_of_lt_of_le hε_lt hδpj_cw
    have hn' : naorThreshold mu (R + ε) c_w = x := by
      refine (naorThreshold_eq_iff hcw (by omega : 1 ≤ x)).2 ⟨?_, ?_⟩
      · dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']; nlinarith only [hε0, hmu]
      · push_cast; dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']
        linarith only [(lt_div_iff₀ hmu).1 hε_cw]
    have hall12 : costAllInspect12 lam mu (R + ε) c_w < C_I := by
      rw [costAllInspect12_def, hn']
      have hsaw : (1 - r) * r ^ x / (1 - r ^ (x + 1)) * (c_w * (x : ℝ) / mu + c_w / mu - R) =
          sawtoothHeight lam mu c_w x := by
        have hsub : c_w * (x : ℝ) / mu + c_w / mu - R = c_w / mu := by dsimp only [R]; ring
        rw [sawtoothHeight_def, show trafficIntensity lam mu = r from rfl, hsub]
        field_simp [hmu.ne', h1rx1]
      have hcoef : 0 < (1 - r) * r ^ x / (1 - r ^ (x + 1)) :=
        div_pos (mul_pos (sub_pos.mpr hr1) hrx_pos) (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1
          (Nat.succ_ne_zero x)))
      have hlt :
          (1 - r) * r ^ x / (1 - r ^ (x + 1)) * (c_w * (x : ℝ) / mu + c_w / mu - (R + ε)) <
            (1 - r) * r ^ x / (1 - r ^ (x + 1)) * (c_w * (x : ℝ) / mu + c_w / mu - R) :=
        mul_lt_mul_of_pos_left (by linarith only [hε0]) hcoef
      change (1 - r) * r ^ x / (1 - r ^ (x + 1)) * (c_w * (x : ℝ) / mu + c_w / mu - (R + ε)) < C_I
      linarith only [hlt, hsaw, hsw_le]
    obtain ⟨hno, hno1⟩ := hno_lt ε hε0 hε_no
    have hb' : IsValidBaseParams lam mu (R + ε) c_w :=
      isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by nlinarith only [hRmu, hε0, hmu]⟩
    have hp' : IsValidParams lam mu (R + ε) c_w C_I := isValidParams_iff.mpr ⟨hb', hCI_pos.le⟩
    have hp_eq : noBalkEquilJoinProb lam mu (R + ε) c_w C_I = pJ1_fn ε := by
      obtain ⟨_, _, hy'_pos, hy'_root, _⟩ := noBalkQuadY_props hp'
      have ha'_eq : noBalkQuadCoeffA lam mu (R + ε) c_w C_I = a1_0 := by
        rw [noBalkQuadCoeffA_def, hn']
      have hb'_eq : noBalkQuadCoeffB mu (R + ε) c_w C_I = C_I + ε := by
        rw [noBalkQuadCoeffB_def, hn']; dsimp only [R]; ring
      rw [ha'_eq, hb'_eq] at hy'_root
      obtain ⟨_, _, hy'_uniq, _, _⟩ :=
        lemma11_gen_quad ha1_pos (b := C_I + ε) (by linarith only [hCI_pos, hε0]) hc_neg le_rfl
          zero_le_one (by norm_num : (0 : ℝ) < 0 + 1)
      have hy'_eq := hy'_uniq (noBalkQuadY lam mu (R + ε) c_w C_I) hy'_pos
        (by rw [neg_div]; linarith only [hy'_root])
      rw [noBalkEquilJoinProb_def, hy'_eq, ← show r = trafficIntensity lam mu from rfl]
    have hnear := hball_p (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_p)
    rw [Real.dist_eq, hpJ1_fn_at_0, abs_lt] at hnear
    exact ⟨hn', hall12, hno, hno1, hp_eq, (noBalkEquilJoinProb_bounds hp').2.2.1 hall12,
      by linarith only [hp_eq, hnear.2]⟩
  set R_mid := R + c_w / (2 * mu)
  have hb_mid : IsValidBaseParams lam mu R_mid c_w :=
    isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by
      have hRmid_mul : R_mid * mu = R * mu + c_w / 2 := by
        dsimp only [R_mid]; field_simp [hmu.ne']
      linarith only [hRmu, hcw, hRmid_mul]⟩
  have hn_mid : naorThreshold mu R_mid c_w = x := by
    refine (naorThreshold_eq_iff hcw (by omega : 1 ≤ x)).2 ⟨?_, ?_⟩
    · dsimp only [R_mid, R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']
      have hhalf : 0 < c_w / (2 * mu) * mu := mul_pos (div_pos hcw (by linarith only [hmu])) hmu
      linarith only [hhalf]
    · push_cast; dsimp only [R_mid, R]
      have : (R + c_w / (2 * mu)) * mu = (x : ℝ) * c_w + c_w / 2 := by
        dsimp only [R]; field_simp [hmu.ne']
      linarith only [this, hcw]
  let uJ_x : ℝ → ℝ → ℝ := fun pI pJ ↦ utilityJoin lam mu R_mid c_w pI pJ - c_w / (2 * mu)
  let uI_x : ℝ → ℝ → ℝ := fun pI pJ ↦
    utilityInspect lam mu R_mid c_w C_I pI pJ -
      (c_w / (2 * mu)) * probQueueLt lam mu R_mid c_w pI pJ x
  have huJ_eq : ∀ {ε pI pJ : ℝ}, 0 < ε → ε < c_w / mu →
      utilityJoin lam mu (R + ε) c_w pI pJ = uJ_x pI pJ + ε := by
    intro ε pI pJ hε0 hε_cw
    have hn' : naorThreshold mu (R + ε) c_w = x := by
      refine (naorThreshold_eq_iff hcw (by omega : 1 ≤ x)).2 ⟨?_, ?_⟩
      · dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']; nlinarith only [hε0, hmu]
      · push_cast; dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']
        linarith only [(lt_div_iff₀ hmu).1 hε_cw]
    dsimp only [uJ_x]
    rw [utilityJoin_def, utilityJoin_def, expectedQueue_def, expectedQueue_def]
    simp only [steadyStateProb_def, steadyStateProb0_def, hn', hn_mid]
    dsimp only [R_mid]; ring
  have huI_eq : ∀ {ε pI pJ : ℝ}, 0 < ε → ε < c_w / mu →
      utilityInspect lam mu (R + ε) c_w C_I pI pJ =
        uI_x pI pJ + ε * probQueueLt lam mu R_mid c_w pI pJ x := by
    intro ε pI pJ hε0 hε_cw
    have hn' : naorThreshold mu (R + ε) c_w = x := by
      refine (naorThreshold_eq_iff hcw (by omega : 1 ≤ x)).2 ⟨?_, ?_⟩
      · dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']; nlinarith only [hε0, hmu]
      · push_cast; dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hmu.ne']
        linarith only [(lt_div_iff₀ hmu).1 hε_cw]
    dsimp only [uI_x]
    rw [utilityInspect_def, utilityInspect_def]
    simp only [condExpectedQueueLt_def, probQueueLt_def, steadyStateProb_def, steadyStateProb0_def,
      hn', hn_mid]
    dsimp only [R_mid]; ring
  have hu_diff_zero : uJ_x (1 - pJ1_0) pJ1_0 = uI_x (1 - pJ1_0) pJ1_0 := by
    have hs_pJ : IsValidStrategy (1 - pJ1_0) pJ1_0 :=
      isValidStrategy_iff.mpr ⟨by linarith only [hpJ1_0_lt1], hpJ1_0_nn, by linarith only⟩
    have hsum_pg := probQueueLt_add_probQueueGe hb_mid hs_pJ
    dsimp only at hsum_pg; rw [hn_mid] at hsum_pg
    have hdiff_raw :
        uJ_x (1 - pJ1_0) pJ1_0 - uI_x (1 - pJ1_0) pJ1_0 =
          utilityDiff lam mu R_mid c_w C_I (1 - pJ1_0) pJ1_0 -
            (c_w / (2 * mu)) * probQueueGe lam mu R_mid c_w (1 - pJ1_0) pJ1_0 x := by
      dsimp only [uJ_x, uI_x]
      rw [utilityDiff_def]
      linear_combination (c_w / (2 * mu)) * hsum_pg
    have hq := utilityDiff_noBalk_eq_quad (C_I := C_I) hb_mid hpJ1_0_nn hpJ1_0_lt1.le
    have hpg := probQueueGe_threshold_eq hb_mid hs_pJ
    have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
    dsimp only at hq hpg
    simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hr_eq, sub_add_cancel,
      one_mul, hn_mid] at hq hpg
    simp only [show trafficIntensity lam mu = r from rfl] at hq
    have hy_eq : 1 - pJ1_0 * r = y1_0 := by
      dsimp only [pJ1_0]; field_simp [hr_pos.ne']; ring
    have hy_prod : pJ1_0 * r = 1 - y1_0 := by linarith only [hy_eq]
    have ha_eq : noBalkQuadCoeffA lam mu R_mid c_w C_I = a1_0 := by
      rw [noBalkQuadCoeffA_def, hn_mid]
    have hb_eq : noBalkQuadCoeffB mu R_mid c_w C_I = C_I + c_w / (2 * mu) := by
      rw [noBalkQuadCoeffB_def, hn_mid]; dsimp only [R_mid, R]; ring
    rw [← sub_eq_zero, hdiff_raw, hq, hpg, hy_eq, hy_prod, ha_eq, hb_eq]
    have hden_ne : (y1_0 * (y1_0 + (1 - r - y1_0) * r ^ x)) ≠ 0 := by
      have hden_pos := denom_pos hb_mid hs_pJ
      dsimp only at hden_pos
      simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hr_eq, sub_add_cancel,
        one_mul, hn_mid] at hden_pos
      have h1 : 1 - pJ1_0 * r - (r - pJ1_0 * r) * r ^ x = y1_0 + (1 - r - y1_0) * r ^ x := by
        rw [hy_eq, hy_prod]; ring
      rw [h1] at hden_pos
      exact mul_ne_zero hy1_props.1.ne' hden_pos.ne'
    have halg :
        r ^ x * (1 - r) / (y1_0 * (y1_0 + (1 - r - y1_0) * r ^ x)) *
            (a1_0 * y1_0 ^ 2 + (C_I + c_w / (2 * mu)) * y1_0 - c_w / mu) -
          c_w / (2 * mu) *
            ((1 - r) * r ^ x / (y1_0 - (r - (1 - y1_0)) * r ^ x)) =
          r ^ x * (1 - r) / (y1_0 * (y1_0 + (1 - r - y1_0) * r ^ x)) *
            (a1_0 * y1_0 ^ 2 + C_I * y1_0 - c_w / mu) := by
      have h1 : y1_0 - (r - (1 - y1_0)) * r ^ x = y1_0 + (1 - r - y1_0) * r ^ x := by ring
      rw [h1]
      have hy1_ne : y1_0 ≠ 0 := hy1_props.1.ne'
      have hd2_ne : y1_0 + (1 - r - y1_0) * r ^ x ≠ 0 := right_ne_zero_of_mul hden_ne
      field_simp [hy1_ne, hd2_ne]
      ring
    rw [halg, hy1_props.2, mul_zero]
  by_cases huI_pos : 0 < uI_x (1 - pJ1_0) pJ1_0
  · let ui_fn : ℝ → ℝ := fun ε ↦
      let pJ := pJ1_fn ε
      let rU := pJ * r
      let d := 1 - rU - (r - rU) * r ^ x
      (1 - rU) / d * (R * (1 - r ^ x) -
        c_w * (1 + (x : ℝ) * r ^ (x + 1) - ((x : ℝ) + 1) * r ^ x) / (mu * (1 - r))) - C_I +
        ε * ((1 - rU) * (1 - r ^ x) / d)
    have hui_eq_at : ∀ P_J ε : ℝ, 0 ≤ P_J → P_J ≤ 1 →
        uI_x (1 - P_J) P_J + ε * probQueueLt lam mu R_mid c_w (1 - P_J) P_J x =
          (1 - P_J * r) / (1 - P_J * r - (r - P_J * r) * r ^ x) * (R * (1 - r ^ x) -
            c_w * (1 + (x : ℝ) * r ^ (x + 1) - ((x : ℝ) + 1) * r ^ x) / (mu * (1 - r))) - C_I +
            ε * ((1 - P_J * r) * (1 - r ^ x) / (1 - P_J * r - (r - P_J * r) * r ^ x)) := by
      intro P_J ε hP0 hP1
      have hs_P : IsValidStrategy (1 - P_J) P_J :=
        isValidStrategy_iff.mpr ⟨by linarith only [hP1], hP0, by linarith only⟩
      have hUI_m := utilityInspect_eq (C_I := C_I) hb_mid hs_P
      have hplt_m := probQueueLt_threshold_eq hb_mid hs_P
      have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
      dsimp only at hUI_m hplt_m
      simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hr_eq, sub_add_cancel,
        one_mul, hn_mid] at hUI_m hplt_m
      dsimp only [uI_x]
      rw [hUI_m, hplt_m]
      dsimp only [R_mid]
      ring
    have hui_0 : ui_fn 0 = uI_x (1 - pJ1_0) pJ1_0 := by
      have h := hui_eq_at pJ1_0 0 hpJ1_0_nn hpJ1_0_lt1.le
      simp only [zero_mul, add_zero] at h
      dsimp only [ui_fn]
      rw [hpJ1_fn_at_0]
      simp only [zero_mul, add_zero]
      exact h.symm
    have hden0_ne : 1 - pJ1_0 * r - (r - pJ1_0 * r) * r ^ x ≠ 0 := by
      have hs_pJ : IsValidStrategy (1 - pJ1_0) pJ1_0 :=
        isValidStrategy_iff.mpr ⟨by linarith only [hpJ1_0_lt1], hpJ1_0_nn, by linarith only⟩
      have hd := (denom_pos hb_mid hs_pJ).ne'
      have hr_eq : lam / mu = r := (trafficIntensity_apply lam mu).symm
      simpa only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply, hr_eq, sub_add_cancel,
        one_mul, hn_mid] using hd
    have hui_cont : ContinuousAt ui_fn 0 := by
      have hui_eq_rw : ui_fn = fun ε ↦
          let pJ := (1 - (-(C_I + ε) + Real.sqrt ((C_I + ε) ^ 2 - 4 * a1_0 * (-c_w / mu))) /
            (2 * a1_0)) / r
          let rU := pJ * r
          let d := 1 - rU - (r - rU) * r ^ x
          (1 - rU) / d * (R * (1 - r ^ x) -
            c_w * (1 + (x : ℝ) * r ^ (x + 1) - ((x : ℝ) + 1) * r ^ x) / (mu * (1 - r))) -
            C_I + ε * ((1 - rU) * (1 - r ^ x) / d) := by
        ext ε; dsimp only [ui_fn, pJ1_fn]; rw [posQuadRoot_def]
      rw [hui_eq_rw]
      have hm1r : mu * (1 - r) ≠ 0 := mul_ne_zero hmu.ne' h1r
      have hrad0 : (C_I + 0) ^ 2 - 4 * a1_0 * (-c_w / mu) ≠ 0 := by
        nlinarith only [hCI_pos, ha1_pos, hc_neg]
      have hden_at0 : 1 - (1 - (-(C_I + 0) + Real.sqrt ((C_I + 0) ^ 2 - 4 * a1_0 * (-c_w / mu))) /
            (2 * a1_0)) / r * r -
          (r - (1 - (-(C_I + 0) + Real.sqrt ((C_I + 0) ^ 2 - 4 * a1_0 * (-c_w / mu))) /
            (2 * a1_0)) / r * r) * r ^ x ≠ 0 := by
        rwa [← posQuadRoot_def, show (1 - posQuadRoot a1_0 (C_I + 0) (-c_w / mu)) / r = pJ1_0 from
          by rw [add_zero]]
      fun_prop (disch := first | exact hden_at0 | exact hm1r | exact hrad0 |
        exact (by linarith only [ha1_pos] : 2 * a1_0 ≠ 0) | exact hr_pos.ne')
    obtain ⟨δ_ui, hδui_pos, hball_ui⟩ := Metric.continuousAt_iff.1 hui_cont
      (uI_x (1 - pJ1_0) pJ1_0) huI_pos
    refine ⟨min δ_pj δ_ui, lt_min hδpj_pos hδui_pos, fun ε hε0 hε_lt ↦ ?_⟩
    dsimp only
    have hε_pj : ε < δ_pj := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_ui : ε < δ_ui := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hε_cw : ε < c_w / mu := lt_of_lt_of_le hε_pj hδpj_cw
    obtain ⟨hn', hall12, _, hno1, hp_eq, hPJ_pos, hPJ_lt_q2⟩ := h_eps_props ε hε0 hε_pj
    have hnear := hball_ui (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_ui)
    rw [Real.dist_eq, hui_0, abs_lt] at hnear
    have hui_ε_pos : 0 < ui_fn ε := by linarith only [hnear.1]
    have hpJ_lt1 : noBalkEquilJoinProb lam mu (R + ε) c_w C_I < 1 :=
      lt_trans hPJ_lt_q2 hPJ_lt
    have hUI_ε_eq :
        utilityInspect lam mu (R + ε) c_w C_I
          (1 - noBalkEquilJoinProb lam mu (R + ε) c_w C_I)
          (noBalkEquilJoinProb lam mu (R + ε) c_w C_I) = ui_fn ε := by
      rw [huI_eq hε0 hε_cw, hp_eq]
      exact hui_eq_at (pJ1_fn ε) ε (hp_eq ▸ hPJ_pos.le) (hp_eq ▸ hpJ_lt1.le)
    have hb' : IsValidBaseParams lam mu (R + ε) c_w :=
      isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by nlinarith only [hRmu, hε0, hmu]⟩
    have hp' : IsValidParams lam mu (R + ε) c_w C_I := isValidParams_iff.mpr ⟨hb', hCI_pos.le⟩
    obtain ⟨_, _, heq'⟩ := noBalk_interior_isNashEquilibrium hp' hall12 hno1
      (by rw [hUI_ε_eq]; exact hui_ε_pos.le)
    have hq'_eq := equilStrategy_eq_of_isNashEquilibrium hp' heq'
    rw [hq'_eq]
    exact hPJ_lt_q2
  · have huI_le : uI_x (1 - pJ1_0) pJ1_0 ≤ 0 := not_lt.mp huI_pos
    have huJ_pJ1 : uJ_x (1 - pJ1_0) pJ1_0 ≤ 0 := by linarith only [hu_diff_zero, huI_le]
    exact lemma13_ui_nonpos_branch hx hp hsum1 hq1_pos hq2_pos hPJ_lt hUI_q_nn hUD_q0 hCI_pos
      hpJ1_0_nn hpJ1_0_lt_q2 hpJ1_0_lt1 hδpj_pos hδpj_cw
      (fun ε hε0 hε_lt ↦
        ⟨(h_eps_props ε hε0 hε_lt).2.2.1, (h_eps_props ε hε0 hε_lt).2.2.2.2.2.2⟩)
      hb_mid hn_mid huJ_eq huJ_pJ1

/-- Lemma 13 (`prop:equil_prob_cross_threshold`, Appendix C.3): when the equilibrium at
`R = x c_w / μ` (`x ≥ 2`) satisfies `P_B = 0` and `P_I, P_J < 1`, there exists `ε_x > 0` such that
for all `ε ∈ (0, ε_x)`, increasing `R` from `x c_w / μ` to `x c_w / μ + ε` strictly decreases the
equilibrium blind-joining probability `P_J^*`. This holds unconditionally across all transitions
at `R + ε` (Cyan, Blue, and Brown). -/
theorem lemma13_equil_prob_cross_threshold {lam mu c_w C_I : ℝ} {x : ℕ}
    (hx : 2 ≤ x)
    (hp : IsValidParams lam mu ((x : ℝ) * c_w / mu) c_w C_I)
    (hB0 : balkProb (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).1
      (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).2 = 0)
    (hPI_lt : (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).1 < 1)
    (hPJ_lt : (equilStrategy lam mu ((x : ℝ) * c_w / mu) c_w C_I).2 < 1) :
    ∃ ε_x : ℝ, 0 < ε_x ∧ ∀ ε : ℝ, 0 < ε → ε < ε_x →
      let R := (x : ℝ) * c_w / mu
      (equilStrategy lam mu (R + ε) c_w C_I).2 < (equilStrategy lam mu R c_w C_I).2 := by
  have hb := hp.toBase
  obtain ⟨hlam, hlmu, hcw, hmu, hR_gt, _, _⟩ := baseParams_props hb
  set R := (x : ℝ) * c_w / mu
  set q := equilStrategy lam mu R c_w C_I
  have heq := equilStrategy_spec hp
  have hs := isValidStrategy_iff.mp ((isNashEquilibrium_def lam mu R c_w C_I q.1 q.2).mp heq).1
  have hsum1 : q.1 + q.2 = 1 := by rw [balkProb_apply] at hB0; linarith only [hB0]
  have hq1_pos : 0 < q.1 := by linarith only [hsum1, hPJ_lt]
  have hq2_pos : 0 < q.2 := by linarith only [hsum1, hPI_lt]
  have hnot3 : ¬ R ≤ c_w * (2 / mu - 1 / (mu + lam)) := by
    have h2le : 2 * c_w / mu ≤ R := by
      dsimp only [R]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hcw.le) hmu.le
    have hlt_b := (scenario_thresholds_lt hb).2.1
    linarith only [h2le, hlt_b]
  have hCI_gt_all : costAllInspect lam mu R c_w < C_I := by
    by_contra hle
    have hq_eq := nashEquilibrium_unique hb heq
      ((proposition8_all_inspect_equilibrium hp).1.1 (not_lt.mp hle))
    linarith only [hPI_lt, hq_eq.1]
  have hCI_lo : costAllInspect12 lam mu R c_w < C_I := by
    rwa [costAllInspect_def, ite_eq_right hnot3] at hCI_gt_all
  have hCI_lt_no : C_I < costNoInspect lam mu R c_w := by
    by_contra hle
    have hq1_0 := (proposition7_no_inspect_equilibrium hp).2.2 (not_lt.mp hle) q.1 q.2 heq
    linarith only [hq1_pos, hq1_0]
  have hCI_hi : C_I < costNoInspect1 lam mu R c_w :=
    lt_of_lt_of_le hCI_lt_no (costNoInspect_le_costNoInspect1 hb)
  have hcont_no : ContinuousAt (fun r ↦ costNoInspect lam mu r c_w) R :=
    (costNoInspect_continuousOn_and_differentiable hlam hlmu hcw).1.continuousAt
      (Ioi_mem_nhds hR_gt)
  have hcont_no1 : ContinuousAt (fun r ↦ costNoInspect1 lam mu r c_w) R :=
    (costNoInspect1_continuousOn hlam hlmu hcw).continuousAt (Ioi_mem_nhds hR_gt)
  obtain ⟨δ1, hδ1_pos, hball1⟩ := Metric.continuousAt_iff.1 hcont_no
    (costNoInspect lam mu R c_w - C_I) (sub_pos.mpr hCI_lt_no)
  obtain ⟨δ2, hδ2_pos, hball2⟩ := Metric.continuousAt_iff.1 hcont_no1
    (costNoInspect1 lam mu R c_w - C_I) (sub_pos.mpr hCI_hi)
  set δ_no := min (min δ1 δ2) (c_w / mu)
  have hδno_pos : 0 < δ_no := lt_min (lt_min hδ1_pos hδ2_pos) (div_pos hcw hmu)
  have hδno_cw : δ_no ≤ c_w / mu := min_le_right _ _
  have hno_lt : ∀ ε : ℝ, 0 < ε → ε < δ_no →
      C_I < costNoInspect lam mu (R + ε) c_w ∧ C_I < costNoInspect1 lam mu (R + ε) c_w := by
    intro ε hε0 hε_lt
    have h1 := hball1 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
      exact lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
    have h2 := hball2 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
      exact lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at h1 h2
    exact ⟨by linarith only [h1.1], by linarith only [h2.1]⟩
  by_cases hsw : C_I < sawtoothHeight lam mu c_w x
  · have htend := (costAllInspect12_sawtooth_and_discontinuous hlam hlmu hcw).1 x hx
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ_sw, hδsw_pos, hball_sw⟩ := htend (sawtoothHeight lam mu c_w x - C_I) (sub_pos.mpr hsw)
    refine ⟨min δ_no δ_sw, lt_min hδno_pos hδsw_pos, fun ε hε0 hε_lt ↦ ?_⟩
    dsimp only
    have hball := hball_sw (Set.mem_Ioi.mpr hε0) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_lt_of_le hε_lt (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hball
    have hCI_le_12 : C_I ≤ costAllInspect12 lam mu (R + ε) c_w := by linarith only [hball.1]
    have hnot3' : ¬ R + ε ≤ c_w * (2 / mu - 1 / (mu + lam)) := fun hle ↦
      hnot3 (le_trans (le_add_of_nonneg_right hε0.le) hle)
    have hCI_le_all : C_I ≤ costAllInspect lam mu (R + ε) c_w := by
      rwa [costAllInspect_def, ite_eq_right hnot3']
    have hb' : IsValidBaseParams lam mu (R + ε) c_w :=
      isValidBaseParams_iff.mpr ⟨hlam, hlmu, hcw, by
        have hRmu : c_w < R * mu := (div_lt_iff₀ hmu).1 hR_gt
        nlinarith only [hRmu, hε0, hmu]⟩
    have hp' : IsValidParams lam mu (R + ε) c_w C_I :=
      isValidParams_iff.mpr ⟨hb', (isValidParams_iff.mp hp).2⟩
    have heq' := equilStrategy_spec hp'
    have hq' := (proposition8_all_inspect_equilibrium hp').2 hCI_le_all
      (equilStrategy lam mu (R + ε) c_w C_I).1 (equilStrategy lam mu (R + ε) c_w C_I).2 heq'
    rw [hq'.2]
    exact hq2_pos
  · exact lemma13_sawtooth_ge_case hx hp hCI_lo hCI_hi hδno_pos hδno_cw hno_lt hB0 hPI_lt hPJ_lt
      (not_lt.mp hsw)

end

end Papers.arxiv_2503_13232

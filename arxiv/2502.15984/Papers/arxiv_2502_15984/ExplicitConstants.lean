module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15984.HausdorffDiscrepancy

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit Uniform and Asymptotic Lower-Bound Constants

Formalizes Section 5 and the asymptotic constant derivation of Section 6
of Dmitriy Bilyk and Johann S. Brauchart, *On the lower bounds for the spherical cap discrepancy*
(`arXiv:2502.15984`):
1. **Diagonal-only pre-asymptotic bounds** (`\label{eq:pre.bound.asymp.const}` and Section 6
   analogue): retaining both even and odd terms $m \ge 2M$ via $(1 + \langle \mathbf{x}_j,
   \mathbf{x}_k \rangle) \ge 0$ and $a_{2r}(\alpha) - a_{2r+1}(\alpha) > 0$.
2. **Uniform lower bound**: for every $d \ge 2$, every $N \ge 2$,
   and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
   $$D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)
     \ge c_d^* \, N^{-\frac{1}{2} - \frac{1}{2d}},$$
   together with the $d = 2$ specialization `(uniformBoundConst 2)^2 = 1 / (6 * √(6π))`, the sharp
   repair `uniformBoundConst 2 = 1 / √(6 * √(6π))`, and the standard-Lean-axioms disproof of the
   omitted outer radical in Section 5.1 (`uniformBoundConst_two_ne`).
3. **Asymptotic lower bounds**: both the uniform $\varepsilon$-eventual
   real bounds and the complete-lattice `liminf` inequalities for $c_{\alpha, d}^{\mathrm{asymp}}$
   and $c_d^{***}$, surface-area representations via $\omega_d$, and exact closed forms for
   $c_2^{***}$, $c_4^{***}$, $c_8^{***}$, and $c_{24}^{***}$.

## Main declarations

* `Papers.arxiv_2502_15984.powerDistDiscrepancy_ge_pre_asymp`,
  `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_sq_ge_pre_asymp`.
* `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_ge_uniformBoundConst`,
  `Papers.arxiv_2502_15984.uniformBoundConst_two_sq`,
  `Papers.arxiv_2502_15984.uniformBoundConst_two`,
  `Papers.arxiv_2502_15984.uniformBoundConst_two_ne`.
* `Papers.arxiv_2502_15984.eventually_powerDistDiscrepancy_ge_asymp`,
  `Papers.arxiv_2502_15984.powerAsympConst_le_liminf`,
  `Papers.arxiv_2502_15984.eventually_sphericalCapDiscrepancy_ge_asympBoundConst`,
  `Papers.arxiv_2502_15984.asympBoundConst_le_liminf`.
* `Papers.arxiv_2502_15984.asympBoundConst_eq_roundSphereVolume`,
  `Papers.arxiv_2502_15984.asympBoundConst_two`,
  `Papers.arxiv_2502_15984.asympBoundConst_four`,
  `Papers.arxiv_2502_15984.asympBoundConst_eight`,
  `Papers.arxiv_2502_15984.asympBoundConst_twentyFour`,
  `Papers.arxiv_2502_15984.powerAsympConst_eq_roundSphereVolume`,
  `Papers.arxiv_2502_15984.powerAsympConst_two`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  `\label{sec:constants}`, `\label{eq:c.2.s.asymp}`.

## Formalization Notes

* Line 696 of `Lower_bound_spherical_discrepancy_d_sphere_03.tex` writes
  `c_2^* = \frac{1}{6\sqrt{6\pi}} = 0.1959291678902056\dots`, omitting the outer square root in the
  symbolic fraction while giving the numerical value of $\frac{1}{\sqrt{6\sqrt{6\pi}}}$. We prove
  `uniformBoundConst_two_ne`, `uniformBoundConst_two_sq`, and `uniformBoundConst_two`; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### Section 1: Diagonal-only pre-asymptotic bounds (even + odd tail rearrangement) -/

private lemma pochhammer_half_div_le_one (d q : ℕ) :
    pochhammer (1 / 2) q / pochhammer (((d : ℝ) + 1) / 2) q ≤ 1 := by
  rw [div_le_one (pochhammer_pos (by positivity) q)]
  induction q with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) d]) ih
      (pochhammer_pos (by norm_num) k).le (by positivity)

/-- Non-negativity of the $\alpha$-power distance discrepancy $S_\alpha(\mathbf{x}_1, \dots,
\mathbf{x}_N)$ for $d \ge 1$, $N \ge 1$, and $0 < \alpha < 2$. -/
theorem powerDistDiscrepancy_nonneg {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (x : Fin N → SpherePt d) :
    0 ≤ powerDistDiscrepancy α x := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  rw [powerDistDiscrepancy_eq_tsum hN hα0 hα2 x]
  refine mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (tsum_nonneg fun k ↦ ?_)
  refine mul_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le ?_
  have h := zonalMomentEnergy_sub_uniformSphere_nonneg hd (k + 1) (empiricalSphereMeasure x)
  rwa [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def] at h

/-- **Pre-asymptotic diagonal tail bound for $S_\alpha$** (Section 6, line 1376): for $d \ge 1$,
$N \ge 1$, $M \ge 1$, $0 < \alpha < 2$, and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in
\mathbb{S}^d$,
$$S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge 2^{\alpha/2} \left( \frac{1}{N} \sum_{k=0}^\infty \frac{-(-\alpha/2)_{2M+k}}{(2M+k)!}
    - \sum_{r=0}^\infty \frac{-(-\alpha/2)_{2(M+r)}}{(2(M+r))!} \,
      \frac{(1/2)_{M+r}}{((d+1)/2)_{M+r}} \right).$$ -/
theorem powerDistDiscrepancy_ge_pre_asymp {d N M : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hM : 1 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (x : Fin N → SpherePt d) :
    (2 : ℝ) ^ (α / 2) *
        ((1 / (N : ℝ)) * (∑' k : ℕ, binomCoeff α (2 * M + k)) -
          ∑' r : ℕ,
            binomCoeff α (2 * (M + r)) *
              (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) ≤
      powerDistDiscrepancy α x := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [powerDistDiscrepancy_eq_tsum hN hα0 hα2 x]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
  let E : ℕ → ℝ := fun m ↦
    (1 / (N : ℝ) ^ 2) *
      ∑ j : Fin N, ∑ l : Fin N,
        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
          (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
  let I : ℕ → ℝ := fun m ↦
    ∫ u : SpherePt d, ∫ v : SpherePt d,
      ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
        (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
      ∂uniformSphere d ∂uniformSphere d
  let f : ℕ → ℝ := fun k ↦ binomCoeff α (k + 1) * (E (k + 1) - I (k + 1))
  have hf_sum : Summable f := by
    refine (summable_binomCoeff_mul_zonalMoment_diff hd hα0 hα2
      (empiricalSphereMeasure x)).congr fun k ↦ ?_
    dsimp only [f, E, I]
    rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := by
    intro k
    refine mul_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le ?_
    have h := zonalMomentEnergy_sub_uniformSphere_nonneg hd (k + 1) (empiricalSphereMeasure x)
    rwa [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def] at h
  let g_shift : ℕ → ℕ := fun n ↦ 2 * M - 1 + n
  have hg_inj : Function.Injective g_shift := fun a b hab ↦ by dsimp only [g_shift] at hab; omega
  have htail_le : (∑' n : ℕ, f (g_shift n)) ≤ ∑' k : ℕ, f k :=
    tsum_comp_le_tsum_of_nonneg hf_sum hf_nn hg_inj
  let h : ℕ → ℝ := fun n ↦ f (g_shift n)
  have hh_sum : Summable h := hf_sum.comp_injective hg_inj
  have hh_even : Summable (fun r : ℕ ↦ h (2 * r)) :=
    hh_sum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hh_odd : Summable (fun r : ℕ ↦ h (2 * r + 1)) :=
    hh_sum.comp_injective fun a b hab ↦ by omega
  have heven_odd : (∑' n : ℕ, h n) = (∑' r : ℕ, h (2 * r)) + ∑' r : ℕ, h (2 * r + 1) :=
    (tsum_even_add_odd hh_even hh_odd).symm
  let b : ℕ → ℝ := fun n ↦ binomCoeff α (2 * M + n)
  have hb_sum : Summable b :=
    (summable_binomCoeff hα0 hα2).comp_injective (add_right_injective (2 * M))
  have hb_even : Summable (fun r : ℕ ↦ b (2 * r)) :=
    hb_sum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hb_odd : Summable (fun r : ℕ ↦ b (2 * r + 1)) :=
    hb_sum.comp_injective fun a b hab ↦ by omega
  have hb_split : (∑' n : ℕ, b n) = (∑' r : ℕ, (b (2 * r) + b (2 * r + 1))) := by
    rw [← tsum_even_add_odd hb_even hb_odd, Summable.tsum_add hb_even hb_odd]
  have hp_sum : Summable (fun r : ℕ ↦
      binomCoeff α (2 * (M + r)) *
        (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) := by
    refine Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le
        (div_nonneg (pochhammer_pos (by norm_num) _).le (pochhammer_pos (by positivity) _).le))
      (fun r ↦ ?_) hb_even
    dsimp only [b]
    rw [show 2 * (M + r) = 2 * M + 2 * r by omega]
    exact mul_le_of_le_one_right (binomCoeff_pos hα0 hα2 (by omega)).le
      (pochhammer_half_div_le_one d (M + r))
  have hpair_ge : ∀ r : ℕ,
      (1 / (N : ℝ)) * (b (2 * r) + b (2 * r + 1)) -
        binomCoeff α (2 * (M + r)) *
          (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)) ≤
      h (2 * r) + h (2 * r + 1) := by
    intro r
    have hidx_even : 2 * M - 1 + 2 * r + 1 = 2 * (M + r) := by omega
    have hidx_odd : 2 * M - 1 + (2 * r + 1) + 1 = 2 * (M + r) + 1 := by omega
    dsimp only [h, f, g_shift, b]
    rw [hidx_even, hidx_odd, show 2 * M + 2 * r = 2 * (M + r) by omega,
      show 2 * M + (2 * r + 1) = 2 * (M + r) + 1 by omega]
    have hI_even : I (2 * (M + r)) =
        pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r) :=
      double_integral_inner_pow_even hd (M + r)
    have hI_odd : I (2 * (M + r) + 1) = 0 :=
      double_integral_inner_pow_odd ⟨M + r, rfl⟩
    rw [hI_even, hI_odd, sub_zero]
    set a0 := binomCoeff α (2 * (M + r))
    set a1 := binomCoeff α (2 * (M + r) + 1)
    have ha1_pos : 0 < a1 := binomCoeff_pos hα0 hα2 (by omega)
    have ha_diff : 0 < a0 - a1 := sub_pos.mpr
      (binomCoeff_strictAntiOn hα0 hα2 (mem_Ici.mpr (by omega))
        (mem_Ici.mpr (by omega)) (by omega))
    have hsum_pt : (N : ℝ) * (a0 + a1) ≤
        ∑ j : Fin N, ∑ l : Fin N,
          (a0 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) +
            a1 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r) + 1)) := by
      have hrow : ∀ j : Fin N, a0 + a1 ≤
          ∑ l : Fin N,
            (a0 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) +
              a1 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r) + 1)) := by
        intro j
        calc a0 + a1
            = a0 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) +
                a1 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r) + 1) := by
              rw [inner_self_spherePt, one_pow, one_pow, mul_one, mul_one]
          _ ≤ ∑ l : Fin N,
                (a0 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                    (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) +
                  a1 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                    (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r) + 1)) := by
              refine Finset.single_le_sum
                (f := fun l : Fin N ↦
                  a0 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                      (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) +
                    a1 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                      (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r) + 1))
                (fun l _ ↦ ?_) (Finset.mem_univ j)
              set t := ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫
              have ht_ge : -1 ≤ t := (inner_mem_Icc_of_spherePt (x j) (x l)).1
              have ht_even : 0 ≤ t ^ (2 * (M + r)) := by
                rw [pow_mul]; exact pow_nonneg (sq_nonneg t) _
              have hrew : a0 * t ^ (2 * (M + r)) + a1 * t ^ (2 * (M + r) + 1) =
                  (a0 - a1) * t ^ (2 * (M + r)) + a1 * t ^ (2 * (M + r)) * (1 + t) := by
                rw [pow_succ]; ring
              rw [hrew]
              exact add_nonneg (mul_nonneg ha_diff.le ht_even)
                (mul_nonneg (mul_nonneg ha1_pos.le ht_even) (by linarith))
      calc (N : ℝ) * (a0 + a1) = ∑ _j : Fin N, (a0 + a1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hrow j
    have hE_comb : a0 * E (2 * (M + r)) + a1 * E (2 * (M + r) + 1) =
        (1 / (N : ℝ) ^ 2) *
          ∑ j : Fin N, ∑ l : Fin N,
            (a0 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) +
              a1 * ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r) + 1)) := by
      dsimp only [E]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hdiv_ge : (1 / (N : ℝ)) * (a0 + a1) ≤
        a0 * E (2 * (M + r)) + a1 * E (2 * (M + r) + 1) := by
      rw [hE_comb]
      calc (1 / (N : ℝ)) * (a0 + a1)
          = (1 / (N : ℝ) ^ 2) * ((N : ℝ) * (a0 + a1)) := by field_simp [hN_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_pt (by positivity)
    linarith
  have htsum_ge := Summable.tsum_le_tsum hpair_ge
    (((hb_even.add hb_odd).mul_left (1 / (N : ℝ))).sub hp_sum) (hh_even.add hh_odd)
  rw [Summable.tsum_sub ((hb_even.add hb_odd).mul_left _) hp_sum, tsum_mul_left, ← hb_split,
    Summable.tsum_add hh_even hh_odd, ← heven_odd] at htsum_ge
  exact htsum_ge.trans htail_le

/-- Relation $(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N))^2 =
C_d \, S_1(\mathbf{x}_1, \dots, \mathbf{x}_N)$ from Stolarsky's invariance principle. -/
theorem sphericalCapDiscrepancy_sq_eq_stolarsky_mul_powerDist {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → SpherePt d) :
    (sphericalCapDiscrepancy x) ^ 2 = stolarskyConst d * powerDistDiscrepancy 1 x := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC := stolarskyConst_pos (by omega : 1 ≤ d)
  have hstol := stolarsky_invariance_principle hd hN x
  rw [powerDistDiscrepancy_def]
  simp only [Real.rpow_one]
  field_simp [hC.ne', hN_ne] at hstol ⊢
  linarith

/-- **Pre-asymptotic diagonal tail bound for discrepancy**:
for $d \ge 2$, $N \ge 1$, $M \ge 1$, and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$\left(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)\right)^2
  \ge \sqrt{2}\,C_d \left( \frac{1}{N} \sum_{k=0}^\infty \frac{-(-1/2)_{2M+k}}{(2M+k)!}
    - \sum_{r=0}^\infty \frac{-(-1/2)_{2(M+r)}}{(2(M+r))!} \,
      \frac{(1/2)_{M+r}}{((d+1)/2)_{M+r}} \right).$$ -/
theorem sphericalCapDiscrepancy_sq_ge_pre_asymp {d N M : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : Fin N → SpherePt d) :
    Real.sqrt 2 * stolarskyConst d *
        ((1 / (N : ℝ)) * (∑' k : ℕ, binomCoeff 1 (2 * M + k)) -
          ∑' r : ℕ,
            binomCoeff 1 (2 * (M + r)) *
              (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) ≤
      (sphericalCapDiscrepancy x) ^ 2 := by
  rw [sphericalCapDiscrepancy_sq_eq_stolarsky_mul_powerDist hd hN x]
  have hp := powerDistDiscrepancy_ge_pre_asymp (by omega : 1 ≤ d) hN hM zero_lt_one
    (by norm_num) x
  rw [← Real.sqrt_eq_rpow] at hp
  have hm := mul_le_mul_of_nonneg_left hp (stolarskyConst_pos (d := d) (by omega)).le
  linarith

/-! ### Section 2: Uniform lower bound (`eq:uniform.lower.bound`) and $d = 2$ analysis -/

private lemma half_le_gamma_ratio {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) ≤ Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 => omega
    | 2 =>
      rw [Nat.cast_ofNat, show (2 + 1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num),
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by norm_num)).ne']
    | 3 =>
      rw [Nat.cast_ofNat, show (3 + 1 : ℝ) / 2 = 2 by norm_num, Real.Gamma_two,
        Real.Gamma_one_half_eq]
      have hsqrt_lt : Real.sqrt Real.pi < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
        exact Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
      exact (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr Real.pi_pos) hsqrt_lt).le
    | d' + 4 =>
      have hprev := ih (d' + 2) (by omega) (by omega)
      rw [show ((d' + 4 : ℕ) : ℝ) = ((d' + 2 : ℕ) : ℝ) + 2 by push_cast; ring,
        show (((d' + 2 : ℕ) : ℝ) + 2 + 1) / 2 = (((d' + 2 : ℕ) : ℝ) + 1) / 2 + 1 by ring,
        Real.Gamma_add_one (by positivity), mul_div_assoc]
      have hge1 : (1 : ℝ) ≤ (((d' + 2 : ℕ) : ℝ) + 1) / 2 := by
        have : (0 : ℝ) ≤ d' := Nat.cast_nonneg d'
        push_cast; linarith
      calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
        _ ≤ ((((d' + 2 : ℕ) : ℝ) + 1) / 2) *
              (Real.Gamma ((((d' + 2 : ℕ) : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) :=
          mul_le_mul hge1 hprev (by norm_num) (by positivity)

/-- **Uniform lower bound**: for every $d \ge 2$, every
$N \ge 2$, and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge c_d^* \, N^{-\frac{1}{2} - \frac{1}{2d}}.$$ -/
theorem sphericalCapDiscrepancy_ge_uniformBoundConst {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → SpherePt d) :
    uniformBoundConst d * (N : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * (d : ℝ))) ≤
      sphericalCapDiscrepancy x := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let β_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)
  have hβ_ge_half : (1 / 2 : ℝ) ≤ β_d := half_le_gamma_ratio hd
  have hβ_pos : 0 < β_d := lt_of_lt_of_le (by norm_num) hβ_ge_half
  set B : ℝ := (5 / 8 : ℝ) * ((d : ℝ) + 1) * β_d * (N : ℝ)
  have hB_gt_one : 1 < B := by
    have hd2 : (3 : ℝ) ≤ (d : ℝ) + 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [B]
    have hprod : (3 : ℝ) * (1 / 2) * 2 ≤ ((d : ℝ) + 1) * β_d * (N : ℝ) :=
      mul_le_mul (mul_le_mul hd2 hβ_ge_half (by norm_num) (by positivity)) hN2
        two_pos.le (by positivity)
    linarith
  set xN : ℝ := B ^ (2 / (d : ℝ))
  have hxN_gt_one : 1 < xN := Real.one_lt_rpow hB_gt_one (by positivity)
  set M : ℕ := ⌈xN⌉₊
  have hM_ge_xN : xN ≤ (M : ℝ) := Nat.le_ceil xN
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < M := lt_trans zero_lt_one (hxN_gt_one.trans_le hM_ge_xN)
    exact_mod_cast this
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_le_2xN : (M : ℝ) ≤ 2 * xN := by
    have hlt := (Nat.ceil_lt_add_one (zero_lt_one.trans hxN_gt_one).le).le
    linarith
  have hMd2_ge : B ≤ (M : ℝ) ^ ((d : ℝ) / 2) := by
    have hp := Real.rpow_le_rpow (by positivity) hM_ge_xN (by positivity : 0 ≤ (d : ℝ) / 2)
    dsimp only [xN] at hp
    rwa [← Real.rpow_mul (by positivity),
      show (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
      Real.rpow_one] at hp
  have hpre := sphericalCapDiscrepancy_sq_ge_pre_asymp hd (by omega : 1 ≤ N) hM1 x
  rw [tsum_binomCoeff_from zero_lt_one (by norm_num) (by omega : 1 ≤ 2 * M)] at hpre
  have hsum_even : Summable (fun r : ℕ ↦ binomCoeff 1 (2 * (M + r))) :=
    (summable_binomCoeff zero_lt_one (by norm_num)).comp_injective fun _ _ hab ↦
      Nat.add_left_cancel (Nat.mul_left_cancel two_pos hab)
  have hsum_prod : Summable (fun r : ℕ ↦
      binomCoeff 1 (2 * (M + r)) *
        (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) :=
    Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
        (div_nonneg (pochhammer_pos (by norm_num) _).le (pochhammer_pos (by positivity) _).le))
      (fun r ↦ mul_le_of_le_one_right (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
        (pochhammer_half_div_le_one d (M + r)))
      hsum_even
  have hprod_ub : (∑' r : ℕ,
      binomCoeff 1 (2 * (M + r)) *
        (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) ≤
      (5 / 8 : ℝ) * (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) * binomTailTerm 1 (2 * M) := by
    have hpt : ∀ r : ℕ,
        binomCoeff 1 (2 * (M + r)) *
          (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)) ≤
          (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) * binomCoeff 1 (2 * (M + r)) := by
      intro r
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
      have hp_lt := (pochhammer_half_div_lt (by omega : 1 ≤ d) (by omega : 1 ≤ M + r)).le
      have hMr_ge : (M : ℝ) ^ ((d : ℝ) / 2) ≤ ((M + r : ℕ) : ℝ) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow hM_pos.le (by exact_mod_cast Nat.le_add_right M r) (by positivity)
      calc pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)
          ≤ β_d * (1 / ((M + r : ℕ) : ℝ) ^ ((d : ℝ) / 2)) := hp_lt
        _ ≤ β_d * (1 / (M : ℝ) ^ ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hM_pos _) hMr_ge) hβ_pos.le
        _ = β_d / (M : ℝ) ^ ((d : ℝ) / 2) := mul_one_div _ _
    calc (∑' r : ℕ,
            binomCoeff 1 (2 * (M + r)) *
              (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)))
        ≤ ∑' r : ℕ, (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) * binomCoeff 1 (2 * (M + r)) :=
          Summable.tsum_le_tsum hpt hsum_prod (hsum_even.mul_left _)
      _ = (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) * ∑' r : ℕ, binomCoeff 1 (2 * (M + r)) := tsum_mul_left
      _ ≤ (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) * ((5 / 8 : ℝ) * binomTailTerm 1 (2 * M)) :=
          mul_le_mul_of_nonneg_left (tsum_binomCoeff_one_two_mul_le hM1) (by positivity)
      _ = (5 / 8 : ℝ) * (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) * binomTailTerm 1 (2 * M) := by ring
  have hbt_gt := (binomTailTerm_one_gt (K := 2 * M) (by omega)).le
  have hbt_pos : 0 < binomTailTerm 1 (2 * M) :=
    lt_of_lt_of_le (by positivity) hbt_gt
  have hgap_ge : (1 / ((1 + 1 / (d : ℝ)) * (N : ℝ))) ≤
      1 / (N : ℝ) - (5 / 8 : ℝ) * (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) := by
    have hsub_le : (5 / 8 : ℝ) * (β_d / (M : ℝ) ^ ((d : ℝ) / 2)) ≤
        1 / (((d : ℝ) + 1) * (N : ℝ)) := by
      calc (5 / 8 : ℝ) * (β_d / (M : ℝ) ^ ((d : ℝ) / 2))
          = ((5 / 8 : ℝ) * β_d) / (M : ℝ) ^ ((d : ℝ) / 2) := by ring
        _ ≤ ((5 / 8 : ℝ) * β_d) / B :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hMd2_ge
        _ = 1 / (((d : ℝ) + 1) * (N : ℝ)) := by
            dsimp only [B]
            field_simp [hβ_pos.ne', hN_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
    have hid : 1 / (N : ℝ) - 1 / (((d : ℝ) + 1) * (N : ℝ)) =
        1 / ((1 + 1 / (d : ℝ)) * (N : ℝ)) := by
      field_simp [hd_pos.ne', hN_pos.ne', (by positivity : (d : ℝ) + 1 ≠ 0)]
      ring
    linarith
  have hgamma_id : ((d : ℝ) + 1) * β_d =
      Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ) := by
    dsimp only [β_d]
    rw [show (((d : ℝ) + 3) / 2) = (((d : ℝ) + 1) / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)]
    have hG1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG1]
  have hsqrtM_ub : Real.sqrt (M : ℝ) ≤
      Real.sqrt 2 * (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
        (N : ℝ) ^ (1 / (d : ℝ)) := by
    have hs := Real.sqrt_le_sqrt hM_le_2xN
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow xN] at hs
    have hxN_half : xN ^ ((1 : ℝ) / 2) =
        (5 / 8 : ℝ) ^ (1 / (d : ℝ)) *
          (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
          (N : ℝ) ^ (1 / (d : ℝ)) := by
      dsimp only [xN, B]
      rw [← Real.rpow_mul (by positivity),
        show (2 / (d : ℝ)) * (1 / 2) = 1 / (d : ℝ) by ring,
        mul_assoc (5 / 8 : ℝ) ((d : ℝ) + 1) β_d, hgamma_id,
        Real.mul_rpow (by positivity) hN_pos.le,
        Real.mul_rpow (by norm_num) (by positivity)]
    have h58_le : (5 / 8 : ℝ) ^ (1 / (d : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    rw [hxN_half] at hs
    refine hs.trans ?_
    calc Real.sqrt 2 *
            ((5 / 8 : ℝ) ^ (1 / (d : ℝ)) *
              (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
              (N : ℝ) ^ (1 / (d : ℝ)))
        ≤ Real.sqrt 2 *
            (1 *
              (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
              (N : ℝ) ^ (1 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h58_le (by positivity)) (by positivity))
            (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 *
            (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
            (N : ℝ) ^ (1 / (d : ℝ)) := by ring
  have hsq_lb : (uniformBoundConst d) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ)) ≤
      (sphericalCapDiscrepancy x) ^ 2 := by
    have huc_sq : (uniformBoundConst d) ^ 2 =
        (stolarskyConst d / (2 * Real.sqrt Real.pi)) *
          (1 / (1 + 1 / (d : ℝ))) *
          (Real.Gamma (3 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 3) / 2)) ^ (1 / (d : ℝ)) := by
      rw [uniformBoundConst_def, Real.sq_sqrt]
      exact mul_nonneg
        (mul_nonneg (div_nonneg (stolarskyConst_pos (by omega)).le (by positivity))
          (by positivity))
        (by positivity)
    have hbt_lb2 : 1 / (Real.sqrt Real.pi * Real.sqrt 2 *
          (Real.sqrt 2 *
            (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
            (N : ℝ) ^ (1 / (d : ℝ)))) ≤
        binomTailTerm 1 (2 * M) := by
      have h2M_sqrt : Real.sqrt (Real.pi * ((2 * M : ℕ) : ℝ)) =
          Real.sqrt Real.pi * Real.sqrt 2 * Real.sqrt (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul Real.pi_pos.le,
          Real.sqrt_mul two_pos.le, mul_assoc]
      rw [h2M_sqrt] at hbt_gt
      exact (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hsqrtM_ub (by positivity))).trans hbt_gt
    have hinv_gamma :
        1 / (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) =
          (Real.Gamma (3 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 3) / 2)) ^ (1 / (d : ℝ)) := by
      rw [one_div, ← Real.inv_rpow (by positivity), inv_div]
    have hrpow_N : (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ)) =
        1 / ((N : ℝ) * (N : ℝ) ^ (1 / (d : ℝ))) := by
      rw [show -(1 : ℝ) - 1 / (d : ℝ) = -(1 + 1 / (d : ℝ)) by ring,
        Real.rpow_neg hN_pos.le, Real.rpow_add hN_pos, Real.rpow_one, ← one_div]
    have hsqrt2_ge : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos) ?_
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hstep1 : Real.sqrt 2 * stolarskyConst d *
          (binomTailTerm 1 (2 * M) * (1 / ((1 + 1 / (d : ℝ)) * (N : ℝ)))) ≤
        (sphericalCapDiscrepancy x) ^ 2 := by
      refine le_trans ?_ hpre
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
      have hlin : binomTailTerm 1 (2 * M) *
            (1 / (N : ℝ) - (5 / 8 : ℝ) * (β_d / (M : ℝ) ^ ((d : ℝ) / 2))) ≤
          (1 / (N : ℝ)) * binomTailTerm 1 (2 * M) -
            ∑' r : ℕ,
              binomCoeff 1 (2 * (M + r)) *
                (pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)) := by
        linarith [hprod_ub]
      exact (mul_le_mul_of_nonneg_left hgap_ge hbt_pos.le).trans hlin
    refine le_trans ?_ hstep1
    have hstep2 : (uniformBoundConst d) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ)) ≤
        Real.sqrt 2 * stolarskyConst d *
          ((1 / (Real.sqrt Real.pi * Real.sqrt 2 *
              (Real.sqrt 2 *
                (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
                (N : ℝ) ^ (1 / (d : ℝ))))) *
            (1 / ((1 + 1 / (d : ℝ)) * (N : ℝ)))) := by
      rw [huc_sq, hrpow_N, ← hinv_gamma]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hrew_rhs : Real.sqrt 2 * stolarskyConst d *
          ((1 / (Real.sqrt Real.pi * Real.sqrt 2 *
              (Real.sqrt 2 *
                (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) *
                (N : ℝ) ^ (1 / (d : ℝ))))) *
            (1 / ((1 + 1 / (d : ℝ)) * (N : ℝ)))) =
          (1 / Real.sqrt 2) *
            ((stolarskyConst d / Real.sqrt Real.pi) *
              (1 / (1 + 1 / (d : ℝ))) *
              (1 / (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ))) *
              (1 / ((N : ℝ) * (N : ℝ) ^ (1 / (d : ℝ))))) := by
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hg_ne :
            (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hrN : (N : ℝ) ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
        field_simp [hs2, hpi, hg_ne, hrN, hN_pos.ne', (by positivity : 1 + 1 / (d : ℝ) ≠ 0)]
      have hrew_lhs : (stolarskyConst d / (2 * Real.sqrt Real.pi)) *
            (1 / (1 + 1 / (d : ℝ))) *
            (1 / (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ))) *
            (1 / ((N : ℝ) * (N : ℝ) ^ (1 / (d : ℝ)))) =
          (1 / 2 : ℝ) *
            ((stolarskyConst d / Real.sqrt Real.pi) *
              (1 / (1 + 1 / (d : ℝ))) *
              (1 / (Real.Gamma (((d : ℝ) + 3) / 2) / Real.Gamma (3 / 2 : ℝ)) ^ (1 / (d : ℝ))) *
              (1 / ((N : ℝ) * (N : ℝ) ^ (1 / (d : ℝ))))) := by ring
      rw [hrew_lhs, hrew_rhs]
      refine mul_le_mul_of_nonneg_right hsqrt2_ge ?_
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (div_nonneg (stolarskyConst_pos (by omega)).le (by positivity))
            (by positivity))
          (by positivity))
        (by positivity)
    exact hstep2.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbt_lb2 (by positivity))
        (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le))
  have hsqrt := Real.sqrt_le_sqrt hsq_lb
  rw [Real.sqrt_sq (sphericalCapDiscrepancy_nonneg x),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (uniformBoundConst_pos (by omega)).le,
    Real.sqrt_eq_rpow ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
    show (-(1 : ℝ) - 1 / (d : ℝ)) * (1 / 2) = -(1 / 2 : ℝ) - 1 / (2 * (d : ℝ)) by ring] at hsqrt
  exact hsqrt

/-- Exact square `(uniformBoundConst 2)^2 = 1 / (6 * √(6π))` on $\mathbb{S}^2$. -/
theorem uniformBoundConst_two_sq :
    (uniformBoundConst 2) ^ 2 = 1 / (6 * Real.sqrt (6 * Real.pi)) := by
  rw [uniformBoundConst_def, stolarskyConst_two, Nat.cast_ofNat,
    show ((2 : ℝ) + 3) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  have hG32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hratio : Real.Gamma (3 / 2 : ℝ) / ((3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)) = 2 / 3 := by
    field_simp [hG32]
  rw [hratio, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
    Real.sqrt_div two_pos.le, show (6 : ℝ) * Real.pi = 2 * 3 * Real.pi by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_mul two_pos.le]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2, hs3, hpi]
  nlinarith

/-- Sharp repair for the $d = 2$ specialization in Section 5.1 (`.tex:696`):
$$c_2^* = \frac{1}{\sqrt{6\sqrt{6\pi}}} = 0.1959291678902056\dots.$$ -/
theorem uniformBoundConst_two :
    uniformBoundConst 2 = 1 / Real.sqrt (6 * Real.sqrt (6 * Real.pi)) := by
  have hpos := (uniformBoundConst_pos (d := 2) (by norm_num)).le
  rw [← Real.sqrt_sq hpos, uniformBoundConst_two_sq, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Standard-Lean-axioms disproof of the literal fraction printed on line 696 of
`Lower_bound_spherical_discrepancy_d_sphere_03.tex`, where the outer square root was omitted:
$$c_2^* \neq \frac{1}{6\sqrt{6\pi}}.$$ -/
theorem uniformBoundConst_two_ne :
    uniformBoundConst 2 ≠ 1 / (6 * Real.sqrt (6 * Real.pi)) := by
  intro heq
  have hpos := uniformBoundConst_pos (d := 2) (by norm_num)
  have hsq := uniformBoundConst_two_sq
  rw [← heq] at hsq
  have h1 : uniformBoundConst 2 = 1 := by nlinarith
  rw [h1, one_pow] at hsq
  have hgt1 : 1 < 6 * Real.sqrt (6 * Real.pi) := by
    have h6pi : (1 : ℝ) < Real.sqrt (6 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
    linarith
  have hdiv_lt : 1 / (6 * Real.sqrt (6 * Real.pi)) < 1 :=
    (div_lt_one (by positivity)).mpr hgt1
  linarith

/-! ### Section 3: Asymptotic constant lower bounds (`eq:c.d.s.asymp` and `eq:c.d.***`) -/

/-- **Uniform $\varepsilon$-eventual asymptotic lower bound for $S_\alpha$**: for every $d \ge
2$, $0 < \alpha < 2$, and $\varepsilon > 0$,
eventually for all sufficiently large $N$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in
\mathbb{S}^d$,
$$S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge \left(c_{\alpha, d}^{\mathrm{asymp}} - \varepsilon\right) N^{-1 - \frac{\alpha}{d}}.$$ -/
theorem eventually_powerDistDiscrepancy_ge_asymp {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → SpherePt d,
      (powerAsympConst α d - ε) * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) ≤
        powerDistDiscrepancy α x := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG1_pos : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  let β : ℝ := α * Real.Gamma (((d : ℝ) + 1) / 2) /
    (2 * Real.sqrt Real.pi * ((d : ℝ) + α))
  have hβ_pos : 0 < β := div_pos (mul_pos hα0 (Real.Gamma_pos_of_pos (by positivity)))
    (by positivity)
  let c_opt : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / (2 * Real.sqrt Real.pi)
  have hc_opt_pos : 0 < c_opt := div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  have hc_opt_eq : c_opt = β * (1 + 1 / (α / (d : ℝ))) := by
    dsimp only [c_opt, β]
    field_simp [hα0.ne', hd_pos.ne', (by positivity : (d : ℝ) + α ≠ 0),
      (Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring
  have hmax_val : (1 / Real.Gamma (1 - α / 2)) *
      ((c_opt - β) / c_opt ^ (1 + α / (d : ℝ))) = powerAsympConst α d := by
    have hc_ge_β : β ≤ c_opt := by
      rw [hc_opt_eq]
      exact le_mul_of_one_le_right hβ_pos.le (le_add_of_nonneg_right (by positivity))
    have hopt := (sub_div_rpow_eq_max_iff hβ_pos (div_pos hα0 hd_pos) hc_ge_β).mpr hc_opt_eq
    rw [hopt, ← hc_opt_eq, powerAsympConst_def]
    dsimp only [c_opt]
    rw [Real.Gamma_one_half_eq,
      show 2 * Real.sqrt Real.pi / Real.Gamma (((d : ℝ) + 1) / 2) =
        (Real.Gamma (((d : ℝ) + 1) / 2) / (2 * Real.sqrt Real.pi))⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity)]
    have hc_rpow_ne :
        (Real.Gamma (((d : ℝ) + 1) / 2) / (2 * Real.sqrt Real.pi)) ^ (α / (d : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hG1_pos.ne', (by positivity : 1 + α / (d : ℝ) ≠ 0), hc_rpow_ne]
  obtain ⟨C₁, hC₁⟩ := (isBigO_iff.mp (sum_asymptotics_alpha_first hα0 hα2))
  obtain ⟨C₂, hC₂⟩ := (isBigO_iff.mp (sum_asymptotics_alpha_second hα0 hα2 d))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hC₁
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hC₂
  let M₀ : ℕ := max 1 (max M₁ M₂)
  let C₁' : ℝ := max C₁ 1
  let C₂' : ℝ := max C₂ 1
  let Mseq : ℕ → ℕ := fun N ↦ ⌈(c_opt * (N : ℝ)) ^ (2 / (d : ℝ))⌉₊
  have hxN_tendsto : Tendsto (fun N : ℕ ↦ (c_opt * (N : ℝ)) ^ (2 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (Tendsto.const_mul_atTop hc_opt_pos tendsto_natCast_atTop_atTop)
  have hMseq_ev : ∀ᶠ N : ℕ in atTop, M₀ ≤ Mseq N ∧ 1 ≤ N ∧
      1 ≤ (c_opt * (N : ℝ)) ^ (2 / (d : ℝ)) := by
    filter_upwards [hxN_tendsto.eventually_ge_atTop (max 1 (M₀ : ℝ)),
      eventually_ge_atTop 1] with N hxN hN1
    have hx1 : 1 ≤ (c_opt * (N : ℝ)) ^ (2 / (d : ℝ)) :=
      (le_max_left 1 (M₀ : ℝ)).trans hxN
    have hxM₀ : (M₀ : ℝ) ≤ (Mseq N : ℝ) :=
      ((le_max_right 1 (M₀ : ℝ)).trans hxN).trans (Nat.le_ceil _)
    exact ⟨by exact_mod_cast hxM₀, hN1, hx1⟩
  let qseq : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (2 / (d : ℝ)) / (Mseq N : ℝ)
  have hq_tendsto : Tendsto qseq atTop (𝓝 (c_opt ^ (-(2 / (d : ℝ))))) := by
    have hratio : Tendsto (fun N : ℕ ↦
        (Mseq N : ℝ) / (c_opt * (N : ℝ)) ^ (2 / (d : ℝ))) atTop (𝓝 1) := by
      have hub : Tendsto (fun N : ℕ ↦
          1 + 1 / (c_opt * (N : ℝ)) ^ (2 / (d : ℝ))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hxN_tendsto)
      rw [add_zero] at hub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [hMseq_ev] with N ⟨_, _, hx1⟩
        exact (one_le_div (by linarith)).mpr (Nat.le_ceil _)
      · filter_upwards [hMseq_ev] with N ⟨_, _, hx1⟩
        have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (c_opt * (N : ℝ)) ^ (2 / (d : ℝ)))).le
        rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
        exact hlt
    have hinv := (hratio.const_mul (c_opt ^ (2 / (d : ℝ)))).inv₀
      (by rw [mul_one]; exact (Real.rpow_pos_of_pos hc_opt_pos _).ne')
    rw [mul_one, ← Real.rpow_neg hc_opt_pos.le] at hinv
    refine hinv.congr' ?_
    filter_upwards [hMseq_ev] with N ⟨hMN, hN1, _⟩
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hM_pos : 0 < (Mseq N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_left 1 _) hMN)
    dsimp only [qseq]
    rw [Real.mul_rpow hc_opt_pos.le hN_pos.le]
    field_simp [hM_pos.ne', hN_pos.ne', (Real.rpow_pos_of_pos hN_pos (2 / (d : ℝ))).ne',
      (Real.rpow_pos_of_pos hc_opt_pos (2 / (d : ℝ))).ne']
  let errSeq : ℕ → ℝ := fun N ↦
    (2 : ℝ) ^ (α / 2) * C₁' *
        ((N : ℝ) ^ (α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + α / 2)) +
      (2 : ℝ) ^ (α / 2) * C₂' *
        ((N : ℝ) ^ (1 + α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2))
  have herr_tendsto : Tendsto errSeq atTop (𝓝 0) := by
    have hN_inv : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(2 / (d : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < 2 / (d : ℝ))).comp tendsto_natCast_atTop_atTop
    let K_err : ℝ := (2 : ℝ) ^ (α / 2) * C₁' / c_opt ^ ((2 + α) / (d : ℝ)) +
      (2 : ℝ) ^ (α / 2) * C₂' / c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ))
    have hbd_zero : Tendsto (fun N : ℕ ↦ K_err * (N : ℝ) ^ (-(2 / (d : ℝ)))) atTop (𝓝 0) := by
      simpa using hN_inv.const_mul K_err
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_zero ?_ ?_
    · filter_upwards [hMseq_ev] with N ⟨hMN, hN1, _⟩
      have hM_pos : 0 < (Mseq N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_left 1 _) hMN)
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      dsimp only [errSeq, C₁', C₂']
      positivity
    · filter_upwards [hMseq_ev] with N ⟨hMN, hN1, _⟩
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hM_ge : (c_opt * (N : ℝ)) ^ (2 / (d : ℝ)) ≤ (Mseq N : ℝ) := Nat.le_ceil _
      have h1 : (N : ℝ) ^ (α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + α / 2) ≤
          (1 / c_opt ^ ((2 + α) / (d : ℝ))) * (N : ℝ) ^ (-(2 / (d : ℝ))) := by
        have hden := Real.rpow_le_rpow (by positivity) hM_ge (by positivity : 0 ≤ 1 + α / 2)
        rw [← Real.rpow_mul (by positivity),
          show (2 / (d : ℝ)) * (1 + α / 2) = (2 + α) / (d : ℝ) by field_simp [hd_pos.ne'],
          Real.mul_rpow hc_opt_pos.le hN_pos.le] at hden
        calc (N : ℝ) ^ (α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + α / 2)
            ≤ (N : ℝ) ^ (α / (d : ℝ)) /
                (c_opt ^ ((2 + α) / (d : ℝ)) * (N : ℝ) ^ ((2 + α) / (d : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (1 / c_opt ^ ((2 + α) / (d : ℝ))) *
                ((N : ℝ) ^ (α / (d : ℝ)) / (N : ℝ) ^ ((2 + α) / (d : ℝ))) := by ring
          _ = (1 / c_opt ^ ((2 + α) / (d : ℝ))) * (N : ℝ) ^ (-(2 / (d : ℝ))) := by
              rw [← Real.rpow_sub hN_pos]; congr 2; field_simp [hd_pos.ne']; ring
      have h2 : (N : ℝ) ^ (1 + α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2) ≤
          (1 / c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ))) * (N : ℝ) ^ (-(2 / (d : ℝ))) := by
        have hden := Real.rpow_le_rpow (by positivity) hM_ge
          (by positivity : 0 ≤ 1 + ((d : ℝ) + α) / 2)
        rw [← Real.rpow_mul (by positivity),
          show (2 / (d : ℝ)) * (1 + ((d : ℝ) + α) / 2) =
            (2 + (d : ℝ) + α) / (d : ℝ) by field_simp [hd_pos.ne']; ring,
          Real.mul_rpow hc_opt_pos.le hN_pos.le] at hden
        calc (N : ℝ) ^ (1 + α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2)
            ≤ (N : ℝ) ^ (1 + α / (d : ℝ)) /
                (c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ)) *
                  (N : ℝ) ^ ((2 + (d : ℝ) + α) / (d : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (1 / c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ))) *
                ((N : ℝ) ^ (1 + α / (d : ℝ)) /
                  (N : ℝ) ^ ((2 + (d : ℝ) + α) / (d : ℝ))) := by ring
          _ = (1 / c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ))) * (N : ℝ) ^ (-(2 / (d : ℝ))) := by
              rw [← Real.rpow_sub hN_pos]; congr 2; field_simp [hd_pos.ne']; ring
      have hc1_nn : 0 ≤ (2 : ℝ) ^ (α / 2) * C₁' := by dsimp only [C₁']; positivity
      have hc2_nn : 0 ≤ (2 : ℝ) ^ (α / 2) * C₂' := by dsimp only [C₂']; positivity
      dsimp only [errSeq, K_err]
      linarith [mul_le_mul_of_nonneg_left h1 hc1_nn, mul_le_mul_of_nonneg_left h2 hc2_nn,
        show ((2 : ℝ) ^ (α / 2) * C₁') * ((1 / c_opt ^ ((2 + α) / (d : ℝ))) *
            (N : ℝ) ^ (-(2 / (d : ℝ)))) +
          ((2 : ℝ) ^ (α / 2) * C₂') * ((1 / c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ))) *
            (N : ℝ) ^ (-(2 / (d : ℝ)))) =
          ((2 : ℝ) ^ (α / 2) * C₁' / c_opt ^ ((2 + α) / (d : ℝ)) +
            (2 : ℝ) ^ (α / 2) * C₂' / c_opt ^ ((2 + (d : ℝ) + α) / (d : ℝ))) *
            (N : ℝ) ^ (-(2 / (d : ℝ))) by ring]
  let Gseq : ℕ → ℝ := fun N ↦
    (1 / Real.Gamma (1 - α / 2)) *
      (qseq N ^ (α / 2) - β * qseq N ^ (((d : ℝ) + α) / 2)) - errSeq N
  have hG_tendsto : Tendsto Gseq atTop (𝓝 (powerAsympConst α d)) := by
    have hq_pos : 0 < c_opt ^ (-(2 / (d : ℝ))) := Real.rpow_pos_of_pos hc_opt_pos _
    have ht1 : Tendsto (fun N : ℕ ↦ qseq N ^ (α / 2)) atTop
        (𝓝 ((c_opt ^ (-(2 / (d : ℝ)))) ^ (α / 2))) :=
      hq_tendsto.rpow_const (Or.inl hq_pos.ne')
    have ht2 : Tendsto (fun N : ℕ ↦ qseq N ^ (((d : ℝ) + α) / 2)) atTop
        (𝓝 ((c_opt ^ (-(2 / (d : ℝ)))) ^ (((d : ℝ) + α) / 2))) :=
      hq_tendsto.rpow_const (Or.inl hq_pos.ne')
    have hcomb := ((ht1.sub (ht2.const_mul β)).const_mul (1 / Real.Gamma (1 - α / 2))).sub
      herr_tendsto
    have hlim_id : (1 / Real.Gamma (1 - α / 2)) *
        ((c_opt ^ (-(2 / (d : ℝ)))) ^ (α / 2) -
          β * (c_opt ^ (-(2 / (d : ℝ)))) ^ (((d : ℝ) + α) / 2)) - 0 =
        powerAsympConst α d := by
      rw [sub_zero, ← Real.rpow_mul hc_opt_pos.le, ← Real.rpow_mul hc_opt_pos.le,
        show -(2 / (d : ℝ)) * (α / 2) = -(α / (d : ℝ)) by field_simp [hd_pos.ne'],
        show -(2 / (d : ℝ)) * (((d : ℝ) + α) / 2) = -(1 + α / (d : ℝ)) by
          field_simp [hd_pos.ne'],
        Real.rpow_neg hc_opt_pos.le, Real.rpow_neg hc_opt_pos.le, ← hmax_val]
      congr 1
      have hc_r1 : c_opt ^ (1 + α / (d : ℝ)) = c_opt * c_opt ^ (α / (d : ℝ)) := by
        rw [Real.rpow_add hc_opt_pos, Real.rpow_one]
      rw [hc_r1]
      field_simp [hc_opt_pos.ne', (Real.rpow_pos_of_pos hc_opt_pos (α / (d : ℝ))).ne']
    rwa [hlim_id] at hcomb
  filter_upwards [hMseq_ev,
    hG_tendsto.eventually (Ici_mem_nhds (by linarith : powerAsympConst α d - ε <
      powerAsympConst α d))] with N ⟨hMN, hN1, _⟩ hGN x
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hM1 : 1 ≤ Mseq N := le_trans (le_max_left 1 _) hMN
  have hM_pos : 0 < (Mseq N : ℝ) := Nat.cast_pos.mpr hM1
  have hpre := powerDistDiscrepancy_ge_pre_asymp (by omega : 1 ≤ d) hN1 hM1 hα0 hα2 x
  have hb1 := hM₁ (Mseq N) (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hMN)
  have hb2 := hM₂ (Mseq N) (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hMN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (Real.rpow_pos_of_pos hM_pos _))] at hb1 hb2
  have hs1_lb : ((2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)) *
        (1 / (Mseq N : ℝ) ^ (α / 2)) -
      C₁' * (1 / (Mseq N : ℝ) ^ (1 + α / 2)) ≤
      ∑' k : ℕ, binomCoeff α (2 * Mseq N + k) := by
    have hle1 : C₁ * (1 / (Mseq N : ℝ) ^ (1 + α / 2)) ≤
        C₁' * (1 / (Mseq N : ℝ) ^ (1 + α / 2)) :=
      mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity)
    linarith [(abs_le.mp hb1).1]
  have hs2_ub : (∑' r : ℕ,
        binomCoeff α (2 * (Mseq N + r)) *
          (pochhammer (1 / 2) (Mseq N + r) / pochhammer (((d : ℝ) + 1) / 2) (Mseq N + r))) ≤
      (1 / (Mseq N : ℝ) ^ ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (-α / 2) *
            (α * Real.Gamma (((d : ℝ) + 1) / 2) /
              (2 * Real.sqrt Real.pi * Real.Gamma (1 - α / 2) * ((d : ℝ) + α))) *
            (1 / (Mseq N : ℝ) ^ (α / 2))) +
        C₂' * (1 / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2)) := by
    have hle2 : C₂ * (1 / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2)) ≤
        C₂' * (1 / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2)) :=
      mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (by positivity)
    linarith [(abs_le.mp hb2).2]
  have hscaled_lb : Gseq N ≤ (N : ℝ) ^ (1 + α / (d : ℝ)) * powerDistDiscrepancy α x := by
    have hlin : (2 : ℝ) ^ (α / 2) *
        ((1 / (N : ℝ)) *
          (((2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)) * (1 / (Mseq N : ℝ) ^ (α / 2)) -
            C₁' * (1 / (Mseq N : ℝ) ^ (1 + α / 2))) -
        ((1 / (Mseq N : ℝ) ^ ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (-α / 2) *
            (α * Real.Gamma (((d : ℝ) + 1) / 2) /
              (2 * Real.sqrt Real.pi * Real.Gamma (1 - α / 2) * ((d : ℝ) + α))) *
            (1 / (Mseq N : ℝ) ^ (α / 2))) +
          C₂' * (1 / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2)))) ≤
        powerDistDiscrepancy α x := by
      refine le_trans ?_ hpre
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
      linarith [mul_le_mul_of_nonneg_left hs1_lb (by positivity : 0 ≤ 1 / (N : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hlin
      (Real.rpow_pos_of_pos hN_pos (1 + α / (d : ℝ))).le
    refine le_trans (le_of_eq ?_) hmul
    dsimp only [Gseq, qseq, errSeq, β]
    have h2_cancel : (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-α / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
    have hq1 : ((N : ℝ) ^ (2 / (d : ℝ)) / (Mseq N : ℝ)) ^ (α / 2) =
        (N : ℝ) ^ (α / (d : ℝ)) / (Mseq N : ℝ) ^ (α / 2) := by
      rw [Real.div_rpow (by positivity) hM_pos.le, ← Real.rpow_mul hN_pos.le,
        show (2 / (d : ℝ)) * (α / 2) = α / (d : ℝ) by ring]
    have hq2 : ((N : ℝ) ^ (2 / (d : ℝ)) / (Mseq N : ℝ)) ^ (((d : ℝ) + α) / 2) =
        (N : ℝ) ^ (1 + α / (d : ℝ)) /
          ((Mseq N : ℝ) ^ ((d : ℝ) / 2) * (Mseq N : ℝ) ^ (α / 2)) := by
      rw [Real.div_rpow (by positivity) hM_pos.le, ← Real.rpow_mul hN_pos.le,
        show (2 / (d : ℝ)) * (((d : ℝ) + α) / 2) = 1 + α / (d : ℝ) by
          field_simp [hd_pos.ne'],
        ← Real.rpow_add hM_pos, show (d : ℝ) / 2 + α / 2 = ((d : ℝ) + α) / 2 by ring]
    have hN_split : (N : ℝ) ^ (1 + α / (d : ℝ)) * (1 / (N : ℝ)) = (N : ℝ) ^ (α / (d : ℝ)) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
      field_simp [hN_pos.ne']
    rw [hq1, hq2]
    have h1 : (N : ℝ) ^ (1 + α / (d : ℝ)) *
        ((2 : ℝ) ^ (α / 2) *
          ((1 / (N : ℝ)) *
            (((2 : ℝ) ^ (-α / 2) / Real.Gamma (1 - α / 2)) * (1 / (Mseq N : ℝ) ^ (α / 2)) -
              C₁' * (1 / (Mseq N : ℝ) ^ (1 + α / 2))) -
          ((1 / (Mseq N : ℝ) ^ ((d : ℝ) / 2)) *
            ((2 : ℝ) ^ (-α / 2) *
              (α * Real.Gamma (((d : ℝ) + 1) / 2) /
                (2 * Real.sqrt Real.pi * Real.Gamma (1 - α / 2) * ((d : ℝ) + α))) *
              (1 / (Mseq N : ℝ) ^ (α / 2))) +
            C₂' * (1 / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2))))) =
        ((2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-α / 2)) *
          ((1 / Real.Gamma (1 - α / 2)) *
            ((N : ℝ) ^ (1 + α / (d : ℝ)) * (1 / (N : ℝ)) / (Mseq N : ℝ) ^ (α / 2) -
              (α * Real.Gamma (((d : ℝ) + 1) / 2) /
                (2 * Real.sqrt Real.pi * ((d : ℝ) + α))) *
                ((N : ℝ) ^ (1 + α / (d : ℝ)) /
                  ((Mseq N : ℝ) ^ ((d : ℝ) / 2) * (Mseq N : ℝ) ^ (α / 2))))) -
        ((2 : ℝ) ^ (α / 2) * C₁' *
            ((N : ℝ) ^ (1 + α / (d : ℝ)) * (1 / (N : ℝ)) / (Mseq N : ℝ) ^ (1 + α / 2)) +
          (2 : ℝ) ^ (α / 2) * C₂' *
            ((N : ℝ) ^ (1 + α / (d : ℝ)) / (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2))) := by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hM_a : (Mseq N : ℝ) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      have hM_d : (Mseq N : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      have hM_1a : (Mseq N : ℝ) ^ (1 + α / 2) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      have hM_1da : (Mseq N : ℝ) ^ (1 + ((d : ℝ) + α) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hM_pos _).ne'
      field_simp [hN_pos.ne', hG1_pos.ne', hpi, (by positivity : (d : ℝ) + α ≠ 0),
        hM_a, hM_d, hM_1a, hM_1da]
      ring
    rw [h1, h2_cancel, one_mul, hN_split]
  have hGN' : powerAsympConst α d - ε ≤ Gseq N := mem_Ici.mp hGN
  have hle_tot := hGN'.trans hscaled_lb
  calc (powerAsympConst α d - ε) * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ))
      = ((powerAsympConst α d - ε) * (N : ℝ) ^ (-(1 + α / (d : ℝ)))) := by
        congr 2; ring
    _ ≤ ((N : ℝ) ^ (1 + α / (d : ℝ)) * powerDistDiscrepancy α x) *
          (N : ℝ) ^ (-(1 + α / (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hle_tot (Real.rpow_pos_of_pos hN_pos _).le
    _ = powerDistDiscrepancy α x := by
        rw [mul_right_comm, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- **Complete-lattice `liminf` form of the $\alpha$-power distance asymptotic lower bound**
(`\label{eq:c.d.s.asymp}`, line 1420): for $d \ge 2$ and $0 < \alpha < 2$,
$$\liminf_{N \to \infty} \inf_{\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d}
  N^{1 + \frac{\alpha}{d}} S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge c_{\alpha, d}^{\mathrm{asymp}}.$$ -/
theorem powerAsympConst_le_liminf {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ENNReal.ofReal (powerAsympConst α d) ≤
      liminf
        (fun N : ℕ ↦
          ⨅ x : Fin N → SpherePt d,
            ENNReal.ofReal ((N : ℝ) ^ (1 + α / (d : ℝ)) * powerDistDiscrepancy α x))
        atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; exact zero_le
  lift r to ℝ≥0 using ne_top_of_lt hr
  have hr_lt_real : (r : ℝ) < powerAsympConst α d :=
    (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hr
  set ε : ℝ := powerAsympConst α d - (r : ℝ)
  have hε_pos : 0 < ε := sub_pos.mpr hr_lt_real
  have hev := eventually_powerDistDiscrepancy_ge_asymp hd hα0 hα2 hε_pos
  have hev_enn : ∀ᶠ N : ℕ in atTop,
      (r : ℝ≥0∞) ≤
        ⨅ x : Fin N → SpherePt d,
          ENNReal.ofReal ((N : ℝ) ^ (1 + α / (d : ℝ)) * powerDistDiscrepancy α x) := by
    filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    refine le_iInf fun x ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx := hN x
    have hr_eq : powerAsympConst α d - ε = (r : ℝ) := by dsimp only [ε]; ring
    rw [hr_eq] at hx
    calc (r : ℝ)
        = ((r : ℝ) * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ))) * (N : ℝ) ^ (1 + α / (d : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos,
            show -(1 : ℝ) - α / (d : ℝ) + (1 + α / (d : ℝ)) = 0 by ring,
            Real.rpow_zero, mul_one]
      _ ≤ powerDistDiscrepancy α x * (N : ℝ) ^ (1 + α / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hx (Real.rpow_pos_of_pos hN_pos _).le
      _ = (N : ℝ) ^ (1 + α / (d : ℝ)) * powerDistDiscrepancy α x := mul_comm _ _
  have hle_liminf := liminf_le_liminf hev_enn
  rwa [liminf_const] at hle_liminf

/-- Exact algebraic relation $(c_d^{***})^2 = C_d \, c_{1, d}^{\mathrm{asymp}}$. -/
theorem asympBoundConst_sq_eq_stolarsky_mul_powerAsympConst (d : ℕ) :
    (asympBoundConst d) ^ 2 = stolarskyConst d * powerAsympConst 1 d := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [asympBoundConst_def, stolarskyConst_def]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [asympBoundConst_def, powerAsympConst_def, Real.sq_sqrt,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  · ring
  · exact mul_nonneg
      (mul_nonneg (div_nonneg (stolarskyConst_pos hd).le (by positivity)) (by positivity))
      (by positivity)

/-- **Uniform $\varepsilon$-eventual asymptotic lower bound for spherical cap discrepancy**
(`\label{eq:c.d.***}`, line 808): for every $d \ge 2$ and $\varepsilon > 0$, eventually for all
sufficiently large $N$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge \left(c_d^{***} - \varepsilon\right) N^{-\frac{1}{2} - \frac{1}{2d}}.$$ -/
theorem eventually_sphericalCapDiscrepancy_ge_asympBoundConst {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → SpherePt d,
      (asympBoundConst d - ε) * (N : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * (d : ℝ))) ≤
        sphericalCapDiscrepancy x := by
  by_cases hε_ge : asympBoundConst d ≤ ε
  · refine Eventually.of_forall fun N x ↦ ?_
    refine le_trans ?_ (sphericalCapDiscrepancy_nonneg x)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  push Not at hε_ge
  have hC_pos := stolarskyConst_pos (by omega : 1 ≤ d)
  let δ : ℝ := ((asympBoundConst d) ^ 2 - (asympBoundConst d - ε) ^ 2) / stolarskyConst d
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine div_pos ?_ hC_pos
    nlinarith
  have hev := eventually_powerDistDiscrepancy_ge_asymp hd zero_lt_one (by norm_num) hδ_pos
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1 x
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hsq_eq := sphericalCapDiscrepancy_sq_eq_stolarsky_mul_powerDist hd hN1 x
  have h1 := mul_le_mul_of_nonneg_left (hN x) hC_pos.le
  rw [← hsq_eq] at h1
  have hprod_eq : stolarskyConst d *
      ((powerAsympConst 1 d - δ) * (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ))) =
      ((asympBoundConst d - ε) * (N : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * (d : ℝ)))) ^ 2 := by
    have hcoeff : stolarskyConst d * (powerAsympConst 1 d - δ) = (asympBoundConst d - ε) ^ 2 := by
      dsimp only [δ]
      rw [mul_sub, mul_div_cancel₀ _ hC_pos.ne',
        ← asympBoundConst_sq_eq_stolarsky_mul_powerAsympConst]
      ring
    rw [← mul_assoc, hcoeff, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2
    push_cast; ring
  rw [hprod_eq] at h1
  have hsq := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (sphericalCapDiscrepancy_nonneg x),
    Real.sqrt_sq (mul_nonneg (by linarith) (by positivity))] at hsq

/-- **Complete-lattice `liminf` form of the spherical cap discrepancy asymptotic lower bound**
(`\label{eq:c.d.***}`, line 808): for every $d \ge 2$,
$$\liminf_{N \to \infty} \inf_{\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d}
  N^{\frac{1}{2} + \frac{1}{2d}} D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge c_d^{***}.$$ -/
theorem asympBoundConst_le_liminf {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal (asympBoundConst d) ≤
      liminf
        (fun N : ℕ ↦
          ⨅ x : Fin N → SpherePt d,
            ENNReal.ofReal
              ((N : ℝ) ^ ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) * sphericalCapDiscrepancy x))
        atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; exact zero_le
  lift r to ℝ≥0 using ne_top_of_lt hr
  have hr_lt_real : (r : ℝ) < asympBoundConst d :=
    (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hr
  set ε : ℝ := asympBoundConst d - (r : ℝ)
  have hε_pos : 0 < ε := sub_pos.mpr hr_lt_real
  have hev := eventually_sphericalCapDiscrepancy_ge_asympBoundConst hd hε_pos
  have hev_enn : ∀ᶠ N : ℕ in atTop,
      (r : ℝ≥0∞) ≤
        ⨅ x : Fin N → SpherePt d,
          ENNReal.ofReal
            ((N : ℝ) ^ ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) * sphericalCapDiscrepancy x) := by
    filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    refine le_iInf fun x ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx := hN x
    have hr_eq : asympBoundConst d - ε = (r : ℝ) := by dsimp only [ε]; ring
    rw [hr_eq] at hx
    calc (r : ℝ)
        = ((r : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * (d : ℝ)))) *
            (N : ℝ) ^ ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos,
            show -(1 / 2 : ℝ) - 1 / (2 * (d : ℝ)) + ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) = 0 by ring,
            Real.rpow_zero, mul_one]
      _ ≤ sphericalCapDiscrepancy x * (N : ℝ) ^ ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hx (Real.rpow_pos_of_pos hN_pos _).le
      _ = (N : ℝ) ^ ((1 / 2 : ℝ) + 1 / (2 * (d : ℝ))) * sphericalCapDiscrepancy x := mul_comm _ _
  have hle_liminf := liminf_le_liminf hev_enn
  rwa [liminf_const] at hle_liminf

/-! ### Section 4: Surface-area representations and closed-form constants ($d = 2, 4, 8, 24$) -/

/-- Surface-area representation of $c_{\alpha, d}^{\mathrm{asymp}}$ (`\label{eq:c.d.s.asymp}`,
line 1428): for $d \ge 1$,
$$c_{\alpha, d}^{\mathrm{asymp}}
  = \big(\omega_d\big)^{\frac{\alpha}{d}} \frac{1}{\Gamma(1 - \frac{\alpha}{2})}
    \frac{1}{1 + \frac{\alpha}{d}} \frac{1}{\pi^{\frac{\alpha}{2}}}.$$ -/
theorem powerAsympConst_eq_roundSphereVolume (α : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    powerAsympConst α d =
      (TauCeti.roundSphereVolume d) ^ (α / (d : ℝ)) *
        (1 / Real.Gamma (1 - α / 2)) *
        (1 / (1 + α / (d : ℝ))) *
        (1 / Real.pi ^ (α / 2)) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [powerAsympConst_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    Real.Gamma_one_half_eq]
  have hp1 : 2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) =
      (2 * Real.sqrt Real.pi / Real.Gamma (((d : ℝ) + 1) / 2)) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow,
      show (((d : ℝ) + 1) / 2) = (1 / 2 : ℝ) + (d : ℝ) / 2 by ring,
      Real.rpow_add Real.pi_pos]
    ring
  rw [hp1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul Real.pi_pos.le,
    show ((d : ℝ) / 2) * (α / (d : ℝ)) = α / 2 by field_simp [hd_pos.ne']]
  have hpi_r : Real.pi ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hpi_r]

/-- Exact evaluation $c_{\alpha, 2}^{\mathrm{asymp}} = \frac{1}{\Gamma(1 - \alpha/2)}
\frac{2^\alpha}{1 + \alpha/2}$ on $\mathbb{S}^2$ (`\label{eq:c.2.s.asymp}`, line 1434). -/
theorem powerAsympConst_two (α : ℝ) :
    powerAsympConst α 2 = (1 / Real.Gamma (1 - α / 2)) * ((2 : ℝ) ^ α / (1 + α / 2)) := by
  rw [powerAsympConst_def, Nat.cast_ofNat,
    show (2 + 1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  have hG1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hdiv : 2 * Real.Gamma (1 / 2 : ℝ) / ((1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ)) = 4 := by
    field_simp [hG1]; norm_num
  rw [hdiv, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
    ← Real.rpow_mul two_pos.le, show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring]
  ring

/-- Surface-area representation of $c_d^{***}$ (Section 5.3, line 998): for $d \ge 1$,
$$c_d^{***} = \sqrt{C_d \, \big(\omega_d\big)^{\frac{1}{d}} \frac{1}{\pi}
  \frac{1}{1 + \frac{1}{d}}}.$$ -/
theorem asympBoundConst_eq_roundSphereVolume {d : ℕ} (hd : 1 ≤ d) :
    asympBoundConst d =
      Real.sqrt
        (stolarskyConst d * (TauCeti.roundSphereVolume d) ^ (1 / (d : ℝ)) *
          (1 / Real.pi) * (1 / (1 + 1 / (d : ℝ)))) := by
  have hpos := (asympBoundConst_pos hd).le
  rw [← Real.sqrt_sq hpos, asympBoundConst_sq_eq_stolarsky_mul_powerAsympConst,
    powerAsympConst_eq_roundSphereVolume 1 hd,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  congr 1
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, Real.pi_pos.ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- Exact closed form $c_2^{***} = \frac{1}{\sqrt{3\sqrt{\pi}}}$ (`\label{eq:c.2.***}`,
line 818). -/
theorem asympBoundConst_two :
    asympBoundConst 2 = 1 / Real.sqrt (3 * Real.sqrt Real.pi) := by
  have hpos := (asympBoundConst_pos (d := 2) (by norm_num)).le
  have hrhs : 1 / Real.sqrt (3 * Real.sqrt Real.pi) =
      Real.sqrt (1 / (3 * Real.sqrt Real.pi)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [← Real.sqrt_sq hpos, asympBoundConst_sq_eq_stolarsky_mul_powerAsympConst,
    stolarskyConst_two, powerAsympConst_two 1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq, Real.rpow_one, hrhs]
  congr 1
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hnum : (2 : ℝ) / (1 + 1 / 2) = 4 / 3 := by norm_num
  rw [hnum]
  field_simp [hpi]

private lemma asympBoundConst_two_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    (asympBoundConst (2 * m)) ^ (4 * m) * Real.pi ^ m =
      2 * (pochhammer (1 / 2) m) ^ (2 * m - 1) /
        (((2 * (m : ℝ) + 1) * ((m - 1)! : ℝ)) ^ (2 * m)) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq := asympBoundConst_sq_eq_stolarsky_mul_powerAsympConst (2 * m)
  have hpow4 : (asympBoundConst (2 * m)) ^ (4 * m) =
      ((asympBoundConst (2 * m)) ^ 2) ^ (2 * m) := by
    rw [← pow_mul, show 2 * (2 * m) = 4 * m by omega]
  have hGm_half : Real.Gamma (((2 * m : ℕ) + 1 : ℝ) / 2) =
      pochhammer (1 / 2) m * Real.sqrt Real.pi := by
    have hp := pochhammer_eq_gamma_div_gamma (a := 1 / 2) m (fun k _ ↦ by positivity)
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + (m : ℝ) = ((2 * m : ℕ) + 1 : ℝ) / 2 by
      push_cast; ring] at hp
    rw [hp, div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hGm_int : Real.Gamma ((2 * m : ℕ) / (2 : ℝ)) = ((m - 1)! : ℝ) := by
    have hm_sub : ((2 * m : ℕ) : ℝ) / 2 = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one]; ring
    rw [hm_sub, Real.Gamma_nat_eq_factorial]
  have hC : stolarskyConst (2 * m) =
      pochhammer (1 / 2) m / (2 * (m : ℝ) * ((m - 1)! : ℝ)) := by
    rw [stolarskyConst_def, hGm_half, hGm_int, Nat.cast_mul, Nat.cast_ofNat]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac : ((m - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm_pos.ne', hpi, hfac]
  have hp1 : powerAsympConst 1 (2 * m) =
      (1 / Real.sqrt Real.pi) * (2 * (m : ℝ) / (2 * (m : ℝ) + 1)) *
        (2 / pochhammer (1 / 2) m) ^ (1 / (2 * (m : ℝ))) := by
    rw [powerAsympConst_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      hGm_half, Nat.cast_mul, Nat.cast_ofNat]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1 : 2 * Real.sqrt Real.pi / (pochhammer (1 / 2) m * Real.sqrt Real.pi) =
        2 / pochhammer (1 / 2) m := by
      field_simp [hpi, (pochhammer_pos (a := 1 / 2) (by norm_num) m).ne']
    have h2 : 1 / (1 + 1 / (2 * (m : ℝ))) = 2 * (m : ℝ) / (2 * (m : ℝ) + 1) := by
      field_simp [hm_pos.ne', (by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
    rw [h1, h2]
  rw [hpow4, hsq, hC, hp1]
  have hprod_in : (pochhammer (1 / 2) m / (2 * (m : ℝ) * ((m - 1)! : ℝ))) *
      ((1 / Real.sqrt Real.pi) * (2 * (m : ℝ) / (2 * (m : ℝ) + 1)) *
        (2 / pochhammer (1 / 2) m) ^ (1 / (2 * (m : ℝ)))) =
      (pochhammer (1 / 2) m / ((2 * (m : ℝ) + 1) * ((m - 1)! : ℝ) * Real.sqrt Real.pi)) *
        (2 / pochhammer (1 / 2) m) ^ (1 / (2 * (m : ℝ))) := by
    have hfac : ((m - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hm_pos.ne', hfac, hpi, (by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
  rw [hprod_in, mul_pow, div_pow, mul_pow,
    show (Real.sqrt Real.pi) ^ (2 * m) = Real.pi ^ m by
      rw [pow_mul, Real.sq_sqrt Real.pi_pos.le],
    ← Real.rpow_natCast ((2 / pochhammer (1 / 2) m) ^ _),
    ← Real.rpow_mul (div_nonneg two_pos.le (pochhammer_pos (a := 1 / 2) (by norm_num) m).le),
    show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by
      rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm_pos.ne'],
    Real.rpow_one]
  have hp_ne : pochhammer (1 / 2) m ≠ 0 := (pochhammer_pos (by norm_num) m).ne'
  have hp_pow : (pochhammer (1 / 2) m) ^ (2 * m) =
      pochhammer (1 / 2) m * (pochhammer (1 / 2) m) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
  have hpi_pow : Real.pi ^ m ≠ 0 := pow_ne_zero m Real.pi_pos.ne'
  have hden_ne : ((2 * (m : ℝ) + 1) * ((m - 1)! : ℝ)) ^ (2 * m) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  rw [hp_pow]
  field_simp [hp_ne, hpi_pow, hden_ne]

/-- Exact closed form $c_4^{***} = \frac{3^{3/8}}{2^{5/8}\sqrt{5}\,\pi^{1/4}}$ (Section 5.3.2,
line 1049). -/
theorem asympBoundConst_four :
    asympBoundConst 4 =
      (3 : ℝ) ^ ((3 : ℝ) / 8) /
        ((2 : ℝ) ^ ((5 : ℝ) / 8) * Real.sqrt 5 * Real.pi ^ ((1 : ℝ) / 4)) := by
  have hlhs_nn := (asympBoundConst_pos (d := 4) (by norm_num)).le
  have hrhs_nn : 0 ≤ (3 : ℝ) ^ ((3 : ℝ) / 8) /
      ((2 : ℝ) ^ ((5 : ℝ) / 8) * Real.sqrt 5 * Real.pi ^ ((1 : ℝ) / 4)) := by positivity
  rw [← pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : 8 ≠ 0)]
  have hid := asympBoundConst_two_mul_pow (m := 2) (by norm_num)
  have hp2 : pochhammer (1 / 2) 2 = 3 / 4 := by
    rw [pochhammer_succ, pochhammer_one]; norm_num
  rw [show 2 * 2 = 4 by rfl, show 4 * 2 = 8 by rfl, hp2] at hid
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  have hlhs_val : (asympBoundConst 4) ^ 8 = (27 / 20000 : ℝ) / Real.pi ^ 2 := by
    rw [eq_div_iff hpi2, hid]
    norm_num
  rw [hlhs_val, div_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    show (Real.sqrt 5) ^ 8 = ((Real.sqrt 5) ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
  norm_num
  rw [div_div]

/-- Exact closed form $c_8^{***} = \frac{35^{7/16}}{12 \cdot 2^{3/16} \cdot 3^{1/16} \, \pi^{1/4}}$
(Section 5.3.3, line 1071). -/
theorem asympBoundConst_eight :
    asympBoundConst 8 =
      (35 : ℝ) ^ ((7 : ℝ) / 16) /
        (12 * (2 : ℝ) ^ ((3 : ℝ) / 16) * (3 : ℝ) ^ ((1 : ℝ) / 16) *
          Real.pi ^ ((1 : ℝ) / 4)) := by
  have hlhs_nn := (asympBoundConst_pos (d := 8) (by norm_num)).le
  have hrhs_nn : 0 ≤ (35 : ℝ) ^ ((7 : ℝ) / 16) /
      (12 * (2 : ℝ) ^ ((3 : ℝ) / 16) * (3 : ℝ) ^ ((1 : ℝ) / 16) *
        Real.pi ^ ((1 : ℝ) / 4)) := by positivity
  rw [← pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : 16 ≠ 0)]
  have hid := asympBoundConst_two_mul_pow (m := 4) (by norm_num)
  have hp4 : pochhammer (1 / 2) 4 = 105 / 16 := by
    iterate 3 rw [pochhammer_succ]
    rw [pochhammer_one]
    norm_num
  rw [show 2 * 4 = 8 by rfl, show 4 * 4 = 16 by rfl, hp4] at hid
  have hpi4 : Real.pi ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_pos.ne'
  have hlhs_val : (asympBoundConst 8) ^ 16 =
      ((35 : ℝ) ^ 7 / ((12 : ℝ) ^ 16 * (2 : ℝ) ^ 3 * 3)) / Real.pi ^ 4 := by
    rw [eq_div_iff hpi4, hid]
    norm_num [Nat.factorial]
  rw [hlhs_val, div_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((35 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
  norm_num
  rw [div_div]

/-- Exact closed form
$$c_{24}^{***} = \frac{3^{19/48} \cdot 7^{11/24} \cdot 96577^{23/48}}
  {2560 \cdot 2^{35/48} \cdot 5^{1/24} \cdot 11^{1/48} \, \pi^{1/4}}$$
(Section 5.3.3, line 1079). -/
theorem asympBoundConst_twentyFour :
    asympBoundConst 24 =
      ((3 : ℝ) ^ ((19 : ℝ) / 48) * (7 : ℝ) ^ ((11 : ℝ) / 24) *
          (96577 : ℝ) ^ ((23 : ℝ) / 48)) /
        (2560 * (2 : ℝ) ^ ((35 : ℝ) / 48) * (5 : ℝ) ^ ((1 : ℝ) / 24) *
          (11 : ℝ) ^ ((1 : ℝ) / 48) * Real.pi ^ ((1 : ℝ) / 4)) := by
  have hlhs_nn := (asympBoundConst_pos (d := 24) (by norm_num)).le
  have hrhs_nn : 0 ≤ ((3 : ℝ) ^ ((19 : ℝ) / 48) * (7 : ℝ) ^ ((11 : ℝ) / 24) *
          (96577 : ℝ) ^ ((23 : ℝ) / 48)) /
        (2560 * (2 : ℝ) ^ ((35 : ℝ) / 48) * (5 : ℝ) ^ ((1 : ℝ) / 24) *
          (11 : ℝ) ^ ((1 : ℝ) / 48) * Real.pi ^ ((1 : ℝ) / 4)) := by positivity
  rw [← pow_left_inj₀ hlhs_nn hrhs_nn (by norm_num : 48 ≠ 0)]
  have hid := asympBoundConst_two_mul_pow (m := 12) (by norm_num)
  have hp12 : pochhammer (1 / 2) 12 = 316234143225 / 4096 := by
    iterate 11 rw [pochhammer_succ]
    rw [pochhammer_one]
    norm_num
  rw [show 2 * 12 = 24 by rfl, show 4 * 12 = 48 by rfl, hp12] at hid
  have hpi12 : Real.pi ^ 12 ≠ 0 := pow_ne_zero 12 Real.pi_pos.ne'
  have hlhs_val : (asympBoundConst 24) ^ 48 =
      (((3 : ℝ) ^ 19 * (7 : ℝ) ^ 22 * (96577 : ℝ) ^ 23) /
        ((2560 : ℝ) ^ 48 * (2 : ℝ) ^ 35 * (5 : ℝ) ^ 2 * 11)) / Real.pi ^ 12 := by
    rw [eq_div_iff hpi12, hid]
    norm_num [Nat.factorial]
  rw [hlhs_val, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((7 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((96577 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((5 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((11 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
  norm_num
  rw [div_div]

end Papers.arxiv_2502_15984


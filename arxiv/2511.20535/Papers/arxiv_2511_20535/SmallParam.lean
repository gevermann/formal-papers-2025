module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jéfferson L. R. Bastos, Danilo Caprio,
   Oyran Raizzaro, "Backward Julia sets for a class of p-adic Hénon like maps",
   arXiv:2511.20535 (v1), https://arxiv.org/abs/2511.20535. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20535.Defs

import Mathlib.NumberTheory.Padics.Hensel

/-!
# Backward Julia Sets of $p$-adic Hénon-like Maps for $\|c\|_p < 1$ and $\|c\|_p = 1$

Formalization of the small-parameter ($\|c\|_p < 1$) and unit-parameter ($\|c\|_p = 1$)
classifications of the backward filled Julia set $\mathcal{K}^-(f_c)$ of
$f_c(x, y) = (x y + c, x)$ over $\mathbb{Q}_p^2$ from Bastos, Caprio, and Raizzaro
(`arXiv:2511.20535v1`), under standard Lean axioms.

## Main declarations

- **Small-parameter ($\|c\|_p < 1$)**:
  - `backwardStep_mapsTo_unitSphereSet`, `unitSphereSet_subset_backwardJuliaSet`, and
    `paramSphereSet_inter_backwardJuliaSet_nonempty` (via Hensel's lemma on $X^2 - (1 - 4 c)$).
  - `smallParam_partition`, `smallParamA_mapsTo`, `smallParamA5_iterate_two_mapsTo`,
    `tendsto_norm_smallParamA`, `tendsto_norm_smallParamB`, and `tendsto_norm_smallParamP`.
  - `backwardJuliaSet_of_norm_lt_one` and witnesses `remark1_escape_witness`,
    `remark1_bounded_witness`.
- **Unit-parameter ($\|c\|_p = 1$)**:
  - `unitParamF_mapsTo_unitParamG`, `unitParamG_mapsTo_unitParamH`,
    `unitParamH_mapsTo_unitParamG`, `tendsto_norm_unitParamG`, `tendsto_norm_unitParamFGH`,
    and `unitParamFGH_disjoint_backwardJuliaSet`.
  - `unitParamM_mapsTo`, `unitParamMUnion_disjoint_backwardJuliaSet`, `unitParamM_eq_rpow`,
    and `unitParam_partition`.
  - `backwardJuliaSet_subset_of_norm_eq_one` and witnesses `remark3_escape_witness`,
    `remark3_bounded_witness`.

## Source correspondence

- `artigo_24_11_2025.tex`: Sections 3, 4, and 6
  (Theorems `theokmenosmenor` and `teokmenosum`, Remarks 1 and 3, Lemmas `lemmaA`, `lemmaB`,
  and the inner-region and unit-parameter escape lemmas).

## Formalization Notes

- For `‖c‖ < 1`, the source proof of `lemmaA` asserts $f^{-2}(A_5) \subset A_2$ and omits `c ≠ 0`
  in claiming $R \cap \mathcal{K}^- \neq \emptyset$. Here `smallParamA5_iterate_two_mapsTo` proves
  $f^{-2}(A_5) \subseteq A_2 \cup A_5$, `tendsto_norm_smallParamA` handles the $A_5 \leftrightarrow
  A_6$ oscillation for all $c$ (including $c = 0$), and
  `paramSphereSet_inter_backwardJuliaSet_nonempty` takes `c ≠ 0`.
- For `‖c‖ = 1` and `p = 2`, the escape witness $(-1, -p)$ has $|2|_2 = 1/2$, so
  `remark3_escape_witness` assumes `p ≠ 2`.
-/

@[expose] public section

namespace Papers.arxiv_2511_20535

open Filter Topology

section Helpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma one_add_inv_goldenRatio : 1 + (Real.goldenRatio)⁻¹ = Real.goldenRatio := by
  have hne := Real.goldenRatio_ne_zero; apply mul_right_cancel₀ hne
  rw [add_mul, one_mul, inv_mul_cancel₀ hne, ← sq, Real.goldenRatio_sq, add_comm]

private lemma mul_rpow_inv_goldenRatio {a : ℝ} (ha : 0 < a) :
    a * a ^ (Real.goldenRatio)⁻¹ = a ^ Real.goldenRatio := by
  nth_rw 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha, one_add_inv_goldenRatio]

private lemma norm_rpow_inv_goldenRatio_lt_one {x : ℚ_[p]} (hx1 : ‖x‖ < 1) :
    ‖x‖ ^ (Real.goldenRatio)⁻¹ < 1 := by
  simpa using Real.rpow_lt_rpow (norm_nonneg x) hx1 (inv_pos.mpr Real.goldenRatio_pos)

private lemma one_lt_norm_rpow_inv_goldenRatio {x : ℚ_[p]} (hx1 : 1 < ‖x‖) :
    1 < ‖x‖ ^ (Real.goldenRatio)⁻¹ := by
  simpa using Real.rpow_lt_rpow zero_le_one hx1 (inv_pos.mpr Real.goldenRatio_pos)

private lemma norm_lt_rpow_inv_goldenRatio_iff {x y : ℚ_[p]} (hy0 : y ≠ 0) :
    ‖y‖ < ‖x‖ ^ (Real.goldenRatio)⁻¹ ↔ ‖y‖ * ‖y‖ ^ (Real.goldenRatio)⁻¹ < ‖x‖ := by
  rw [mul_rpow_inv_goldenRatio (norm_pos_iff.mpr hy0),
    Real.lt_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) Real.goldenRatio_pos]

private lemma rpow_inv_goldenRatio_lt_norm_iff {x y : ℚ_[p]} (hy0 : y ≠ 0) :
    ‖x‖ ^ (Real.goldenRatio)⁻¹ < ‖y‖ ↔ ‖x‖ < ‖y‖ * ‖y‖ ^ (Real.goldenRatio)⁻¹ := by
  rw [mul_rpow_inv_goldenRatio (norm_pos_iff.mpr hy0),
    Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) (norm_nonneg _) Real.goldenRatio_pos]

private lemma norm_lt_self_rpow_inv_goldenRatio {x : ℚ_[p]} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    ‖x‖ < ‖x‖ ^ (Real.goldenRatio)⁻¹ := by
  calc ‖x‖ = ‖x‖ ^ (1 : ℝ) := (Real.rpow_one ‖x‖).symm
    _ < ‖x‖ ^ (Real.goldenRatio)⁻¹ := Real.rpow_lt_rpow_of_exponent_gt
        (norm_pos_iff.mpr hx0) hx1 (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)

private lemma valuation_neg_of_one_lt_norm {x : ℚ_[p]} (hx : 1 < ‖x‖) : x.valuation < 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; linarith
  rw [Padic.norm_eq_zpow_neg_valuation hx0, ← zpow_zero (p : ℝ),
    zpow_lt_zpow_iff_right₀ (mod_cast hp.out.one_lt)] at hx; omega

private lemma valuation_pos_of_norm_lt_one {x : ℚ_[p]} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    0 < x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx0, ← zpow_zero (p : ℝ),
    zpow_lt_zpow_iff_right₀ (mod_cast hp.out.one_lt)] at hx; omega

private lemma valuation_backwardStep_snd_of_norm_lt {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hy0 : z.2 ≠ 0) (hlt : ‖c‖ < ‖z.1‖) :
    (backwardStep c z).2.valuation = z.1.valuation - z.2.valuation := by
  have hx0 : z.1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hlt; linarith [norm_nonneg c]
  have hxc0 : z.1 - c ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h] at hlt; exact lt_irrefl _ hlt
  have hnorm : ‖z.1 - c‖ = ‖z.1‖ := by
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hlt.ne'), norm_neg,
      max_eq_left hlt.le]
  rw [Padic.norm_eq_zpow_neg_valuation hxc0, Padic.norm_eq_zpow_neg_valuation hx0] at hnorm
  have hv := zpow_right_inj₀ (mod_cast hp.out.pos : (0 : ℝ) < p)
    (mod_cast hp.out.ne_one : (p : ℝ) ≠ 1) |>.mp hnorm
  rw [backwardStep_snd, div_eq_mul_inv, Padic.valuation_mul hxc0 (inv_ne_zero hy0),
    Padic.valuation_inv]; omega

private lemma tendsto_norm_shift {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (k : ℕ)
    (ht : Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] ((backwardStep c)^[k] z)‖) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop :=
  (tendsto_add_atTop_iff_nat k).mp (ht.congr fun n ↦ by rw [Function.iterate_add_apply])

private lemma tendsto_pow_div_two {a r : ℝ} (ha : 0 < a) (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ a * r ^ (n / 2)) atTop atTop :=
  ((tendsto_pow_atTop_atTop_of_one_lt hr).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun _ hn ↦ by omega⟩)).const_mul_atTop ha

private lemma norm_two_eq_one_of_ne_two (hp2 : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have h2 : (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) := by norm_cast
  rw [h2, Padic.norm_natCast_eq_one_iff]
  exact hp.out.coprime_iff_not_dvd.mpr fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out
    Nat.prime_two).mp hd)

private lemma nat_le_two_pow (t : ℕ) : (t : ℤ) ≤ (2 : ℤ) ^ t := by
  induction t with | zero => norm_num | succ t iht =>
    have : (1 : ℤ) ≤ (2 : ℤ) ^ t := one_le_pow₀ (by omega); rw [pow_succ]; omega

private lemma nat_le_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : (m : ℤ) ≤ (2 : ℤ) ^ m - 1 := by
  have h : ∀ r : ℕ, 2 ≤ r → (r : ℤ) + 1 ≤ (2 : ℤ) ^ r := fun r hr ↦ by
    induction r with | zero => omega | succ r ihr =>
      rcases eq_or_lt_of_le hr with h2 | _
      · have : r = 1 := by omega
        subst this; norm_num
      · have := ihr (by omega); rw [pow_succ]; omega
  linarith [h m hm]

private lemma nat_le_two_pow_pred {m : ℕ} (hm : 1 ≤ m) : (m : ℤ) ≤ (2 : ℤ) ^ (m - 1) := by
  rcases m with _ | _ | m
  · omega
  · norm_num
  · rw [show m + 2 - 1 = m + 1 by omega]
    have h : (m : ℤ) + 2 ≤ (2 : ℤ) ^ (m + 1) := by
      induction m with | zero => norm_num | succ m ihm =>
        have := nat_le_two_pow m; rw [pow_succ] at *; omega
    push_cast; linarith

private lemma fib_add (k : ℕ) : paperFib k + paperFib (k + 1) = paperFib (k + 2) :=
  (add_comm _ _).trans (paperFib_add_two k).symm

private lemma norm_backwardStep_zpow_of_lt {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} {ec b : ℤ}
    (hp_pos : (0 : ℝ) < p) (hc : ‖c‖ = (p : ℝ) ^ ec) (hz1 : ‖z.1‖ < ‖c‖)
    (hz2 : ‖z.2‖ = (p : ℝ) ^ b) : ‖(backwardStep c z).2‖ = (p : ℝ) ^ (ec - b) := by
  rw [norm_backwardStep_snd_of_lt_norm hz1, hc, hz2, ← zpow_sub₀ hp_pos.ne']

private lemma norm_backwardStep_zpow_of_gt {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} {a b : ℤ}
    (hp_pos : (0 : ℝ) < p) (hz1 : ‖c‖ < ‖z.1‖) (ha : ‖z.1‖ = (p : ℝ) ^ a)
    (hz2 : ‖z.2‖ = (p : ℝ) ^ b) : ‖(backwardStep c z).2‖ = (p : ℝ) ^ (a - b) := by
  rw [norm_backwardStep_snd_of_norm_lt hz1, ha, hz2, ← zpow_sub₀ hp_pos.ne']

end Helpers

/-! ### Section 4: Small Parameter (`‖c‖ < 1`) -/

section SmallParam

variable {p : ℕ} [hp : Fact p.Prime]

/-- The unit sphere `unitSphereSet c` is backward-invariant when `‖c‖ < 1`. -/
theorem backwardStep_mapsTo_unitSphereSet {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (unitSphereSet c) (unitSphereSet c) := by
  intro z hz; rcases (mem_unitSphereSet_iff c z).mp hz with ⟨hzQ, hx1, hy1⟩
  refine (mem_unitSphereSet_iff c _).mpr ⟨backwardStep_mem_backwardDomain hzQ,
    by simpa [backwardStep_fst] using hy1, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt (hx1.symm ▸ hc), hx1, hy1, div_one]

/-- For `‖c‖ < 1`, the unit sphere `unitSphereSet c` is contained in `backwardJuliaSet c`. -/
theorem unitSphereSet_subset_backwardJuliaSet {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    unitSphereSet c ⊆ backwardJuliaSet c := by
  refine subset_backwardJuliaSet_of_mapsTo_isBounded
    (fun _ hz ↦ ((mem_unitSphereSet_iff c _).mp hz).1) (backwardStep_mapsTo_unitSphereSet hc) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℚ_[p] × ℚ_[p])) (r := 1)).subset fun z hz ↦ ?_
  rw [mem_unitSphereSet_iff] at hz; rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖z.1‖ ‖z.2‖ ≤ 1; rw [hz.2.1, hz.2.2, max_self]

/-- For nonzero `c` with `‖c‖ < 1`, Hensel's lemma produces a fixed point of `henonLikeMap c`
inside `paramSphereSet c ∩ backwardJuliaSet c`. -/
theorem paramSphereSet_inter_backwardJuliaSet_nonempty {c : ℚ_[p]} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    (paramSphereSet c ∩ backwardJuliaSet c).Nonempty := by
  let cZ : ℤ_[p] := ⟨c, hc.le⟩
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C (1 - 4 * cZ)
  have hF_deriv : F.derivative = 2 * Polynomial.X := by simp [F, Polynomial.derivative_C]; ring
  have h2_ne : (2 : ℤ_[p]) ≠ 0 := fun h0 ↦ absurd (congrArg ((↑) : ℤ_[p] → ℚ_[p]) h0) (by norm_num)
  have hF_eval_one : F.aeval (1 : ℤ_[p]) = 4 * cZ := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, one_pow]; ring
  have hF_deriv_one : F.derivative.aeval (1 : ℤ_[p]) = 2 := by simp [hF_deriv]
  have hnorm_hensel : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hF_eval_one, hF_deriv_one, show (4 : ℤ_[p]) = (2 : ℤ_[p]) ^ 2 by norm_num, norm_mul,
      norm_pow]
    change ‖(2 : ℤ_[p])‖ ^ 2 * ‖c‖ < ‖(2 : ℤ_[p])‖ ^ 2
    exact mul_lt_of_lt_one_right (sq_pos_of_pos (norm_pos_iff.mpr h2_ne)) hc
  obtain ⟨qZ, hq_root, hq_dist, _⟩ := hensels_lemma hnorm_hensel
  rw [hF_deriv_one] at hq_dist; let q : ℚ_[p] := (qZ : ℚ_[p])
  have hq_sq : q ^ 2 = 1 - 4 * c := by
    have h0 : F.aeval qZ = 0 := hq_root
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply] at h0
    have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h0; push_cast at hcoe; exact sub_eq_zero.mp hcoe
  have h1q_norm : ‖1 + q‖ = ‖(2 : ℚ_[p])‖ := by
    have hsub : ‖q - 1‖ < ‖(2 : ℚ_[p])‖ := hq_dist
    rw [show (1 : ℚ_[p]) + q = 2 + (q - 1) by ring,
      Padic.add_eq_max_of_ne hsub.ne', max_eq_left hsub.le]
  let a : ℚ_[p] := (1 - q) / 2
  have ha_norm : ‖a‖ = ‖c‖ := by
    have hmul : a * (1 + q) = 2 * c := by
      dsimp [a]; calc ((1 - q) / 2) * (1 + q) = (1 - q ^ 2) / 2 := by ring
        _ = 2 * c := by rw [hq_sq]; ring
    have hnorm_eq : ‖a‖ * ‖(2 : ℚ_[p])‖ = ‖c‖ * ‖(2 : ℚ_[p])‖ := by
      nth_rw 1 [← h1q_norm]; rw [← norm_mul, hmul, norm_mul, mul_comm]
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (by norm_num)) hnorm_eq
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha_norm.symm ▸ norm_ne_zero_iff.mpr hc0)
  have hback_fix : backwardStep c (a, a) = (a, a) := by
    have hfix := (isFixedPt_henonLikeMap_iff_of_sq_eq hq_sq (a, a)).mpr (Or.inl rfl)
    calc backwardStep c (a, a) = backwardStep c (henonLikeMap c (a, a)) := by rw [hfix]
      _ = (a, a) := backwardStep_henonLikeMap_of_fst_ne_zero ha_ne
  have hiter : ∀ n : ℕ, (backwardStep c)^[n] (a, a) = (a, a) :=
    fun n ↦ Function.IsFixedPt.iterate hback_fix n
  have hQ : (a, a) ∈ backwardDomain c :=
    (mem_backwardDomain_iff c (a, a)).mpr fun n ↦ by rw [hiter n]; exact ha_ne
  refine ⟨(a, a), (mem_paramSphereSet_iff c _).mpr ⟨hQ, ha_norm, ha_norm⟩, ?_⟩
  rw [mem_backwardJuliaSet_iff_range]
  refine ⟨hQ, (Set.finite_singleton (a, a)).isBounded.subset ?_⟩
  rintro _ ⟨n, rfl⟩; simp only [Set.mem_singleton_iff]; exact hiter n

/-! #### Small-parameter sub-partition sets and escape lemmas -/

private def smallParamA1 (c : ℚ_[p]) := {z ∈ backwardDomain c | ‖z.1‖ ≤ ‖c‖ ∧ 1 ≤ ‖z.2‖}
private def smallParamA2 (c : ℚ_[p]) := {z ∈ backwardDomain c | 1 ≤ ‖z.1‖ ∧ ‖z.2‖ ≤ ‖c‖}
private def smallParamA3 (c : ℚ_[p]) := {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ ‖z.2‖ = 1}
private def smallParamA4 (c : ℚ_[p]) := {z ∈ backwardDomain c | ‖z.1‖ = 1 ∧ 1 < ‖z.2‖}
private def smallParamA5 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | 1 ≤ ‖z.1‖ ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1}
private def smallParamA6 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ 1 ≤ ‖z.2‖}
private def smallParamB1 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ < ‖z.1‖ ^ (Real.goldenRatio)⁻¹}
private def smallParamB2 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ ‖z.1‖ ^ (Real.goldenRatio)⁻¹ < ‖z.2‖}
private def smallParamP1 (c : ℚ_[p]) := {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ ‖z.2‖ ≤ ‖c‖}
private def smallParamP2 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ ‖z.2‖ ≤ ‖c‖}
private def smallParamP3 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1}
private def smallParamP4 (c : ℚ_[p]) := {z ∈ backwardDomain c |
  ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < ‖z.1‖ ^ (Real.goldenRatio)⁻¹}
private def smallParamP5 (c : ℚ_[p]) := {z ∈ backwardDomain c |
  ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ ‖z.1‖ ^ (Real.goldenRatio)⁻¹ < ‖z.2‖ ∧ ‖z.2‖ < 1}
private def smallParamP6 (c : ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ = ‖c‖ ∧ (‖z.2‖ < ‖c‖ ∨ (‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1))}

/-- Partition of `backwardDomain c` into `A`, `B`, `P`, `R`, and `Z`. -/
theorem smallParam_partition (c : ℚ_[p]) :
    backwardDomain c =
      smallParamA c ∪ smallParamB c ∪ smallParamP c ∪ paramSphereSet c ∪ unitSphereSet c := by
  ext z; simp only [Set.mem_union, mem_smallParamA_iff, mem_smallParamB_iff, mem_smallParamP_iff,
    mem_paramSphereSet_iff, mem_unitSphereSet_iff]; tauto

private lemma smallParamA_eq_union {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    smallParamA c =
      smallParamA1 c ∪ smallParamA2 c ∪ smallParamA3 c ∪
        smallParamA4 c ∪ smallParamA5 c ∪ smallParamA6 c := by
  ext z
  simp only [Set.mem_union, Set.mem_sep_iff, smallParamA1, smallParamA2, smallParamA3,
    smallParamA4, smallParamA5, smallParamA6, mem_smallParamA_iff, mem_smallParamB_iff,
    mem_smallParamP_iff, mem_paramSphereSet_iff, mem_unitSphereSet_iff]
  constructor
  · rintro ⟨hQ, hnB, hnP, hnR, hnZ⟩
    rcases lt_trichotomy ‖z.1‖ 1 with hx_lt | hx_eq | hx_gt <;>
      rcases lt_trichotomy ‖z.2‖ 1 with hy_lt | hy_eq | hy_gt
    · exfalso; by_cases hR : ‖z.1‖ = ‖c‖ ∧ ‖z.2‖ = ‖c‖
      · exact hnR ⟨hQ, hR⟩
      · exact hnP ⟨hQ, hx_lt, hy_lt, hR⟩
    · by_cases hxc : ‖z.1‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hQ, hxc, hy_eq.ge⟩))))
      · exact Or.inr ⟨hQ, not_le.mp hxc, hx_lt, hy_eq.ge⟩
    · by_cases hxc : ‖z.1‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hQ, hxc, hy_gt.le⟩))))
      · exact Or.inr ⟨hQ, not_le.mp hxc, hx_lt, hy_gt.le⟩
    · by_cases hyc : ‖z.2‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ, hx_eq.ge, hyc⟩))))
      · exact Or.inl (Or.inr ⟨hQ, hx_eq.ge, not_le.mp hyc, hy_lt⟩)
    · exact absurd ⟨hQ, hx_eq, hy_eq⟩ hnZ
    · exact Or.inl (Or.inl (Or.inr ⟨hQ, hx_eq, hy_gt⟩))
    · by_cases hyc : ‖z.2‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ, hx_gt.le, hyc⟩))))
      · exact Or.inl (Or.inr ⟨hQ, hx_gt.le, not_le.mp hyc, hy_lt⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ, hx_gt, hy_eq⟩)))
    · exact absurd ⟨hQ, hx_gt, hy_gt⟩ hnB
  · rintro (((((h | h) | h) | h) | h) | h) <;>
      refine ⟨h.1, ?_, ?_, ?_, ?_⟩ <;> simp only [not_and] <;> intros <;> linarith [h.2.1, h.2.2]

private lemma smallParamA1_mapsTo_A2 {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamA1 c) (smallParamA2 c) := by
  intro z ⟨hQ, hx, hy⟩
  refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst] using hy, ?_⟩
  rw [backwardStep_snd, norm_div, sub_eq_add_neg]
  have hnum : ‖z.1 + -c‖ ≤ ‖c‖ :=
    (Padic.nonarchimedean z.1 (-c)).trans (max_le hx (by simp [norm_neg]))
  exact div_le_of_le_mul₀ (norm_nonneg z.2) (norm_nonneg c)
    (hnum.trans (le_mul_of_one_le_right (norm_nonneg c) hy))

private lemma smallParamA2_mapsTo_A1 {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamA2 c) (smallParamA1 c) := by
  intro z ⟨hQ, hx, hy⟩
  have hy_pos := norm_pos_iff.mpr ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp hQ).1
  refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst] using hy, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt (hc.trans_le hx)]
  exact (one_le_div hy_pos).mpr (hy.trans (hc.le.trans hx))

private lemma smallParamA3_mapsTo_A4 {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamA3 c) (smallParamA4 c) := by
  intro z ⟨hQ, hx, hy⟩
  refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst] using hy, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt (hc.trans hx), hy, div_one]; exact hx

private lemma smallParamA4_mapsTo_A2_union_A5 {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamA4 c) (smallParamA2 c ∪ smallParamA5 c) := by
  intro z ⟨hQ, hx, hy⟩; have hQ' := backwardStep_mem_backwardDomain hQ
  have hx' : 1 ≤ ‖(backwardStep c z).1‖ := by simpa [backwardStep_fst] using hy.le
  have hy' : ‖(backwardStep c z).2‖ < 1 := by
    rw [norm_backwardStep_snd_of_norm_lt (hx.symm ▸ hc), hx, one_div]
    exact inv_lt_one_of_one_lt₀ hy
  by_cases hyc : ‖(backwardStep c z).2‖ ≤ ‖c‖
  · exact Or.inl ⟨hQ', hx', hyc⟩
  · exact Or.inr ⟨hQ', hx', not_le.mp hyc, hy'⟩

private lemma smallParamA5_mapsTo_A6 {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamA5 c) (smallParamA6 c) := by
  intro z ⟨hQ, hx, hyc, hy1⟩
  refine ⟨backwardStep_mem_backwardDomain hQ,
    by simpa [backwardStep_fst] using hyc, by simpa [backwardStep_fst] using hy1, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt (hc.trans_le hx)]
  exact (one_le_div ((norm_nonneg c).trans_lt hyc)).mpr (hy1.le.trans hx)

private lemma smallParamA6_mapsTo_A2_union_A5 {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamA6 c) (smallParamA2 c ∪ smallParamA5 c) := by
  intro z ⟨hQ, hcx, hx1, hy⟩; have hQ' := backwardStep_mem_backwardDomain hQ
  have hx' : 1 ≤ ‖(backwardStep c z).1‖ := by simpa [backwardStep_fst] using hy
  have hy' : ‖(backwardStep c z).2‖ < 1 := by
    rw [norm_backwardStep_snd_of_norm_lt hcx]
    exact (div_le_of_le_mul₀ (norm_nonneg z.2) (norm_nonneg z.1)
      (le_mul_of_one_le_right (norm_nonneg z.1) hy)).trans_lt hx1
  by_cases hyc : ‖(backwardStep c z).2‖ ≤ ‖c‖
  · exact Or.inl ⟨hQ', hx', hyc⟩
  · exact Or.inr ⟨hQ', hx', not_le.mp hyc, hy'⟩

/-- Two-step image of `A_5`: `f^{-2}(A_5) ⊆ A_2 ∪ A_5`. -/
theorem smallParamA5_iterate_two_mapsTo {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo ((backwardStep c)^[2])
      {z ∈ backwardDomain c | 1 ≤ ‖z.1‖ ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1}
      ({z ∈ backwardDomain c | 1 ≤ ‖z.1‖ ∧ ‖z.2‖ ≤ ‖c‖} ∪
        {z ∈ backwardDomain c | 1 ≤ ‖z.1‖ ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1}) :=
  fun _ hz ↦ smallParamA6_mapsTo_A2_union_A5 (smallParamA5_mapsTo_A6 hc hz)

/-- Invariance of `smallParamA c` under `backwardStep c` for `‖c‖ < 1`. -/
theorem smallParamA_mapsTo {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamA c) (smallParamA c) := by
  intro z hz; rw [smallParamA_eq_union hc] at hz ⊢
  rcases hz with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (smallParamA1_mapsTo_A2 h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (smallParamA2_mapsTo_A1 hc h)))))
  · exact Or.inl (Or.inl (Or.inr (smallParamA3_mapsTo_A4 hc h)))
  · rcases smallParamA4_mapsTo_A2_union_A5 hc h with h2 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact Or.inl (Or.inr h5)
  · exact Or.inr (smallParamA5_mapsTo_A6 hc h)
  · rcases smallParamA6_mapsTo_A2_union_A5 h with h2 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · exact Or.inl (Or.inr h5)

private lemma tendsto_norm_smallParamA1 {c : ℚ_[p]} (hc : ‖c‖ < 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ smallParamA1 c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  have hc0 : c ≠ 0 := fun h0 ↦ ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp
    hz.1).2 0 (h0.symm ▸ norm_le_zero_iff.mp (by simpa [h0] using hz.2.1))
  have h1c : 1 < ‖c‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hc0)).mpr hc
  have hstep : ∀ k : ℕ, (backwardStep c)^[2 * k] z ∈ smallParamA1 c ∧
      (‖c‖⁻¹) ^ k ≤ ‖((backwardStep c)^[2 * k] z).2‖ := fun k ↦ by
    induction k with | zero => exact ⟨hz, by simpa using hz.2.2⟩ | succ k ih =>
      rcases ih with ⟨hk1, hk_ge⟩; have hw1 := smallParamA1_mapsTo_A2 hk1
      have hsucc : (backwardStep c)^[2 * (k + 1)] z =
          backwardStep c (backwardStep c ((backwardStep c)^[2 * k] z)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      refine ⟨hsucc ▸ smallParamA2_mapsTo_A1 hc hw1, ?_⟩
      have hw1_snd_pos := norm_pos_iff.mpr
        ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c _).mp hw1.1).1
      rw [hsucc, norm_backwardStep_snd_of_norm_lt (hc.trans_le hw1.2.1), backwardStep_fst,
        pow_succ', ← div_eq_inv_mul]
      exact div_le_div₀ (by positivity) hk_ge hw1_snd_pos hw1.2.2
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_pow_div_two zero_lt_one h1c)
  rw [one_mul]; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ (by decide)]; exact (hstep m).2.trans (le_max_right _ _)
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hfst : ((backwardStep c)^[2 * m + 1] z).1 = ((backwardStep c)^[2 * m] z).2 := by
      rw [Function.iterate_succ_apply', backwardStep_fst]
    exact (hstep m).2.trans (hfst ▸ le_max_left _ _)

private lemma tendsto_norm_smallParamA5 {c : ℚ_[p]} (hc : ‖c‖ < 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ smallParamA5 c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  classical
  by_cases hhit : ∃ k : ℕ, (backwardStep c)^[k] z ∈ smallParamA2 c
  · obtain ⟨k, hk⟩ := hhit; refine tendsto_norm_shift (k + 1) ?_
    rw [Function.iterate_succ_apply']
    exact tendsto_norm_smallParamA1 hc (smallParamA2_mapsTo_A1 hc hk)
  · push Not at hhit
    have hy0_pos := (norm_nonneg c).trans_lt hz.2.2.1
    have hinv_gt := (one_lt_inv₀ hy0_pos).mpr hz.2.2.2
    have hx0_pos := zero_lt_one.trans_le hz.2.1
    have hstep : ∀ m : ℕ, (backwardStep c)^[2 * m] z ∈ smallParamA5 c ∧
        ‖((backwardStep c)^[2 * m] z).2‖ ≤ ‖z.2‖ ∧
        ‖z.1‖ * (‖z.2‖⁻¹) ^ m ≤ ‖((backwardStep c)^[2 * m] z).1‖ := fun m ↦ by
      induction m with | zero => exact ⟨hz, le_rfl, by simp⟩ | succ m ih =>
        rcases ih with ⟨hw_mem, hm_snd_le, hm_fst_ge⟩; set w := (backwardStep c)^[2 * m] z
        have hw_snd_pos := (norm_nonneg c).trans_lt hw_mem.2.2.1
        have hw1 := smallParamA5_mapsTo_A6 hc hw_mem
        have hsucc_eq : (backwardStep c)^[2 * (m + 1)] z = backwardStep c (backwardStep c w) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply',
            Function.iterate_succ_apply']
        have hw2_mem : (backwardStep c)^[2 * (m + 1)] z ∈ smallParamA5 c := by
          rcases smallParamA6_mapsTo_A2_union_A5 hw1 with h2' | h5'
          · exact False.elim (hhit (2 * (m + 1)) (hsucc_eq ▸ h2'))
          · exact hsucc_eq ▸ h5'
        have hw1_snd : ‖(backwardStep c w).2‖ = ‖w.1‖ / ‖w.2‖ :=
          norm_backwardStep_snd_of_norm_lt (hc.trans_le hw_mem.2.1)
        refine ⟨hw2_mem, ?_, ?_⟩
        · rw [hsucc_eq, norm_backwardStep_snd_of_norm_lt hw1.2.1, backwardStep_fst, hw1_snd,
            div_div_eq_mul_div, ← sq]
          exact (div_le_self (sq_nonneg _) hw_mem.2.1).trans
            ((by nlinarith [hw_mem.2.2.2, hw_snd_pos] : ‖w.2‖ ^ 2 ≤ ‖w.2‖).trans hm_snd_le)
        · rw [hsucc_eq, backwardStep_fst, hw1_snd, pow_succ, ← mul_assoc,
            mul_comm (‖z.1‖ * (‖z.2‖⁻¹) ^ m) ‖z.2‖⁻¹, ← div_eq_inv_mul]
          exact div_le_div₀ (by positivity) hm_fst_ge hw_snd_pos hm_snd_le
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_pow_div_two hx0_pos hinv_gt)
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [Nat.mul_div_right _ (by decide)]; exact (hstep m).2.2.trans (le_max_left _ _)
    · rw [show (2 * m + 1) / 2 = m by omega]
      have hge1 : ‖z.1‖ * (‖z.2‖⁻¹) ^ m ≤ ‖z.1‖ * (‖z.2‖⁻¹) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv_gt.le (Nat.le_succ m)) hx0_pos.le
      have hstep_snd : ((backwardStep c)^[2 * m + 1] z).2 =
          ((backwardStep c)^[2 * (m + 1)] z).1 := by
        conv_rhs => rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply',
          backwardStep_fst]
      exact hge1.trans ((hstep (m + 1)).2.2.trans (hstep_snd ▸ le_max_right _ _))

/-- Every point of `smallParamA c` (`‖c‖ < 1`) escapes to infinity in backward norm. -/
theorem tendsto_norm_smallParamA {c : ℚ_[p]} (hc : ‖c‖ < 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ smallParamA c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  have fromA2 : ∀ w ∈ smallParamA2 c ∪ smallParamA5 c,
      Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] w‖) atTop atTop := fun w hw ↦ by
    rcases hw with h2 | h5
    · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
      exact tendsto_norm_smallParamA1 hc (smallParamA2_mapsTo_A1 hc h2)
    · exact tendsto_norm_smallParamA5 hc h5
  rw [smallParamA_eq_union hc] at hz
  rcases hz with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact tendsto_norm_smallParamA1 hc h1
  · exact fromA2 _ (Or.inl h2)
  · refine tendsto_norm_shift 2 ?_; rw [Function.iterate_succ_apply', Function.iterate_one]
    exact fromA2 _ (smallParamA4_mapsTo_A2_union_A5 hc (smallParamA3_mapsTo_A4 hc h3))
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    exact fromA2 _ (smallParamA4_mapsTo_A2_union_A5 hc h4)
  · exact tendsto_norm_smallParamA5 hc h5
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    exact fromA2 _ (smallParamA6_mapsTo_A2_union_A5 h6)

private lemma smallParamB_eq_union (c : ℚ_[p]) :
    smallParamB c = smallParamB1 c ∪ smallParamB2 c := by
  ext z; simp only [Set.mem_union, Set.mem_sep_iff, smallParamB1, smallParamB2, mem_smallParamB_iff]
  constructor
  · rintro ⟨hQ, hx, hy⟩
    rcases lt_or_gt_of_ne (norm_ne_rpow_inv_goldenRatio (y := z.2) hx) with hlt | hgt <;>
      [exact Or.inl ⟨hQ, hx, hy, hlt⟩; exact Or.inr ⟨hQ, hx, hgt⟩]
  · rintro (⟨hQ, hx, hy, _⟩ | ⟨hQ, hx, hgt⟩)
    · exact ⟨hQ, hx, hy⟩
    · exact ⟨hQ, hx, (one_lt_norm_rpow_inv_goldenRatio hx).trans hgt⟩

private lemma smallParamB1_mapsTo_B2 {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamB1 c) (smallParamB2 c) := by
  intro z ⟨hQ, hx, hy, hlt⟩
  have hy0 : z.2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy; linarith
  refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst] using hy, ?_⟩
  rw [backwardStep_fst, norm_backwardStep_snd_of_norm_lt (hc.trans hx),
    lt_div_iff₀ (norm_pos_iff.mpr hy0), mul_comm]
  exact (norm_lt_rpow_inv_goldenRatio_iff hy0).mp hlt

private lemma smallParamB2_mapsTo {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    Set.MapsTo (backwardStep c) (smallParamB2 c)
      (smallParamB1 c ∪ smallParamA2 c ∪ smallParamA3 c ∪ smallParamA5 c) := by
  intro z ⟨hQ, hx, hgt⟩
  have hy : 1 < ‖z.2‖ := (one_lt_norm_rpow_inv_goldenRatio hx).trans hgt
  have hy0 : z.2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy; linarith
  have hQ' := backwardStep_mem_backwardDomain hQ
  have hx' : 1 < ‖(backwardStep c z).1‖ := by simpa [backwardStep_fst] using hy
  have hy'_eq := norm_backwardStep_snd_of_norm_lt (hc.trans hx)
  rcases lt_trichotomy ‖(backwardStep c z).2‖ 1 with hy'_lt | hy'_eq1 | hy'_gt
  · by_cases hyc : ‖(backwardStep c z).2‖ ≤ ‖c‖
    · exact Or.inl (Or.inl (Or.inr ⟨hQ', hx'.le, hyc⟩))
    · exact Or.inr ⟨hQ', hx'.le, not_le.mp hyc, hy'_lt⟩
  · exact Or.inl (Or.inr ⟨hQ', hx', hy'_eq1⟩)
  · refine Or.inl (Or.inl (Or.inl ⟨hQ', hx', hy'_gt, ?_⟩))
    rw [backwardStep_fst, hy'_eq, div_lt_iff₀ (norm_pos_iff.mpr hy0), mul_comm]
    exact (rpow_inv_goldenRatio_lt_norm_iff hy0).mp hgt

private lemma smallParamB_eventually_hits_A {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    ∀ n : ℕ, ∀ z : ℚ_[p] × ℚ_[p], z ∈ smallParamB c →
      (-z.1.valuation - z.2.valuation).toNat = n →
      ∃ k : ℕ, (backwardStep c)^[k] z ∈ smallParamA c := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro z hz hn; have hzB := (mem_smallParamB_iff c z).mp hz
  have hv1 := valuation_neg_of_one_lt_norm hzB.2.1; have hv2 := valuation_neg_of_one_lt_norm hzB.2.2
  by_cases hz' : backwardStep c z ∈ smallParamB c
  · have hy0 : z.2 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzB; linarith
    have hv1' : (backwardStep c z).1.valuation = z.2.valuation := rfl
    have hv2' := valuation_backwardStep_snd_of_norm_lt hy0 (hc.trans hzB.2.1)
    have hdec : (-((backwardStep c z).1.valuation) - (backwardStep c z).2.valuation).toNat < n := by
      rw [hv1', hv2', ← hn]; omega
    obtain ⟨k, hk⟩ := ih _ hdec (backwardStep c z) hz' rfl
    exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  · have hA : backwardStep c z ∈ smallParamA2 c ∪ smallParamA3 c ∪ smallParamA5 c := by
      rw [smallParamB_eq_union] at hz; rcases hz with hB1 | hB2
      · exact False.elim
          (hz' ((smallParamB_eq_union c).symm ▸ Or.inr (smallParamB1_mapsTo_B2 hc hB1)))
      · rcases smallParamB2_mapsTo hc hB2 with ((hB1' | hA2) | hA3) | hA5
        · exact False.elim (hz' ((smallParamB_eq_union c).symm ▸ Or.inl hB1'))
        · exact Or.inl (Or.inl hA2)
        · exact Or.inl (Or.inr hA3)
        · exact Or.inr hA5
    refine ⟨1, ?_⟩; rw [Function.iterate_one, smallParamA_eq_union hc]
    rcases hA with (hA2 | hA3) | hA5
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA2))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hA3)))
    · exact Or.inl (Or.inr hA5)

/-- Every point of `smallParamB c` (`‖c‖ < 1`) escapes to infinity in backward norm. -/
theorem tendsto_norm_smallParamB {c : ℚ_[p]} (hc : ‖c‖ < 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ smallParamB c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  obtain ⟨k, hk⟩ := smallParamB_eventually_hits_A hc _ z hz rfl
  exact tendsto_norm_shift k (tendsto_norm_smallParamA hc hk)

private lemma smallParamP_eq_union {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    smallParamP c =
      smallParamP1 c ∪ smallParamP2 c ∪ smallParamP3 c ∪
        smallParamP4 c ∪ smallParamP5 c ∪ smallParamP6 c := by
  ext z
  simp only [Set.mem_union, Set.mem_sep_iff, smallParamP1, smallParamP2, smallParamP3,
    smallParamP4, smallParamP5, smallParamP6, mem_smallParamP_iff]
  constructor
  · rintro ⟨hQ, hx1, hy1, hnR⟩
    rcases lt_trichotomy ‖z.1‖ ‖c‖ with hxc | hxc | hcx
    · by_cases hyc : ‖z.2‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hQ, hxc, hyc⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ, hxc, not_le.mp hyc, hy1⟩)))
    · right; rcases lt_or_gt_of_ne (fun hyc ↦ hnR ⟨hxc, hyc⟩) with hlt | hgt
      · exact ⟨hQ, hxc, Or.inl hlt⟩
      · exact ⟨hQ, hxc, Or.inr ⟨hgt, hy1⟩⟩
    · by_cases hyc : ‖z.2‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ, hcx, hx1, hyc⟩))))
      · have hx0 : z.1 ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hcx).ne'
        rcases lt_or_gt_of_ne (norm_ne_rpow_inv_goldenRatio_of_lt_one (y := z.2) hx0 hx1)
          with hlt | hgt
        · exact Or.inl (Or.inl (Or.inr ⟨hQ, hcx, hx1, not_le.mp hyc, hlt⟩))
        · exact Or.inl (Or.inr ⟨hQ, hcx, hx1, hgt, hy1⟩)
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨h.1, h.2.1.trans hc, h.2.2.trans_lt hc, fun ⟨h1, _⟩ ↦ h.2.1.ne h1⟩
    · exact ⟨h.1, h.2.2.1, h.2.2.2.trans_lt hc, fun ⟨h1, _⟩ ↦ h.2.1.ne' h1⟩
    · exact ⟨h.1, h.2.1.trans hc, h.2.2.2, fun ⟨h1, _⟩ ↦ h.2.1.ne h1⟩
    · exact ⟨h.1, h.2.2.1, h.2.2.2.2.trans (norm_rpow_inv_goldenRatio_lt_one h.2.2.1),
        fun ⟨h1, _⟩ ↦ h.2.1.ne' h1⟩
    · exact ⟨h.1, h.2.2.1, h.2.2.2.2, fun ⟨h1, _⟩ ↦ h.2.1.ne' h1⟩
    · refine ⟨h.1, h.2.1.symm ▸ hc, ?_, fun ⟨_, h2⟩ ↦ ?_⟩
      · rcases h.2.2 with hlt | ⟨_, hlt1⟩ <;> [exact hlt.trans hc; exact hlt1]
      · rcases h.2.2 with hlt | ⟨hgt, _⟩ <;> [exact hlt.ne h2; exact hgt.ne' h2]

private lemma smallParamP1_union_P2_mapsTo_A1 {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamP1 c ∪ smallParamP2 c) (smallParamA1 c) := by
  intro z hz; rcases hz with ⟨hQ, hxc, hyc⟩ | ⟨hQ, hcx, _, hyc⟩
  · have hy_pos := norm_pos_iff.mpr ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp hQ).1
    refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst] using hyc, ?_⟩
    rw [norm_backwardStep_snd_of_lt_norm hxc]; exact (one_le_div hy_pos).mpr hyc
  · have hy_pos := norm_pos_iff.mpr ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp hQ).1
    refine ⟨backwardStep_mem_backwardDomain hQ, by simpa [backwardStep_fst] using hyc, ?_⟩
    rw [norm_backwardStep_snd_of_norm_lt hcx]; exact (one_le_div hy_pos).mpr (hyc.trans hcx.le)

private lemma smallParamP3_mapsTo {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamP3 c) (smallParamP4 c ∪ smallParamP5 c) := by
  intro z ⟨hQ, hxc, hcy, hy1⟩; have hQ' := backwardStep_mem_backwardDomain hQ
  have hy_pos := (norm_nonneg c).trans_lt hcy
  have hx' : ‖c‖ < ‖(backwardStep c z).1‖ ∧ ‖(backwardStep c z).1‖ < 1 := by
    simpa [backwardStep_fst] using ⟨hcy, hy1⟩
  have hy'_eq := norm_backwardStep_snd_of_lt_norm hxc
  have hy'_gt : ‖c‖ < ‖(backwardStep c z).2‖ := by
    rw [hy'_eq, lt_div_iff₀ hy_pos]
    exact mul_lt_of_lt_one_right ((norm_nonneg z.1).trans_lt hxc) hy1
  have hy'_lt : ‖(backwardStep c z).2‖ < 1 := by rw [hy'_eq]; exact (div_lt_one hy_pos).mpr hcy
  have hx'0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hx'.1).ne'
  rcases lt_or_gt_of_ne (norm_ne_rpow_inv_goldenRatio_of_lt_one
      (y := (backwardStep c z).2) hx'0 hx'.2) with hlt | hgt
  · exact Or.inl ⟨hQ', hx'.1, hx'.2, hy'_gt, hlt⟩
  · exact Or.inr ⟨hQ', hx'.1, hx'.2, hgt, hy'_lt⟩

private lemma smallParamP4_mapsTo {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamP4 c) (smallParamP5 c ∪ smallParamA6 c) := by
  intro z ⟨hQ, hcx, hx1, hcy, hlt⟩
  have hy0 : z.2 ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hcy).ne'
  have hQ' := backwardStep_mem_backwardDomain hQ
  have hx'_gt : ‖c‖ < ‖(backwardStep c z).1‖ := by simpa [backwardStep_fst] using hcy
  have hx'_lt : ‖(backwardStep c z).1‖ < 1 := by
    simpa [backwardStep_fst] using hlt.trans (norm_rpow_inv_goldenRatio_lt_one hx1)
  have hy'_gt : ‖(backwardStep c z).1‖ ^ (Real.goldenRatio)⁻¹ < ‖(backwardStep c z).2‖ := by
    rw [backwardStep_fst, norm_backwardStep_snd_of_norm_lt hcx,
      lt_div_iff₀ (norm_pos_iff.mpr hy0), mul_comm]
    exact (norm_lt_rpow_inv_goldenRatio_iff hy0).mp hlt
  by_cases hy'1 : ‖(backwardStep c z).2‖ < 1
  · exact Or.inl ⟨hQ', hx'_gt, hx'_lt, hy'_gt, hy'1⟩
  · exact Or.inr ⟨hQ', hx'_gt, hx'_lt, not_lt.mp hy'1⟩

private lemma smallParamP5_mapsTo_P4 {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamP5 c) (smallParamP4 c) := by
  intro z ⟨hQ, hcx, hx1, hgt, hy1⟩
  have hx0 : z.1 ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hcx).ne'
  have hy0 : z.2 ≠ 0 := norm_ne_zero_iff.mp (((norm_nonneg c).trans_lt hcx).trans
    ((norm_lt_self_rpow_inv_goldenRatio hx0 hx1).trans hgt)).ne'
  have hy_pos := norm_pos_iff.mpr hy0; have hy'_eq := norm_backwardStep_snd_of_norm_lt hcx
  refine ⟨backwardStep_mem_backwardDomain hQ, ?_, ?_, ?_, ?_⟩
  · simpa [backwardStep_fst] using hcx.trans ((norm_lt_self_rpow_inv_goldenRatio hx0 hx1).trans hgt)
  · simpa [backwardStep_fst] using hy1
  · rw [hy'_eq, lt_div_iff₀ hy_pos]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy1.le).trans_lt hcx
  · rw [backwardStep_fst, hy'_eq, div_lt_iff₀ hy_pos, mul_comm]
    exact (rpow_inv_goldenRatio_lt_norm_iff hy0).mp hgt

private lemma smallParamP6_mapsTo {c : ℚ_[p]} :
    Set.MapsTo (backwardStep c) (smallParamP6 c)
      (smallParamA1 c ∪ smallParamP1 c ∪ smallParamP3 c ∪
        smallParamP2 c ∪ smallParamP4 c ∪ smallParamP5 c) := by
  intro z ⟨hQ, hxc, hy_cases⟩; have hQ' := backwardStep_mem_backwardDomain hQ
  have hy_pos := norm_pos_iff.mpr ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp hQ).1
  have hnum_le : ‖z.1 - c‖ ≤ ‖c‖ := by
    rw [sub_eq_add_neg]; exact (Padic.nonarchimedean _ _).trans (max_le hxc.le (by simp))
  rcases hy_cases with hyc | ⟨hcy, hy1⟩
  · have hx' : ‖(backwardStep c z).1‖ < ‖c‖ := by simpa [backwardStep_fst] using hyc
    by_cases hy'1 : 1 ≤ ‖(backwardStep c z).2‖
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hQ', hx'.le, hy'1⟩))))
    · by_cases hy'c : ‖(backwardStep c z).2‖ ≤ ‖c‖
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ', hx', hy'c⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ', hx', not_le.mp hy'c, not_le.mp hy'1⟩)))
  · have hx' : ‖c‖ < ‖(backwardStep c z).1‖ ∧ ‖(backwardStep c z).1‖ < 1 := by
      simpa [backwardStep_fst] using ⟨hcy, hy1⟩
    have hy'_lt1 : ‖(backwardStep c z).2‖ < 1 := by
      rw [backwardStep_snd, norm_div]
      exact (div_le_div₀ (norm_nonneg _) hnum_le hy_pos le_rfl).trans_lt
        ((div_lt_one hy_pos).mpr hcy)
    by_cases hy'c : ‖(backwardStep c z).2‖ ≤ ‖c‖
    · exact Or.inl (Or.inl (Or.inr ⟨hQ', hx'.1, hx'.2, hy'c⟩))
    · have hx'0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hx'.1).ne'
      rcases lt_or_gt_of_ne (norm_ne_rpow_inv_goldenRatio_of_lt_one
          (y := (backwardStep c z).2) hx'0 hx'.2) with hlt | hgt
      · exact Or.inl (Or.inr ⟨hQ', hx'.1, hx'.2, not_le.mp hy'c, hlt⟩)
      · exact Or.inr ⟨hQ', hx'.1, hx'.2, hgt, hy'_lt1⟩

private lemma smallParamP45_eventually_hits_A6 {c : ℚ_[p]} :
    ∀ n : ℕ, ∀ z : ℚ_[p] × ℚ_[p], z ∈ smallParamP4 c ∪ smallParamP5 c →
      (z.1.valuation + z.2.valuation).toNat = n →
      ∃ k : ℕ, (backwardStep c)^[k] z ∈ smallParamA6 c := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro z hz hn
  have hbounds : ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < 1 := by
    rcases hz with h4 | h5
    · exact ⟨h4.2.1, h4.2.2.1, h4.2.2.2.1,
        h4.2.2.2.2.trans (norm_rpow_inv_goldenRatio_lt_one h4.2.2.1)⟩
    · have hx0 : z.1 ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt h5.2.1).ne'
      exact ⟨h5.2.1, h5.2.2.1,
        h5.2.1.trans ((norm_lt_self_rpow_inv_goldenRatio hx0 h5.2.2.1).trans h5.2.2.2.1),
        h5.2.2.2.2⟩
  rcases hbounds with ⟨hcx, hx1, hcy, hy1⟩
  have hx0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hcx).ne'
  have hy0 := norm_ne_zero_iff.mp ((norm_nonneg c).trans_lt hcy).ne'
  have hv1 := valuation_pos_of_norm_lt_one hx0 hx1; have hv2 := valuation_pos_of_norm_lt_one hy0 hy1
  by_cases hz' : backwardStep c z ∈ smallParamP4 c ∪ smallParamP5 c
  · have hv1' : (backwardStep c z).1.valuation = z.2.valuation := rfl
    have hv2' := valuation_backwardStep_snd_of_norm_lt hy0 hcx
    have hdec : ((backwardStep c z).1.valuation + (backwardStep c z).2.valuation).toNat < n := by
      rw [hv1', hv2', ← hn]; omega
    obtain ⟨k, hk⟩ := ih _ hdec (backwardStep c z) hz' rfl
    exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  · have hA6 : backwardStep c z ∈ smallParamA6 c := by
      rcases hz with h4 | h5
      · rcases smallParamP4_mapsTo h4 with h5' | h6'
        · exact False.elim (hz' (Or.inr h5'))
        · exact h6'
      · exact False.elim (hz' (Or.inl (smallParamP5_mapsTo_P4 h5)))
    exact ⟨1, by rwa [Function.iterate_one]⟩

private lemma tendsto_norm_smallParamP12345 {c : ℚ_[p]} (hc : ‖c‖ < 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ smallParamP1 c ∪ smallParamP2 c ∪ smallParamP3 c ∪
      smallParamP4 c ∪ smallParamP5 c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  have fromA6 : ∀ w ∈ smallParamA6 c,
      Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] w‖) atTop atTop := fun w hw ↦
    tendsto_norm_smallParamA hc (by rw [smallParamA_eq_union hc]; exact Or.inr hw)
  rcases hz with (((h1 | h2) | h3) | h4) | h5
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    exact tendsto_norm_smallParamA1 hc (smallParamP1_union_P2_mapsTo_A1 (Or.inl h1))
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    exact tendsto_norm_smallParamA1 hc (smallParamP1_union_P2_mapsTo_A1 (Or.inr h2))
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    obtain ⟨k, hk⟩ := smallParamP45_eventually_hits_A6 _ _ (smallParamP3_mapsTo h3) rfl
    exact tendsto_norm_shift k (fromA6 _ hk)
  · obtain ⟨k, hk⟩ := smallParamP45_eventually_hits_A6 _ z (Or.inl h4) rfl
    exact tendsto_norm_shift k (fromA6 _ hk)
  · obtain ⟨k, hk⟩ := smallParamP45_eventually_hits_A6 _ z (Or.inr h5) rfl
    exact tendsto_norm_shift k (fromA6 _ hk)

/-- Every point of `smallParamP c` (`‖c‖ < 1`) escapes to infinity in backward norm. -/
theorem tendsto_norm_smallParamP {c : ℚ_[p]} (hc : ‖c‖ < 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ smallParamP c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  rw [smallParamP_eq_union hc] at hz
  rcases hz with h12345 | h6
  · exact tendsto_norm_smallParamP12345 hc h12345
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    rcases smallParamP6_mapsTo h6 with (((((hA1 | hP1) | hP3) | hP2) | hP4) | hP5)
    · exact tendsto_norm_smallParamA1 hc hA1
    · exact tendsto_norm_smallParamP12345 hc (Or.inl (Or.inl (Or.inl (Or.inl hP1))))
    · exact tendsto_norm_smallParamP12345 hc (Or.inl (Or.inl (Or.inr hP3)))
    · exact tendsto_norm_smallParamP12345 hc (Or.inl (Or.inl (Or.inl (Or.inr hP2))))
    · exact tendsto_norm_smallParamP12345 hc (Or.inl (Or.inr hP4))
    · exact tendsto_norm_smallParamP12345 hc (Or.inr hP5)

/-- Characterization of the backward filled Julia set for `‖c‖ < 1`:
`unitSphereSet c ⊆ backwardJuliaSet c ⊆ paramSphereSet c ∪ unitSphereSet c`. -/
theorem backwardJuliaSet_of_norm_lt_one {c : ℚ_[p]} (hc : ‖c‖ < 1) :
    unitSphereSet c ⊆ backwardJuliaSet c ∧
      backwardJuliaSet c ⊆ paramSphereSet c ∪ unitSphereSet c := by
  refine ⟨unitSphereSet_subset_backwardJuliaSet hc, fun z hz ↦ ?_⟩
  have hzQ := backwardJuliaSet_subset_backwardDomain c hz; rw [smallParam_partition c] at hzQ
  rcases hzQ with (((hA | hB) | hP) | hR) | hZ
  · exact False.elim
      (notMem_backwardJuliaSet_of_tendsto_norm_atTop (tendsto_norm_smallParamA hc hA) hz)
  · exact False.elim
      (notMem_backwardJuliaSet_of_tendsto_norm_atTop (tendsto_norm_smallParamB hc hB) hz)
  · exact False.elim
      (notMem_backwardJuliaSet_of_tendsto_norm_atTop (tendsto_norm_smallParamP hc hP) hz)
  · exact Or.inl hR
  · exact Or.inr hZ

/-- Escaping witness in `paramSphereSet p \ backwardJuliaSet p` for odd `p` and `c = p`. -/
theorem remark1_escape_witness (hp2 : p ≠ 2) :
    ((p : ℚ_[p]) + 2 * (p : ℚ_[p]) ^ 3, 2 * (p : ℚ_[p])) ∈
      paramSphereSet (p : ℚ_[p]) \ backwardJuliaSet (p : ℚ_[p]) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖((backwardStep (p : ℚ_[p]))^[2 * n + 1]
          ((p : ℚ_[p]) + 2 * (p : ℚ_[p]) ^ 3, 2 * (p : ℚ_[p]))).1‖ =
        (p : ℝ) ^ ((2 : ℤ) ^ n - 1) ∧
      ‖((backwardStep (p : ℚ_[p]))^[2 * n + 1]
          ((p : ℚ_[p]) + 2 * (p : ℚ_[p]) ^ 3, 2 * (p : ℚ_[p]))).2‖ =
        (p : ℝ) ^ (-((2 : ℤ) ^ n)) ∧
      ‖((backwardStep (p : ℚ_[p]))^[2 * n + 2]
          ((p : ℚ_[p]) + 2 * (p : ℚ_[p]) ^ 3, 2 * (p : ℚ_[p]))).1‖ =
        (p : ℝ) ^ (-((2 : ℤ) ^ n)) ∧
      ‖((backwardStep (p : ℚ_[p]))^[2 * n + 2]
          ((p : ℚ_[p]) + 2 * (p : ℚ_[p]) ^ 3, 2 * (p : ℚ_[p]))).2‖ =
        (p : ℝ) ^ ((2 : ℤ) ^ (n + 1) - 1)) ∧
    Tendsto (fun n : ℕ ↦ ‖(backwardStep (p : ℚ_[p]))^[n]
      ((p : ℚ_[p]) + 2 * (p : ℚ_[p]) ^ 3, 2 * (p : ℚ_[p]))‖) atTop atTop := by
  let c : ℚ_[p] := (p : ℚ_[p]); let z : ℚ_[p] × ℚ_[p] := (c + 2 * c ^ 3, 2 * c)
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h2_norm := norm_two_eq_one_of_ne_two hp2
  have hc_norm : ‖c‖ = (p : ℝ) ^ (-1 : ℤ) := by simp [c]
  have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h2_ne : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have hz1 : backwardStep c z = (2 * c, c ^ 2) := by
    simp only [backwardStep_apply, z, Prod.ext_iff, true_and]
    calc (c + 2 * c ^ 3 - c) / (2 * c) = (2 * c) * c ^ 2 / (2 * c) := by ring
      _ = c ^ 2 := mul_div_cancel_left₀ _ (mul_ne_zero h2_ne hc_ne)
  have hz2 : (backwardStep c)^[2] z = (c ^ 2, c⁻¹) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one, hz1]
    simp only [backwardStep_apply, Prod.ext_iff, true_and]; field_simp [hc_ne]; ring
  have hz3 : (backwardStep c)^[3] z = (c⁻¹, c ^ 3 - c ^ 2) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply', hz2]
    simp only [backwardStep_apply, Prod.ext_iff, true_and]; rw [div_inv_eq_mul]; ring
  have h3_1 : ‖((backwardStep c)^[3] z).1‖ = (p : ℝ) ^ ((2 : ℤ) ^ 1 - 1) := by
    rw [hz3]; simp only [c, norm_inv, Padic.norm_p, inv_inv]; norm_num
  have h3_2 : ‖((backwardStep c)^[3] z).2‖ = (p : ℝ) ^ (-((2 : ℤ) ^ 1)) := by
    have hc3_lt : ‖c ^ 3‖ < ‖c ^ 2‖ := by
      simp only [c, Padic.norm_p_pow]; exact zpow_lt_zpow_right₀ hp_gt (by omega)
    rw [hz3, sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hc3_lt.ne),
      norm_neg, max_eq_right hc3_lt.le]; simp only [c, Padic.norm_p_pow]; norm_num
  have hnorms : ∀ n : ℕ, 1 ≤ n →
      ‖((backwardStep c)^[2 * n + 1] z).1‖ = (p : ℝ) ^ ((2 : ℤ) ^ n - 1) ∧
      ‖((backwardStep c)^[2 * n + 1] z).2‖ = (p : ℝ) ^ (-((2 : ℤ) ^ n)) ∧
      ‖((backwardStep c)^[2 * n + 2] z).1‖ = (p : ℝ) ^ (-((2 : ℤ) ^ n)) ∧
      ‖((backwardStep c)^[2 * n + 2] z).2‖ = (p : ℝ) ^ ((2 : ℤ) ^ (n + 1) - 1) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base =>
      have h4_1 : ‖((backwardStep c)^[4] z).1‖ = (p : ℝ) ^ (-((2 : ℤ) ^ 1)) := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', backwardStep_fst]; exact h3_2
      have hlt : ‖c‖ < ‖((backwardStep c)^[3] z).1‖ := by
        rw [hc_norm, h3_1]; exact zpow_lt_zpow_right₀ hp_gt (by norm_num)
      refine ⟨h3_1, h3_2, h4_1, ?_⟩
      rw [show 2 * 1 + 2 = 3 + 1 by rfl, Function.iterate_succ_apply',
        norm_backwardStep_zpow_of_gt hp_pos hlt h3_1 h3_2]; congr 1
    | succ n hn ih =>
      rcases ih with ⟨_, _, ih3, ih4⟩
      have h2n : (2 : ℤ) ≤ (2 : ℤ) ^ n :=
        (by norm_num : (2 : ℤ) = (2 : ℤ) ^ 1) ▸ pow_right_mono₀ (by omega) hn
      have hlt1 : ‖((backwardStep c)^[2 * n + 2] z).1‖ < ‖c‖ := by
        rw [ih3, hc_norm]; exact zpow_lt_zpow_right₀ hp_gt (by omega)
      have ho1 : ‖((backwardStep c)^[2 * (n + 1) + 1] z).1‖ =
          (p : ℝ) ^ ((2 : ℤ) ^ (n + 1) - 1) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Function.iterate_succ_apply',
          backwardStep_fst]; exact ih4
      have ho2 : ‖((backwardStep c)^[2 * (n + 1) + 1] z).2‖ = (p : ℝ) ^ (-((2 : ℤ) ^ (n + 1))) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Function.iterate_succ_apply',
          norm_backwardStep_zpow_of_lt hp_pos hc_norm hlt1 ih4]; congr 1; rw [pow_succ]; omega
      have hlt2 : ‖c‖ < ‖((backwardStep c)^[2 * (n + 1) + 1] z).1‖ := by
        rw [ho1, hc_norm, pow_succ]; exact zpow_lt_zpow_right₀ hp_gt (by omega)
      have he1 : ‖((backwardStep c)^[2 * (n + 1) + 2] z).1‖ = (p : ℝ) ^ (-((2 : ℤ) ^ (n + 1))) := by
        rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
          backwardStep_fst]; exact ho2
      refine ⟨ho1, ho2, he1, ?_⟩
      rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
        norm_backwardStep_zpow_of_gt hp_pos hlt2 ho1 ho2]
      congr 1; rw [pow_succ (2 : ℤ) (n + 1)]; omega
  have hQ : z ∈ backwardDomain c := by
    rw [mem_backwardDomain_iff]; intro k; rcases k with _ | _ | _ | k
    · simpa [z] using mul_ne_zero h2_ne hc_ne
    · rw [Function.iterate_one, hz1]; exact pow_ne_zero 2 hc_ne
    · rw [hz2]; exact inv_ne_zero hc_ne
    · rw [← norm_ne_zero_iff]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, (hnorms (m + 1) (by omega)).2.1]
        exact (zpow_pos hp_pos _).ne'
      · rw [show 2 * m + 1 + 3 = 2 * (m + 1) + 2 by omega, (hnorms (m + 1) (by omega)).2.2.2]
        exact (zpow_pos hp_pos _).ne'
  have hzR : z ∈ paramSphereSet c := by
    refine (mem_paramSphereSet_iff c z).mpr ⟨hQ, ?_, by simp [z, norm_mul, h2_norm]⟩
    have hlt : ‖2 * c ^ 3‖ < ‖c‖ := by
      rw [norm_mul, h2_norm, one_mul, norm_pow, hc_norm, zpow_neg_one]
      simpa using pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr hp_pos)
        (inv_lt_one_of_one_lt₀ hp_gt) (by omega : 1 < 3)
    rw [Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le]
  have ht : Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_div_two zero_lt_one hp_gt)
    refine eventually_atTop.mpr ⟨5, fun k hk ↦ ?_⟩; dsimp only; rw [one_mul, ← zpow_natCast]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [Nat.mul_div_right _ (by decide), show 2 * m = 2 * (m - 1) + 2 by omega]
      have hle : (m : ℤ) ≤ (2 : ℤ) ^ (m - 1 + 1) - 1 := by
        rw [show m - 1 + 1 = m by omega]; exact nat_le_two_pow_sub_one (by omega)
      exact (zpow_le_zpow_right₀ hp_gt.le hle).trans
        ((hnorms (m - 1) (by omega)).2.2.2.symm ▸ le_max_right _ _)
    · rw [show (2 * m + 1) / 2 = m by omega]
      exact (zpow_le_zpow_right₀ hp_gt.le (nat_le_two_pow_sub_one (by omega))).trans
        ((hnorms m (by omega)).1.symm ▸ le_max_left _ _)
  exact ⟨⟨hzR, notMem_backwardJuliaSet_of_tendsto_norm_atTop ht⟩, hnorms, ht⟩

/-- Bounded witness `(p, p) ∈ paramSphereSet (p - p^2) ∩ backwardJuliaSet (p - p^2)`. -/
theorem remark1_bounded_witness :
    ((p : ℚ_[p]), (p : ℚ_[p])) ∈
      paramSphereSet ((p : ℚ_[p]) - (p : ℚ_[p]) ^ 2) ∩
        backwardJuliaSet ((p : ℚ_[p]) - (p : ℚ_[p]) ^ 2) := by
  let c : ℚ_[p] := (p : ℚ_[p]) - (p : ℚ_[p]) ^ 2
  let z : ℚ_[p] × ℚ_[p] := ((p : ℚ_[p]), (p : ℚ_[p]))
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc_norm : ‖c‖ = (p : ℝ)⁻¹ := by
    have hlt : ‖(p : ℚ_[p]) ^ 2‖ < ‖(p : ℚ_[p])‖ := by
      simp only [Padic.norm_p_pow, Padic.norm_p, ← zpow_neg_one]
      exact zpow_lt_zpow_right₀ (mod_cast hp.out.one_lt) (by omega)
    dsimp [c]; rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by simpa [norm_neg] using hlt.ne'),
      norm_neg, max_eq_left hlt.le, Padic.norm_p]
  have hback : backwardStep c z = z := by
    have hfix : henonLikeMap c z = z := by
      simp only [henonLikeMap_apply, z, c, Prod.ext_iff, and_true]; ring
    calc backwardStep c z = backwardStep c (henonLikeMap c z) := by rw [hfix]
      _ = z := backwardStep_henonLikeMap_of_fst_ne_zero hp_ne
  have hiter : ∀ n : ℕ, (backwardStep c)^[n] z = z := fun n ↦ Function.IsFixedPt.iterate hback n
  have hQ : z ∈ backwardDomain c :=
    (mem_backwardDomain_iff c z).mpr fun n ↦ by rw [hiter n]; exact hp_ne
  refine ⟨(mem_paramSphereSet_iff c z).mpr ⟨hQ, by simpa [z] using hc_norm.symm,
    by simpa [z] using hc_norm.symm⟩, ?_⟩
  rw [mem_backwardJuliaSet_iff_range]; refine ⟨hQ, (Set.finite_singleton z).isBounded.subset ?_⟩
  rintro _ ⟨n, rfl⟩; simp only [Set.mem_singleton_iff]; exact hiter n

end SmallParam

/-! ### Section 6: Unit Parameter (`‖c‖ = 1`) -/

section UnitParam

variable {p : ℕ} [hp : Fact p.Prime]

/-- `unitParamF c` maps into `unitParamG c` under `backwardStep c` when `‖c‖ = 1`. -/
theorem unitParamF_mapsTo_unitParamG {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    Set.MapsTo (backwardStep c) (unitParamF c) (unitParamG c) := by
  intro z hz; rcases (mem_unitParamF_iff c z).mp hz with ⟨hQ, hx1, hy1⟩
  have hy_pos := norm_pos_iff.mpr ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp hQ).1
  refine (mem_unitParamG_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    by simpa [backwardStep_fst] using hy1.le, ?_⟩
  rw [norm_backwardStep_snd_of_lt_norm (hx1.trans_eq hc.symm), hc]
  exact (one_lt_div hy_pos).mpr hy1

/-- `unitParamG c` maps into `unitParamH c` under `backwardStep c` when `‖c‖ = 1`. -/
theorem unitParamG_mapsTo_unitParamH {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    Set.MapsTo (backwardStep c) (unitParamG c) (unitParamH c) := by
  intro z hz; rcases (mem_unitParamG_iff c z).mp hz with ⟨hQ, hx1, hy1⟩
  refine (mem_unitParamH_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    by simpa [backwardStep_fst] using hy1, ?_⟩
  rw [backwardStep_snd, norm_div, sub_eq_add_neg]
  have hnum : ‖z.1 + -c‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le hx1 (by simp [norm_neg, hc]))
  exact div_le_one_of_le₀ (hnum.trans hy1.le) (norm_nonneg z.2)

/-- `unitParamH c` maps into `unitParamG c` under `backwardStep c` when `‖c‖ = 1`. -/
theorem unitParamH_mapsTo_unitParamG {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    Set.MapsTo (backwardStep c) (unitParamH c) (unitParamG c) := by
  intro z hz; rcases (mem_unitParamH_iff c z).mp hz with ⟨hQ, hx1, hy1⟩
  have hy_pos := norm_pos_iff.mpr ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c z).mp hQ).1
  refine (mem_unitParamG_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
    by simpa [backwardStep_fst] using hy1, ?_⟩
  rw [norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hx1)]
  exact (one_lt_div hy_pos).mpr (hy1.trans_lt hx1)

/-- Every point of `unitParamG c` (`‖c‖ = 1`) escapes to infinity in backward norm. -/
theorem tendsto_norm_unitParamG {c : ℚ_[p]} (hc : ‖c‖ = 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ unitParamG c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  have hr : 1 < ‖z.2‖ := ((mem_unitParamG_iff c z).mp hz).2.2
  have hstep : ∀ k : ℕ, (backwardStep c)^[2 * k] z ∈ unitParamG c ∧
      ‖z.2‖ ^ (2 ^ k) ≤ ‖((backwardStep c)^[2 * k] z).2‖ := fun k ↦ by
    induction k with | zero => exact ⟨hz, by simp⟩ | succ k ih =>
      rcases ih with ⟨hkG, hk_ge⟩; have hkG' := (mem_unitParamG_iff c _).mp hkG
      have hw1 := unitParamG_mapsTo_unitParamH hc hkG
      have hw1' := (mem_unitParamH_iff c _).mp hw1
      have hsucc : (backwardStep c)^[2 * (k + 1)] z =
          backwardStep c (backwardStep c ((backwardStep c)^[2 * k] z)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      refine ⟨hsucc ▸ unitParamH_mapsTo_unitParamG hc hw1, ?_⟩
      rw [hsucc, norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hw1'.2.1)]
      have hw1_snd_le : ‖(backwardStep c ((backwardStep c)^[2 * k] z)).2‖ ≤
          (‖((backwardStep c)^[2 * k] z).2‖)⁻¹ := by
        rw [backwardStep_snd, norm_div, sub_eq_add_neg, div_eq_mul_inv]
        have hnum : ‖((backwardStep c)^[2 * k] z).1 + -c‖ ≤ 1 :=
          (Padic.nonarchimedean _ _).trans (max_le hkG'.2.1 (by simp [norm_neg, hc]))
        exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hnum
      have hy1_pos := norm_pos_iff.mpr
        ((mem_backwardDomain_iff_snd_ne_zero_and_fst_ne c _).mp hw1'.1).1
      have hsq : ‖((backwardStep c)^[2 * k] z).2‖ ^ 2 ≤
          ‖(backwardStep c ((backwardStep c)^[2 * k] z)).1‖ /
            ‖(backwardStep c ((backwardStep c)^[2 * k] z)).2‖ := by
        rw [backwardStep_fst, sq, ← div_inv_eq_mul]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hy1_pos hw1_snd_le
      calc ‖z.2‖ ^ (2 ^ (k + 1)) = (‖z.2‖ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ ‖((backwardStep c)^[2 * k] z).2‖ ^ 2 := pow_le_pow_left₀ (by positivity) hk_ge 2
        _ ≤ _ := hsq
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_pow_div_two zero_lt_one hr)
  rw [one_mul]; have hdiv_le : ∀ m : ℕ, m ≤ 2 ^ m := fun m ↦ by
    induction m with | zero => norm_num | succ m ihm =>
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [pow_succ]; omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right _ (by decide)]
    exact (pow_right_mono₀ hr.le (hdiv_le m)).trans ((hstep m).2.trans (le_max_right _ _))
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hfst : ((backwardStep c)^[2 * m + 1] z).1 = ((backwardStep c)^[2 * m] z).2 := by
      rw [Function.iterate_succ_apply', backwardStep_fst]
    exact (pow_right_mono₀ hr.le (hdiv_le m)).trans ((hstep m).2.trans (hfst ▸ le_max_left _ _))

/-- Every point of `unitParamF c ∪ unitParamG c ∪ unitParamH c` (`‖c‖ = 1`) escapes in norm. -/
theorem tendsto_norm_unitParamFGH {c : ℚ_[p]} (hc : ‖c‖ = 1) {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ unitParamF c ∪ unitParamG c ∪ unitParamH c) :
    Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop := by
  rcases hz with (hF | hG) | hH
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    exact tendsto_norm_unitParamG hc (unitParamF_mapsTo_unitParamG hc hF)
  · exact tendsto_norm_unitParamG hc hG
  · refine tendsto_norm_shift 1 ?_; rw [Function.iterate_one]
    exact tendsto_norm_unitParamG hc (unitParamH_mapsTo_unitParamG hc hH)

/-- For `‖c‖ = 1`, `unitParamF c ∪ unitParamG c ∪ unitParamH c` is disjoint from
`backwardJuliaSet c`. -/
theorem unitParamFGH_disjoint_backwardJuliaSet {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    Disjoint (unitParamF c ∪ unitParamG c ∪ unitParamH c) (backwardJuliaSet c) :=
  Set.disjoint_left.mpr fun _ hz ↦
    notMem_backwardJuliaSet_of_tendsto_norm_atTop (tendsto_norm_unitParamFGH hc hz)

private lemma one_lt_of_pow_lt_pow_succ {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (h : r ^ k < r ^ (k + 1)) :
    1 < r := by
  by_contra hle; push Not at hle; rw [pow_succ] at h
  linarith [mul_le_of_le_one_right (pow_nonneg hr k) hle]

private lemma norm_gt_one_of_mem_unitParamM {c : ℚ_[p]} {i : ℕ} (hi : 1 ≤ i)
    {z : ℚ_[p] × ℚ_[p]} (hz : z ∈ unitParamM c i) : 1 < ‖z.1‖ ∧ 1 < ‖z.2‖ := by
  rcases i with _ | _ | _ | k
  · omega
  · rw [mem_unitParamM_one_iff] at hz; exact ⟨hz.2.1, hz.2.1.trans_le hz.2.2⟩
  · rw [mem_unitParamM_two_iff] at hz
    exact ⟨hz.2.1.trans ((by nlinarith [hz.2.1] : ‖z.2‖ < ‖z.2‖ ^ 2).trans_le hz.2.2), hz.2.1⟩
  · rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · rw [mem_unitParamM_two_mul_add_three_iff] at hz; rcases hz with ⟨_, h1, h2, _⟩; set m := n + 1
      have hcas : paperFib (2 * m) * paperFib (2 * m - 2) = paperFib (2 * m - 1) ^ 2 + 1 := by
        have h := paperFib_cassini (2 * m - 2)
        rw [show 2 * m - 2 + 2 = 2 * m by omega, show 2 * m - 2 + 1 = 2 * m - 1 by omega,
          Even.neg_one_pow ⟨m, by omega⟩] at h; zify; linarith
      have hp1 := pow_lt_pow_left₀ (n := paperFib (2 * m - 1)) h1
        (pow_nonneg (norm_nonneg _) _) (paperFib_pos _).ne'
      have hp2 := pow_lt_pow_left₀ (n := paperFib (2 * m - 2)) h2
        (pow_nonneg (norm_nonneg _) _) (paperFib_pos _).ne'
      rw [← pow_mul, ← pow_mul] at hp1 hp2
      rw [← sq] at hp1; rw [mul_comm (paperFib (2 * m - 1)), hcas] at hp2
      have hy1 := one_lt_of_pow_lt_pow_succ (norm_nonneg _) (hp1.trans hp2)
      exact ⟨(one_lt_pow_iff_of_nonneg (norm_nonneg _) (paperFib_pos _).ne').mp
        ((one_lt_pow₀ hy1 (paperFib_pos _).ne').trans h1), hy1⟩
    · rw [show 2 * n + 1 + 3 = 2 * n + 4 by omega, mem_unitParamM_two_mul_add_four_iff] at hz
      rcases hz with ⟨_, h1, h2, _⟩; set m := n + 1
      have hcas : paperFib (2 * m) ^ 2 = paperFib (2 * m + 1) * paperFib (2 * m - 1) + 1 := by
        have h := paperFib_cassini_odd (n := m) (by omega); zify; linarith
      have hp1 := pow_lt_pow_left₀ (n := paperFib (2 * m - 1)) h2
        (pow_nonneg (norm_nonneg _) _) (paperFib_pos _).ne'
      have hp2 := pow_lt_pow_left₀ (n := paperFib (2 * m)) h1
        (pow_nonneg (norm_nonneg _) _) (paperFib_pos _).ne'
      rw [← pow_mul, ← pow_mul] at hp1 hp2
      rw [mul_comm (paperFib (2 * m - 1)), ← sq, hcas] at hp2
      have hy1 := one_lt_of_pow_lt_pow_succ (norm_nonneg _) (hp1.trans hp2)
      exact ⟨(one_lt_pow_iff_of_nonneg (norm_nonneg _) (paperFib_pos _).ne').mp
        ((one_lt_pow₀ hy1 (paperFib_pos _).ne').trans h2), hy1⟩

/-- Transition inclusions for `unitParamM c` under `backwardStep c` when `‖c‖ = 1`:
`f⁻¹(M_1) ⊆ H`, `f⁻¹(M_2) ⊆ M_1`, `f⁻¹(M_{2n+2}) ⊆ M_{2n+1}`, and `f⁻¹(M_{2n+1}) ⊆ M_{2n}`. -/
theorem unitParamM_mapsTo {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    Set.MapsTo (backwardStep c) (unitParamM c 1) (unitParamH c) ∧
    Set.MapsTo (backwardStep c) (unitParamM c 2) (unitParamM c 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      Set.MapsTo (backwardStep c) (unitParamM c (2 * n + 2)) (unitParamM c (2 * n + 1)) ∧
      Set.MapsTo (backwardStep c) (unitParamM c (2 * n + 1)) (unitParamM c (2 * n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; rcases (mem_unitParamM_one_iff c z).mp hz with ⟨hQ, hx1, hxy⟩
    have hy1 := hx1.trans_le hxy
    refine (mem_unitParamH_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
      by simpa [backwardStep_fst] using hy1, ?_⟩
    rw [norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hx1)]
    exact (div_le_one (zero_lt_one.trans hy1)).mpr hxy
  · intro z hz; rcases (mem_unitParamM_two_iff c z).mp hz with ⟨hQ, hy1, hsq⟩
    have hx1 : 1 < ‖z.1‖ := hy1.trans ((by nlinarith : ‖z.2‖ < ‖z.2‖ ^ 2).trans_le hsq)
    refine (mem_unitParamM_one_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ,
      by simpa [backwardStep_fst] using hy1, ?_⟩
    rw [backwardStep_fst, norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hx1),
      le_div_iff₀ (zero_lt_one.trans hy1), ← sq]; exact hsq
  · intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; refine ⟨?_, ?_⟩
    · intro z hz; have hgt := norm_gt_one_of_mem_unitParamM (by omega) hz
      have hy_pos := zero_lt_one.trans hgt.2
      rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, mem_unitParamM_two_mul_add_four_iff] at hz
      rcases hz with ⟨hQ, h1, h2, h3⟩
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, mem_unitParamM_two_mul_add_three_iff,
        show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega]
      have hy'_eq := norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hgt.1)
      refine ⟨backwardStep_mem_backwardDomain hQ, ?_, ?_, ?_⟩ <;>
        rw [backwardStep_fst, hy'_eq, div_pow]
      · rw [div_lt_iff₀ (pow_pos hy_pos _), ← pow_add, fib_add (2 * m)]
        simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega] using h1
      · rw [lt_div_iff₀ (pow_pos hy_pos _), ← pow_add, fib_add (2 * m + 1)]
        simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using h2
      · rw [le_div_iff₀ (pow_pos hy_pos _), ← pow_add, fib_add (2 * m + 2)]
        simpa [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by omega,
          show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega] using h3
    · rcases m with _ | m
      · intro z hz; have hgt := norm_gt_one_of_mem_unitParamM (by omega) hz
        have hy_pos := zero_lt_one.trans hgt.2
        rw [show 2 * (0 + 1) + 1 = 2 * 0 + 3 by omega, mem_unitParamM_two_mul_add_three_iff] at hz
        rcases hz with ⟨hQ, h1, _, h3⟩
        have hy'_eq := norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hgt.1)
        refine (mem_unitParamM_two_iff c _).mpr ⟨backwardStep_mem_backwardDomain hQ, ?_, ?_⟩
        · rw [hy'_eq]; exact (one_lt_div hy_pos).mpr (by simpa using h1)
        · rw [backwardStep_fst, hy'_eq, div_pow, div_le_iff₀ (pow_pos hy_pos 2), ← pow_succ']
          simpa [show paperFib 3 = 3 by rw [show 3 = 1 + 2 by rfl, paperFib_add_two]; decide]
            using h3
      · intro z hz; have hgt := norm_gt_one_of_mem_unitParamM (by omega) hz
        have hy_pos := zero_lt_one.trans hgt.2
        rw [show 2 * (m + 1 + 1) + 1 = 2 * (m + 1) + 3 by omega,
          mem_unitParamM_two_mul_add_three_iff] at hz
        rcases hz with ⟨hQ, h1, h2, h3⟩
        rw [show 2 * (m + 1 + 1) = 2 * m + 4 by omega, mem_unitParamM_two_mul_add_four_iff,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
        have hy'_eq := norm_backwardStep_snd_of_norm_lt (hc.symm ▸ hgt.1)
        refine ⟨backwardStep_mem_backwardDomain hQ, ?_, ?_, ?_⟩ <;>
          rw [backwardStep_fst, hy'_eq, div_pow]
        · rw [lt_div_iff₀ (pow_pos hy_pos _), ← pow_add, fib_add (2 * m + 1)]
          simpa [show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega,
            show 2 * (m + 1 + 1) - 2 = 2 * m + 2 by omega] using h1
        · rw [div_lt_iff₀ (pow_pos hy_pos _), ← pow_add, fib_add (2 * m + 2)]
          simpa [show 2 * (m + 1 + 1) - 1 = 2 * m + 2 + 1 by omega,
            show 2 * (m + 1 + 1) = 2 * m + 2 + 2 by omega] using h2
        · rw [div_le_iff₀ (pow_pos hy_pos _), ← pow_add, fib_add (2 * m + 2 + 1)]
          simpa [show 2 * (m + 1 + 1) = 2 * m + 2 + 2 by omega,
            show 2 * (m + 1 + 1) + 1 = 2 * m + 2 + 1 + 2 by omega] using h3

/-- For `‖c‖ = 1`, `unitParamMUnion c` is disjoint from `backwardJuliaSet c`. -/
theorem unitParamMUnion_disjoint_backwardJuliaSet {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    Disjoint (unitParamMUnion c) (backwardJuliaSet c) := by
  have hmaps := unitParamM_mapsTo hc
  have htoH : ∀ i : ℕ, 1 ≤ i → ∀ z ∈ unitParamM c i, (backwardStep c)^[i] z ∈ unitParamH c := by
    intro i hi; induction i using Nat.strong_induction_on with | ind i ih =>
    intro z hz; rcases i with _ | _ | i
    · omega
    · rw [Function.iterate_one]; exact hmaps.1 hz
    · have hstep : backwardStep c z ∈ unitParamM c (i + 1) := by
        rcases i with _ | i
        · exact hmaps.2.1 hz
        · rcases Nat.even_or_odd' i with ⟨n, rfl | rfl⟩
          · rw [show 2 * n + 1 + 1 + 1 = 2 * (n + 1) + 1 by omega] at hz
            rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
            exact (hmaps.2.2 (n + 1) (by omega)).2 hz
          · rw [show 2 * n + 1 + 1 + 1 + 1 = 2 * (n + 1) + 2 by omega] at hz
            rw [show 2 * n + 1 + 1 + 1 = 2 * (n + 1) + 1 by omega]
            exact (hmaps.2.2 (n + 1) (by omega)).1 hz
      rw [Function.iterate_succ_apply]; exact ih (i + 1) (by omega) (by omega) _ hstep
  refine Set.disjoint_left.mpr fun z hz ↦ ?_
  obtain ⟨i, hi, hzi⟩ := (mem_unitParamMUnion_iff c z).mp hz
  exact notMem_backwardJuliaSet_of_tendsto_norm_atTop
    (tendsto_norm_shift i (tendsto_norm_unitParamFGH hc (Or.inr (htoH i hi z hzi))))

private lemma rpow_div_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : ℕ} (hb : 0 < b) :
    x ^ ((a : ℝ) / b) ≤ y ↔ x ^ a ≤ y ^ b := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast,
    Real.rpow_inv_le_iff_of_pos (pow_nonneg hx a) hy (Nat.cast_pos.mpr hb), Real.rpow_natCast]

private lemma rpow_div_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : ℕ} (hb : 0 < b) :
    x ^ ((a : ℝ) / b) < y ↔ x ^ a < y ^ b := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast,
    Real.rpow_inv_lt_iff_of_pos (pow_nonneg hx a) hy (Nat.cast_pos.mpr hb), Real.rpow_natCast]

private lemma le_rpow_div_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : ℕ} (hb : 0 < b) :
    y ≤ x ^ ((a : ℝ) / b) ↔ y ^ b ≤ x ^ a := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast,
    Real.le_rpow_inv_iff_of_pos hy (pow_nonneg hx a) (Nat.cast_pos.mpr hb), Real.rpow_natCast]

private lemma lt_rpow_div_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : ℕ} (hb : 0 < b) :
    y < x ^ ((a : ℝ) / b) ↔ y ^ b < x ^ a := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast,
    Real.lt_rpow_inv_iff_of_pos hy (pow_nonneg hx a) (Nat.cast_pos.mpr hb), Real.rpow_natCast]

private lemma one_lt_of_rpow_lt_rpow {x : ℝ} (hx : 0 ≤ x) {p q : ℝ} (hpq : p < q)
    (hp_pos : 0 < p) (h : x ^ p < x ^ q) : 1 < x := by
  have hx0 : x ≠ 0 := fun h0 ↦ by
    simp only [h0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (hp_pos.trans hpq).ne'] at h; linarith
  by_contra hle; push Not at hle
  linarith [Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx hx0.symm) hle hpq.le]

/-- Real-power characterization of `unitParamM c 2`. -/
theorem unitParamM_two_eq_rpow (c : ℚ_[p]) :
    unitParamM c 2 = {z ∈ backwardDomain c | 1 < ‖z.2‖ ∧ ‖z.2‖ ≤ ‖z.1‖ ^ ((2 : ℝ)⁻¹)} := by
  ext z; simp only [mem_unitParamM_two_iff, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) (by positivity), Real.rpow_two]

/-- Real-power characterization of `unitParamM c (2 * n + 3)`. -/
theorem unitParamM_two_mul_add_three_eq_rpow (c : ℚ_[p]) (n : ℕ) :
    unitParamM c (2 * n + 3) = {z ∈ backwardDomain c |
      ‖z.1‖ ^ ((paperFib (2 * (n + 1)) : ℝ) / paperFib (2 * (n + 1) + 1)) ≤ ‖z.2‖ ∧
      ‖z.2‖ < ‖z.1‖ ^ ((paperFib (2 * (n + 1) - 2) : ℝ) / paperFib (2 * (n + 1) - 1))} := by
  ext z; set m := n + 1; simp only [mem_unitParamM_two_mul_add_three_iff, Set.mem_sep_iff]
  constructor
  · rintro ⟨hQ, h1, _, h3⟩
    exact ⟨hQ, (rpow_div_le_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mpr h3,
      (lt_rpow_div_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mpr h1⟩
  · rintro ⟨hQ, hge, hlt⟩; have hf := paperFib_pos_real
    have hfrac : (paperFib (2 * m) : ℝ) / paperFib (2 * m + 1) <
        (paperFib (2 * m - 2) : ℝ) / paperFib (2 * m - 1) := by
      rw [div_lt_div_iff₀ (hf _) (hf _)]
      have hc : (paperFib (2 * m + 1) : ℝ) * paperFib (2 * m - 2) -
          (paperFib (2 * m) : ℝ) * paperFib (2 * m - 1) = 1 := by
        exact_mod_cast paperFib_cross_even (n := m) (by omega)
      linarith
    have hgt1 := one_lt_of_rpow_lt_rpow (norm_nonneg _) hfrac (div_pos (hf _) (hf _))
      (hge.trans_lt hlt)
    have hmid_frac : (paperFib (2 * m - 1) : ℝ) / paperFib (2 * m) <
        (paperFib (2 * m) : ℝ) / paperFib (2 * m + 1) := by
      rw [div_lt_div_iff₀ (hf _) (hf _)]
      have hco : (paperFib (2 * m) : ℝ) ^ 2 -
          (paperFib (2 * m + 1) : ℝ) * paperFib (2 * m - 1) = 1 := by
        exact_mod_cast paperFib_cassini_odd (n := m) (by omega)
      nlinarith
    have hmid := (rpow_div_lt_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mp
      ((Real.rpow_lt_rpow_of_exponent_lt hgt1 hmid_frac).trans_le hge)
    exact ⟨hQ, (lt_rpow_div_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mp hlt, hmid,
      (rpow_div_le_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mp hge⟩

/-- Real-power characterization of `unitParamM c (2 * n + 4)`. -/
theorem unitParamM_two_mul_add_four_eq_rpow (c : ℚ_[p]) (n : ℕ) :
    unitParamM c (2 * n + 4) = {z ∈ backwardDomain c |
      ‖z.1‖ ^ ((paperFib (2 * (n + 1) - 1) : ℝ) / paperFib (2 * (n + 1))) < ‖z.2‖ ∧
      ‖z.2‖ ≤ ‖z.1‖ ^ ((paperFib (2 * (n + 1) + 1) : ℝ) / paperFib (2 * (n + 1) + 2))} := by
  ext z; set m := n + 1; simp only [mem_unitParamM_two_mul_add_four_iff, Set.mem_sep_iff]
  constructor
  · rintro ⟨hQ, h1, _, h3⟩
    exact ⟨hQ, (rpow_div_lt_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mpr h1,
      (le_rpow_div_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mpr h3⟩
  · rintro ⟨hQ, hlt, hle⟩; have hf := paperFib_pos_real
    have hfrac : (paperFib (2 * m - 1) : ℝ) / paperFib (2 * m) <
        (paperFib (2 * m + 1) : ℝ) / paperFib (2 * m + 2) := by
      rw [div_lt_div_iff₀ (hf _) (hf _)]
      have hc : (paperFib (2 * m + 1) : ℝ) * paperFib (2 * m) -
          (paperFib (2 * m + 2) : ℝ) * paperFib (2 * m - 1) = 1 := by
        exact_mod_cast paperFib_cross_odd (n := m) (by omega)
      linarith
    have hgt1 := one_lt_of_rpow_lt_rpow (norm_nonneg _) hfrac (div_pos (hf _) (hf _))
      (hlt.trans_le hle)
    have hmid_frac : (paperFib (2 * m + 1) : ℝ) / paperFib (2 * m + 2) <
        (paperFib (2 * m) : ℝ) / paperFib (2 * m + 1) := by
      rw [div_lt_div_iff₀ (hf _) (hf _)]
      have hce : (paperFib (2 * m + 2) : ℝ) * paperFib (2 * m) -
          (paperFib (2 * m + 1) : ℝ) ^ 2 = 1 := by exact_mod_cast paperFib_cassini_even m
      nlinarith
    have hmid := (lt_rpow_div_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mp
      (hle.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hgt1 hmid_frac))
    exact ⟨hQ, (rpow_div_lt_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mp hlt, hmid,
      (le_rpow_div_iff (norm_nonneg _) (norm_nonneg _) (paperFib_pos _)).mp hle⟩

/-- Combined real-power characterizations of `unitParamM c i` for `i = 2`, `2 * n + 3`, and
`2 * n + 4`. -/
theorem unitParamM_eq_rpow (c : ℚ_[p]) :
    unitParamM c 2 = {z ∈ backwardDomain c | 1 < ‖z.2‖ ∧ ‖z.2‖ ≤ ‖z.1‖ ^ ((2 : ℝ)⁻¹)} ∧
    (∀ n : ℕ, unitParamM c (2 * n + 3) = {z ∈ backwardDomain c |
      ‖z.1‖ ^ ((paperFib (2 * (n + 1)) : ℝ) / paperFib (2 * (n + 1) + 1)) ≤ ‖z.2‖ ∧
      ‖z.2‖ < ‖z.1‖ ^ ((paperFib (2 * (n + 1) - 2) : ℝ) / paperFib (2 * (n + 1) - 1))}) ∧
    (∀ n : ℕ, unitParamM c (2 * n + 4) = {z ∈ backwardDomain c |
      ‖z.1‖ ^ ((paperFib (2 * (n + 1) - 1) : ℝ) / paperFib (2 * (n + 1))) < ‖z.2‖ ∧
      ‖z.2‖ ≤ ‖z.1‖ ^ ((paperFib (2 * (n + 1) + 1) : ℝ) / paperFib (2 * (n + 1) + 2))}) :=
  ⟨unitParamM_two_eq_rpow c, unitParamM_two_mul_add_three_eq_rpow c,
    unitParamM_two_mul_add_four_eq_rpow c⟩

private lemma exists_fib_even_bracket {r : ℝ} (h1 : (1 / 2 : ℝ) < r)
    (h2 : r < (Real.goldenRatio)⁻¹) : ∃ m : ℕ,
      (paperFib (2 * m + 1) : ℝ) / paperFib (2 * m + 2) < r ∧
      r ≤ (paperFib (2 * (m + 1) + 1) : ℝ) / paperFib (2 * (m + 1) + 2) := by
  classical
  have hlim := tendsto_paperFib_div_succ_goldenRatio_inv.comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k (hk : b ≤ k) ↦ show b ≤ 2 * k + 1 by omega⟩)
  have hex : ∃ k : ℕ, r ≤ (paperFib (2 * k + 1) : ℝ) / paperFib (2 * k + 2) := by
    obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds h2)).exists_forall_of_atTop
    exact ⟨N, (hN N le_rfl).le⟩
  let k0 := Nat.find hex
  have hk0 : r ≤ (paperFib (2 * k0 + 1) : ℝ) / paperFib (2 * k0 + 2) := Nat.find_spec hex
  have hk0_ne : k0 ≠ 0 := fun h0 ↦ by
    have hv : (paperFib (2 * 0 + 1) : ℝ) / paperFib (2 * 0 + 2) = 1 / 2 := by
      norm_num [paperFib_one, paperFib_two]
    rw [h0, hv] at hk0; linarith
  obtain ⟨m, hm⟩ : ∃ m, k0 = m + 1 := ⟨k0 - 1, by omega⟩
  exact ⟨m, not_le.mp (Nat.find_min hex (m := m) (by omega)), hm ▸ hk0⟩

private lemma exists_fib_odd_bracket {r : ℝ} (h1 : (Real.goldenRatio)⁻¹ < r) (h2 : r < 1) :
    ∃ m : ℕ, (paperFib (2 * (m + 1)) : ℝ) / paperFib (2 * (m + 1) + 1) ≤ r ∧
      r < (paperFib (2 * m) : ℝ) / paperFib (2 * m + 1) := by
  classical
  have hlim := tendsto_paperFib_div_succ_goldenRatio_inv.comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k (hk : b ≤ k) ↦ show b ≤ 2 * k by omega⟩)
  have hex : ∃ k : ℕ, (paperFib (2 * k) : ℝ) / paperFib (2 * k + 1) ≤ r := by
    obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds h1)).exists_forall_of_atTop
    exact ⟨N, (hN N le_rfl).le⟩
  let k0 := Nat.find hex
  have hk0 : (paperFib (2 * k0) : ℝ) / paperFib (2 * k0 + 1) ≤ r := Nat.find_spec hex
  have hk0_ne : k0 ≠ 0 := fun h0 ↦ by
    have hv : (paperFib (2 * 0) : ℝ) / paperFib (2 * 0 + 1) = 1 := by
      norm_num [paperFib_zero, paperFib_one]
    rw [h0, hv] at hk0; linarith
  obtain ⟨m, hm⟩ : ∃ m, k0 = m + 1 := ⟨k0 - 1, by omega⟩
  exact ⟨m, hm ▸ hk0, not_le.mp (Nat.find_min hex (m := m) (by omega))⟩

/-- Partition of `backwardDomain c` into `C_0`, `F`, `G`, `H`, and `⋃ i ≥ 1, M_i`. -/
theorem unitParam_partition (c : ℚ_[p]) :
    backwardDomain c =
      unitParamC0 c ∪ unitParamF c ∪ unitParamG c ∪ unitParamH c ∪ unitParamMUnion c := by
  ext z; simp only [Set.mem_union, mem_unitParamC0_iff, mem_unitParamF_iff, mem_unitParamG_iff,
    mem_unitParamH_iff, mem_unitParamMUnion_iff]; constructor
  · intro hQ; rcases lt_trichotomy (max ‖z.1‖ ‖z.2‖) 1 with hlt1 | heq1 | hgt1
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hQ, (le_max_left _ _).trans_lt hlt1,
        (le_max_right _ _).trans_lt hlt1⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hQ, heq1⟩)))
    · by_cases hx1 : ‖z.1‖ ≤ 1
      · have hy1 : 1 < ‖z.2‖ := by
          rcases le_or_gt ‖z.2‖ 1 with h2 | h2
          · exact False.elim (not_lt_of_ge (max_le hx1 h2) hgt1)
          · exact h2
        exact Or.inl (Or.inl (Or.inr ⟨hQ, hx1, hy1⟩))
      · have hx_gt := not_le.mp hx1; by_cases hy1 : ‖z.2‖ ≤ 1
        · exact Or.inl (Or.inr ⟨hQ, hx_gt, hy1⟩)
        · have hy_gt := not_le.mp hy1; right; by_cases hxy : ‖z.1‖ ≤ ‖z.2‖
          · exact ⟨1, le_rfl, (mem_unitParamM_one_iff c z).mpr ⟨hQ, hx_gt, hxy⟩⟩
          · have hyx := not_le.mp hxy; by_cases hsq : ‖z.2‖ ^ 2 ≤ ‖z.1‖
            · exact ⟨2, by omega, (mem_unitParamM_two_iff c z).mpr ⟨hQ, hy_gt, hsq⟩⟩
            · have hx_pos := zero_lt_one.trans hx_gt; have hy_pos := zero_lt_one.trans hy_gt
              let r : ℝ := Real.log ‖z.2‖ / Real.log ‖z.1‖
              have hy_rpow : ‖z.1‖ ^ r = ‖z.2‖ := by
                dsimp [r]; rw [Real.rpow_def_of_pos hx_pos,
                  mul_div_cancel₀ _ (Real.log_pos hx_gt).ne', Real.exp_log hy_pos]
              have hr1 : r < 1 := by
                rw [← Real.rpow_lt_rpow_left_iff hx_gt, hy_rpow, Real.rpow_one]; exact hyx
              have hr2 : (1 / 2 : ℝ) < r := by
                rw [← Real.rpow_lt_rpow_left_iff hx_gt, hy_rpow, one_div,
                  Real.rpow_inv_lt_iff_of_pos hx_pos.le hy_pos.le zero_lt_two, Real.rpow_two]
                exact not_le.mp hsq
              have hr_ne : r ≠ (Real.goldenRatio)⁻¹ := fun heq ↦
                norm_ne_rpow_inv_goldenRatio (y := z.2) hx_gt (by rw [← hy_rpow, heq])
              rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
              · obtain ⟨m, hm1, hm2⟩ := exists_fib_even_bracket hr2 hr_lt
                refine ⟨2 * m + 4, by omega, ?_⟩; rw [unitParamM_two_mul_add_four_eq_rpow]
                refine ⟨hQ, ?_, ?_⟩
                · rw [← hy_rpow, Real.rpow_lt_rpow_left_iff hx_gt,
                    show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
                    show 2 * (m + 1) = 2 * m + 2 by omega]; exact hm1
                · rw [← hy_rpow, Real.rpow_le_rpow_left_iff hx_gt]; exact hm2
              · obtain ⟨m, hm1, hm2⟩ := exists_fib_odd_bracket hr_gt hr1
                refine ⟨2 * m + 3, by omega, ?_⟩; rw [unitParamM_two_mul_add_three_eq_rpow]
                refine ⟨hQ, ?_, ?_⟩
                · rw [← hy_rpow, Real.rpow_le_rpow_left_iff hx_gt]; exact hm1
                · rw [← hy_rpow, Real.rpow_lt_rpow_left_iff hx_gt,
                    show 2 * (m + 1) - 2 = 2 * m by omega,
                    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; exact hm2
  · rintro ((((h | h) | h) | h) | ⟨i, hi, hM⟩)
    · exact h.1
    · exact h.1
    · exact h.1
    · exact h.1
    · rcases i with _ | _ | _ | k
      · omega
      · exact ((mem_unitParamM_one_iff c z).mp hM).1
      · exact ((mem_unitParamM_two_iff c z).mp hM).1
      · rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
        · exact ((mem_unitParamM_two_mul_add_three_iff c n z).mp hM).1
        · rw [show 2 * n + 1 + 3 = 2 * n + 4 by omega] at hM
          exact ((mem_unitParamM_two_mul_add_four_iff c n z).mp hM).1

/-- Characterization of the backward filled Julia set for `‖c‖ = 1`:
`backwardJuliaSet c ⊆ unitParamC0 c`. -/
theorem backwardJuliaSet_subset_of_norm_eq_one {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    backwardJuliaSet c ⊆ unitParamC0 c := by
  intro z hz; have hzQ := backwardJuliaSet_subset_backwardDomain c hz
  rw [unitParam_partition c] at hzQ
  rcases hzQ with ((((hC0 | hF) | hG) | hH) | hM)
  · exact hC0
  · exact False.elim ((unitParamFGH_disjoint_backwardJuliaSet hc).le_bot ⟨Or.inl (Or.inl hF), hz⟩)
  · exact False.elim ((unitParamFGH_disjoint_backwardJuliaSet hc).le_bot ⟨Or.inl (Or.inr hG), hz⟩)
  · exact False.elim ((unitParamFGH_disjoint_backwardJuliaSet hc).le_bot ⟨Or.inr hH, hz⟩)
  · exact False.elim ((unitParamMUnion_disjoint_backwardJuliaSet hc).le_bot ⟨hM, hz⟩)

/-- Escaping witness `(-1, -p) ∈ unitParamC0 1 \ backwardJuliaSet 1` for odd `p`. -/
theorem remark3_escape_witness (hp2 : p ≠ 2) :
    ((-1 : ℚ_[p]), -(p : ℚ_[p])) ∈ unitParamC0 (1 : ℚ_[p]) \ backwardJuliaSet (1 : ℚ_[p]) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n] ((-1 : ℚ_[p]), -(p : ℚ_[p]))).1‖ =
        (p : ℝ) ^ ((2 : ℤ) ^ (n - 1)) ∧
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n] ((-1 : ℚ_[p]), -(p : ℚ_[p]))).2‖ =
        (p : ℝ) ^ (-((2 : ℤ) ^ (n - 1))) ∧
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n + 1] ((-1 : ℚ_[p]), -(p : ℚ_[p]))).1‖ =
        (p : ℝ) ^ (-((2 : ℤ) ^ (n - 1))) ∧
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n + 1] ((-1 : ℚ_[p]), -(p : ℚ_[p]))).2‖ =
        (p : ℝ) ^ ((2 : ℤ) ^ n)) ∧
    Tendsto (fun n : ℕ ↦ ‖(backwardStep (1 : ℚ_[p]))^[n] ((-1 : ℚ_[p]), -(p : ℚ_[p]))‖)
      atTop atTop := by
  let z : ℚ_[p] × ℚ_[p] := ((-1 : ℚ_[p]), -(p : ℚ_[p]))
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h2_norm := norm_two_eq_one_of_ne_two hp2
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc1 : ‖(1 : ℚ_[p])‖ = (p : ℝ) ^ (0 : ℤ) := by simp
  have hz1 : backwardStep (1 : ℚ_[p]) z = (-(p : ℚ_[p]), 2 / (p : ℚ_[p])) := by
    simp only [backwardStep_apply, z, Prod.ext_iff, true_and]; ring
  have hz1_1 : ‖(backwardStep (1 : ℚ_[p]) z).1‖ = (p : ℝ) ^ (-1 : ℤ) := by
    rw [hz1]; simp [Padic.norm_p]
  have hz1_2 : ‖(backwardStep (1 : ℚ_[p]) z).2‖ = (p : ℝ) ^ (1 : ℤ) := by
    rw [hz1]; simp [norm_div, h2_norm, Padic.norm_p]
  have hnorms : ∀ n : ℕ, 1 ≤ n →
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n] z).1‖ = (p : ℝ) ^ ((2 : ℤ) ^ (n - 1)) ∧
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n] z).2‖ = (p : ℝ) ^ (-((2 : ℤ) ^ (n - 1))) ∧
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n + 1] z).1‖ = (p : ℝ) ^ (-((2 : ℤ) ^ (n - 1))) ∧
      ‖((backwardStep (1 : ℚ_[p]))^[2 * n + 1] z).2‖ = (p : ℝ) ^ ((2 : ℤ) ^ n) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base =>
      have h2_1 : ‖((backwardStep (1 : ℚ_[p]))^[2 * 1] z).1‖ = (p : ℝ) ^ ((2 : ℤ) ^ (1 - 1)) := by
        rw [show 2 * 1 = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one,
          backwardStep_fst, hz1_2]; norm_num
      have hlt1 : ‖(backwardStep (1 : ℚ_[p]) z).1‖ < ‖(1 : ℚ_[p])‖ := by
        rw [hz1_1, hc1]; exact zpow_lt_zpow_right₀ hp_gt (by omega)
      have h2_2 : ‖((backwardStep (1 : ℚ_[p]))^[2 * 1] z).2‖ =
          (p : ℝ) ^ (-((2 : ℤ) ^ (1 - 1))) := by
        rw [show 2 * 1 = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one,
          norm_backwardStep_zpow_of_lt hp_pos hc1 hlt1 hz1_2]; congr 1
      have h3_1 : ‖((backwardStep (1 : ℚ_[p]))^[2 * 1 + 1] z).1‖ =
          (p : ℝ) ^ (-((2 : ℤ) ^ (1 - 1))) := by
        rw [Function.iterate_succ_apply', backwardStep_fst]; exact h2_2
      have hlt2 : ‖(1 : ℚ_[p])‖ < ‖((backwardStep (1 : ℚ_[p]))^[2 * 1] z).1‖ := by
        rw [h2_1, hc1]; exact zpow_lt_zpow_right₀ hp_gt (by norm_num)
      refine ⟨h2_1, h2_2, h3_1, ?_⟩
      rw [Function.iterate_succ_apply', norm_backwardStep_zpow_of_gt hp_pos hlt2 h2_1 h2_2]; congr 1
    | succ n hn ih =>
      rcases ih with ⟨_, _, ih3, ih4⟩
      have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := one_le_pow₀ (by omega)
      have hlt1 : ‖((backwardStep (1 : ℚ_[p]))^[2 * n + 1] z).1‖ < ‖(1 : ℚ_[p])‖ := by
        rw [ih3, hc1]; exact zpow_lt_zpow_right₀ hp_gt (by omega)
      have he1 : ‖((backwardStep (1 : ℚ_[p]))^[2 * (n + 1)] z).1‖ =
          (p : ℝ) ^ ((2 : ℤ) ^ (n + 1 - 1)) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply',
          backwardStep_fst, show n + 1 - 1 = n by omega]; exact ih4
      have he2 : ‖((backwardStep (1 : ℚ_[p]))^[2 * (n + 1)] z).2‖ =
          (p : ℝ) ^ (-((2 : ℤ) ^ (n + 1 - 1))) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply',
          norm_backwardStep_zpow_of_lt hp_pos hc1 hlt1 ih4, show n + 1 - 1 = n by omega]
        congr 1; omega
      have hlt2 : ‖(1 : ℚ_[p])‖ < ‖((backwardStep (1 : ℚ_[p]))^[2 * (n + 1)] z).1‖ := by
        rw [he1, hc1]; have : (1 : ℤ) ≤ (2 : ℤ) ^ (n + 1 - 1) := one_le_pow₀ (by omega)
        exact zpow_lt_zpow_right₀ hp_gt (by omega)
      have ho1 : ‖((backwardStep (1 : ℚ_[p]))^[2 * (n + 1) + 1] z).1‖ =
          (p : ℝ) ^ (-((2 : ℤ) ^ (n + 1 - 1))) := by
        rw [Function.iterate_succ_apply', backwardStep_fst]; exact he2
      refine ⟨he1, he2, ho1, ?_⟩
      rw [Function.iterate_succ_apply', norm_backwardStep_zpow_of_gt hp_pos hlt2 he1 he2]
      congr 1; rw [show n + 1 - 1 = n by omega, pow_succ]; omega
  have hQ : z ∈ backwardDomain (1 : ℚ_[p]) := by
    rw [mem_backwardDomain_iff]; intro k; rcases k with _ | _ | k
    · simp [z, hp_ne]
    · rw [Function.iterate_one, hz1]; exact div_ne_zero (by norm_num) hp_ne
    · rw [← norm_ne_zero_iff]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [show 2 * m + 2 = 2 * (m + 1) by omega, (hnorms (m + 1) (by omega)).2.1]
        exact (zpow_pos hp_pos _).ne'
      · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, (hnorms (m + 1) (by omega)).2.2.2]
        exact (zpow_pos hp_pos _).ne'
  have hzC0 : z ∈ unitParamC0 (1 : ℚ_[p]) := by
    refine (mem_unitParamC0_iff (1 : ℚ_[p]) z).mpr ⟨hQ, ?_⟩
    have hle : ‖-(p : ℚ_[p])‖ ≤ 1 := by rw [norm_neg]; exact (Padic.norm_p_lt_one (p := p)).le
    simpa [z] using hle
  have ht : Tendsto (fun n : ℕ ↦ ‖(backwardStep (1 : ℚ_[p]))^[n] z‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_div_two zero_lt_one hp_gt)
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩; dsimp only; rw [one_mul, ← zpow_natCast]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [Nat.mul_div_right _ (by decide)]
      exact (zpow_le_zpow_right₀ hp_gt.le (nat_le_two_pow_pred (by omega))).trans
        ((hnorms m (by omega)).1.symm ▸ le_max_left _ _)
    · rw [show (2 * m + 1) / 2 = m by omega]
      exact (zpow_le_zpow_right₀ hp_gt.le (nat_le_two_pow m)).trans
        ((hnorms m (by omega)).2.2.2.symm ▸ le_max_right _ _)
  exact ⟨⟨hzC0, notMem_backwardJuliaSet_of_tendsto_norm_atTop ht⟩, hnorms, ht⟩

/-- Bounded witness `(-1, -1) ∈ unitParamC0 1 ∩ backwardJuliaSet 1`. -/
theorem remark3_bounded_witness :
    ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈
      unitParamC0 (1 : ℚ_[p]) ∩ backwardJuliaSet (1 : ℚ_[p]) := by
  have hK : ((-1 : ℚ_[p]), (-1 : ℚ_[p])) ∈ backwardJuliaSet (1 : ℚ_[p]) :=
    neg_one_mem_backwardJuliaSet (by norm_num)
  refine ⟨(mem_unitParamC0_iff (1 : ℚ_[p]) _).mpr
    ⟨backwardJuliaSet_subset_backwardDomain _ hK, by simp⟩, hK⟩

end UnitParam

end Papers.arxiv_2511_20535

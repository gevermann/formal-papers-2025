module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.SetDistributionTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Weight Distribution on the Typical Partition Set

This module formalizes Theorem `set distribution` of Offer Kopelevitch, *The Ginibre Ensemble
Conditioned on an Overcrowding Event* (`arXiv:2511.12654`, Section 2), building on the tail
estimates (`first_bound`, `bound_on_big_sum`) from `SetDistributionTail`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_12654

private abbrev coordFactor (N m : ℕ) (z : ℝ) (v : PartitionVec N m) (k : Fin m) : ℝ :=
  (Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) z /
    Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) z) *
  ((1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) z) /
    (1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) z))

private abbrev HasAsympGamma (δ_lam Λ C₁ A₀ : ℝ) : Prop :=
  ∀ {a lam : ℝ}, A₀ ≤ a → lam ∈ Icc (1 + δ_lam) Λ →
    |Real.regularizedUpperGamma a (lam * a) -
      Real.exp (-a * (lam - 1 - Real.log lam)) /
        (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)| ≤
      C₁ * (Real.exp (-a * (lam - 1 - Real.log lam)) /
        (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt a)) *
        (1 / a + 1 / (a * (lam - 1) ^ 2))

private lemma card_filter_fin_lt (m D : ℕ) (hDm : D ≤ m) :
    (Finset.univ.filter (fun k : Fin m ↦ k.1 < D)).card = D := by
  have hbij : Finset.univ.image (fun j : Fin D ↦ (⟨j.1, lt_of_lt_of_le j.2 hDm⟩ : Fin m)) =
      Finset.univ.filter (fun k : Fin m ↦ k.1 < D) := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; exact j.2, fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)

private lemma le_of_ceil_add_le {X : ℝ} {k N : ℕ} (h : Nat.ceil X + k ≤ N) : X ≤ (N : ℝ) :=
  (Nat.le_ceil X).trans (Nat.cast_le.2 (by omega))


/-! ### Typical Partition Set and Asymptotic Weight Distribution (`set distribution`) -/

/-- The set $\mathcal{B}_N$ of typical partition vectors
$\mathbf{n} \in \mathrm{PartitionVec}(N, m)$ satisfying $\sum_{k=0}^{m-1} n_k \le M \log N$. -/
noncomputable def typicalPartitionSet (N m : ℕ) (M : ℝ) : Finset (PartitionVec N m) :=
  Finset.univ.filter (fun v : PartitionVec N m ↦
    (∑ k : Fin m, v.1 k : ℝ) ≤ M * Real.log (N : ℝ))

/-- Definitional unfolding of `typicalPartitionSet`. -/
theorem typicalPartitionSet_def (N m : ℕ) (M : ℝ) :
    typicalPartitionSet N m M =
      Finset.univ.filter (fun v : PartitionVec N m ↦
        (∑ k : Fin m, v.1 k : ℝ) ≤ M * Real.log (N : ℝ)) := by
  dsimp only [typicalPartitionSet]

@[simp]
theorem mem_typicalPartitionSet_iff {N m : ℕ} {M : ℝ} {v : PartitionVec N m} :
    v ∈ typicalPartitionSet N m M ↔ (∑ k : Fin m, v.1 k : ℝ) ≤ M * Real.log (N : ℝ) := by
  simp only [typicalPartitionSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sub_one_sub_log_pos {x : ℝ} (hx : 1 < x) : 0 < x - 1 - Real.log x := by
  have hlog_ne : Real.log x ≠ 0 := Real.log_ne_zero.2 ⟨by linarith, by linarith, by linarith⟩
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log (by linarith)] at hlt
  linarith

private lemma log_one_add_ge_sub_sq_half {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (1 / (1 + t) - (1 - t)) t := by
    intro t (ht : 0 ≤ t)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith : 1 + t ≠ 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1; ring
    exact h1.sub h2
  have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    rw [(hderiv t (le_of_lt ht0)).deriv,
      show 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring]
    positivity
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [f] at hle; simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_self] at hle; linarith

private lemma abs_log_one_add_le_two_mul_of_ge {u : ℝ} (hu : -1 / 2 ≤ u) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  rw [abs_le]
  have h1u : 0 < 1 + u := by linarith
  constructor
  · by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]; linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + u)]
    · push Not at hu0; rw [abs_of_neg hu0]
      let y : ℝ := -u / (1 + u)
      have hy1 : 1 + y = (1 + u)⁻¹ := by dsimp [y]; field_simp [h1u.ne']; ring
      have hy_pos : 0 < 1 + y := by rw [hy1]; exact inv_pos.2 h1u
      have hy_le : y ≤ -2 * u := by dsimp [y]; rw [div_le_iff₀ h1u]; nlinarith
      have hlog_inv : -Real.log (1 + u) = Real.log (1 + y) := by rw [hy1, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos hy_pos]
  · linarith [Real.log_le_sub_one_of_pos h1u, le_abs_self u, abs_nonneg u]

private lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.1 hx
  have hexp_neg : 1 - |x| ≤ Real.exp (-|x|) := by linarith [Real.add_one_le_exp (-|x|)]
  have hexp_pos_le : Real.exp |x| ≤ 1 + 2 * |x| := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
        rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)])
      exact h2.trans (by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith)
    · rw [abs_of_neg hx0]
      have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
      exact h2.trans (by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith)
  rw [abs_le]
  exact ⟨by linarith [Real.exp_le_exp.2 (neg_abs_le x), abs_nonneg x],
    by linarith [Real.exp_le_exp.2 (le_abs_self x), abs_nonneg x]⟩

private lemma log_cube_div_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 / x ≤ 216 / Real.sqrt x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let u : ℝ := x ^ ((1 : ℝ) / 6)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hlog_u : Real.log x ≤ 6 * u := by
    have h1 := Real.log_le_sub_one_of_pos hu0
    have h2 : Real.log u = (1 / 6) * Real.log x := by dsimp [u]; rw [Real.log_rpow hx0]
    linarith
  have hu3_eq : u ^ 3 = Real.sqrt x := by
    symm; rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (pow_pos hu0 3)]
    have hu6 : u ^ 6 = x := by dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    linarith [show u ^ 3 * u ^ 3 = u ^ 6 by ring]
  have hcube : (Real.log x) ^ 3 ≤ 216 * Real.sqrt x :=
    (pow_le_pow_left₀ (Real.log_nonneg hx) hlog_u 3).trans_eq (by rw [← hu3_eq]; ring)
  calc (Real.log x) ^ 3 / x ≤ (216 * Real.sqrt x) / x := div_le_div_of_nonneg_right hcube hx0.le
    _ = 216 / Real.sqrt x := by
        conv_lhs => rhs; rw [(Real.mul_self_sqrt hx0.le).symm]
        field_simp [(Real.sqrt_pos.2 hx0).ne']

private lemma typicalPartitionVec_eq_zero_of_gt {N m : ℕ} {M : ℝ} (v : PartitionVec N m)
    (hv : (∑ k : Fin m, v.1 k : ℝ) ≤ M * Real.log (N : ℝ))
    {j : Fin m} (hj : Nat.floor (M * Real.log (N : ℝ)) < j.1) :
    v.1 j = 0 := by
  by_contra hne
  have hvj : 1 ≤ v.1 j := Nat.one_le_iff_ne_zero.2 hne
  let B : ℕ := Nat.floor (M * Real.log (N : ℝ))
  let sB : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < B + 1)
  have hsum_ge : B + 1 ≤ ∑ k : Fin m, v.1 k := by
    calc B + 1 = ∑ _i ∈ sB, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            card_filter_fin_lt m (B + 1) (by have := j.2; omega)]
      _ ≤ ∑ i ∈ sB, v.1 i := Finset.sum_le_sum fun i hi ↦
          hvj.trans (v.2.1 (Fin.le_def.2 (by have := (Finset.mem_filter.1 hi).2; omega)))
      _ ≤ ∑ k : Fin m, v.1 k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  have hsum_ge' : ((B + 1 : ℕ) : ℝ) ≤ ∑ k : Fin m, (v.1 k : ℝ) := by exact_mod_cast hsum_ge
  have hlt : M * Real.log (N : ℝ) < ((B + 1 : ℕ) : ℝ) := by
    dsimp [B]; push_cast; exact Nat.lt_floor_add_one _
  linarith [hsum_ge'.trans hv]

private lemma rel_err_le_of_asymp {c δ_lam Λ C₁ A₀ N x z : ℝ}
    (hc1 : c < 1) (hδ_lam : 0 < δ_lam) (hC₁ : 0 < C₁) (hA₀ : 1 ≤ A₀) (hN0 : 0 < N)
    (hx_half : ((1 - c) / 2) * N ≤ x) (hlam : z / x ∈ Icc (1 + δ_lam) Λ)
    (hasymp : HasAsympGamma δ_lam Λ C₁ A₀) (hxA : A₀ ≤ x) :
    let lam := z / x
    let M_a := Real.exp (-x * (lam - 1 - Real.log lam)) /
      (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt x)
    |Real.regularizedUpperGamma x z / M_a - 1| ≤
      (C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2)) / N := by
  intro lam M_a
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hx0 : 0 < x := zero_lt_one.trans_le (hA₀.trans hxA)
  have hlam_sub : δ_lam ≤ lam - 1 := by dsimp [lam]; linarith [hlam.1]
  have hlam_sub0 : 0 < lam - 1 := hδ_lam.trans_le hlam_sub
  have hMa0 : 0 < M_a := by positivity
  have h1 := hasymp hxA hlam
  change |Real.regularizedUpperGamma x (lam * x) - M_a| ≤
    C₁ * M_a * (1 / x + 1 / (x * (lam - 1) ^ 2)) at h1
  rw [show lam * x = z from div_mul_cancel₀ z hx0.ne'] at h1
  have h2 : |Real.regularizedUpperGamma x z / M_a - 1| ≤
      C₁ * (1 / x + 1 / (x * (lam - 1) ^ 2)) := by
    rw [div_sub_one hMa0.ne', abs_div, abs_of_pos hMa0, div_le_iff₀ hMa0]
    linarith [show C₁ * M_a * (1 / x + 1 / (x * (lam - 1) ^ 2)) =
      C₁ * (1 / x + 1 / (x * (lam - 1) ^ 2)) * M_a by ring]
  have hinv_x : 1 / x ≤ 1 / (((1 - c) / 2) * N) :=
    one_div_le_one_div_of_le (by positivity) hx_half
  have hsq : δ_lam ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ hδ_lam.le hlam_sub 2
  have hinv_x2 : 1 / (x * (lam - 1) ^ 2) ≤ (1 / δ_lam ^ 2) / (((1 - c) / 2) * N) := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul hsq hx_half (by positivity) (by positivity)).trans_eq (mul_comm _ _))
  calc |Real.regularizedUpperGamma x z / M_a - 1|
      ≤ C₁ * (1 / x + 1 / (x * (lam - 1) ^ 2)) := h2
    _ ≤ C₁ * ((1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * N)) := by
        rw [add_div]; exact mul_le_mul_of_nonneg_left (add_le_add hinv_x hinv_x2) hC₁.le
    _ = (C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2)) / N := by
        field_simp [h1c.ne', hδ_lam.ne', hN0.ne']

private lemma err_bound_alg_id (C_η c δ_lam Λ d ad N : ℝ) :
    ((2 * (1 + Λ) / (1 - c)) * (d ^ 2) / N +
      (2 / (1 - c)) * (d * ad) / N) +
      (2 * C_η / N + 2 * C_η / N) +
      ((2 / (1 - c) + 2 / ((1 - c) * δ_lam)) * d / N +
      (1 / (1 - c)) * d / N) + (2 / N + 2 / N) =
    ((4 * C_η + 4) * 1 + (3 / (1 - c) + 2 / ((1 - c) * δ_lam)) * d +
      (2 * (1 + Λ) / (1 - c)) * (d ^ 2) +
      (2 / (1 - c)) * (d * ad)) / N := by
  simp only [add_div, mul_add, add_mul, mul_one]; ring

private lemma k_err_bounds {C_η c δ_lam Λ : ℝ}
    (hC : 0 < C_η) (h1c : 0 < 1 - c) (hδ : 0 < δ_lam) (hΛ : 0 < Λ) :
    let K_err := 4 * C_η + 4 + 3 / (1 - c) + 2 / ((1 - c) * δ_lam) +
      2 * (1 + Λ) / (1 - c) + 2 / (1 - c)
    4 * C_η + 4 ≤ K_err ∧ 3 / (1 - c) + 2 / ((1 - c) * δ_lam) ≤ K_err ∧
    2 * (1 + Λ) / (1 - c) ≤ K_err ∧ 2 / (1 - c) ≤ K_err := by
  have h1 : 0 ≤ 4 * C_η := by positivity
  have h2 : 0 ≤ 3 / (1 - c) := by positivity
  have h3 : 0 ≤ 2 / ((1 - c) * δ_lam) := by positivity
  have h4 : 0 ≤ 2 * (1 + Λ) / (1 - c) := by positivity
  have h5 : 0 ≤ 2 / (1 - c) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma err_num_le_K_mul {K c1 c2 c3 c4 a1 a2 a3 a4 N : ℝ}
    (h1 : c1 ≤ K) (h2 : c2 ≤ K) (h3 : c3 ≤ K) (h4 : c4 ≤ K)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (hN : 0 ≤ N) :
    (c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4) / N ≤ K * (a1 + a2 + a3 + a4) / N := by
  calc (c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4) / N
      ≤ (K * a1 + K * a2 + K * a3 + K * a4) / N := by gcongr
    _ = K * (a1 + a2 + a3 + a4) / N := by ring

private lemma single_coord_asymp_bound {R c δ_lam Λ : ℝ}
    (hR0 : 0 < R) (hc1 : c < 1)
    (hδ_lam : 0 < δ_lam) (hΛ : 1 + δ_lam ≤ Λ)
    {C₁ A₀ : ℝ} (hC₁ : 0 < C₁) (hA₀ : 1 ≤ A₀)
    (hasymp : HasAsympGamma δ_lam Λ C₁ A₀) :
    ∃ K_err > 0, ∀ {N a d : ℕ},
      2 ≤ N → d ≤ a → A₀ ≤ ((a - d : ℕ) : ℝ) →
      ((1 - c) / 2) * (N : ℝ) ≤ ((a - d : ℕ) : ℝ) →
      (N : ℝ) * R ^ 2 / ((a : ℕ) : ℝ) ∈ Icc (1 + δ_lam) Λ →
      (N : ℝ) * R ^ 2 / ((a - d : ℕ) : ℝ) ∈ Icc (1 + δ_lam) Λ →
      C₁ * (1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * (N : ℝ)) ≤ 1 / 2 →
      Real.regularizedUpperGamma ((a : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ 1 / (N : ℝ) →
      Real.regularizedUpperGamma ((a - d : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ 1 / (N : ℝ) →
      ∃ err : ℝ,
        (Real.regularizedUpperGamma ((a - d : ℕ) : ℝ) ((N : ℝ) * R ^ 2) /
          Real.regularizedUpperGamma ((a : ℕ) : ℝ) ((N : ℝ) * R ^ 2)) *
        ((1 - Real.regularizedUpperGamma ((a : ℕ) : ℝ) ((N : ℝ) * R ^ 2)) /
          (1 - Real.regularizedUpperGamma ((a - d : ℕ) : ℝ) ((N : ℝ) * R ^ 2))) =
        Real.exp (-Real.log (R ^ 2 / (1 - c)) * (d : ℝ) + err) ∧
        |err| ≤ K_err * (1 + (d : ℝ) + (d : ℝ) ^ 2 +
          (d : ℝ) * |((a - d : ℕ) : ℝ) - (1 - c) * (N : ℝ)|) / (N : ℝ) := by
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hΛ_pos : 0 < Λ := by linarith
  let C_η : ℝ := C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2)
  have hC_η : 0 < C_η := by positivity
  let K_err : ℝ := 4 * C_η + 4 + 3 / (1 - c) + 2 / ((1 - c) * δ_lam) +
    2 * (1 + Λ) / (1 - c) + 2 / (1 - c)
  have hK_err_pos : 0 < K_err := by dsimp [K_err]; positivity
  refine ⟨K_err, hK_err_pos, fun {N a d} hN2 hd_le ha'A ha'_half hlam_a hlam_a' hη_small
      hQa_le hQa'_le ↦ ?_⟩
  let x : ℝ := (a : ℝ)
  let x' : ℝ := ((a - d : ℕ) : ℝ)
  have hx'_eq : x' = x - (d : ℝ) := Nat.cast_sub hd_le
  have hx_eq : x = x' + (d : ℝ) := by linarith
  have hx'0 : 0 < x' := zero_lt_one.trans_le (hA₀.trans ha'A)
  have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let z : ℝ := (N : ℝ) * R ^ 2
  have hz0 : 0 < z := mul_pos hN0 (sq_pos_of_pos hR0)
  let lam : ℝ := z / x
  let lam' : ℝ := z / x'
  have hlam_sub : δ_lam ≤ lam - 1 := by linarith [hlam_a.1]
  have hlam'_sub : δ_lam ≤ lam' - 1 := by linarith [hlam_a'.1]
  have hlam_sub0 : 0 < lam - 1 := hδ_lam.trans_le hlam_sub
  have hlam'_sub0 : 0 < lam' - 1 := hδ_lam.trans_le hlam'_sub
  let M_a : ℝ := Real.exp (-x * (lam - 1 - Real.log lam)) /
    (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt x)
  let M_a' : ℝ := Real.exp (-x' * (lam' - 1 - Real.log lam')) /
    (Real.sqrt (2 * Real.pi) * (lam' - 1) * Real.sqrt x')
  have hMa0 : 0 < M_a := by positivity
  have hMa'0 : 0 < M_a' := by positivity
  let Qa : ℝ := Real.regularizedUpperGamma x z
  let Qa' : ℝ := Real.regularizedUpperGamma x' z
  have hQa0 : 0 < Qa := Real.regularizedUpperGamma_pos hx0 z
  have hQa'0 : 0 < Qa' := Real.regularizedUpperGamma_pos hx'0 z
  let η : ℝ := Qa / M_a - 1
  let η' : ℝ := Qa' / M_a' - 1
  have hη_abs : |η| ≤ C_η / (N : ℝ) := rel_err_le_of_asymp hc1 hδ_lam hC₁ hA₀ hN0
    (ha'_half.trans (by linarith [Nat.cast_nonneg (α := ℝ) d])) hlam_a hasymp
    (ha'A.trans (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hη'_abs : |η'| ≤ C_η / (N : ℝ) :=
    rel_err_le_of_asymp hc1 hδ_lam hC₁ hA₀ hN0 ha'_half hlam_a' hasymp ha'A
  have hCη_div_le : C_η / (N : ℝ) ≤ 1 / 2 := by
    have heq : C_η / (N : ℝ) = C₁ * (1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * (N : ℝ)) := by
      dsimp [C_η]; field_simp [h1c.ne', hδ_lam.ne', hN0.ne']
    rw [heq]; exact hη_small
  have hη_le_half : |η| ≤ 1 / 2 := hη_abs.trans hCη_div_le
  have hη'_le_half : |η'| ≤ 1 / 2 := hη'_abs.trans hCη_div_le
  have h1η_pos : 0 < 1 + η := by linarith [(abs_le.1 hη_le_half).1]
  have h1η'_pos : 0 < 1 + η' := by linarith [(abs_le.1 hη'_le_half).1]
  have hN_ge2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hQa_half : Qa ≤ 1 / 2 := hQa_le.trans (one_div_le_one_div_of_le (by norm_num) hN_ge2_real)
  have hQa'_half : Qa' ≤ 1 / 2 := hQa'_le.trans (one_div_le_one_div_of_le (by norm_num) hN_ge2_real)
  have h1Qa_pos : 0 < 1 - Qa := by linarith
  have h1Qa'_pos : 0 < 1 - Qa' := by linarith
  let P_num : ℝ := ((1 + η') / (1 + η)) * ((lam - 1) / (lam' - 1)) *
    (Real.sqrt x / Real.sqrt x') * ((1 - Qa) / (1 - Qa'))
  have hP_num_pos : 0 < P_num := by positivity
  let Δ : ℝ := -x' * (lam' - 1 - Real.log lam') + x * (lam - 1 - Real.log lam)
  let err : ℝ := (Δ + Real.log (R ^ 2 / (1 - c)) * (d : ℝ)) + Real.log P_num
  refine ⟨err, ?_, ?_⟩
  · have hQa_eq : Qa = M_a * (1 + η) := by
      dsimp [η]; rw [add_sub_cancel, mul_div_cancel₀ _ hMa0.ne']
    have hQa'_eq : Qa' = M_a' * (1 + η') := by
      dsimp [η']; rw [add_sub_cancel, mul_div_cancel₀ _ hMa'0.ne']
    have hexp_div : Real.exp (-x' * (lam' - 1 - Real.log lam')) /
        Real.exp (-x * (lam - 1 - Real.log lam)) = Real.exp Δ := by
      dsimp [Δ]; rw [← Real.exp_sub]; congr 1; ring
    have hM_ratio : M_a' / M_a = Real.exp Δ * (((lam - 1) / (lam' - 1)) *
        (Real.sqrt x / Real.sqrt x')) := by
      dsimp [M_a', M_a]
      rw [div_div_div_eq, ← hexp_div]
      field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne',
        hlam_sub0.ne', hlam'_sub0.ne', (Real.sqrt_pos.2 hx0).ne', (Real.sqrt_pos.2 hx'0).ne',
        (Real.exp_pos _).ne']
    have hratio_eq : (Qa' / Qa) * ((1 - Qa) / (1 - Qa')) = Real.exp Δ * P_num := by
      calc (Qa' / Qa) * ((1 - Qa) / (1 - Qa'))
          = ((M_a' * (1 + η')) / (M_a * (1 + η))) * ((1 - Qa) / (1 - Qa')) := by
            rw [hQa_eq, hQa'_eq]
        _ = (M_a' / M_a) * (((1 + η') / (1 + η)) * ((1 - Qa) / (1 - Qa'))) := by ring
        _ = Real.exp Δ * P_num := by rw [hM_ratio]; dsimp [P_num]; ring
    change (Qa' / Qa) * ((1 - Qa) / (1 - Qa')) =
      Real.exp (-Real.log (R ^ 2 / (1 - c)) * (d : ℝ) + err)
    rw [hratio_eq, ← Real.exp_log hP_num_pos, ← Real.exp_add]
    congr 1; dsimp [err]; ring
  · have hlog_P : Real.log P_num =
        (Real.log (1 + η') - Real.log (1 + η)) + Real.log ((lam - 1) / (lam' - 1)) +
          Real.log (Real.sqrt x / Real.sqrt x') + (Real.log (1 - Qa) - Real.log (1 - Qa')) := by
      dsimp [P_num]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div h1η'_pos.ne' h1η_pos.ne', Real.log_div h1Qa_pos.ne' h1Qa'_pos.ne']
    have hb1 : |Real.log (1 + η')| ≤ 2 * C_η / (N : ℝ) := by
      have h := abs_log_one_add_le_two_mul_of_ge (u := η') (by linarith [(abs_le.1 hη'_le_half).1])
      linarith [mul_le_mul_of_nonneg_left hη'_abs zero_le_two,
        show 2 * (C_η / (N : ℝ)) = 2 * C_η / (N : ℝ) by ring]
    have hb2 : |Real.log (1 + η)| ≤ 2 * C_η / (N : ℝ) := by
      have h := abs_log_one_add_le_two_mul_of_ge (u := η) (by linarith [(abs_le.1 hη_le_half).1])
      linarith [mul_le_mul_of_nonneg_left hη_abs zero_le_two,
        show 2 * (C_η / (N : ℝ)) = 2 * C_η / (N : ℝ) by ring]
    have hb3 : |Real.log (1 - Qa)| ≤ 2 / (N : ℝ) := by
      rw [sub_eq_add_neg]
      have h := abs_log_one_add_le_two_mul_of_ge (u := -Qa) (by linarith)
      rw [abs_neg, abs_of_pos hQa0] at h
      linarith [mul_le_mul_of_nonneg_left hQa_le zero_le_two,
        show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]
    have hb4 : |Real.log (1 - Qa')| ≤ 2 / (N : ℝ) := by
      rw [sub_eq_add_neg]
      have h := abs_log_one_add_le_two_mul_of_ge (u := -Qa') (by linarith)
      rw [abs_neg, abs_of_pos hQa'0] at h
      linarith [mul_le_mul_of_nonneg_left hQa'_le zero_le_two,
        show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]
    have hdx'_nn : 0 ≤ (d : ℝ) / x' := by positivity
    have hdx'_le : (d : ℝ) / x' ≤ (2 / (1 - c)) * (d : ℝ) / (N : ℝ) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) ha'_half).trans_eq
        (by field_simp [h1c.ne', hN0.ne'])
    have hb5 : |Real.log (Real.sqrt x / Real.sqrt x')| ≤ (1 / (1 - c)) * (d : ℝ) / (N : ℝ) := by
      have hsqrt_div : Real.sqrt x / Real.sqrt x' = Real.sqrt (1 + (d : ℝ) / x') := by
        rw [← Real.sqrt_div hx0.le]; congr 1; rw [hx_eq]; field_simp [hx'0.ne']
      rw [hsqrt_div, Real.sqrt_eq_rpow, Real.log_rpow (by positivity), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (Real.log_nonneg (by linarith))]
      have hlog_le : Real.log (1 + (d : ℝ) / x') ≤ (d : ℝ) / x' := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (d : ℝ) / x')]
      linarith [mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_le_mul_of_nonneg_left hdx'_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (1 / 2 : ℝ) * ((2 / (1 - c)) * (d : ℝ) / (N : ℝ)) =
          (1 / (1 - c)) * (d : ℝ) / (N : ℝ) by ring]
    have hzx_eq : z - x = x * (lam - 1) := by dsimp [lam]; field_simp [hx0.ne']
    have hzx_pos : 0 < z - x := by rw [hzx_eq]; positivity
    have hzx_ge : ((1 - c) / 2) * δ_lam * (N : ℝ) ≤ z - x := by
      have hx_ge : ((1 - c) / 2) * (N : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) d]
      rw [hzx_eq, show ((1 - c) / 2) * δ_lam * (N : ℝ) = (((1 - c) / 2) * (N : ℝ)) * δ_lam by ring]
      exact mul_le_mul hx_ge hlam_sub (by positivity) (by positivity)
    have hdzx_le : (d : ℝ) / (z - x) ≤ (2 / ((1 - c) * δ_lam)) * (d : ℝ) / (N : ℝ) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) hzx_ge).trans_eq
        (by field_simp [h1c.ne', hδ_lam.ne', hN0.ne'])
    have hb6 : |Real.log ((lam - 1) / (lam' - 1))| ≤
        (2 / (1 - c) + 2 / ((1 - c) * δ_lam)) * (d : ℝ) / (N : ℝ) := by
      have hlam_ratio : (lam - 1) / (lam' - 1) =
          ((1 + (d : ℝ) / x') * (1 + (d : ℝ) / (z - x)))⁻¹ := by
        have h1 : 1 + (d : ℝ) / x' = x / x' := by rw [hx_eq]; field_simp [hx'0.ne']
        have h2 : 1 + (d : ℝ) / (z - x) = (z - x') / (z - x) := by
          have : z - x' = (z - x) + (d : ℝ) := by linarith
          rw [this]; field_simp [hzx_pos.ne']
        rw [h1, h2]; dsimp [lam, lam']; field_simp [hx0.ne', hx'0.ne', hzx_pos.ne']
      have hdzx_nn : 0 ≤ (d : ℝ) / (z - x) := by positivity
      rw [hlam_ratio, Real.log_inv, abs_neg, Real.log_mul (by positivity) (by positivity),
        abs_of_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)))]
      have hl1 : Real.log (1 + (d : ℝ) / x') ≤ (d : ℝ) / x' := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (d : ℝ) / x')]
      have hl2 : Real.log (1 + (d : ℝ) / (z - x)) ≤ (d : ℝ) / (z - x) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (d : ℝ) / (z - x))]
      linarith [show (2 / (1 - c)) * (d : ℝ) / (N : ℝ) +
        (2 / ((1 - c) * δ_lam)) * (d : ℝ) / (N : ℝ) =
        (2 / (1 - c) + 2 / ((1 - c) * δ_lam)) * (d : ℝ) / (N : ℝ) by ring]
    have hΔ_eq : Δ = (x * Real.log (1 + (d : ℝ) / x') - (d : ℝ)) - (d : ℝ) * Real.log (z / x') := by
      have h1 : 1 + (d : ℝ) / x' = x / x' := by rw [hx_eq]; field_simp [hx'0.ne']
      have hx'lam' : x' * lam' = z := mul_div_cancel₀ z hx'0.ne'
      have hxlam : x * lam = z := mul_div_cancel₀ z hx0.ne'
      have hΔ_expand :
          Δ = -(x' * lam') + x' + x' * Real.log lam' + (x * lam) - x - x * Real.log lam := by
        dsimp [Δ]; ring
      rw [hΔ_expand, hx'lam', hxlam, h1]; dsimp [lam, lam']
      rw [Real.log_div hz0.ne' hx'0.ne', Real.log_div hz0.ne' hx0.ne',
        Real.log_div hx0.ne' hx'0.ne', hx_eq]; ring
    have hb7 : |x * Real.log (1 + (d : ℝ) / x') - (d : ℝ)| ≤
        (2 * (1 + Λ) / (1 - c)) * ((d : ℝ) ^ 2) / (N : ℝ) := by
      have hlog_up : Real.log (1 + (d : ℝ) / x') ≤ (d : ℝ) / x' := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (d : ℝ) / x')]
      have hlog_lo := log_one_add_ge_sub_sq_half hdx'_nn
      have hxt_sub : x * ((d : ℝ) / x') - (d : ℝ) = (d : ℝ) ^ 2 / x' := by
        rw [hx_eq]; field_simp [hx'0.ne']; ring
      have hx_le_Λ : x ≤ Λ * x' :=
        ((one_mul x).symm.trans_le
          (mul_le_mul_of_nonneg_right (by linarith [hlam_a.1]) hx0.le)).trans
          ((div_mul_cancel₀ z hx0.ne').trans_le
            ((div_mul_cancel₀ z hx'0.ne').symm.trans_le
              (mul_le_mul_of_nonneg_right hlam_a'.2 hx'0.le)))
      have hxt2_le : x * (((d : ℝ) / x') ^ 2 / 2) ≤ Λ * ((d : ℝ) ^ 2 / x') := by
        have h1 : x * (((d : ℝ) / x') ^ 2 / 2) ≤ (Λ * x') * (((d : ℝ) / x') ^ 2 / 2) := by gcongr
        have h2 : (Λ * x') * (((d : ℝ) / x') ^ 2 / 2) = (Λ / 2) * ((d : ℝ) ^ 2 / x') := by
          field_simp [hx'0.ne']
        exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hbound_x' : (1 + Λ) * ((d : ℝ) ^ 2 / x') ≤
          (2 * (1 + Λ) / (1 - c)) * ((d : ℝ) ^ 2) / (N : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ha'_half)
          (by linarith)).trans_eq (by field_simp [h1c.ne', hN0.ne'])
      have hmul_lo := mul_le_mul_of_nonneg_left hlog_lo hx0.le
      have hmul_lo' : x * ((d : ℝ) / x') - x * (((d : ℝ) / x') ^ 2 / 2) ≤
          x * Real.log (1 + (d : ℝ) / x') := by
        linarith [show x * ((d : ℝ) / x' - ((d : ℝ) / x') ^ 2 / 2) =
          x * ((d : ℝ) / x') - x * (((d : ℝ) / x') ^ 2 / 2) by ring]
      have hmul_up := mul_le_mul_of_nonneg_left hlog_up hx0.le
      have hD_nn : 0 ≤ (d : ℝ) ^ 2 / x' := by positivity
      have hΛ_nn : 0 ≤ Λ * ((d : ℝ) ^ 2 / x') := by positivity
      have hsq_nn : 0 ≤ x * (((d : ℝ) / x') ^ 2 / 2) := by positivity
      have hsplit_Λ :
          (1 + Λ) * ((d : ℝ) ^ 2 / x') = (d : ℝ) ^ 2 / x' + Λ * ((d : ℝ) ^ 2 / x') := by ring
      rw [abs_le]; constructor <;> linarith
    have hb8 : |-(d : ℝ) * Real.log (z / x') + Real.log (R ^ 2 / (1 - c)) * (d : ℝ)| ≤
        (2 / (1 - c)) * ((d : ℝ) * |x' - (1 - c) * (N : ℝ)|) / (N : ℝ) := by
      let u : ℝ := (x' - (1 - c) * (N : ℝ)) / ((1 - c) * (N : ℝ))
      have hu_ge : -1 / 2 ≤ u := by
        dsimp [u]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h1u_eq : 1 + u = (R ^ 2 / (1 - c)) / (z / x') := by
        dsimp [u, z]; field_simp [h1c.ne', hN0.ne', hR0.ne', hx'0.ne']; ring
      have hsub_log : -(d : ℝ) * Real.log (z / x') + Real.log (R ^ 2 / (1 - c)) * (d : ℝ) =
          (d : ℝ) * Real.log (1 + u) := by
        rw [h1u_eq, Real.log_div hz0.ne' hx'0.ne',
          Real.log_div (div_pos (sq_pos_of_pos hR0) h1c).ne' (div_pos hz0 hx'0).ne',
          Real.log_div (sq_pos_of_pos hR0).ne' h1c.ne', Real.log_div hz0.ne' hx'0.ne']; ring
      rw [hsub_log, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      have hu_abs : |u| = |x' - (1 - c) * (N : ℝ)| / ((1 - c) * (N : ℝ)) := by
        rw [abs_div, abs_of_pos (mul_pos h1c hN0)]
      exact (mul_le_mul_of_nonneg_left (abs_log_one_add_le_two_mul_of_ge hu_ge)
        (Nat.cast_nonneg d)).trans_eq (by rw [hu_abs]; field_simp [h1c.ne', hN0.ne'])
    have herr_abs : |err| ≤
        ((4 * C_η + 4) * 1 + (3 / (1 - c) + 2 / ((1 - c) * δ_lam)) * (d : ℝ) +
          (2 * (1 + Λ) / (1 - c)) * ((d : ℝ) ^ 2) +
          (2 / (1 - c)) * ((d : ℝ) * |x' - (1 - c) * (N : ℝ)|)) / (N : ℝ) := by
      have hrew : err =
          (((x * Real.log (1 + (d : ℝ) / x') - (d : ℝ)) +
            (-(d : ℝ) * Real.log (z / x') + Real.log (R ^ 2 / (1 - c)) * (d : ℝ))) +
            (Real.log (1 + η') - Real.log (1 + η))) +
            (Real.log ((lam - 1) / (lam' - 1)) + Real.log (Real.sqrt x / Real.sqrt x')) +
            (Real.log (1 - Qa) - Real.log (1 - Qa')) := by
        dsimp [err]; rw [hΔ_eq, hlog_P]; ring
      have htri : |err| ≤
          (|x * Real.log (1 + (d : ℝ) / x') - (d : ℝ)| +
            |-(d : ℝ) * Real.log (z / x') + Real.log (R ^ 2 / (1 - c)) * (d : ℝ)|) +
            (|Real.log (1 + η')| + |Real.log (1 + η)|) +
            (|Real.log ((lam - 1) / (lam' - 1))| + |Real.log (Real.sqrt x / Real.sqrt x')|) +
            (|Real.log (1 - Qa)| + |Real.log (1 - Qa')|) := by
        rw [hrew]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_sub _ _)))
          (abs_add_le _ _))) (abs_sub _ _))
      have hsum_le := add_le_add (add_le_add (add_le_add (add_le_add hb7 hb8) (add_le_add hb1 hb2))
        (add_le_add hb6 hb5)) (add_le_add hb3 hb4)
      exact htri.trans (hsum_le.trans_eq
        (err_bound_alg_id C_η c δ_lam Λ (d : ℝ) |x' - (1 - c) * (N : ℝ)| (N : ℝ)))
    obtain ⟨hK1, hK2, hK3, hK4⟩ := k_err_bounds hC_η h1c hδ_lam hΛ_pos
    exact herr_abs.trans (err_num_le_K_mul hK1 hK2 hK3 hK4 zero_le_one
      (Nat.cast_nonneg d) (sq_nonneg _) (by positivity) hN0.le)

private lemma regularizedUpperGamma_le_one_div_of_large_N {c δ_lam Λ C₁ A₀ N y z : ℝ}
    (hc1 : c < 1) (hδ_lam : 0 < δ_lam) (hC₁ : 0 < C₁) (hA₀ : 1 ≤ A₀)
    (hN_pos : 0 < N) (hy_half : ((1 - c) / 2) * N ≤ y)
    (hyA : A₀ ≤ y) (hlam_y : z / y ∈ Icc (1 + δ_lam) Λ)
    (hη_small : C₁ * (1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * N) ≤ 1 / 2)
    (hasymp : HasAsympGamma δ_lam Λ C₁ A₀)
    (hcψ_N : Real.log N + Real.log (3 / (2 * δ_lam) + 1) ≤
      (((1 - c) / 2) * ((1 + δ_lam) - 1 - Real.log (1 + δ_lam))) * N) :
    Real.regularizedUpperGamma y z ≤ 1 / N := by
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hy0 : 0 < y := zero_lt_one.trans_le (hA₀.trans hyA)
  have hlam_sub : δ_lam ≤ z / y - 1 := by linarith [hlam_y.1]
  have hzy1_pos : 0 < z / y - 1 := hδ_lam.trans_le hlam_sub
  have h1 := hasymp hyA hlam_y
  rw [div_mul_cancel₀ z hy0.ne'] at h1
  have hinv1 : 1 / y ≤ 1 / (((1 - c) / 2) * N) := one_div_le_one_div_of_le (by positivity) hy_half
  have hinv2 : 1 / (y * (z / y - 1) ^ 2) ≤ (1 / δ_lam ^ 2) / (((1 - c) / 2) * N) := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul (pow_le_pow_left₀ hδ_lam.le hlam_sub 2) hy_half (by positivity)
        (by positivity)).trans_eq (mul_comm _ _))
  have hC_small : C₁ * (1 / y + 1 / (y * (z / y - 1) ^ 2)) ≤ 1 / 2 := by
    calc C₁ * (1 / y + 1 / (y * (z / y - 1) ^ 2))
        ≤ C₁ * ((1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * N)) := by
          rw [add_div]; exact mul_le_mul_of_nonneg_left (add_le_add hinv1 hinv2) hC₁.le
      _ = C₁ * (1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * N) := by ring
      _ ≤ 1 / 2 := hη_small
  let My : ℝ := Real.exp (-y * (z / y - 1 - Real.log (z / y))) /
    (Real.sqrt (2 * Real.pi) * (z / y - 1) * Real.sqrt y)
  have hMy_pos : 0 < My := by positivity
  have hQ_le_My : Real.regularizedUpperGamma y z ≤ (3 / 2) * My := by
    have habs := (abs_le.1 h1).2
    have h2 : My * (1 + C₁ * (1 / y + 1 / (y * (z / y - 1) ^ 2))) ≤ My * (3 / 2) := by
      gcongr; linarith
    linarith
  let ψ₀ : ℝ := (1 + δ_lam) - 1 - Real.log (1 + δ_lam)
  have hψ₀ : 0 < ψ₀ := sub_one_sub_log_pos (by linarith)
  have hψ_ge : ψ₀ ≤ z / y - 1 - Real.log (z / y) := by
    have h1d_pos : 0 < 1 + δ_lam := by linarith
    have hzy_pos : 0 < z / y := by linarith [hlam_y.1]
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hzy_pos h1d_pos)
    have hlog2 : Real.log ((z / y) / (1 + δ_lam)) = Real.log (z / y) - Real.log (1 + δ_lam) :=
      Real.log_div hzy_pos.ne' h1d_pos.ne'
    have hlin : (z / y) / (1 + δ_lam) - 1 = (z / y - (1 + δ_lam)) / (1 + δ_lam) := by
      field_simp [h1d_pos.ne']
    have hdiv_le : (z / y - (1 + δ_lam)) / (1 + δ_lam) ≤ z / y - (1 + δ_lam) :=
      div_le_self (by linarith [hlam_y.1]) (by linarith)
    dsimp [ψ₀]; linarith
  have hMy_le : My ≤ (1 / δ_lam) * Real.exp (-(((1 - c) / 2) * ψ₀) * N) := by
    have hpi_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
    have hsqy_ge1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.2 (hA₀.trans hyA)
    have hden : δ_lam ≤ Real.sqrt (2 * Real.pi) * (z / y - 1) * Real.sqrt y := by
      calc δ_lam = 1 * δ_lam * 1 := by ring
        _ ≤ Real.sqrt (2 * Real.pi) * (z / y - 1) * Real.sqrt y := by gcongr
    have hexp_arg : -y * (z / y - 1 - Real.log (z / y)) ≤ -(((1 - c) / 2) * ψ₀) * N := by
      have h1 : (((1 - c) / 2) * ψ₀) * N ≤ y * (z / y - 1 - Real.log (z / y)) := by
        calc (((1 - c) / 2) * ψ₀) * N = (((1 - c) / 2) * N) * ψ₀ := by ring
          _ ≤ y * (z / y - 1 - Real.log (z / y)) :=
              mul_le_mul hy_half hψ_ge hψ₀.le (by positivity)
      linarith
    exact (div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.2 hexp_arg) hδ_lam hden).trans_eq
      (by ring)
  calc Real.regularizedUpperGamma y z
      ≤ (3 / 2) * ((1 / δ_lam) * Real.exp (-(((1 - c) / 2) * ψ₀) * N)) :=
        hQ_le_My.trans (mul_le_mul_of_nonneg_left hMy_le (by norm_num))
    _ ≤ (3 / (2 * δ_lam) + 1) * Real.exp (-(((1 - c) / 2) * ψ₀) * N) := by
        have hexp_nn : 0 ≤ Real.exp (-(((1 - c) / 2) * ψ₀) * N) := Real.exp_nonneg _
        nlinarith [show (3 / 2) * (1 / δ_lam) = 3 / (2 * δ_lam) by ring]
    _ ≤ (3 / (2 * δ_lam) + 1) * Real.exp (-(Real.log N + Real.log (3 / (2 * δ_lam) + 1))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        dsimp [ψ₀] at *; linarith
    _ = 1 / N := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log hN_pos, Real.exp_log (by positivity)]
        field_simp [hN_pos.ne', (show 3 / (2 * δ_lam) + 1 ≠ 0 by positivity)]

private lemma typicalPartitionVec_error_bound {R c δ_lam Λ C₁ A₀ K_err M : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1)
    (hδ_lam : 0 < δ_lam) (hΛ_eq : Λ = 2 * (R ^ 2 / (1 - c)))
    (hc_gap : 0 < R ^ 2 / (1 + δ_lam) - (1 - c))
    (hC₁ : 0 < C₁) (hA₀ : 1 ≤ A₀) (hK_err : 0 < K_err) (hM_pos : 0 < M)
    (hasymp : HasAsympGamma δ_lam Λ C₁ A₀)
    (hcoord : ∀ {N a d : ℕ},
      2 ≤ N → d ≤ a → A₀ ≤ ((a - d : ℕ) : ℝ) →
      ((1 - c) / 2) * (N : ℝ) ≤ ((a - d : ℕ) : ℝ) →
      (N : ℝ) * R ^ 2 / ((a : ℕ) : ℝ) ∈ Icc (1 + δ_lam) Λ →
      (N : ℝ) * R ^ 2 / ((a - d : ℕ) : ℝ) ∈ Icc (1 + δ_lam) Λ →
      C₁ * (1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * (N : ℝ)) ≤ 1 / 2 →
      Real.regularizedUpperGamma ((a : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ 1 / (N : ℝ) →
      Real.regularizedUpperGamma ((a - d : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ 1 / (N : ℝ) →
      ∃ err : ℝ,
        (Real.regularizedUpperGamma ((a - d : ℕ) : ℝ) ((N : ℝ) * R ^ 2) /
          Real.regularizedUpperGamma ((a : ℕ) : ℝ) ((N : ℝ) * R ^ 2)) *
        ((1 - Real.regularizedUpperGamma ((a : ℕ) : ℝ) ((N : ℝ) * R ^ 2)) /
          (1 - Real.regularizedUpperGamma ((a - d : ℕ) : ℝ) ((N : ℝ) * R ^ 2))) =
        Real.exp (-Real.log (R ^ 2 / (1 - c)) * (d : ℝ) + err) ∧
        |err| ≤ K_err * (1 + (d : ℝ) + (d : ℝ) ^ 2 +
          (d : ℝ) * |((a - d : ℕ) : ℝ) - (1 - c) * (N : ℝ)|) / (N : ℝ))
    {N : ℕ} (hm : overcrowdingCount c N ≤ N) (hN_ge3 : 3 ≤ N)
    (hMlog_le_half1c : (M + 2) * Real.log (N : ℝ) ≤ ((1 - c) / 2) * (N : ℝ))
    (hMlog_le_gap : (M + 2) * Real.log (N : ℝ) ≤
      ((R ^ 2 / (1 + δ_lam) - (1 - c)) / 2) * (N : ℝ))
    (hMlog_le_cN : (M + 2) * Real.log (N : ℝ) ≤ c * (N : ℝ))
    (hN_lin : 4 * (A₀ + 2) / (1 - c) + 4 / (R ^ 2 / (1 + δ_lam) - (1 - c)) +
      2 * C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2) + 4 ≤ (N : ℝ))
    (hcψ_N : Real.log (N : ℝ) + Real.log (3 / (2 * δ_lam) + 1) ≤
      (((1 - c) / 2) * ((1 + δ_lam) - 1 - Real.log (1 + δ_lam))) * (N : ℝ))
    (v : PartitionVec N (overcrowdingCount c N))
    (hv : v ∈ typicalPartitionSet N (overcrowdingCount c N) M) :
    ∃ E : ℝ,
      condSubsetWeight N (overcrowdingCount c N) R ((subsetToPartitionVec hm).symm v) /
        condSubsetWeight N (overcrowdingCount c N) R (groundSubset hm) =
      Real.exp (-Real.log (R ^ 2 / (1 - c)) *
        (∑ j : Fin (overcrowdingCount c N), v.1 j : ℝ) + E) ∧
      |E| ≤ K_err * ((M + 1) + M + M ^ 2 + M * (M + 2)) *
        ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by
  let m : ℕ := overcrowdingCount c N
  let P0 : ℝ := condSubsetWeight N m R (groundSubset hm)
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hR2_lt1 : R ^ 2 < 1 := by nlinarith
  have hc_pos : 0 < c := by linarith
  have hΛ_pos : 0 < Λ := by rw [hΛ_eq]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge3
      linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
  have hv_sum_le : (∑ k : Fin m, v.1 k : ℝ) ≤ M * Real.log (N : ℝ) :=
    mem_typicalPartitionSet_iff.1 hv
  have hm_gt : c * (N : ℝ) - 1 < (m : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
  have hm_le_real : (m : ℝ) ≤ c * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (mul_nonneg hc_pos.le hN_pos.le)
  let B : ℕ := Nat.floor (M * Real.log (N : ℝ))
  have hB_le : (B : ℝ) ≤ M * Real.log (N : ℝ) := Nat.floor_le (by positivity)
  have hB1_lt_m : B + 1 ≤ m := by
    have hMlog_shift : M * Real.log (N : ℝ) + 2 ≤ (M + 2) * Real.log (N : ℝ) := by nlinarith
    exact_mod_cast (show (B + 1 : ℝ) < (m : ℝ) by linarith).le
  let sB : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < B + 1)
  have hsB_card : sB.card = B + 1 := card_filter_fin_lt m (B + 1) hB1_lt_m
  have hv_zero : ∀ j : Fin m, j ∉ sB → v.1 j = 0 := by
    intro j hj
    simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact typicalPartitionVec_eq_zero_of_gt v hv_sum_le hj
  have hsum_sB : (∑ j ∈ sB, v.1 j : ℝ) = (∑ j : Fin m, v.1 j : ℝ) := by
    norm_cast; exact Finset.sum_subset (Finset.subset_univ sB) fun j _ hj ↦ hv_zero j hj
  let z : ℝ := (N : ℝ) * R ^ 2
  have hz0 : 0 < z := mul_pos hN_pos hR2
  have hprod_sB :
      condSubsetWeight N m R ((subsetToPartitionVec hm).symm v) / P0 =
      ∏ j ∈ sB, coordFactor N m z v j := by
    dsimp only [P0, m]
    rw [condSubsetWeight_ratio_eq_subsetWeight_ratio hm (by omega) hR0,
      subsetWeight_ratio_eq_prod hm (by omega) hR0]
    symm
    refine Finset.prod_subset (Finset.subset_univ sB) fun j _ hj ↦ ?_
    dsimp only [coordFactor]
    rw [hv_zero j hj, Nat.sub_zero]
    have hpos1 := Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega : 0 < N - m + j.1 + 1)) z
    have hlt1 := Real.regularizedUpperGamma_lt_one
      (Nat.cast_pos.2 (by omega : 0 < N - m + j.1 + 1)) hz0
    rw [div_self hpos1.ne', div_self (by linarith), mul_one]
  let c_gap : ℝ := R ^ 2 / (1 + δ_lam) - (1 - c)
  have hlin_nn1 : 0 ≤ 4 * (A₀ + 2) / (1 - c) := by positivity
  have hlin_nn2 : 0 ≤ 4 / c_gap := by positivity
  have hlin_nn3 : 0 ≤ 2 * C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2) := by positivity
  have hη_small : C₁ * (1 + 1 / δ_lam ^ 2) / (((1 - c) / 2) * (N : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 * C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2) ≤ (N : ℝ) := by
      dsimp [c_gap] at hlin_nn2; linarith
    have h2 := (div_le_iff₀ (by positivity : 0 < (1 - c) / 2)).1 h1
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hvj_le_sum : ∀ j : Fin m, (v.1 j : ℝ) ≤ M * Real.log (N : ℝ) := fun j ↦
    (by exact_mod_cast Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j) :
      (v.1 j : ℝ) ≤ ∑ k : Fin m, (v.1 k : ℝ)).trans hv_sum_le
  have hcoord_ex : ∀ j : Fin m, ∃ err_j : ℝ, j ∈ sB →
      coordFactor N m z v j =
      Real.exp (-Real.log (R ^ 2 / (1 - c)) * (v.1 j : ℝ) + err_j) ∧
      |err_j| ≤ K_err * (1 + (v.1 j : ℝ) + (v.1 j : ℝ) ^ 2 +
        (v.1 j : ℝ) * |((N - m + j.1 + 1 - v.1 j : ℕ) : ℝ) - (1 - c) * (N : ℝ)|) /
        (N : ℝ) := by
    intro j
    by_cases hj : j ∈ sB
    · have hj_le_B : (j.1 : ℝ) ≤ M * Real.log (N : ℝ) := by
        have hlt : j.1 < B + 1 := (Finset.mem_filter.1 hj).2
        exact (Nat.cast_le.2 (by omega : j.1 ≤ B)).trans hB_le
      have hvj_le := hvj_le_sum j
      have hvj_le_a : v.1 j ≤ N - m + j.1 + 1 := by have := v.2.2 j; omega
      let x' : ℝ := ((N - m + j.1 + 1 - v.1 j : ℕ) : ℝ)
      let x : ℝ := ((N - m + j.1 + 1 : ℕ) : ℝ)
      have hx'_cast : x' = (N : ℝ) - (m : ℝ) + (j.1 : ℝ) + 1 - (v.1 j : ℝ) := by
        dsimp [x']; rw [Nat.cast_sub hvj_le_a, Nat.cast_add, Nat.cast_add, Nat.cast_sub hm]
        push_cast; ring
      have hx_cast : x = (N : ℝ) - (m : ℝ) + (j.1 : ℝ) + 1 := by
        dsimp [x]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hm]; push_cast; ring
      have hx'_half : ((1 - c) / 2) * (N : ℝ) ≤ x' := by linarith
      have hx'_A : A₀ ≤ x' := by
        have h1 : 4 * (A₀ + 2) / (1 - c) ≤ (N : ℝ) := by dsimp [c_gap] at hlin_nn2; linarith
        linarith [(div_le_iff₀ h1c).1 h1]
      have hx_le_upper : x ≤ (R ^ 2 / (1 + δ_lam)) * (N : ℝ) := by
        have h1 : 4 / c_gap ≤ (N : ℝ) := by dsimp [c_gap] at *; linarith
        have h2 := (div_le_iff₀ hc_gap).1 h1
        have hgap_def : (N : ℝ) * c_gap = (R ^ 2 / (1 + δ_lam)) * (N : ℝ) - (1 - c) * (N : ℝ) := by
          dsimp [c_gap]; ring
        have hgap_half : ((R ^ 2 / (1 + δ_lam) - (1 - c)) / 2) * (N : ℝ) =
            ((R ^ 2 / (1 + δ_lam)) * (N : ℝ) - (1 - c) * (N : ℝ)) / 2 := by ring
        linarith
      have hlam_x : z / x ∈ Icc (1 + δ_lam) Λ := by
        have hx0 : 0 < x := lt_of_lt_of_le (by positivity) (hx'_half.trans (by linarith))
        constructor
        · rw [le_div_iff₀ hx0]
          have h1 := mul_le_mul_of_nonneg_left hx_le_upper (by positivity : 0 ≤ 1 + δ_lam)
          have hcancel : (1 + δ_lam) * ((R ^ 2 / (1 + δ_lam)) * (N : ℝ)) = z := by
            dsimp [z]; field_simp [(show 1 + δ_lam ≠ 0 by positivity)]
          linarith
        · rw [div_le_iff₀ hx0]
          have hx_ge : ((1 - c) / 2) * (N : ℝ) ≤ x := by linarith
          calc z = (R ^ 2 / (1 - c)) * ((1 - c) * (N : ℝ)) := by dsimp [z]; field_simp [h1c.ne']
            _ = Λ * (((1 - c) / 2) * (N : ℝ)) := by rw [hΛ_eq]; ring
            _ ≤ Λ * x := mul_le_mul_of_nonneg_left hx_ge hΛ_pos.le
      have hlam_x' : z / x' ∈ Icc (1 + δ_lam) Λ := by
        have hx'0 : 0 < x' := lt_of_lt_of_le (by positivity) hx'_half
        constructor
        · rw [le_div_iff₀ hx'0]
          have h1 : (1 + δ_lam) * x ≤ z := (le_div_iff₀ (by linarith)).1 hlam_x.1
          exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h1
        · rw [div_le_iff₀ hx'0]
          calc z = (R ^ 2 / (1 - c)) * ((1 - c) * (N : ℝ)) := by dsimp [z]; field_simp [h1c.ne']
            _ = Λ * (((1 - c) / 2) * (N : ℝ)) := by rw [hΛ_eq]; ring
            _ ≤ Λ * x' := mul_le_mul_of_nonneg_left hx'_half hΛ_pos.le
      obtain ⟨err_j, herr_j1, herr_j2⟩ := hcoord (by omega : 2 ≤ N) hvj_le_a hx'_A hx'_half
        hlam_x hlam_x' hη_small
        (regularizedUpperGamma_le_one_div_of_large_N hc1 hδ_lam hC₁ hA₀ hN_pos
          (by linarith) (hx'_A.trans (by linarith)) hlam_x hη_small hasymp hcψ_N)
        (regularizedUpperGamma_le_one_div_of_large_N hc1 hδ_lam hC₁ hA₀ hN_pos
          hx'_half hx'_A hlam_x' hη_small hasymp hcψ_N)
      exact ⟨err_j, fun _ ↦ ⟨herr_j1, herr_j2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose err_fn herr using hcoord_ex
  let E : ℝ := ∑ j ∈ sB, err_fn j
  refine ⟨E, ?_, ?_⟩
  · rw [hprod_sB, ← hsum_sB,
      Finset.prod_congr rfl (fun j hj ↦ (herr j hj).1), ← Real.exp_sum]
    congr 1; dsimp [E]; rw [Finset.sum_add_distrib, Finset.mul_sum]
  · have hterm_sB : ∀ j ∈ sB, |err_fn j| ≤
        (K_err / (N : ℝ)) * (1 + (1 + M * Real.log (N : ℝ) +
          (M + 2) * Real.log (N : ℝ)) * (v.1 j : ℝ)) := by
      intro j hj
      have hj_le_B : (j.1 : ℝ) ≤ M * Real.log (N : ℝ) := by
        have hlt : j.1 < B + 1 := (Finset.mem_filter.1 hj).2
        exact (Nat.cast_le.2 (by omega : j.1 ≤ B)).trans hB_le
      have hvj_le := hvj_le_sum j
      have hvj_le_a : v.1 j ≤ N - m + j.1 + 1 := by have := v.2.2 j; omega
      have hdiff_abs : |((N - m + j.1 + 1 - v.1 j : ℕ) : ℝ) - (1 - c) * (N : ℝ)| ≤
          (M + 2) * Real.log (N : ℝ) := by
        have hcast : ((N - m + j.1 + 1 - v.1 j : ℕ) : ℝ) - (1 - c) * (N : ℝ) =
            (c * (N : ℝ) - (m : ℝ)) + (j.1 : ℝ) + 1 - (v.1 j : ℝ) := by
          rw [Nat.cast_sub hvj_le_a, Nat.cast_add, Nat.cast_add, Nat.cast_sub hm]; push_cast; ring
        rw [hcast, abs_le]; constructor <;> linarith
      have hvj_nn : 0 ≤ (v.1 j : ℝ) := Nat.cast_nonneg _
      have hvj2 : (v.1 j : ℝ) ^ 2 ≤ (M * Real.log (N : ℝ)) * (v.1 j : ℝ) :=
        (sq _).trans_le (mul_le_mul_of_nonneg_right hvj_le hvj_nn)
      have hvjd : (v.1 j : ℝ) * |((N - m + j.1 + 1 - v.1 j : ℕ) : ℝ) - (1 - c) * (N : ℝ)| ≤
          ((M + 2) * Real.log (N : ℝ)) * (v.1 j : ℝ) :=
        (mul_le_mul_of_nonneg_left hdiff_abs hvj_nn).trans_eq (mul_comm _ _)
      calc |err_fn j| ≤ K_err * (1 + (v.1 j : ℝ) + (v.1 j : ℝ) ^ 2 +
            (v.1 j : ℝ) * |((N - m + j.1 + 1 - v.1 j : ℕ) : ℝ) - (1 - c) * (N : ℝ)|) /
            (N : ℝ) := (herr j hj).2
        _ ≤ K_err * (1 + (v.1 j : ℝ) + (M * Real.log (N : ℝ)) * (v.1 j : ℝ) +
            ((M + 2) * Real.log (N : ℝ)) * (v.1 j : ℝ)) / (N : ℝ) := by gcongr
        _ = (K_err / (N : ℝ)) * (1 + (1 + M * Real.log (N : ℝ) +
            (M + 2) * Real.log (N : ℝ)) * (v.1 j : ℝ)) := by ring
    have hsum_bound : ∑ j ∈ sB, |err_fn j| ≤
        K_err * ((B + 1 : ℝ) + (∑ j ∈ sB, (v.1 j : ℝ)) +
          (M * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ)) +
          ((M + 2) * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ))) / (N : ℝ) := by
      calc ∑ j ∈ sB, |err_fn j| ≤ ∑ j ∈ sB, (K_err / (N : ℝ)) *
            (1 + (1 + M * Real.log (N : ℝ) + (M + 2) * Real.log (N : ℝ)) * (v.1 j : ℝ)) :=
          Finset.sum_le_sum hterm_sB
        _ = (K_err / (N : ℝ)) * ((sB.card : ℝ) +
            (1 + M * Real.log (N : ℝ) + (M + 2) * Real.log (N : ℝ)) *
              (∑ j ∈ sB, (v.1 j : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum]
        _ = K_err * ((B + 1 : ℝ) + (∑ j ∈ sB, (v.1 j : ℝ)) +
            (M * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ)) +
            ((M + 2) * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ))) / (N : ℝ) := by
          rw [hsB_card]; push_cast; ring
    have hvsB_le : ∑ j ∈ sB, (v.1 j : ℝ) ≤ M * Real.log (N : ℝ) := by rw [hsum_sB]; exact hv_sum_le
    have hlog_pow1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 :=
      (by ring : Real.log (N : ℝ) = Real.log (N : ℝ) * 1 * 1).trans_le
        ((by gcongr : Real.log (N : ℝ) * 1 * 1 ≤
          Real.log (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ)).trans_eq (by ring))
    have hlog_pow2 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 :=
      (mul_one _).symm.trans_le ((by gcongr :
        (Real.log (N : ℝ)) ^ 2 * 1 ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ)).trans_eq (by ring))
    have hB_le_log3 : (B + 1 : ℝ) ≤ (M + 1) * (Real.log (N : ℝ)) ^ 3 := by
      linarith [mul_le_mul_of_nonneg_left hlog_pow1 hM_pos.le]
    have hsum_le_log3 : ∑ j ∈ sB, (v.1 j : ℝ) ≤ M * (Real.log (N : ℝ)) ^ 3 :=
      hvsB_le.trans (mul_le_mul_of_nonneg_left hlog_pow1 hM_pos.le)
    have hsum2_le_log3 : (M * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ)) ≤
        M ^ 2 * (Real.log (N : ℝ)) ^ 3 :=
      (mul_le_mul_of_nonneg_left hvsB_le (by positivity)).trans
        ((by ring : (M * Real.log (N : ℝ)) * (M * Real.log (N : ℝ)) =
          M ^ 2 * (Real.log (N : ℝ)) ^ 2).trans_le
          (mul_le_mul_of_nonneg_left hlog_pow2 (sq_nonneg M)))
    have hsum3_le_log3 : ((M + 2) * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ)) ≤
        M * (M + 2) * (Real.log (N : ℝ)) ^ 3 :=
      (mul_le_mul_of_nonneg_left hvsB_le (by positivity)).trans
        ((by ring : ((M + 2) * Real.log (N : ℝ)) * (M * Real.log (N : ℝ)) =
          M * (M + 2) * (Real.log (N : ℝ)) ^ 2).trans_le
          (mul_le_mul_of_nonneg_left hlog_pow2 (by positivity)))
    calc |E| ≤ ∑ j ∈ sB, |err_fn j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ K_err * ((B + 1 : ℝ) + (∑ j ∈ sB, (v.1 j : ℝ)) +
          (M * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ)) +
          ((M + 2) * Real.log (N : ℝ)) * (∑ j ∈ sB, (v.1 j : ℝ))) / (N : ℝ) := hsum_bound
      _ ≤ K_err * ((M + 1) * (Real.log (N : ℝ)) ^ 3 + M * (Real.log (N : ℝ)) ^ 3 +
          M ^ 2 * (Real.log (N : ℝ)) ^ 3 + M * (M + 2) * (Real.log (N : ℝ)) ^ 3) / (N : ℝ) := by
        gcongr
      _ = K_err * ((M + 1) + M + M ^ 2 + M * (M + 2)) *
          ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by ring

/-- Typical partition vector set and asymptotic weight formula (Theorem `set distribution` of
`arXiv:2511.12654`): for $R \in (0, 1)$ and $c \in (1 - R^2, 1)$, there exists $M_0 > 0$ such
that for every $M > M_0$, there exist $K > 0$, $C > 0$, and $N_0 \in \mathbb{N}$ such that for all
$N \ge N_0$:
1. $\mathbb{P}_c(n(J) \notin \mathcal{B}_N) \le K P_{\mathbf{0}} N^{-10}$;
2. for all $\mathbf{n} \in \mathcal{B}_N$,
   $$\left|\frac{P_{\mathbf{n}}}{P_{\mathbf{0}}} - \exp\Bigl(-k \sum_{j=1}^{N_c} n_j\Bigr)\right|
   \le C \exp\Bigl(-k \sum_{j=1}^{N_c} n_j\Bigr) \frac{\log^3 N}{N}, \qquad
   k = \log\frac{R^2}{1 - c}.$$ -/
theorem set_distribution {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ M₀ > 0, ∀ {M : ℝ}, M₀ < M →
      ∃ K > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (hm : overcrowdingCount c N ≤ N),
          (∑ v ∈ Finset.univ \ typicalPartitionSet N (overcrowdingCount c N) M,
            condSubsetWeight N (overcrowdingCount c N) R
              ((subsetToPartitionVec hm).symm v) ≤
            K * condSubsetWeight N (overcrowdingCount c N) R (groundSubset hm) *
              (N : ℝ) ^ (-10 : ℤ)) ∧
          (∀ v ∈ typicalPartitionSet N (overcrowdingCount c N) M,
            |condSubsetWeight N (overcrowdingCount c N) R
                ((subsetToPartitionVec hm).symm v) /
              condSubsetWeight N (overcrowdingCount c N) R (groundSubset hm) -
              Real.exp (-Real.log (R ^ 2 / (1 - c)) *
                (∑ j : Fin (overcrowdingCount c N), v.1 j : ℝ))| ≤
              C * Real.exp (-Real.log (R ^ 2 / (1 - c)) *
                (∑ j : Fin (overcrowdingCount c N), v.1 j : ℝ)) *
                ((Real.log (N : ℝ)) ^ 3 / (N : ℝ))) := by
  obtain ⟨M₀, hM₀, hbig⟩ := bound_on_big_sum hR0 hR1 hc0 hc1
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hR2_lt1 : R ^ 2 < 1 := by nlinarith
  have hc_pos : 0 < c := by linarith
  have hΛ₀ : 1 < R ^ 2 / (1 - c) := (one_lt_div h1c).2 (by linarith)
  let δ_lam : ℝ := (R ^ 2 / (1 - c) - 1) / 2
  have hδ_lam : 0 < δ_lam := half_pos (sub_pos.2 hΛ₀)
  let Λ : ℝ := 2 * (R ^ 2 / (1 - c))
  have hΛ : 1 + δ_lam ≤ Λ := by dsimp [δ_lam, Λ]; linarith
  obtain ⟨C₁, hC₁, A₀, hA₀, hasymp⟩ := incomplete_gamma_upper_asymp_Icc hδ_lam hΛ
  obtain ⟨K_err, hK_err, hcoord⟩ := single_coord_asymp_bound hR0 hc1 hδ_lam hΛ hC₁ hA₀ hasymp
  refine ⟨M₀, hM₀, fun {M} hM ↦ ?_⟩
  have hM_pos : 0 < M := hM₀.trans hM
  obtain ⟨N₁, hN₁⟩ := hbig hM
  let C_tot : ℝ := K_err * ((M + 1) + M + M ^ 2 + M * (M + 2))
  have hC_tot : 0 < C_tot := by positivity
  let C : ℝ := 2 * C_tot
  let ψ₀ : ℝ := (1 + δ_lam) - 1 - Real.log (1 + δ_lam)
  have hψ₀ : 0 < ψ₀ := sub_one_sub_log_pos (by linarith)
  let c_ψ : ℝ := ((1 - c) / 2) * ψ₀
  have hc_ψ : 0 < c_ψ := by positivity
  let c_gap : ℝ := R ^ 2 / (1 + δ_lam) - (1 - c)
  have hc_gap : 0 < c_gap := by
    dsimp [c_gap, δ_lam]; rw [sub_pos, lt_div_iff₀ (by positivity)]
    have h1 : (1 - c) * (1 + (R ^ 2 / (1 - c) - 1) / 2) = (R ^ 2 + (1 - c)) / 2 := by
      field_simp [h1c.ne']; ring
    rw [h1]; linarith
  let N_lin : ℕ := Nat.ceil (4 * (A₀ + 2) / (1 - c) + 4 / c_gap +
    2 * C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2) + 4) + 3
  let N_log : ℕ := Nat.ceil ((216 * (M + 2) / min ((1 - c) / 2) (min (c_gap / 2) c)) ^ 2 +
    (216 * (2 * C_tot)) ^ 2) + 3
  let N_tail : ℕ := Nat.ceil ((4 / c_ψ) ^ 2 +
    (2 * Real.log (3 / (2 * δ_lam) + 1) / c_ψ) + 2) + 3
  refine ⟨1, zero_lt_one, C, by positivity, max N₁ (max N_lin (max N_log N_tail)), fun N hN hm ↦ ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_lin' : N_lin ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_log' : N_log ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN_tail' : N_tail ≤ N := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  let m : ℕ := overcrowdingCount c N
  let P0 : ℝ := condSubsetWeight N m R (groundSubset hm)
  have hN_ge3 : 3 ≤ N := by dsimp [N_lin] at hN_lin'; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge3
      linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
  constructor
  · let e := subsetToPartitionVec hm
    have hsum_tail :
        ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, condSubsetWeight N m R (e.symm v) =
        ∑ J ∈ Finset.univ.filter (fun J : SubsetOfCard N m ↦
          M * Real.log (N : ℝ) < (∑ k : Fin m, (e J).1 k : ℝ)),
          condSubsetWeight N m R J := by
      refine (Finset.sum_equiv e (fun J ↦ ?_) (fun J _ ↦ ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          mem_typicalPartitionSet_iff, not_le]
      · simp only [e.symm_apply_apply]
    rw [hsum_tail, one_mul]; exact hN₁ N hN₁' hm
  · intro v hv
    have hlog3_sqrt : (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ≤ 216 / Real.sqrt (N : ℝ) :=
      log_cube_div_le hN_gt1.le
    have hN_log_ge : (216 * (M + 2) / min ((1 - c) / 2) (min (c_gap / 2) c)) ^ 2 +
        (216 * (2 * C_tot)) ^ 2 ≤ (N : ℝ) :=
      le_of_ceil_add_le (by dsimp [N_log] at hN_log'; omega)
    have hsqrt_1 : 216 * (M + 2) / min ((1 - c) / 2) (min (c_gap / 2) c) ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (216 * (2 * C_tot))])
    have hsqrt_2 : 216 * (2 * C_tot) ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by
        linarith [sq_nonneg (216 * (M + 2) / min ((1 - c) / 2) (min (c_gap / 2) c))])
    have hMlog_div : (M + 2) * Real.log (N : ℝ) / (N : ℝ) ≤
        min ((1 - c) / 2) (min (c_gap / 2) c) := by
      have hmin_pos : 0 < min ((1 - c) / 2) (min (c_gap / 2) c) := by positivity
      have h1 : Real.log (N : ℝ) / (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 / (N : ℝ) :=
        div_le_div_of_nonneg_right ((by ring : Real.log (N : ℝ) = Real.log (N : ℝ) * 1 * 1).trans_le
          ((by gcongr : Real.log (N : ℝ) * 1 * 1 ≤
            Real.log (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ)).trans_eq (by ring))) hN_pos.le
      have h2 : 216 / Real.sqrt (N : ℝ) ≤ min ((1 - c) / 2) (min (c_gap / 2) c) / (M + 2) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 hN_pos) (by positivity)]
        linarith [(div_le_iff₀ hmin_pos).1 hsqrt_1]
      calc (M + 2) * Real.log (N : ℝ) / (N : ℝ) = (M + 2) * (Real.log (N : ℝ) / (N : ℝ)) := by ring
        _ ≤ (M + 2) * (216 / Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans hlog3_sqrt) (by positivity)
        _ ≤ (M + 2) * (min ((1 - c) / 2) (min (c_gap / 2) c) / (M + 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = min ((1 - c) / 2) (min (c_gap / 2) c) := mul_div_cancel₀ _ (by positivity)
    have hMlog_le_half1c : (M + 2) * Real.log (N : ℝ) ≤ ((1 - c) / 2) * (N : ℝ) := by
      linarith [(div_le_iff₀ hN_pos).1 (hMlog_div.trans (min_le_left _ _))]
    have hMlog_le_gap : (M + 2) * Real.log (N : ℝ) ≤ (c_gap / 2) * (N : ℝ) := by
      linarith [(div_le_iff₀ hN_pos).1
        (hMlog_div.trans ((min_le_right _ _).trans (min_le_left _ _)))]
    have hMlog_le_cN : (M + 2) * Real.log (N : ℝ) ≤ c * (N : ℝ) := by
      linarith [(div_le_iff₀ hN_pos).1
        (hMlog_div.trans ((min_le_right _ _).trans (min_le_right _ _)))]
    have hN_lin_ge : 4 * (A₀ + 2) / (1 - c) + 4 / c_gap +
        2 * C₁ * (1 + 1 / δ_lam ^ 2) / ((1 - c) / 2) + 4 ≤ (N : ℝ) :=
      le_of_ceil_add_le (by dsimp [N_lin] at hN_lin'; omega)
    have hN_tail_ge : (4 / c_ψ) ^ 2 +
        (2 * Real.log (3 / (2 * δ_lam) + 1) / c_ψ) + 2 ≤ (N : ℝ) :=
      le_of_ceil_add_le (by dsimp [N_tail] at hN_tail'; omega)
    have hcψ_N : Real.log (N : ℝ) + Real.log (3 / (2 * δ_lam) + 1) ≤ c_ψ * (N : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (3 / (2 * δ_lam) + 1) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 3 / (2 * δ_lam) by positivity])
      have h1 : (4 / c_ψ) ^ 2 ≤ (N : ℝ) := by
        linarith [show 0 ≤ 2 * Real.log (3 / (2 * δ_lam) + 1) / c_ψ by positivity]
      have h3 : 4 ≤ c_ψ * Real.sqrt (N : ℝ) := by
        linarith [(div_le_iff₀ hc_ψ).1 (Real.le_sqrt_of_sq_le h1)]
      have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h1' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN_pos)
        have h2' : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
        linarith
      have hhalf1 : Real.log (N : ℝ) ≤ (c_ψ / 2) * (N : ℝ) :=
        hlog_sqrt.trans
          ((mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (c_ψ / 2) * Real.sqrt (N : ℝ))
            (Real.sqrt_nonneg _)).trans_eq
            (by rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]))
      have hhalf2 : Real.log (3 / (2 * δ_lam) + 1) ≤ (c_ψ / 2) * (N : ℝ) := by
        have h1' : 2 * Real.log (3 / (2 * δ_lam) + 1) / c_ψ ≤ (N : ℝ) := by
          linarith [sq_nonneg (4 / c_ψ)]
        linarith [(div_le_iff₀ hc_ψ).1 h1']
      linarith
    obtain ⟨E, hprod_exp, hE_abs⟩ := typicalPartitionVec_error_bound hR0 hR1 hc0 hc1
      hδ_lam rfl hc_gap hC₁ hA₀ hK_err hM_pos hasymp hcoord hm hN_ge3
      hMlog_le_half1c hMlog_le_gap hMlog_le_cN hN_lin_ge hcψ_N v hv
    have hE_half : |E| ≤ 1 / 2 := by
      have h1 : 216 / Real.sqrt (N : ℝ) ≤ 1 / (2 * C_tot) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.2 hN_pos) (by positivity)]; linarith [hsqrt_2]
      calc |E| ≤ C_tot * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := hE_abs
        _ ≤ C_tot * (216 / Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hlog3_sqrt hC_tot.le
        _ ≤ C_tot * (1 / (2 * C_tot)) := mul_le_mul_of_nonneg_left h1 hC_tot.le
        _ = 1 / 2 := by field_simp [hC_tot.ne']
    let mainTerm : ℝ := Real.exp (-Real.log (R ^ 2 / (1 - c)) *
      (∑ j : Fin (overcrowdingCount c N), v.1 j : ℝ))
    have hmain_pos : 0 < mainTerm := Real.exp_pos _
    have hdiff_eq :
        condSubsetWeight N (overcrowdingCount c N) R ((subsetToPartitionVec hm).symm v) /
          condSubsetWeight N (overcrowdingCount c N) R (groundSubset hm) - mainTerm =
        mainTerm * (Real.exp E - 1) := by
      rw [hprod_exp, Real.exp_add]; dsimp [mainTerm]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos hmain_pos]
    calc mainTerm * |Real.exp E - 1| ≤ mainTerm * (2 * |E|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_two_mul hE_half) hmain_pos.le
      _ ≤ mainTerm * (2 * (C_tot * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_abs zero_le_two) hmain_pos.le
      _ = C * mainTerm * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) := by dsimp [C]; ring

end Papers.arxiv_2511_12654

end

end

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

public import Papers.arxiv_2511_12654.SpecialFunctions
public import Papers.arxiv_2511_12654.SubsetBijection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditional Set Distribution Asymptotics for the Overcrowded Ginibre Ensemble

This module formalizes Section 2 (Equations (2.11)–(2.12), Lemma `first bound`,
Lemma `bound on big sum`, and Theorem `set distribution`) of Offer Kopelevitch,
*The Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_12654

/-! ### Consecutive Regularized Upper Gamma Ratio Bounds -/

private lemma upperIncompleteGamma_le_of_lt {a z : ℝ} (ha1 : 1 ≤ a) (haz : a < z) :
    Real.upperIncompleteGamma a z ≤ z ^ (a - 1) * Real.exp (-z) / (1 - (a - 1) / z) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hz0 : 0 < z := ha0.trans haz
  let α : ℝ := 1 - (a - 1) / z
  have hα : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one hz0]; linarith
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ioi z) := by
    have h := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := α) (a := z)
      zero_lt_one hα hz0.le
    exact (by ext t; simp [neg_mul] :
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-(α * t))) = fun t ↦ Real.exp (-α * t)) ▸ h
  have hpoint : ∀ t ∈ Ioi z,
      t ^ (a - 1) * Real.exp (-t) ≤ z ^ (a - 1) * Real.exp (-(a - 1)) * Real.exp (-α * t) := by
    intro t (ht : z < t)
    have htz : 0 < t / z := div_pos (hz0.trans ht) hz0
    have hlog : Real.log (t / z) ≤ (t - z) / z := by
      have h1 := Real.log_le_sub_one_of_pos htz
      have h2 : t / z - 1 = (t - z) / z := by field_simp [hz0.ne']
      linarith
    have hrpow : t ^ (a - 1) ≤ z ^ (a - 1) * Real.exp ((a - 1) * ((t - z) / z)) := by
      calc t ^ (a - 1) = (z * (t / z)) ^ (a - 1) := by
            conv_lhs => rw [(mul_div_cancel₀ t hz0.ne').symm]
        _ = z ^ (a - 1) * Real.exp ((a - 1) * Real.log (t / z)) := by
            rw [Real.mul_rpow hz0.le htz.le, Real.rpow_def_of_pos htz,
              mul_comm (Real.log (t / z)) (a - 1)]
        _ ≤ z ^ (a - 1) * Real.exp ((a - 1) * ((t - z) / z)) := by gcongr
    calc t ^ (a - 1) * Real.exp (-t)
        ≤ (z ^ (a - 1) * Real.exp ((a - 1) * ((t - z) / z))) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
      _ = z ^ (a - 1) * Real.exp ((a - 1) * ((t - z) / z) + -t) := by rw [mul_assoc, ← Real.exp_add]
      _ = z ^ (a - 1) * Real.exp (-(a - 1) + -α * t) := by
          congr 2; dsimp [α]; field_simp [hz0.ne']; ring
      _ = z ^ (a - 1) * Real.exp (-(a - 1)) * Real.exp (-α * t) := by rw [Real.exp_add, mul_assoc]
  have heval : ∫ t in Ioi z, Real.exp (-α * t) = Real.exp (-α * z) / α := by
    have h := Real.integral_Ioi_rpow_mul_exp_neg_mul (s := 1) (c := α) (a := z) hα hz0.le
    simp only [sub_self, Real.rpow_zero, one_mul,
      Real.upperIncompleteGamma_one_left (mul_nonneg hα.le hz0.le)] at h
    rw [show (fun t : ℝ ↦ Real.exp (-α * t)) = fun t ↦ Real.exp (-(α * t)) by ext t; ring_nf,
      h, neg_mul, Real.rpow_neg_one, inv_mul_eq_div]
  rw [Real.upperIncompleteGamma_eq_integral hz0.le]
  calc ∫ t in Ioi z, t ^ (a - 1) * Real.exp (-t)
      ≤ ∫ t in Ioi z, z ^ (a - 1) * Real.exp (-(a - 1)) * Real.exp (-α * t) :=
        setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hz0)
          (hint_exp.const_mul _) measurableSet_Ioi hpoint
    _ = z ^ (a - 1) * Real.exp (-(a - 1)) * ∫ t in Ioi z, Real.exp (-α * t) :=
        integral_const_mul _ _
    _ = z ^ (a - 1) * Real.exp (-z) / α := by
        rw [heval, ← mul_div_assoc, mul_assoc, ← Real.exp_add]
        congr 3; dsimp [α]; field_simp [hz0.ne']; ring

/-- Consecutive regularized upper incomplete Gamma ratio bound (Equations (2.11)–(2.12) of
`arXiv:2511.12654`): for every $\delta \in (0, 1)$, there exists $\kappa \in (0, 1)$ such that
for all $N \ge 1$, $R > 0$, and $1 \le n < N R^2 (1 - \delta)$,
$$Q(n, N R^2) / Q(n + 1, N R^2) \le \kappa.$$ -/
theorem regularizedUpperGamma_ratio_le_of_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ {N n : ℕ} {R : ℝ}, 1 ≤ N → 0 < R → 1 ≤ n →
      (n : ℝ) < (N : ℝ) * R ^ 2 * (1 - δ) →
      Real.regularizedUpperGamma n ((N : ℝ) * R ^ 2) /
        Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ κ := by
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, fun {N n R} hN hR hn hlt ↦ ?_⟩
  let z : ℝ := (N : ℝ) * R ^ 2
  have hz_pos : 0 < z := mul_pos (Nat.cast_pos.2 (by omega)) (sq_pos_of_pos hR)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hnz : (n : ℝ) < z := by nlinarith
  let α : ℝ := 1 - ((n : ℝ) - 1) / z
  have hα_pos : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one hz_pos]; linarith
  have hG_pos : 0 < Real.upperIncompleteGamma n z := Real.upperIncompleteGamma_pos hn_pos z
  have hpow_ge : (z - ((n : ℝ) - 1)) * Real.upperIncompleteGamma n z ≤
      z ^ (n : ℝ) * Real.exp (-z) := by
    have h2 := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hα_pos).1 (upperIncompleteGamma_le_of_lt (by exact_mod_cast hn) hnz)) hz_pos.le
    have hza : z * α = z - ((n : ℝ) - 1) := by dsimp [α]; field_simp [hz_pos.ne']
    have hr : z * z ^ ((n : ℝ) - 1) = z ^ (n : ℝ) := by
      rw [← Real.rpow_one_add' hz_pos.le (by linarith : (1 : ℝ) + ((n : ℝ) - 1) ≠ 0),
        show (1 : ℝ) + ((n : ℝ) - 1) = (n : ℝ) by ring]
    rwa [mul_comm (Real.upperIncompleteGamma n z) α, ← mul_assoc, hza, ← mul_assoc, hr] at h2
  have hrec : (z + 1) * Real.upperIncompleteGamma n z ≤
      Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) z := by
    rw [Nat.cast_add_one, incomplete_gamma_recursion hn_pos hz_pos.le]; linarith
  have hQ_den : Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) z =
      Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) z / ((n : ℝ) * Real.Gamma n) := by
    rw [Real.regularizedUpperGamma_of_pos_left (by positivity),
      Nat.cast_add_one, Real.Gamma_add_one hn_pos.ne']
  have hQ_den_pos : 0 < Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) z :=
    Real.regularizedUpperGamma_pos (by positivity) z
  rw [Real.regularizedUpperGamma_of_pos_left hn_pos z, hQ_den,
    div_le_iff₀ (by rw [hQ_den] at hQ_den_pos; exact hQ_den_pos),
    show (1 - δ) * (Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) z / ((n : ℝ) * Real.Gamma n)) =
      ((1 - δ) * Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) z / (n : ℝ)) / Real.Gamma n by ring]
  refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hn_pos).le
  rw [le_div_iff₀ hn_pos]
  have h1δ : 0 < 1 - δ := by linarith
  calc Real.upperIncompleteGamma n z * (n : ℝ)
      ≤ Real.upperIncompleteGamma n z * ((z + 1) * (1 - δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hG_pos.le
    _ = (1 - δ) * ((z + 1) * Real.upperIncompleteGamma n z) := by ring
    _ ≤ (1 - δ) * Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) z :=
        mul_le_mul_of_nonneg_left hrec h1δ.le

private lemma regularizedUpperGamma_nat_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {z : ℝ} (hz : 0 < z) :
    Real.regularizedUpperGamma a z ≤ Real.regularizedUpperGamma b z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : ((a + (d + 1) : ℕ) : ℝ) = (((a + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a + (d + 1) = a + d + 1)
    exact (ih (by omega)).trans
      (by rw [heq]; exact (incomplete_gamma_monotone (by omega : 1 ≤ a + d) hz).le)

private lemma regularizedUpperGamma_sub_ratio_le_pow {δ κ : ℝ} (hκ0 : 0 ≤ κ)
    (hstep : ∀ {N n : ℕ} {R : ℝ}, 1 ≤ N → 0 < R → 1 ≤ n →
      (n : ℝ) < (N : ℝ) * R ^ 2 * (1 - δ) →
      Real.regularizedUpperGamma n ((N : ℝ) * R ^ 2) /
        Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ κ)
    {N a d : ℕ} {R : ℝ} (hN : 1 ≤ N) (hR : 0 < R) (ha : 1 ≤ a)
    (had : ((a + d : ℕ) : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ)) :
    Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) /
      Real.regularizedUpperGamma ((a + d : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ κ ^ d := by
  induction d with
  | zero =>
    simp only [add_zero, pow_zero]
    rw [div_self (Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega)) _).ne']
  | succ d ih =>
    have had' : ((a + d : ℕ) : ℝ) < (N : ℝ) * R ^ 2 * (1 - δ) := by
      have : ((a + d : ℕ) : ℝ) < ((a + (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + d < a + d + 1)
      linarith
    have hpos_mid :=
      Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega : 0 < a + d)) ((N : ℝ) * R ^ 2)
    have hpos_hi := Real.regularizedUpperGamma_pos
      (Nat.cast_pos.2 (by omega : 0 < a + (d + 1))) ((N : ℝ) * R ^ 2)
    have hsplit :
        Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) /
          Real.regularizedUpperGamma ((a + (d + 1) : ℕ) : ℝ) ((N : ℝ) * R ^ 2) =
        (Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) /
          Real.regularizedUpperGamma ((a + d : ℕ) : ℝ) ((N : ℝ) * R ^ 2)) *
        (Real.regularizedUpperGamma ((a + d : ℕ) : ℝ) ((N : ℝ) * R ^ 2) /
          Real.regularizedUpperGamma ((a + d + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2)) := by
      have heq : ((a + (d + 1) : ℕ) : ℝ) = ((a + d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + (d + 1) = a + d + 1)
      rw [heq]; field_simp [hpos_mid.ne', hpos_hi.ne']
    rw [hsplit, pow_succ]
    exact mul_le_mul (ih had'.le) (hstep hN hR (by omega : 1 ≤ a + d) had')
      (div_nonneg (Real.regularizedUpperGamma_nonneg _ _) hpos_hi.le) (pow_nonneg hκ0 d)

/-! ### Shared Finite-Index, Product, and Geometric Tail Helpers -/

private abbrev coordFactor (N m : ℕ) (z : ℝ) (v : PartitionVec N m) (k : Fin m) : ℝ :=
  (Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) z /
    Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) z) *
  ((1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) z) /
    (1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) z))

private lemma card_filter_fin_lt (m D : ℕ) (hDm : D ≤ m) :
    (Finset.univ.filter (fun k : Fin m ↦ k.1 < D)).card = D := by
  have hbij : Finset.univ.image (fun j : Fin D ↦ (⟨j.1, lt_of_lt_of_le j.2 hDm⟩ : Fin m)) =
      Finset.univ.filter (fun k : Fin m ↦ k.1 < D) := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; exact j.2, fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)

private lemma fin_prod_le_prod {m : ℕ} {f g : Fin m → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hfg : ∀ k, f k ≤ g k) :
    ∏ k : Fin m, f k ≤ ∏ k : Fin m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun k ↦ hf k.succ) (fun k ↦ hfg k.succ))
      (Finset.prod_nonneg fun k _ ↦ hf k.succ) ((hf 0).trans (hfg 0))

private lemma le_of_ceil_add_le {X : ℝ} {k N : ℕ} (h : Nat.ceil X + k ≤ N) : X ≤ (N : ℝ) :=
  (Nat.le_ceil X).trans (Nat.cast_le.2 (by omega))

private lemma geom_sum_Ico_mul_one_sub_le {r : ℝ} (A B : ℕ) (hAB : A ≤ B) :
    ∑ S ∈ Finset.Ico A B, (r ^ S - r ^ (S + 1)) ≤ r ^ A - r ^ B := by
  induction B with
  | zero => obtain rfl : A = 0 := Nat.eq_zero_of_le_zero hAB; simp
  | succ B ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt)]
      linarith [ih (Nat.le_of_lt_succ hlt)]

private lemma geom_sum_Ico_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A B : ℕ) :
    ∑ S ∈ Finset.Ico A B, r ^ S ≤ r ^ A / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.2 hr1), Finset.sum_mul,
    Finset.sum_congr rfl (fun S _ ↦ show r ^ S * (1 - r) = r ^ S - r ^ (S + 1) by
      rw [pow_succ]; ring)]
  by_cases hAB : A ≤ B
  · linarith [geom_sum_Ico_mul_one_sub_le (r := r) A B hAB, pow_nonneg hr0 B]
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; exact pow_nonneg hr0 A

private lemma sum_pow_partitionVec_le_geom {N m D L₀ : ℕ} (hm : m ≤ N) (hDL : L₀ ≤ D)
    {r k_part r_tilde : ℝ} (hr0 : 0 ≤ r) (hrk : k_part * r = r_tilde)
    (hpart : ∀ n : ℕ, L₀ ≤ n → (Fintype.card (Nat.Partition n) : ℝ) ≤ k_part ^ n) :
    ∑ v ∈ Finset.univ.filter (fun v : PartitionVec N m ↦ D ≤ ∑ k : Fin m, v.1 k),
      r ^ (∑ k : Fin m, v.1 k) ≤ ∑ S ∈ Finset.Ico D (N * N + 1), r_tilde ^ S := by
  let candV := Finset.univ.filter (fun v : PartitionVec N m ↦ D ≤ ∑ k : Fin m, v.1 k)
  rw [(Finset.sum_fiberwise_of_maps_to (fun v hv ↦ by
    have hv_hi : ∑ k : Fin m, v.1 k < N * N + 1 := by
      calc ∑ k : Fin m, v.1 k ≤ ∑ _k : Fin m, (N - m) := Finset.sum_le_sum fun k _ ↦ v.2.2 k
        _ = m * (N - m) := by simp
        _ ≤ N * N := Nat.mul_le_mul hm (Nat.sub_le N m)
        _ < N * N + 1 := Nat.lt_succ_self _
    exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hv).2, hv_hi⟩) _).symm]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.1 hv).2]),
    Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((candV.filter (fun v : PartitionVec N m ↦ ∑ k : Fin m, v.1 k = S)).card : ℝ) ≤
      (Fintype.card (Nat.Partition S) : ℝ) := by
    have hc1 : (candV.filter (fun v : PartitionVec N m ↦ ∑ k : Fin m, v.1 k = S)).card ≤
        Fintype.card {v : PartitionVec N m // ∑ k : Fin m, v.1 k = S} := by
      rw [Fintype.card_subtype]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ candV))
    exact (Nat.cast_le.2 hc1).trans (Nat.cast_le.2 (card_partitionVec_sum_le N m S))
  calc ((candV.filter (fun v : PartitionVec N m ↦ ∑ k : Fin m, v.1 k = S)).card : ℝ) * r ^ S
      ≤ (Fintype.card (Nat.Partition S) : ℝ) * r ^ S :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hr0 S)
    _ ≤ (k_part ^ S) * r ^ S :=
        mul_le_mul_of_nonneg_right (hpart S (hDL.trans (Finset.mem_Ico.1 hS).1))
          (pow_nonneg hr0 S)
    _ = r_tilde ^ S := by rw [← mul_pow, hrk]

/-! ### Exponential Tail Bound (`first bound`) -/

private lemma ginibre_coord_ratio_nonneg {N m : ℕ} (hm : m ≤ N) {R : ℝ} (hR : 0 < R)
    (v : PartitionVec N m) (k : Fin m) :
    0 ≤ coordFactor N m ((N : ℝ) * R ^ 2) v k := by
  have hz : 0 < (N : ℝ) * R ^ 2 :=
    mul_pos (Nat.cast_pos.2 (by have := k.2; omega)) (sq_pos_of_pos hR)
  have hq0_pos := Real.regularizedUpperGamma_pos
    (Nat.cast_pos.2 (by have := v.2.2 k; omega : 0 < N - m + k.1 + 1 - v.1 k)) ((N : ℝ) * R ^ 2)
  have hq1_pos := Real.regularizedUpperGamma_pos
    (Nat.cast_pos.2 (by omega : 0 < N - m + k.1 + 1)) ((N : ℝ) * R ^ 2)
  have hq0_lt1 := Real.regularizedUpperGamma_lt_one
    (Nat.cast_pos.2 (by have := v.2.2 k; omega : 0 < N - m + k.1 + 1 - v.1 k)) hz
  have hq1_lt1 := Real.regularizedUpperGamma_lt_one
    (Nat.cast_pos.2 (by omega : 0 < N - m + k.1 + 1)) hz
  exact mul_nonneg (div_nonneg hq0_pos.le hq1_pos.le) (div_nonneg (by linarith) (by linarith))

private lemma subsetWeight_ratio_le_pow_prefix {N m D : ℕ} (hm : m ≤ N) (hN : 1 ≤ N)
    {R δ κ : ℝ} (hR : 0 < R) (hκ0 : 0 < κ)
    (hstep : ∀ {N' n : ℕ} {R' : ℝ}, 1 ≤ N' → 0 < R' → 1 ≤ n →
      (n : ℝ) < (N' : ℝ) * R' ^ 2 * (1 - δ) →
      Real.regularizedUpperGamma n ((N' : ℝ) * R' ^ 2) /
        Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) ((N' : ℝ) * R' ^ 2) ≤ κ)
    (hD_bound : ((N - m + D : ℕ) : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ))
    (v : PartitionVec N m) :
    condSubsetWeight N m R ((subsetToPartitionVec hm).symm v) /
      condSubsetWeight N m R (groundSubset hm) ≤
      κ ^ (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < D), v.1 k) := by
  let z : ℝ := (N : ℝ) * R ^ 2
  have hz_pos : 0 < z := mul_pos (Nat.cast_pos.2 (by omega)) (sq_pos_of_pos hR)
  rw [condSubsetWeight_ratio_eq_subsetWeight_ratio hm (by omega) hR,
    subsetWeight_ratio_eq_prod hm (by omega) hR]
  let sD : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ k.1 < D)
  have hterm_le : ∀ k : Fin m,
      coordFactor N m z v k ≤ if k ∈ sD then κ ^ (v.1 k) else 1 := by
    intro k
    have hvk : v.1 k ≤ N - m := v.2.2 k
    let a0 : ℕ := N - m + k.1 + 1 - v.1 k
    let a1 : ℕ := N - m + k.1 + 1
    have ha0_ge : 1 ≤ a0 := by omega
    have ha1_eq : a0 + v.1 k = a1 := by omega
    have hq0_pos := Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega : 0 < a0)) z
    have hq1_pos := Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega : 0 < a1)) z
    have hq0_lt1 := Real.regularizedUpperGamma_lt_one (Nat.cast_pos.2 (by omega : 0 < a0)) hz_pos
    have hq1_lt1 := Real.regularizedUpperGamma_lt_one (Nat.cast_pos.2 (by omega : 0 < a1)) hz_pos
    have hq_mono := regularizedUpperGamma_nat_mono ha0_ge (by omega : a0 ≤ a1) hz_pos
    have hfac2_le : (1 - Real.regularizedUpperGamma a1 z) /
        (1 - Real.regularizedUpperGamma a0 z) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hfac2_nn : 0 ≤ (1 - Real.regularizedUpperGamma a1 z) /
        (1 - Real.regularizedUpperGamma a0 z) := div_nonneg (by linarith) (by linarith)
    by_cases hk : k ∈ sD
    · simp only [hk, ↓reduceIte]
      have hk_lt : k.1 < D := (Finset.mem_filter.1 hk).2
      have ha1_le : ((a1 : ℕ) : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ) :=
        (Nat.cast_le.2 (by dsimp [a1]; omega : a1 ≤ N - m + D)).trans hD_bound
      have hfac1_le : Real.regularizedUpperGamma a0 z / Real.regularizedUpperGamma a1 z ≤
          κ ^ (v.1 k) := by
        have h := regularizedUpperGamma_sub_ratio_le_pow hκ0.le hstep hN hR ha0_ge
          (by rw [ha1_eq]; exact ha1_le)
        rwa [ha1_eq] at h
      exact (mul_le_mul_of_nonneg_left hfac2_le
        (div_nonneg hq0_pos.le hq1_pos.le)).trans ((mul_one _).trans_le hfac1_le)
    · simp only [hk, ↓reduceIte]
      exact (mul_le_mul ((div_le_one hq1_pos).2 hq_mono) hfac2_le hfac2_nn zero_le_one).trans_eq
        (mul_one 1)
  calc ∏ k : Fin m, coordFactor N m z v k
      ≤ ∏ k : Fin m, (if k ∈ sD then κ ^ (v.1 k) else 1) :=
        fin_prod_le_prod (ginibre_coord_ratio_nonneg hm hR v) hterm_le
    _ = ∏ k ∈ sD, κ ^ (v.1 k) := by
        rw [← Finset.prod_filter]; simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = κ ^ (∑ k ∈ sD, v.1 k) := Finset.prod_pow_eq_pow_sum sD v.1 κ

private lemma partitionVec_sum_le_mul_prefix {N m D C : ℕ} (hm : m ≤ N) (hD0 : 1 ≤ D)
    (hDm : D ≤ m) (hNC : N ≤ C * D) (v : PartitionVec N m) :
    ∑ k : Fin m, v.1 k ≤
      (1 + C) * ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < D), v.1 k := by
  let sPre : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ k.1 < D)
  let sSuf : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ D ≤ k.1)
  let d0 : Fin m := ⟨D - 1, by omega⟩
  have hpre_ge : D * v.1 d0 ≤ ∑ k ∈ sPre, v.1 k := by
    calc D * v.1 d0 = ∑ _k ∈ sPre, v.1 d0 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_fin_lt m D hDm]; rfl
      _ ≤ ∑ k ∈ sPre, v.1 k := Finset.sum_le_sum fun k hk ↦
          v.2.1 (Fin.le_def.2 (by have := (Finset.mem_filter.1 hk).2; dsimp [d0]; omega))
  have hsuf_le : ∑ k ∈ sSuf, v.1 k ≤ N * v.1 d0 := by
    calc ∑ k ∈ sSuf, v.1 k ≤ ∑ _k ∈ sSuf, v.1 d0 := Finset.sum_le_sum fun k hk ↦
          v.2.1 (Fin.le_def.2 (by have := (Finset.mem_filter.1 hk).2; dsimp [d0]; omega))
      _ = sSuf.card * v.1 d0 := by simp
      _ ≤ N * v.1 d0 := Nat.mul_le_mul_right _
          ((Finset.card_filter_le _ _).trans ((Finset.card_fin m).le.trans hm))
  have hD_mul : D * (∑ k ∈ sSuf, v.1 k) ≤ D * (C * ∑ k ∈ sPre, v.1 k) := by
    calc D * (∑ k ∈ sSuf, v.1 k) ≤ D * (N * v.1 d0) := Nat.mul_le_mul_left D hsuf_le
      _ = N * (D * v.1 d0) := by ring
      _ ≤ N * (∑ k ∈ sPre, v.1 k) := Nat.mul_le_mul_left N hpre_ge
      _ ≤ (C * D) * (∑ k ∈ sPre, v.1 k) := Nat.mul_le_mul_right _ hNC
      _ = D * (C * ∑ k ∈ sPre, v.1 k) := by ring
  have hsuf_bound : ∑ k ∈ sSuf, v.1 k ≤ C * ∑ k ∈ sPre, v.1 k :=
    Nat.le_of_mul_le_mul_left hD_mul (by omega)
  have hpart : ∑ k ∈ sPre, v.1 k + ∑ k ∈ sSuf, v.1 k = ∑ k : Fin m, v.1 k := by
    simpa [sPre, sSuf] using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun k : Fin m ↦ k.1 < D) (fun k ↦ v.1 k)
  dsimp only [sPre] at hpart hsuf_bound
  rw [Nat.add_mul, one_mul]; omega

/-- Exponential tail bound for configurations with an excluded high-index state (Lemma `first bound`
of `arXiv:2511.12654`): for $R \in (0, 1)$ and $c \in (1 - R^2, 1)$, there exist $\varepsilon > 0$,
$\delta > 0$, and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$,
$$\mathbb{P}_c\bigl(\exists x \in \{1, \dots, N\} \setminus J : x > N R^2 (1 - \delta)\bigr)
\le e^{-\varepsilon N} P_{\mathbf{0}}.$$ -/
theorem first_bound {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ ε > 0, ∃ δ > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (hm : overcrowdingCount c N ≤ N),
        ∑ J ∈ Finset.univ.filter (fun J : SubsetOfCard N (overcrowdingCount c N) ↦
          ∃ x : Fin N, x ∉ J.1 ∧ (N : ℝ) * R ^ 2 * (1 - δ) < (x.1 + 1 : ℝ)),
          condSubsetWeight N (overcrowdingCount c N) R J ≤
            Real.exp (-ε * (N : ℝ)) *
              condSubsetWeight N (overcrowdingCount c N) R (groundSubset hm) := by
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hR2_lt1 : R ^ 2 < 1 := by nlinarith
  have hgap_pos : 0 < R ^ 2 + c - 1 := by linarith
  let δ : ℝ := min (1 / 2) ((R ^ 2 + c - 1) / (2 * R ^ 2))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let α : ℝ := (R ^ 2 + c - 1) / 2
  have hα_pos : 0 < α := half_pos hgap_pos
  have hα_le : α ≤ R ^ 2 * (1 - δ) + c - 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) ((R ^ 2 + c - 1) / (2 * R ^ 2)))
      hR2_pos.le
    have h2 : R ^ 2 * ((R ^ 2 + c - 1) / (2 * R ^ 2)) = (R ^ 2 + c - 1) / 2 := by
      field_simp [hR2_pos.ne']
    dsimp [α]; linarith
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hratio⟩ := regularizedUpperGamma_ratio_le_of_lt hδ0 hδ1
  let C_α : ℕ := Nat.ceil (2 / α)
  let κ₁ : ℝ := Real.rpow κ (1 / ((1 + C_α : ℕ) : ℝ))
  have hκ₁_pos : 0 < κ₁ := Real.rpow_pos_of_pos hκ0 _
  have hκ₁_lt1 : κ₁ < 1 := Real.rpow_lt_one hκ0.le hκ1 (by positivity)
  let k_part : ℝ := (1 + κ₁⁻¹) / 2
  have hk_part : 1 < k_part := by
    have := (one_lt_inv₀ hκ₁_pos).2 hκ₁_lt1; dsimp [k_part]; linarith
  let κ_tilde : ℝ := (κ₁ + 1) / 2
  have hκt_pos : 0 < κ_tilde := by positivity
  have hκt_lt1 : κ_tilde < 1 := by dsimp [κ_tilde]; linarith
  have hk_mul : k_part * κ₁ = κ_tilde := by dsimp [k_part, κ_tilde]; field_simp [hκ₁_pos.ne']
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (partition_function_bound hk_part)
  let ε : ℝ := (α / 4) * (-Real.log κ_tilde)
  have hlog_neg : Real.log κ_tilde < 0 := Real.log_neg hκt_pos hκt_lt1
  have hε_pos : 0 < ε := mul_pos (by positivity) (neg_pos.2 hlog_neg)
  let N_lin : ℕ := Nat.ceil ((4 + (L₀ : ℝ)) / α) + 2
  let N_tail : ℕ := Nat.ceil (-Real.log (1 - κ_tilde) / ε) + 1
  refine ⟨ε, hε_pos, δ, hδ0, max 2 (max N_lin N_tail), fun N hN hm ↦ ?_⟩
  let m : ℕ := overcrowdingCount c N
  have hN_ge2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_lin : N_lin ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_tail : N_tail ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_gt : c * (N : ℝ) - 1 < (m : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
  have hm_le_real : (m : ℝ) ≤ c * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (mul_nonneg (by linarith) hN_pos.le)
  let z_floor : ℕ := Nat.floor ((N : ℝ) * R ^ 2 * (1 - δ))
  have hz_floor_le : (z_floor : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ) := Nat.floor_le (by positivity)
  have hz_floor_gt : (N : ℝ) * R ^ 2 * (1 - δ) - 1 < (z_floor : ℝ) := Nat.sub_one_lt_floor _
  let D : ℕ := z_floor + m - N
  have hαN_ge : 4 + (L₀ : ℝ) ≤ α * (N : ℝ) := by
    have h1 := le_of_ceil_add_le
      (by dsimp [N_lin] at hN_lin; omega : Nat.ceil ((4 + (L₀ : ℝ)) / α) + 0 ≤ N)
    linarith [(div_le_iff₀ hα_pos).1 h1]
  have hD_lower_real : α * (N : ℝ) - 2 < (D : ℝ) := by
    have hαN_prod : α * (N : ℝ) ≤ (R ^ 2 * (1 - δ) + c - 1) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hα_le hN_pos.le
    have hsub : N ≤ z_floor + m := by
      by_contra hlt; push Not at hlt
      have : (z_floor : ℝ) + (m : ℝ) < (N : ℝ) := by exact_mod_cast hlt
      linarith
    have hD_cast : (D : ℝ) = (z_floor : ℝ) + (m : ℝ) - (N : ℝ) := by
      dsimp [D]; rw [Nat.cast_sub hsub, Nat.cast_add]
    linarith
  have hD_half : (α / 2) * (N : ℝ) ≤ (D : ℝ) := by linarith
  have hD_ge1 : 1 ≤ D := by exact_mod_cast (show (1 : ℝ) < (D : ℝ) by linarith).le
  have hDm : D ≤ m := by
    have hR2δ : R ^ 2 * (1 - δ) ≤ 1 :=
      (mul_le_mul hR2_lt1.le (by linarith) (by linarith) zero_le_one).trans_eq (mul_one 1)
    have hmul_le : (N : ℝ) * R ^ 2 * (1 - δ) ≤ (N : ℝ) := by
      rw [mul_assoc]; exact mul_le_of_le_one_right hN_pos.le hR2δ
    have hz_le_N : z_floor ≤ N := Nat.floor_le_of_le hmul_le
    omega
  have hD_ge_L0 : L₀ ≤ D := by exact_mod_cast (show (L₀ : ℝ) < (D : ℝ) by linarith).le
  have hNC : N ≤ C_α * D := by
    have hreal : (N : ℝ) ≤ ((C_α * D : ℕ) : ℝ) := by
      push_cast
      calc (N : ℝ) = (2 / α) * ((α / 2) * (N : ℝ)) := by field_simp [hα_pos.ne']
        _ ≤ (C_α : ℝ) * (D : ℝ) :=
            mul_le_mul (Nat.le_ceil _) hD_half (by positivity) (by positivity)
    exact_mod_cast hreal
  have hD_bound : ((N - m + D : ℕ) : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ) := by
    have heq : N - m + D = z_floor := by omega
    rw [heq]; exact hz_floor_le
  let e := subsetToPartitionVec hm
  let badJ : Finset (SubsetOfCard N m) := Finset.univ.filter (fun J : SubsetOfCard N m ↦
    ∃ x : Fin N, x ∉ J.1 ∧ (N : ℝ) * R ^ 2 * (1 - δ) < (x.1 + 1 : ℝ))
  let badV : Finset (PartitionVec N m) := Finset.univ.filter (fun v : PartitionVec N m ↦
    ∃ x : Fin N, x ∉ (e.symm v).1 ∧ (N : ℝ) * R ^ 2 * (1 - δ) < (x.1 + 1 : ℝ))
  have hsum_eq : ∑ J ∈ badJ, condSubsetWeight N m R J =
      ∑ v ∈ badV, condSubsetWeight N m R (e.symm v) := by
    refine Finset.sum_equiv e (fun J ↦ ?_) (fun J _ ↦ ?_)
    · simp only [badJ, badV, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
    · simp only [e.symm_apply_apply]
  let P0 : ℝ := condSubsetWeight N m R (groundSubset hm)
  have hP0_pos : 0 < P0 := by
    dsimp [P0]; rw [condSubsetWeight_def]
    exact div_pos (subsetWeight_pos (by omega) hR0 _) (sum_subsetWeight_card_pos hm (by omega) hR0)
  have hv_bound : ∀ v ∈ badV,
      condSubsetWeight N m R (e.symm v) ≤ κ₁ ^ (∑ k : Fin m, v.1 k) * P0 := by
    intro v hv
    let L : ℕ := ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < D), v.1 k
    have hS_le := partitionVec_sum_le_mul_prefix hm hD_ge1 hDm hNC v
    have hpow_le : κ ^ L ≤ κ₁ ^ (∑ k : Fin m, v.1 k) := by
      have h1 : κ ^ L = κ₁ ^ ((1 + C_α) * L) := by
        dsimp [κ₁]
        rw [← Real.rpow_natCast κ L, ← Real.rpow_natCast _ ((1 + C_α) * L), ← Real.rpow_mul hκ0.le]
        congr 1; push_cast; field_simp [(show ((1 + C_α : ℕ) : ℝ) ≠ 0 by positivity)]
      rw [h1]; exact pow_le_pow_of_le_one hκ₁_pos.le hκ₁_lt1.le hS_le
    have hrat := subsetWeight_ratio_le_pow_prefix hm (by omega) hR0 hκ0
      (fun hN' hR' hn' hlt' ↦ hratio hN' hR' hn' hlt') hD_bound v
    exact (div_le_iff₀ hP0_pos).1 (hrat.trans hpow_le)
  let candV : Finset (PartitionVec N m) := Finset.univ.filter (fun v : PartitionVec N m ↦
    D ≤ ∑ k : Fin m, v.1 k)
  have hbadV_sub : badV ⊆ candV := by
    intro v hv
    obtain ⟨x, hx_not, hx_gt⟩ := (Finset.mem_filter.1 hv).2
    have hlt : z_floor < x.1 + 1 := (Nat.floor_lt (by positivity)).2 (by push_cast; exact hx_gt)
    simp only [candV, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_sum_of_not_mem_subset hm hDm v hx_not (by omega)
  have hgeom : ∑ S ∈ Finset.Ico D (N * N + 1), κ_tilde ^ S ≤ Real.exp (-ε * (N : ℝ)) := by
    have h1 := geom_sum_Ico_le' hκt_pos.le hκt_lt1 D (N * N + 1)
    have h1κt : 0 < 1 - κ_tilde := sub_pos.2 hκt_lt1
    have hN_ge2' := le_of_ceil_add_le
      (by dsimp [N_tail] at hN_tail; omega : Nat.ceil (-Real.log (1 - κ_tilde) / ε) + 0 ≤ N)
    have hlog_bound : -Real.log (1 - κ_tilde) ≤ ε * (N : ℝ) := by
      linarith [(div_le_iff₀ hε_pos).1 hN_ge2']
    have hexp_le : κ_tilde ^ D / (1 - κ_tilde) ≤ Real.exp (-ε * (N : ℝ)) := by
      rw [show κ_tilde ^ D / (1 - κ_tilde) =
          Real.exp ((D : ℝ) * Real.log κ_tilde - Real.log (1 - κ_tilde)) by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hκt_pos, Real.exp_log h1κt],
        Real.exp_le_exp]
      have hD_mul : (D : ℝ) * Real.log κ_tilde ≤ ((α / 2) * (N : ℝ)) * Real.log κ_tilde :=
        mul_le_mul_of_nonpos_right hD_half hlog_neg.le
      linarith [show ((α / 2) * (N : ℝ)) * Real.log κ_tilde = -2 * (ε * (N : ℝ)) by dsimp [ε]; ring]
    exact h1.trans hexp_le
  rw [hsum_eq]
  calc ∑ v ∈ badV, condSubsetWeight N m R (e.symm v)
      ≤ ∑ v ∈ badV, κ₁ ^ (∑ k : Fin m, v.1 k) * P0 := Finset.sum_le_sum hv_bound
    _ ≤ ∑ v ∈ candV, κ₁ ^ (∑ k : Fin m, v.1 k) * P0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hbadV_sub fun _ _ _ ↦ by positivity
    _ = (∑ v ∈ candV, κ₁ ^ (∑ k : Fin m, v.1 k)) * P0 := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.exp (-ε * (N : ℝ)) * P0 := mul_le_mul_of_nonneg_right
        ((sum_pow_partitionVec_le_geom hm hD_ge_L0 hκ₁_pos.le hk_mul hL₀).trans hgeom) hP0_pos.le

/-! ### Super-Logarithmic Sum Tail Bound (`bound on big sum`) -/

private lemma exists_not_mem_ge_of_partitionVec_pos {N m : ℕ} (hm : m ≤ N)
    (v : PartitionVec N m) {k : Fin m} (hvk : 1 ≤ v.1 k) :
    ∃ z : Fin N, z ∉ ((subsetToPartitionVec hm).symm v).1 ∧ N - m + k.1 ≤ z.1 := by
  let J : Finset (Fin N) := ((subsetToPartitionVec hm).symm v).1
  let sHigh : Finset (Fin N) := Finset.univ.filter (fun z : Fin N ↦ N - m + k.1 ≤ z.1)
  by_contra hno; push Not at hno
  have hsHigh_sub : sHigh ⊆ J := fun z hz ↦ by
    by_contra hzJ; exact absurd (Finset.mem_filter.1 hz).2 (not_le.2 (hno z hzJ))
  have hsHigh_card : sHigh.card = m - k.1 := by
    have hbij : Finset.univ.image (fun j : Fin (m - k.1) ↦
        (⟨N - m + k.1 + j.1, by have := j.2; have := k.2; omega⟩ : Fin N)) = sHigh := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sHigh]
      exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; dsimp only; omega,
        fun hz ↦ ⟨⟨z.1 - (N - m + k.1), by have := z.2; omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
    rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  let sGt : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ k.1 < j.1)
  have hJ_inter_sub : J ∩ sHigh ⊆ sGt.image (partitionVecEmb hm v) := by
    intro z hz
    obtain ⟨hzJ, hzs⟩ := Finset.mem_inter.1 hz
    dsimp only [J] at hzJ; rw [subsetToPartitionVec_symm_apply_val] at hzJ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hzJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partitionVecEmb_apply_val,
      sHigh] at hzs
    have hvj_le : v.1 j ≤ N - m := v.2.2 j
    have hjk : k.1 < j.1 := by
      by_contra hle; push Not at hle
      have hanti : v.1 k ≤ v.1 j := v.2.1 (Fin.le_def.2 hle)
      have := k.2; omega
    exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk⟩, rfl⟩
  have hsGt_card : sGt.card = m - k.1 - 1 := by
    have hbij : Finset.univ.image (fun j : Fin (m - k.1 - 1) ↦
        (⟨k.1 + 1 + j.1, by have := j.2; have := k.2; omega⟩ : Fin m)) = sGt := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sGt]
      exact ⟨fun ⟨r, hr⟩ ↦ by subst hr; dsimp only; omega,
        fun hj ↦ ⟨⟨j.1 - (k.1 + 1), by have := j.2; omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
    rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  have hcard1 : sHigh.card ≤ (J ∩ sHigh).card := by rw [Finset.inter_eq_right.2 hsHigh_sub]
  have hcard2 : (J ∩ sHigh).card ≤ sGt.card :=
    (Finset.card_le_card hJ_inter_sub).trans Finset.card_image_le
  have hk_lt : k.1 < m := k.2
  omega

private lemma subsetWeight_ratio_le_pow_of_good {N m : ℕ} (hm : m ≤ N) (hN : 1 ≤ N)
    {R δ κ : ℝ} (hR : 0 < R) (hκ0 : 0 < κ)
    (hstep : ∀ {N' n : ℕ} {R' : ℝ}, 1 ≤ N' → 0 < R' → 1 ≤ n →
      (n : ℝ) < (N' : ℝ) * R' ^ 2 * (1 - δ) →
      Real.regularizedUpperGamma n ((N' : ℝ) * R' ^ 2) /
        Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) ((N' : ℝ) * R' ^ 2) ≤ κ)
    (v : PartitionVec N m)
    (hgood : ∀ x : Fin N, x ∉ ((subsetToPartitionVec hm).symm v).1 →
      (x.1 + 1 : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ)) :
    condSubsetWeight N m R ((subsetToPartitionVec hm).symm v) /
      condSubsetWeight N m R (groundSubset hm) ≤
      κ ^ (∑ k : Fin m, v.1 k) := by
  let z : ℝ := (N : ℝ) * R ^ 2
  have hz_pos : 0 < z := mul_pos (Nat.cast_pos.2 (by omega)) (sq_pos_of_pos hR)
  rw [condSubsetWeight_ratio_eq_subsetWeight_ratio hm (by omega) hR,
    subsetWeight_ratio_eq_prod hm (by omega) hR]
  have hterm_le : ∀ k : Fin m, coordFactor N m z v k ≤ κ ^ (v.1 k) := by
    intro k
    have hvk : v.1 k ≤ N - m := v.2.2 k
    let a0 : ℕ := N - m + k.1 + 1 - v.1 k
    let a1 : ℕ := N - m + k.1 + 1
    have ha0_ge : 1 ≤ a0 := by omega
    have ha1_eq : a0 + v.1 k = a1 := by omega
    have hq0_pos := Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega : 0 < a0)) z
    have hq1_pos := Real.regularizedUpperGamma_pos (Nat.cast_pos.2 (by omega : 0 < a1)) z
    have hq0_lt1 := Real.regularizedUpperGamma_lt_one (Nat.cast_pos.2 (by omega : 0 < a0)) hz_pos
    have hq1_lt1 := Real.regularizedUpperGamma_lt_one (Nat.cast_pos.2 (by omega : 0 < a1)) hz_pos
    have hq_mono := regularizedUpperGamma_nat_mono ha0_ge (by omega : a0 ≤ a1) hz_pos
    have hfac2_le : (1 - Real.regularizedUpperGamma a1 z) /
        (1 - Real.regularizedUpperGamma a0 z) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hfac2_nn : 0 ≤ (1 - Real.regularizedUpperGamma a1 z) /
        (1 - Real.regularizedUpperGamma a0 z) := div_nonneg (by linarith) (by linarith)
    rcases eq_or_lt_of_le (Nat.zero_le (v.1 k)) with hv0 | hv_pos
    · have ha0_eq : ((N - m + k.1 + 1 - 0 : ℕ) : ℝ) = (a0 : ℝ) := by
        congr 1; dsimp [a0]; omega
      dsimp only [coordFactor]; rw [← hv0, pow_zero, ha0_eq]
      exact (mul_le_mul ((div_le_one hq1_pos).2 hq_mono) hfac2_le hfac2_nn zero_le_one).trans_eq
        (mul_one 1)
    · obtain ⟨w, hw_not, hw_ge⟩ := exists_not_mem_ge_of_partitionVec_pos hm v hv_pos
      have ha1_le : ((a1 : ℕ) : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ) :=
        (by dsimp [a1]; exact_mod_cast (by omega : N - m + k.1 + 1 ≤ w.1 + 1) :
          ((a1 : ℕ) : ℝ) ≤ (w.1 : ℝ) + 1).trans (hgood w hw_not)
      have hfac1_le : Real.regularizedUpperGamma a0 z / Real.regularizedUpperGamma a1 z ≤
          κ ^ (v.1 k) := by
        have h := regularizedUpperGamma_sub_ratio_le_pow hκ0.le hstep hN hR ha0_ge
          (by rw [ha1_eq]; exact ha1_le)
        rwa [ha1_eq] at h
      exact (mul_le_mul_of_nonneg_left hfac2_le
        (div_nonneg hq0_pos.le hq1_pos.le)).trans ((mul_one _).trans_le hfac1_le)
  calc ∏ k : Fin m, coordFactor N m z v k
      ≤ ∏ k : Fin m, κ ^ (v.1 k) :=
        fin_prod_le_prod (ginibre_coord_ratio_nonneg hm hR v) hterm_le
    _ = κ ^ (∑ k : Fin m, v.1 k) := Finset.prod_pow_eq_pow_sum Finset.univ v.1 κ

/-- Super-logarithmic sum tail bound (Lemma `bound on big sum` of `arXiv:2511.12654`):
for $R \in (0, 1)$ and $c \in (1 - R^2, 1)$, there exists $M_0 > 0$ such that for every $M > M_0$,
there exists $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$,
$$\mathbb{P}_c\Bigl(\sum_{k=1}^{N_c} (n(J))_k > M \log N\Bigr)
\le P_{\mathbf{0}} \cdot N^{-10}.$$ -/
theorem bound_on_big_sum {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ M₀ > 0, ∀ {M : ℝ}, M₀ < M →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (hm : overcrowdingCount c N ≤ N),
          ∑ J ∈ Finset.univ.filter (fun J : SubsetOfCard N (overcrowdingCount c N) ↦
            M * Real.log (N : ℝ) < (∑ k : Fin (overcrowdingCount c N),
              (subsetToPartitionVec hm J).1 k : ℝ)),
            condSubsetWeight N (overcrowdingCount c N) R J ≤
              condSubsetWeight N (overcrowdingCount c N) R (groundSubset hm) *
                (N : ℝ) ^ (-10 : ℤ) := by
  obtain ⟨ε, hε, δ, hδ, N₁, hfirst⟩ := first_bound hR0 hR1 hc0 hc1
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀0 : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hratio⟩ := regularizedUpperGamma_ratio_le_of_lt hδ₀0 hδ₀1
  let k_part : ℝ := (1 + κ⁻¹) / 2
  have hk_part : 1 < k_part := by
    have := (one_lt_inv₀ hκ0).2 hκ1; dsimp [k_part]; linarith
  let κ_tilde : ℝ := (κ + 1) / 2
  have hκt_pos : 0 < κ_tilde := by positivity
  have hκt_lt1 : κ_tilde < 1 := by dsimp [κ_tilde]; linarith
  have hk_mul : k_part * κ = κ_tilde := by dsimp [k_part, κ_tilde]; field_simp [hκ0.ne']
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (partition_function_bound hk_part)
  have hlog_neg : Real.log κ_tilde < 0 := Real.log_neg hκt_pos hκt_lt1
  have hneg_pos : 0 < -Real.log κ_tilde := neg_pos.2 hlog_neg
  let M₀ : ℝ := 10 / (-Real.log κ_tilde) + 1
  refine ⟨M₀, by positivity, fun {M} hM ↦ ?_⟩
  have hM_pos : 0 < M := (show 0 < M₀ by positivity).trans hM
  have hM_log : M * Real.log κ_tilde < -10 := by
    have h2 : 10 < M * (-Real.log κ_tilde) :=
      (div_lt_iff₀ hneg_pos).1 (by dsimp [M₀] at hM; linarith)
    linarith
  let N_exp : ℕ := Nat.ceil ((11 * 11 / ε) ^ 11) + 2
  let N_log : ℕ := Nat.ceil (Real.exp ((L₀ : ℝ) / M)) + 2
  let N_cst : ℕ := Nat.ceil ((2 / (1 - κ_tilde)) ^ (1 / (M * (-Real.log κ_tilde) - 10))) + 2
  refine ⟨max N₁ (max 2 (max N_exp (max N_log N_cst))), fun N hN hm ↦ ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge2 : 2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_exp : N_exp ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN_log : N_log ≤ N := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))
  have hN_cst : N_cst ≤ N := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))
  let m : ℕ := overcrowdingCount c N
  let P0 : ℝ := condSubsetWeight N m R (groundSubset hm)
  have hP0_pos : 0 < P0 := by
    dsimp [P0]; rw [condSubsetWeight_def]
    exact div_pos (subsetWeight_pos (by omega) hR0 _) (sum_subsetWeight_card_pos hm (by omega) hR0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  let bigJ : Finset (SubsetOfCard N m) := Finset.univ.filter (fun J : SubsetOfCard N m ↦
    M * Real.log (N : ℝ) < (∑ k : Fin m, (subsetToPartitionVec hm J).1 k : ℝ))
  let badPred : SubsetOfCard N m → Prop := fun J ↦
    ∃ x : Fin N, x ∉ J.1 ∧ (N : ℝ) * R ^ 2 * (1 - δ) < (x.1 + 1 : ℝ)
  have hsplit : ∑ J ∈ bigJ, condSubsetWeight N m R J =
      ∑ J ∈ bigJ.filter badPred, condSubsetWeight N m R J +
        ∑ J ∈ bigJ.filter (fun J ↦ ¬ badPred J), condSubsetWeight N m R J :=
    (Finset.sum_filter_add_sum_filter_not bigJ badPred _).symm
  have hbad_le : ∑ J ∈ bigJ.filter badPred, condSubsetWeight N m R J ≤
      Real.exp (-ε * (N : ℝ)) * P0 := by
    calc ∑ J ∈ bigJ.filter badPred, condSubsetWeight N m R J
        ≤ ∑ J ∈ Finset.univ.filter badPred, condSubsetWeight N m R J :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter badPred (Finset.subset_univ bigJ)) fun J _ _ ↦ by
            rw [condSubsetWeight_def]
            exact div_nonneg (subsetWeight_pos (by omega) hR0 _).le
              (sum_subsetWeight_card_pos hm (by omega) hR0).le
      _ ≤ Real.exp (-ε * (N : ℝ)) * P0 := hfirst N hN₁ hm
  let e := subsetToPartitionVec hm
  let goodV : Finset (PartitionVec N m) := (bigJ.filter (fun J ↦ ¬ badPred J)).image e
  have hgood_eq : ∑ J ∈ bigJ.filter (fun J ↦ ¬ badPred J), condSubsetWeight N m R J =
      ∑ v ∈ goodV, condSubsetWeight N m R (e.symm v) := by
    rw [Finset.sum_image (fun J₁ _ J₂ _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [e.symm_apply_apply]
  let L_min : ℕ := Nat.floor (M * Real.log (N : ℝ)) + 1
  have hL_min_ge_L0 : L₀ ≤ L_min := by
    have h1 := le_of_ceil_add_le
      (by dsimp [N_log] at hN_log; omega : Nat.ceil (Real.exp ((L₀ : ℝ) / M)) + 0 ≤ N)
    have h2 : (L₀ : ℝ) / M ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ((L₀ : ℝ) / M)]; exact Real.log_le_log (Real.exp_pos _) h1
    have h3 : (L₀ : ℝ) ≤ M * Real.log (N : ℝ) := by linarith [(div_le_iff₀ hM_pos).1 h2]
    exact_mod_cast (show (L₀ : ℝ) < (L_min : ℝ) by
      dsimp [L_min]; push_cast; linarith [Nat.lt_floor_add_one (M * Real.log (N : ℝ))]).le
  have hgoodV_sub :
      goodV ⊆ Finset.univ.filter (fun v : PartitionVec N m ↦ L_min ≤ ∑ k : Fin m, v.1 k) := by
    intro v hv
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hv
    have hJ_big : M * Real.log (N : ℝ) < ((∑ k : Fin m, (e J).1 k : ℕ) : ℝ) := by
      push_cast; exact (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).1).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfloor_lt : Nat.floor (M * Real.log (N : ℝ)) < ∑ k : Fin m, (e J).1 k :=
      (Nat.floor_lt (mul_nonneg hM_pos.le (Real.log_nonneg hN_gt1.le))).2 hJ_big
    omega
  have hv_good_bound : ∀ v ∈ goodV,
      condSubsetWeight N m R (e.symm v) ≤ κ ^ (∑ k : Fin m, v.1 k) * P0 := by
    intro v hv
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hv
    have hnot_bad : ¬ badPred J := (Finset.mem_filter.1 hJ).2
    have he_symm : (subsetToPartitionVec hm).symm (e J) = J := e.symm_apply_apply J
    have hgood_J : ∀ x : Fin N, x ∉ J.1 → (x.1 + 1 : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ₀) := by
      intro x hx
      have h1 : (x.1 + 1 : ℝ) ≤ (N : ℝ) * R ^ 2 * (1 - δ) := by
        by_contra hgt; push Not at hgt; exact hnot_bad ⟨x, hx, hgt⟩
      have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
      exact h1.trans (by gcongr)
    have hrat := subsetWeight_ratio_le_pow_of_good hm (by omega) hR0 hκ0
      (fun hN' hR' hn' hlt' ↦ hratio hN' hR' hn' hlt') (e J)
      (fun x hx ↦ hgood_J x (by rwa [he_symm] at hx))
    have hrat' : condSubsetWeight N m R (e.symm (e J)) / P0 ≤ κ ^ ∑ k : Fin m, (e J).1 k := by
      simpa [P0, m, he_symm] using hrat
    exact (div_le_iff₀ hP0_pos).1 hrat'
  let candV : Finset (PartitionVec N m) :=
    Finset.univ.filter (fun v : PartitionVec N m ↦ L_min ≤ ∑ k : Fin m, v.1 k)
  have hgeom_good :
      ∑ S ∈ Finset.Ico L_min (N * N + 1), κ_tilde ^ S ≤ (1 / 2) * (N : ℝ) ^ (-10 : ℤ) := by
    have h1 := geom_sum_Ico_le' hκt_pos.le hκt_lt1 L_min (N * N + 1)
    have h1κt : 0 < 1 - κ_tilde := sub_pos.2 hκt_lt1
    have hL_gt : M * Real.log (N : ℝ) < (L_min : ℝ) := by
      dsimp [L_min]; push_cast; exact Nat.lt_floor_add_one _
    have hpow_le : κ_tilde ^ L_min ≤ (N : ℝ) ^ (M * Real.log κ_tilde) := by
      rw [← Real.rpow_natCast κ_tilde L_min, Real.rpow_def_of_pos hκt_pos,
        Real.rpow_def_of_pos hN_pos, Real.exp_le_exp]
      have h1' : (L_min : ℝ) * Real.log κ_tilde ≤ (M * Real.log (N : ℝ)) * Real.log κ_tilde :=
        mul_le_mul_of_nonpos_right hL_gt.le hlog_neg.le
      linarith [show (M * Real.log (N : ℝ)) * Real.log κ_tilde =
        Real.log (N : ℝ) * (M * Real.log κ_tilde) by ring]
    let β_exp : ℝ := M * (-Real.log κ_tilde) - 10
    have hβ_pos : 0 < β_exp := by dsimp [β_exp]; linarith
    have hN_cst_le : (2 / (1 - κ_tilde)) ^ (1 / β_exp) ≤ (N : ℝ) :=
      le_of_ceil_add_le (by
        have hβ_eq : β_exp = M * (-Real.log κ_tilde) - 10 := rfl
        rw [hβ_eq]
        dsimp [N_cst] at hN_cst
        omega)
    have hpow_β : 2 / (1 - κ_tilde) ≤ (N : ℝ) ^ β_exp := by
      calc 2 / (1 - κ_tilde) = ((2 / (1 - κ_tilde)) ^ (1 / β_exp)) ^ β_exp := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ β_exp := Real.rpow_le_rpow (by positivity) hN_cst_le hβ_pos.le
    have hN_zpow : (N : ℝ) ^ (-10 : ℤ) = (N : ℝ) ^ (-10 : ℝ) := by norm_cast
    have hfinal : κ_tilde ^ L_min / (1 - κ_tilde) ≤ (1 / 2) * (N : ℝ) ^ (-10 : ℤ) := by
      rw [hN_zpow, div_le_iff₀ h1κt]
      calc κ_tilde ^ L_min ≤ (N : ℝ) ^ (M * Real.log κ_tilde) := hpow_le
        _ = (N : ℝ) ^ (-10 + -β_exp) := by congr 1; dsimp [β_exp]; ring
        _ = (N : ℝ) ^ (-10 : ℝ) * ((N : ℝ) ^ β_exp)⁻¹ := by
            rw [Real.rpow_add hN_pos, Real.rpow_neg hN_pos.le β_exp]
        _ ≤ (N : ℝ) ^ (-10 : ℝ) * (2 / (1 - κ_tilde))⁻¹ := by gcongr
        _ = (1 / 2) * (N : ℝ) ^ (-10 : ℝ) * (1 - κ_tilde) := by field_simp [h1κt.ne']
    exact h1.trans hfinal
  have hexp_bad : Real.exp (-ε * (N : ℝ)) ≤ (1 / 2) * (N : ℝ) ^ (-10 : ℤ) := by
    have hN_exp_le := le_of_ceil_add_le
      (by dsimp [N_exp] at hN_exp; omega : Nat.ceil ((11 * 11 / ε) ^ 11) + 0 ≤ N)
    have hroot : 11 * 11 / ε ≤ (N : ℝ) ^ ((1 : ℝ) / 11) := by
      calc 11 * 11 / ε = (((11 * 11 / ε) ^ (11 : ℝ)) ^ ((1 : ℝ) / 11)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by norm_num : (11 : ℝ) ≠ 0),
              Real.rpow_one]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 11) :=
            Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hN_exp_le)
              (by positivity)
    have hlog_N : Real.log (N : ℝ) ≤ 11 * (N : ℝ) ^ ((1 : ℝ) / 11) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 11))
      have h2 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 11)) = (1 / 11) * Real.log (N : ℝ) :=
        Real.log_rpow hN_pos _
      linarith
    have h11_log : 11 * Real.log (N : ℝ) ≤ ε * (N : ℝ) := by
      have hε_root : 11 * 11 ≤ ε * (N : ℝ) ^ ((1 : ℝ) / 11) := by
        linarith [(div_le_iff₀ hε).1 hroot]
      have hnn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 11) := Real.rpow_nonneg hN_pos.le _
      have h3 : (N : ℝ) ^ ((1 : ℝ) / 11) * (N : ℝ) ^ ((1 : ℝ) / 11) ≤ (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num : (1 : ℝ) / 11 + 1 / 11 ≤ 1)
      calc 11 * Real.log (N : ℝ) ≤ 11 * (11 * (N : ℝ) ^ ((1 : ℝ) / 11)) :=
            mul_le_mul_of_nonneg_left hlog_N (by norm_num)
        _ = (11 * 11) * (N : ℝ) ^ ((1 : ℝ) / 11) := by ring
        _ ≤ (ε * (N : ℝ) ^ ((1 : ℝ) / 11)) * (N : ℝ) ^ ((1 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_right hε_root hnn
        _ = ε * ((N : ℝ) ^ ((1 : ℝ) / 11) * (N : ℝ) ^ ((1 : ℝ) / 11)) := by ring
        _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_left h3 hε.le
    have hN_zpow : (N : ℝ) ^ (-10 : ℤ) = (N : ℝ) ^ (-10 : ℝ) := by norm_cast
    rw [hN_zpow]
    calc Real.exp (-ε * (N : ℝ)) ≤ Real.exp (-11 * Real.log (N : ℝ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (N : ℝ) ^ (-11 : ℝ) := by rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
      _ = (N : ℝ)⁻¹ * (N : ℝ) ^ (-10 : ℝ) := by
          rw [show (-11 : ℝ) = -1 + -10 by norm_num, Real.rpow_add hN_pos, Real.rpow_neg_one]
      _ ≤ (1 / 2) * (N : ℝ) ^ (-10 : ℝ) := mul_le_mul_of_nonneg_right
          (by rw [inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN_ge2))
          (Real.rpow_nonneg hN_pos.le _)
  rw [hsplit, hgood_eq]
  have hgood_bound : ∑ v ∈ goodV, condSubsetWeight N m R (e.symm v) ≤
      (1 / 2) * (N : ℝ) ^ (-10 : ℤ) * P0 := by
    calc ∑ v ∈ goodV, condSubsetWeight N m R (e.symm v)
        ≤ ∑ v ∈ goodV, κ ^ (∑ k : Fin m, v.1 k) * P0 := Finset.sum_le_sum hv_good_bound
      _ ≤ ∑ v ∈ candV, κ ^ (∑ k : Fin m, v.1 k) * P0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hgoodV_sub fun _ _ _ ↦ by positivity
      _ = (∑ v ∈ candV, κ ^ (∑ k : Fin m, v.1 k)) * P0 := (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 / 2) * (N : ℝ) ^ (-10 : ℤ)) * P0 := mul_le_mul_of_nonneg_right
          ((sum_pow_partitionVec_le_geom hm hL_min_ge_L0 hκ0.le hk_mul hL₀).trans hgeom_good)
          hP0_pos.le
  have hexp_bad' : Real.exp (-ε * (N : ℝ)) * P0 ≤ (1 / 2) * (N : ℝ) ^ (-10 : ℤ) * P0 :=
    mul_le_mul_of_nonneg_right hexp_bad hP0_pos.le
  linarith [show (1 / 2) * (N : ℝ) ^ (-10 : ℤ) * P0 + (1 / 2) * (N : ℝ) ^ (-10 : ℤ) * P0 =
    P0 * (N : ℝ) ^ (-10 : ℤ) by ring]


end Papers.arxiv_2511_12654

end

end

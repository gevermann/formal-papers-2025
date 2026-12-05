module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.AdaptiveDefs
public import Papers.arxiv_2506_13033.QuadraticSecant

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Secant Curvature Hitting Time on Quadratics for Arbitrary `\gamma > 1` (v3)

Extension of `Papers.arxiv_2506_13033.QuadraticSecant` to arbitrary geometric decay factors
`\gamma > 1` (`arXiv:2506.13033v3`, `appendices/app_local_acceleration.tex`, `\label{la:lem:ct}`
at lines 1468–1482 and proof lines 1468–1605) on `f ∈ \mathcal{S}(L, m)` under standard Lean
axioms:

- `gamma_sub_one_mul_pow_le_pow_sub_one` and `quadratic_tau_bound_of_one_lt`:
  `\sum_{j=0}^{N-1} 1 / (1 + \alpha (\gamma^j - 1)) \le 1 + \gamma / (\alpha_0 (\gamma - 1)^2)`
  for all `\gamma > 1` and `\alpha \ge \alpha_0 > 0`.
- `quadNuV3`: explicit complexity multiplier
  `\nu = 1 + \gamma / (\alpha_\phi m (\gamma - 1)^2) \ge 1` bounding `\eqref{la:def:nu}`.
- `geometric_antitone_plateau_sum_lt_of_one_lt` and
  `geometric_antitone_plateau_sum_lt_nu_of_one_lt`: plateau-fiber hitting-time bounds for
  `SatisfiesGeometricUpdateWeak m \gamma` (`\gamma > 1`).
- `quadratic_reach_neighborhood_of_one_lt`, `quadratic_reach_neighborhood_v3`, and
  `nagFreeAdaptive_reach_neighborhood_v3`: accelerated entry of `m_t`
  into `[m / \gamma, (1 + \delta_m) m]` for `\gamma > 1`, including shifted-trajectory transfer
  from `m_0 = L_0 > L` in `\label{alg:nag-free}`.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

/-! ### Geometric Series Bounds for Arbitrary `\gamma > 1` -/

/-- For `\gamma > 1` and any `j : \mathbb{N}`, `(\gamma - 1) \gamma^j \le \gamma^{j+1} - 1`. -/
theorem gamma_sub_one_mul_pow_le_pow_sub_one {γ : ℝ} (hγ : 1 < γ) (j : ℕ) :
    (γ - 1) * γ ^ j ≤ γ ^ (j + 1) - 1 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (γ - 1) * γ ^ (j + 1) = (γ - 1) * γ ^ j * γ := by rw [pow_succ]; ring
      _ ≤ (γ ^ (j + 1) - 1) * γ := mul_le_mul_of_nonneg_right ih hγ0.le
      _ = γ ^ (j + 2) - γ := by rw [pow_succ]; ring
      _ ≤ γ ^ (j + 2) - 1 := by linarith

/-- Monotonicity of individual terms in the `\gamma > 1` secant hitting-time sum. -/
theorem one_div_add_mul_gamma_pow_sub_one_le {γ α α₀ : ℝ} (hγ : 1 < γ) (hα₀ : 0 < α₀)
    (hα : α₀ ≤ α) (j : ℕ) :
    1 / (1 + α * (γ ^ (j + 1) - 1)) ≤ (α₀ * (γ - 1))⁻¹ * (γ⁻¹) ^ j := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hα_pos : 0 < α := hα₀.trans_le hα
  have hgj : 0 < γ ^ j := pow_pos hγ0 j
  have hpow := gamma_sub_one_mul_pow_le_pow_sub_one hγ j
  have hden : α₀ * (γ - 1) * γ ^ j ≤ 1 + α * (γ ^ (j + 1) - 1) := by
    have h1 : α₀ * ((γ - 1) * γ ^ j) ≤ α * (γ ^ (j + 1) - 1) :=
      mul_le_mul hα hpow (mul_nonneg hγ_sub.le hgj.le) hα_pos.le
    linarith
  calc
    1 / (1 + α * (γ ^ (j + 1) - 1)) ≤ 1 / (α₀ * (γ - 1) * γ ^ j) :=
      one_div_le_one_div_of_le (mul_pos (mul_pos hα₀ hγ_sub) hgj) hden
    _ = (α₀ * (γ - 1))⁻¹ * (γ⁻¹) ^ j := by rw [one_div, mul_inv, inv_pow]

/-- Geometric-series upper bound on the finite iteration-complexity sum for arbitrary
`\gamma > 1` (`\label{la:lem:ct}`, `\eqref{la:def:nu}`). -/
theorem quadratic_tau_bound_of_one_lt {γ α α₀ : ℝ} (hγ : 1 < γ) (hα₀ : 0 < α₀)
    (hα : α₀ ≤ α) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (1 + α * (γ ^ j - 1)) ≤ 1 + γ / (α₀ * (γ - 1) ^ 2) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  rcases N with _ | k
  · simp only [Finset.range_zero, Finset.sum_empty]
    linarith [div_nonneg hγ0.le (mul_nonneg hα₀.le (sq_nonneg (γ - 1)))]
  · rw [Finset.sum_range_succ']
    simp only [pow_zero, sub_self, mul_zero, add_zero, div_one]
    have hgeom_id : ∀ n : ℕ,
        (∑ j ∈ Finset.range n, (γ⁻¹) ^ j) * (1 - γ⁻¹) = 1 - (γ⁻¹) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    have hgeom_le : ∑ j ∈ Finset.range k, (γ⁻¹) ^ j ≤ γ / (γ - 1) := by
      have h1m : 1 - γ⁻¹ = (γ - 1) / γ := by field_simp [hγ0.ne']
      have h1m_pos : 0 < 1 - γ⁻¹ := by rw [h1m]; exact div_pos hγ_sub hγ0
      have hprod_le : (∑ j ∈ Finset.range k, (γ⁻¹) ^ j) * (1 - γ⁻¹) ≤ 1 := by
        rw [hgeom_id k]; linarith [pow_nonneg (inv_nonneg.mpr hγ0.le) k]
      calc
        ∑ j ∈ Finset.range k, (γ⁻¹) ^ j ≤ 1 / (1 - γ⁻¹) := (le_div_iff₀ h1m_pos).mpr hprod_le
        _ = γ / (γ - 1) := by rw [h1m, one_div_div]
    have htail_le : ∑ j ∈ Finset.range k, 1 / (1 + α * (γ ^ (j + 1) - 1)) ≤
        γ / (α₀ * (γ - 1) ^ 2) := by
      calc
        ∑ j ∈ Finset.range k, 1 / (1 + α * (γ ^ (j + 1) - 1)) ≤
            ∑ j ∈ Finset.range k, (α₀ * (γ - 1))⁻¹ * (γ⁻¹) ^ j :=
          Finset.sum_le_sum fun j _ ↦ one_div_add_mul_gamma_pow_sub_one_le hγ hα₀ hα j
        _ = (α₀ * (γ - 1))⁻¹ * ∑ j ∈ Finset.range k, (γ⁻¹) ^ j :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ (α₀ * (γ - 1))⁻¹ * (γ / (γ - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_le (inv_nonneg.mpr (mul_pos hα₀ hγ_sub).le)
        _ = γ / (α₀ * (γ - 1) ^ 2) := by field_simp [hα₀.ne', hγ_sub.ne']
    linarith

/-- Explicit upper bound `\nu(\gamma, m, \alpha_\phi) = 1 + \gamma / (\alpha_\phi m (\gamma - 1)^2)`
for the geometric series `\eqref{la:def:nu}` when `\gamma > 1`. -/
def quadNuV3 (m γ αPhi : ℝ) : ℝ :=
  1 + γ / (αPhi * m * (γ - 1) ^ 2)

theorem quadNuV3_def (m γ αPhi : ℝ) :
    quadNuV3 m γ αPhi = 1 + γ / (αPhi * m * (γ - 1) ^ 2) := by rfl

theorem quadNuV3_ge_one {m γ αPhi : ℝ} (hm : 0 < m) (hγ : 1 < γ) (hαPhi : 0 < αPhi) :
    1 ≤ quadNuV3 m γ αPhi := by
  rw [quadNuV3_def]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hnn : 0 ≤ γ / (αPhi * m * (γ - 1) ^ 2) := by positivity
  linarith

theorem quadNuV3_pos {m γ αPhi : ℝ} (hm : 0 < m) (hγ : 1 < γ) (hαPhi : 0 < αPhi) :
    0 < quadNuV3 m γ αPhi :=
  zero_lt_one.trans_le (quadNuV3_ge_one hm hγ hαPhi)

/-! ### Plateau-Fiber Sum Bound and Curvature Hitting Time for `\gamma > 1` -/

private lemma card_eq_sum_card_fiber_v3 {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) :
    s.card = ∑ v ∈ s.image g, (s.filter (fun k ↦ g k = v)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      have hhit : ((insert a s).filter (fun k ↦ g k = g a)).card =
          (s.filter (fun k ↦ g k = g a)).card + 1 := by
        rw [Finset.filter_insert]; simp [ha]
      have hmiss : ∀ v ∈ (s.image g).erase (g a),
          ((insert a s).filter (fun k ↦ g k = v)).card =
            (s.filter (fun k ↦ g k = v)).card := fun v hv ↦ by
        have hne : g a ≠ v := (Finset.mem_erase.mp hv).1.symm
        rw [Finset.filter_insert]; simp [hne]
      have hsplit : ∑ v ∈ s.image g, ((insert a s).filter (fun k ↦ g k = v)).card =
          1 + ∑ v ∈ s.image g, (s.filter (fun k ↦ g k = v)).card := by
        rw [← Finset.sum_erase_add _ _ hmem,
          ← Finset.sum_erase_add (s.image g) (fun v ↦ (s.filter (fun k ↦ g k = v)).card) hmem,
          hhit, Finset.sum_congr rfl hmiss]
        omega
      rw [hsplit, ← ih]; omega
    · have h1 : ((insert a s).filter (fun k ↦ g k = g a)).card = 1 := by
        have hemp : s.filter (fun k ↦ g k = g a) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hk, hgk⟩; exact hmem (hgk ▸ Finset.mem_image_of_mem g hk)
        rw [Finset.filter_insert]; simp [hemp]
      have hmiss : ∀ v ∈ s.image g,
          ((insert a s).filter (fun k ↦ g k = v)).card =
            (s.filter (fun k ↦ g k = v)).card := fun v hv ↦ by
        have hne : g a ≠ v := fun hEq ↦ hmem (hEq ▸ hv)
        rw [Finset.filter_insert]; simp [hne]
      rw [Finset.sum_insert hmem, h1, Finset.sum_congr rfl hmiss, ← ih]; omega

/-- Reusable plateau-fiber sum bound for any nonincreasing sequence `mEst` satisfying
`SatisfiesGeometricUpdateWeak m \gamma mEst` (`\gamma > 1`). -/
theorem geometric_antitone_plateau_sum_lt_of_one_lt {L m γ δm δu C_log αPhi : ℝ}
    (hm : 0 < m) (hγ : 1 < γ) (hδu : 0 < δu) (hδm : δu < δm)
    (hC_log : 0 < C_log) (hαPhi : 0 < αPhi)
    {mEst : ℕ → ℝ} (hant : Antitone mEst) (hm0_le : mEst 0 ≤ L)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    {t : ℕ} (ht_pos : 1 ≤ t) (hgt_t : (1 + δm) * m < mEst t) :
    let δl := (1 + δm) / (1 + δu) - 1
    (∀ v ∈ (Finset.range t).image mEst,
      (((Finset.range t).filter (fun k ↦ mEst k = v)).card : ℝ) <
        C_log * (1 / (1 + αPhi * (v / (1 + δu) - (1 + δl) * m)))) →
    (t : ℝ) < C_log *
      ∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
  classical
  intro δl hdur
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hδu1 : 0 < 1 + δu := by linarith
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  have h1p_prod : (1 + δu) * (1 + δl) = 1 + δm := by dsimp [δl]; field_simp [hδu1.ne']; ring
  obtain ⟨_, _, hm_dec⟩ := satisfiesGeometricUpdateWeak_iff.mp hgeom
  set K_max := Nat.floor (Real.logb γ ((L / m) / (1 + δm)))
  set V := (Finset.range t).image mEst
  set F : ℝ → Finset ℕ := fun v ↦ (Finset.range t).filter (fun k ↦ mEst k = v)
  have hV_bounds : ∀ v ∈ V, (1 + δm) * m < v ∧ v ≤ L := fun v hv ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hgt_t.trans_le (hant (Finset.mem_range.mp hk).le),
      (hant (Nat.zero_le k)).trans hm0_le⟩
  have hF_nonempty : ∀ v ∈ V, (F v).Nonempty := fun v hv ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  set rk : ℝ → ℕ := fun v ↦ (V.filter (· < v)).card
  have hrk_pow : ∀ c : ℕ, ∀ v ∈ V, rk v = c → (1 + δm) * m * γ ^ c < v := by
    intro c; induction c with
    | zero =>
      intro v hv _; rw [pow_zero, mul_one]; exact (hV_bounds v hv).1
    | succ c ih =>
      intro v hv hc
      have hc' : (V.filter (· < v)).card = c + 1 := hc
      have hS_ne : (V.filter (· < v)).Nonempty := Finset.card_pos.mp (by omega)
      set w := (V.filter (· < v)).max' hS_ne
      have hw_mem_flt : w ∈ V.filter (· < v) := Finset.max'_mem _ hS_ne
      obtain ⟨hw_V, hw_lt_v⟩ := Finset.mem_filter.mp hw_mem_flt
      have hw_erase : V.filter (· < w) = (V.filter (· < v)).erase w := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨huV, huw⟩ ↦ ⟨ne_of_lt huw, huV, huw.trans hw_lt_v⟩,
          fun ⟨hune, huV, huv⟩ ↦ ⟨huV, lt_of_le_of_ne
            (Finset.le_max' _ u (Finset.mem_filter.mpr ⟨huV, huv⟩)) hune⟩⟩
      have hrk_w : rk w = c := by
        change (V.filter (· < w)).card = c
        rw [hw_erase, Finset.card_erase_of_mem hw_mem_flt]; omega
      have hFv := hF_nonempty v hv
      set bv := (F v).max' hFv
      have hbv_mem : bv ∈ F v := Finset.max'_mem (F v) hFv
      have hbv_eq : mEst bv = v := (Finset.mem_filter.mp hbv_mem).2
      obtain ⟨kw, hkw_r, hw_eq⟩ := Finset.mem_image.mp hw_V
      have hkw_lt_t : kw < t := Finset.mem_range.mp hkw_r
      have hbv_lt_kw : bv < kw := by
        by_contra hge; push Not at hge; have := hant hge; linarith
      have hbv1_lt_t : bv + 1 < t := by omega
      have hbv1_V : mEst (bv + 1) ∈ V :=
        Finset.mem_image_of_mem mEst (Finset.mem_range.mpr hbv1_lt_t)
      have hbv1_ne : mEst (bv + 1) ≠ v := fun hEq ↦ by
        have hin : bv + 1 ∈ F v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbv1_lt_t, hEq⟩
        have := Finset.le_max' (F v) (bv + 1) hin; omega
      have hbv1_lt_v : mEst (bv + 1) < mEst bv :=
        lt_of_le_of_ne (hant (Nat.le_succ bv)) (hbv_eq ▸ hbv1_ne)
      have hdec_bv := (hm_dec bv hbv1_lt_v).2
      have hbv1_le_w : mEst (bv + 1) ≤ w :=
        Finset.le_max' _ (mEst (bv + 1)) (Finset.mem_filter.mpr ⟨hbv1_V, hbv_eq ▸ hbv1_lt_v⟩)
      have hw_le_bv1 : w ≤ mEst (bv + 1) := hw_eq ▸ hant (by omega : bv + 1 ≤ kw)
      have hw_mul : w * γ ≤ v := by
        have hw_bv1 : w = mEst (bv + 1) := le_antisymm hw_le_bv1 hbv1_le_w
        rw [hw_bv1, ← hbv_eq]; exact (le_div_iff₀ hγ0).mp hdec_bv
      have hih_w := ih w hw_V hrk_w
      rw [pow_succ]
      calc
        (1 + δm) * m * (γ ^ c * γ) = ((1 + δm) * m * γ ^ c) * γ := by ring
        _ < w * γ := mul_lt_mul_of_pos_right hih_w hγ0
        _ ≤ v := hw_mul
  have hrk_range : ∀ v ∈ V, rk v ∈ Finset.range (K_max + 1) := fun v hv ↦ by
    have hlt_v := (hrk_pow (rk v) v hv rfl).le.trans (hV_bounds v hv).2
    have hpow_le : γ ^ rk v ≤ (L / m) / (1 + δm) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + δm), le_div_iff₀ hm]
      linarith [show γ ^ rk v * (1 + δm) * m = (1 + δm) * m * γ ^ rk v by ring]
    have hlog := Real.logb_le_logb_of_le hγ (pow_pos hγ0 (rk v)) hpow_le
    rw [Real.logb_pow, Real.logb_self_eq_one hγ, mul_one] at hlog
    have hfl : rk v ≤ K_max := Nat.le_floor hlog
    exact Finset.mem_range.mpr (by omega)
  have hrk_inj : Set.InjOn rk ↑V := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · have hsub : V.filter (· < v₁) ⊂ V.filter (· < v₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hlt⟩, fun hEq ↦ ?_⟩
        have hv₁_in : v₁ ∈ V.filter (· < v₂) := Finset.mem_filter.mpr ⟨hv₁, hlt⟩
        rw [← hEq] at hv₁_in; exact lt_irrefl v₁ (Finset.mem_filter.mp hv₁_in).2
      exact absurd heq (ne_of_lt (Finset.card_lt_card hsub))
    · rfl
    · have hsub : V.filter (· < v₂) ⊂ V.filter (· < v₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hgt⟩, fun hEq ↦ ?_⟩
        have hv₂_in : v₂ ∈ V.filter (· < v₁) := Finset.mem_filter.mpr ⟨hv₂, hgt⟩
        rw [← hEq] at hv₂_in; exact lt_irrefl v₂ (Finset.mem_filter.mp hv₂_in).2
      exact absurd heq.symm (ne_of_lt (Finset.card_lt_card hsub))
  have hV_nonempty : V.Nonempty :=
    ⟨mEst 0, Finset.mem_image_of_mem mEst (Finset.mem_range.mpr ht_pos)⟩
  have hterm_rk : ∀ v ∈ V,
      ((F v).card : ℝ) < C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1))) := by
    intro v hv
    have hv_pow := (hrk_pow (rk v) v hv rfl).le
    have hℓ_rk : (1 + δl) * m * γ ^ rk v ≤ v / (1 + δu) := by
      rw [le_div_iff₀ hδu1]
      have hprod_eq : (1 + δl) * m * γ ^ rk v * (1 + δu) = (1 + δm) * m * γ ^ rk v := by
        calc (1 + δl) * m * γ ^ rk v * (1 + δu) = ((1 + δu) * (1 + δl)) * m * γ ^ rk v := by ring
          _ = (1 + δm) * m * γ ^ rk v := by rw [h1p_prod]
      linarith
    have hden_ge : 1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1) ≤
        1 + αPhi * (v / (1 + δu) - (1 + δl) * m) := by
      have hsub : m * (1 + δl) * (γ ^ rk v - 1) ≤ v / (1 + δu) - (1 + δl) * m := by linarith
      linarith [mul_le_mul_of_nonneg_left hsub hαPhi.le]
    have hden_pos : 0 < 1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1) := by
      have : 1 ≤ γ ^ rk v := one_le_pow₀ hγ.le; positivity
    exact (hdur v hv).trans_le
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hden_pos hden_ge) hC_log.le)
  have ht_eq_sum : (t : ℝ) = ∑ v ∈ V, ((F v).card : ℝ) := by
    have hc := card_eq_sum_card_fiber_v3 (Finset.range t) mEst
    rw [Finset.card_range] at hc; exact_mod_cast hc
  have hsum_strict : ∑ v ∈ V, ((F v).card : ℝ) <
      ∑ v ∈ V, C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1))) :=
    Finset.sum_lt_sum (fun v hv ↦ (hterm_rk v hv).le)
      (let ⟨v₀, hv₀⟩ := hV_nonempty; ⟨v₀, hv₀, hterm_rk v₀ hv₀⟩)
  have himg_sub : V.image rk ⊆ Finset.range (K_max + 1) := by
    intro j hj; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj; exact hrk_range v hv
  have hsum_le_τ : ∑ v ∈ V, C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1))) ≤
      C_log * ∑ j ∈ Finset.range (K_max + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
    rw [← Finset.sum_image (f := fun j ↦ C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))))
        hrk_inj, Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun j _ _ ↦
      mul_nonneg hC_log.le (div_nonneg zero_le_one
        (by have : 1 ≤ γ ^ j := one_le_pow₀ hγ.le; positivity))
  linarith

/-- Plateau-fiber sum bound expressed directly in terms of `quadNuV3 m \gamma \alpha_\phi`. -/
theorem geometric_antitone_plateau_sum_lt_nu_of_one_lt {L m γ δm δu C_log αPhi : ℝ}
    (hm : 0 < m) (hγ : 1 < γ) (hδu : 0 < δu) (hδm : δu < δm)
    (hC_log : 0 < C_log) (hαPhi : 0 < αPhi)
    {mEst : ℕ → ℝ} (hant : Antitone mEst) (hm0_le : mEst 0 ≤ L)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    {t : ℕ} (ht_pos : 1 ≤ t) (hgt_t : (1 + δm) * m < mEst t) :
    let δl := (1 + δm) / (1 + δu) - 1
    (∀ v ∈ (Finset.range t).image mEst,
      (((Finset.range t).filter (fun k ↦ mEst k = v)).card : ℝ) <
        C_log * (1 / (1 + αPhi * (v / (1 + δu) - (1 + δl) * m)))) →
    (t : ℝ) < C_log * quadNuV3 m γ αPhi := by
  intro δl hdur
  have hlt := geometric_antitone_plateau_sum_lt_of_one_lt hm hγ hδu hδm hC_log hαPhi hant
    hm0_le hgeom ht_pos hgt_t hdur
  have hδu1 : 0 < 1 + δu := by linarith
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  have hbd := quadratic_tau_bound_of_one_lt (α := αPhi * m * (1 + δl)) hγ (mul_pos hαPhi hm)
    (le_mul_of_one_le_right (mul_nonneg hαPhi.le hm.le) (by linarith))
    (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1)
  rw [← quadNuV3_def] at hbd
  exact hlt.trans_le (mul_le_mul_of_nonneg_left hbd hC_log.le)

/-- Generalization of `quadratic_reach_neighborhood` to arbitrary `\gamma > 1`
and `SatisfiesGeometricUpdateWeak m \gamma`. -/
theorem quadratic_reach_neighborhood_of_one_lt {d : ℕ} [NeZero d] {L m LBar δu δm γ δLam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hq : IsQuadraticObjective f) (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : δu < δm)
    (hγ : 1 < γ) :
    let δl := (1 + δm) / (1 + δu) - 1
    ∃ M₁ > 0, ∃ αPhi > 0,
      ∀ {r' ω : ℝ},
        accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ≤ r' → r' < 1 →
        ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
          IsNagFreeTrajectory L f LBar x y mEst →
          SatisfiesGeometricUpdateWeak m γ mEst →
          HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
          HasInitialModeBound ω f (minimizer f) (x 0) →
          x 0 ≠ minimizer f →
          ∀ t : ℕ,
            (-Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r') *
              (∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
                1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))) ≤ (t : ℝ) →
            mEst t ∈ Icc (m / γ) ((1 + δm) * m) := by
  classical
  have hm : 0 < m := hf.strong_pos; have hL : 0 < L := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth; have hLBar : 0 < LBar := hL.trans hLLBar
  have hδu1 : 0 < 1 + δu := by linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  have h1p_prod : (1 + δu) * (1 + δl) = 1 + δm := by dsimp [δl]; field_simp [hδu1.ne']; ring
  by_cases hL_reg : (1 + δm) * m ≤ L
  · obtain ⟨αPhi, hαPhi, hphi_pow⟩ := exists_alphaPhi_phiRatio_sq_le_rpow_of_pos hδu hδl_pos hm
    have hκBar_gt : 1 + δl < LBar / m := by
      rw [lt_div_iff₀ hm]
      have hlt_u : (1 + δl) * m < (1 + δu) * ((1 + δl) * m) :=
        lt_mul_of_one_lt_left (mul_pos (by linarith) hm) (by linarith)
      linarith [show (1 + δu) * ((1 + δl) * m) = (1 + δm) * m by rw [← mul_assoc, h1p_prod]]
    set r₀ := accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))
    have hr₀_eq : r₀ = rPhi δu δl (LBar / m) ^ 2 :=
      (rPhi_sq_eq_accRate hδu hδl_pos hκBar_gt.le).symm
    have hrPhi_ioo := rPhi_mem_Ioo hδu hδl_pos hκBar_gt
    have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact sq_pos_of_pos hrPhi_ioo.1
    have hr₀_lt1 : r₀ < 1 := by
      rw [hr₀_eq]; exact pow_lt_one₀ hrPhi_ioo.1.le hrPhi_ioo.2 two_ne_zero
    have hnlr₀ : 0 < -Real.log r₀ := neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt1)
    set M₁_raw := max 1 δu * quadSecantConst LBar L m γ δLam
    have hQ_ge2 : 2 ≤ quadSecantConst LBar L m γ δLam := by
      rw [quadSecantConst_def, le_div_iff₀ (sq_pos_of_pos (div_pos hm hLBar))]
      have hdiv_lt1 : (m / LBar) ^ 2 ≤ 1 :=
        pow_le_one₀ (div_nonneg hm.le hLBar.le) ((div_le_one hLBar).mpr (hmL.trans hLLBar.le))
      linarith [quadModeUpperConst_ge_two LBar L m γ δLam]
    have hM₁_raw_pos : 0 < M₁_raw :=
      mul_pos (lt_max_of_lt_left zero_lt_one) (quadSecantConst_pos hm hLBar)
    set pad := 2 * (-Real.log r₀) * (1 + αPhi * L)
    have hpad_pos : 0 < pad := by dsimp [pad]; positivity
    set M₁ := M₁_raw * Real.exp pad
    refine ⟨M₁, mul_pos hM₁_raw_pos (Real.exp_pos pad), αPhi, hαPhi, ?_⟩
    intro r' ω hr' hr'1 x y mEst htraj hgeom hsep hinit hx0 t hτ_le
    obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, _, _, hm_upd⟩ :=
      (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
    obtain ⟨_, hm_lb, _⟩ := satisfiesGeometricUpdateWeak_iff.mp hgeom
    refine ⟨hm_lb t, ?_⟩
    by_contra hgt_t; push Not at hgt_t
    set xStar := minimizer f
    have hSym := hq.isSymmetric_hessianOp_at xStar
    have hgrad_eq := hq.grad_eq_hessianOp_sub hf
    have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
      fun i ↦ hf.hessianEigenvalues_mem_Icc (hq.differentiable_grad xStar) i
    obtain ⟨hω_pos, hinit_bd⟩ := (hasInitialModeBound_def ω f xStar (x 0)).mp hinit
    have hω_ge1 : 1 ≤ ω := by
      have h0_le : eigenCoord f xStar (x 0 - xStar) 0 ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 := by
        rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 0 - xStar)]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      have h0_pos : 0 < eigenCoord f xStar (x 0 - xStar) 0 ^ 2 := by
        have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
        by_contra hle; push Not at hle
        rw [le_antisymm hle (sq_nonneg _), mul_zero] at hinit_bd; linarith
      by_contra hlt; push Not at hlt
      linarith [mul_lt_mul_of_pos_right hlt h0_pos]
    have hκ_ge1 : 1 ≤ (L / m) ^ 2 := one_le_pow₀ ((one_le_div hm).mpr hmL)
    have harg_raw_ge : 8 ≤ 4 * (L / m) ^ 2 * M₁_raw * ω / δu := by
      rw [le_div_iff₀ hδu]
      have hM_δu : 2 * δu ≤ M₁_raw := by
        dsimp [M₁_raw]
        exact (by ring : 2 * δu = δu * 2).trans_le
          (mul_le_mul (le_max_right 1 δu) hQ_ge2 zero_le_two (lt_max_of_lt_left zero_lt_one).le)
      have h1 : 2 * δu ≤ (L / m) ^ 2 * M₁_raw * ω := by
        calc
          2 * δu = 1 * (2 * δu) * 1 := by ring
          _ ≤ (L / m) ^ 2 * M₁_raw * ω :=
            mul_le_mul (mul_le_mul hκ_ge1 hM_δu (by positivity) (by positivity))
              hω_ge1 zero_le_one (by positivity)
      linarith
    have hlog_arg_gt : pad < Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) := by
      rw [show 4 * (L / m) ^ 2 * M₁ * ω / δu =
          (4 * (L / m) ^ 2 * M₁_raw * ω / δu) * Real.exp pad by dsimp [M₁]; ring,
        Real.log_mul (by linarith) (Real.exp_pos pad).ne', Real.log_exp]
      linarith [Real.log_pos (by linarith : (1 : ℝ) < 4 * (L / m) ^ 2 * M₁_raw * ω / δu)]
    have hr'_pos : 0 < r' := hr₀_pos.trans_le hr'
    have hnlr' : 0 < -Real.log r' := neg_pos.mpr (Real.log_neg hr'_pos hr'1)
    have hnlr'_le : -Real.log r' ≤ -Real.log r₀ := neg_le_neg (Real.log_le_log hr₀_pos hr')
    set C_log := -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r'
    have hC_log_pos : 0 < C_log := by
      dsimp [C_log]
      rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
        Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
      exact div_pos (hpad_pos.trans hlog_arg_gt) hnlr'
    set K_max := Nat.floor (Real.logb γ ((L / m) / (1 + δm)))
    have hsum_ge1 : 1 ≤ ∑ j ∈ Finset.range (K_max + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, mul_zero, add_zero, div_one]
      have hnn : 0 ≤ ∑ k ∈ Finset.range K_max,
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ (k + 1) - 1)) :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one
          (by have : 1 ≤ γ ^ (k + 1) := one_le_pow₀ hγ.le; positivity)
      linarith
    have ht_pos : 1 ≤ t := by
      have hτ_pos : 0 < C_log * ∑ j ∈ Finset.range (K_max + 1),
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
        mul_pos hC_log_pos (zero_lt_one.trans_le hsum_ge1)
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hτ_pos.trans_le hτ_le))
    set V := (Finset.range t).image mEst
    set F : ℝ → Finset ℕ := fun v ↦ (Finset.range t).filter (fun k ↦ mEst k = v)
    have hdur : ∀ v ∈ V, ((F v).card : ℝ) <
        C_log * (1 / (1 + αPhi * (v / (1 + δu) - (1 + δl) * m))) := by
      intro v hv
      obtain ⟨k_v, hkv_r, hkv_eq⟩ := Finset.mem_image.mp hv
      have hv_lo : (1 + δm) * m < v := hkv_eq ▸ hgt_t.trans_le (hant (Finset.mem_range.mp hkv_r).le)
      have hv_hi : v ≤ L := hkv_eq ▸ (hant (Nat.zero_le k_v)).trans hm0_le
      set ℓ := v / (1 + δu)
      have hℓ_mul : (1 + δu) * ℓ = v := mul_div_cancel₀ v hδu1.ne'
      have hℓ_lo : (1 + δl) * m ≤ ℓ := by
        dsimp [ℓ]; rw [le_div_iff₀ hδu1]
        linarith [show (1 + δl) * m * (1 + δu) = (1 + δm) * m by
          rw [mul_comm ((1 + δl) * m), ← mul_assoc, h1p_prod]]
      have hℓ_hi : ℓ ≤ LBar / (1 + δu) :=
        div_le_div_of_nonneg_right (hv_hi.trans hLLBar.le) hδu1.le
      have hm_le_ℓ : m ≤ ℓ := (by linarith [mul_pos hδl_pos hm] : m ≤ (1 + δl) * m).trans hℓ_lo
      have hℓ_pos : 0 < ℓ := hm.trans_le hm_le_ℓ
      set E_v := 1 + αPhi * (ℓ - (1 + δl) * m)
      have hEv_pos : 0 < E_v := by
        dsimp [E_v]; linarith [mul_nonneg hαPhi.le (sub_nonneg.mpr hℓ_lo)]
      have hEv_ub : E_v ≤ 1 + αPhi * L := by
        have hv_pos : 0 < v := hℓ_mul ▸ mul_pos hδu1 hℓ_pos
        have hℓ_le_L : ℓ ≤ L := (div_le_self hv_pos.le (by linarith)).trans hv_hi
        dsimp [E_v]
        linarith [mul_le_mul_of_nonneg_left
          (by linarith [mul_pos hδl_pos hm] : ℓ - (1 + δl) * m ≤ L) hαPhi.le]
      have hcard_log : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) <
          Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) := by
        by_cases hcard1 : (F v).card ≤ 1
        · have hc_le1 : ((F v).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
          have h1 : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) ≤
              1 * ((1 + αPhi * L) * (-Real.log r₀)) :=
            mul_le_mul hc_le1 (mul_le_mul_of_nonneg_right hEv_ub hnlr₀.le)
              (mul_pos hEv_pos hnlr₀).le zero_le_one
          have h2 : 1 * ((1 + αPhi * L) * (-Real.log r₀)) < pad := by
            dsimp [pad]; linarith [mul_pos (show 0 < 1 + αPhi * L by positivity) hnlr₀]
          exact (h1.trans_lt h2).trans hlog_arg_gt
        · push Not at hcard1
          have hFv : (F v).Nonempty := ⟨k_v, Finset.mem_filter.mpr ⟨hkv_r, hkv_eq⟩⟩
          set a := (F v).min' hFv; set b := (F v).max' hFv
          have ha_eq : mEst a = v := (Finset.mem_filter.mp (Finset.min'_mem (F v) hFv)).2
          have hb_mem : b ∈ F v := Finset.max'_mem (F v) hFv
          have hb_eq : mEst b = v := (Finset.mem_filter.mp hb_mem).2
          have hb_lt_t : b < t := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
          have hFv_eq : F v = Finset.Icc a b := by
            ext k; simp only [F, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            refine ⟨fun hk ↦ ⟨Finset.min'_le (F v) k (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk.1, hk.2⟩),
              Finset.le_max' (F v) k (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk.1, hk.2⟩)⟩,
              fun ⟨hak, hkb⟩ ↦ ⟨by omega,
                le_antisymm ((hant hak).trans_eq ha_eq) (hb_eq ▸ hant hkb)⟩⟩
          have hcard_eq : (F v).card = b + 1 - a := by rw [hFv_eq, Nat.card_Icc]
          set s := b - 1
          have has_le : a ≤ s := by omega
          have hs1_eq : s + 1 = b := by omega
          have hplat_s : ∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ := fun k hk ↦ by
            obtain ⟨hak, hks⟩ := Finset.mem_Icc.mp hk
            have hk_in : k ∈ F v := by rw [hFv_eq]; exact Finset.mem_Icc.mpr ⟨hak, by omega⟩
            rw [hℓ_mul]; exact (Finset.mem_filter.mp hk_in).2
          obtain ⟨hne_s, hsec_s⟩ := quadratic_secant_sub_le_of_plateau hm hmL hLLBar hSym hgrad_eq
            heig_mem hy0 hy_step hx_step hant hm0_le hgeom hsep hinit hx0 hδu hm_le_ℓ
            (by rw [hℓ_mul]; exact hv_hi.trans hLLBar.le) has_le hplat_s
          have hs_eq_v : mEst s = v :=
            (hplat_s s (Finset.mem_Icc.mpr ⟨has_le, le_rfl⟩)).trans hℓ_mul
          have hc_ge_v : v ≤ effectiveCurvature f (x (s + 1)) (x s) := by
            by_contra hlt_c; push Not at hlt_c
            have hm_s1 : mEst (s + 1) = v := hs1_eq.symm ▸ hb_eq
            linarith [hm_upd s hne_s (hs_eq_v ▸ hlt_c)]
          have hδu_le_sec : δu * ℓ ≤
              2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) * ℓ := by
            have hdiff_ge : δu * ℓ ≤ effectiveCurvature f (x (s + 1)) (x s) - ℓ := by
              linarith [hℓ_mul]
            have hphi_le : phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ (2 * (s - a)) ≤
                (r₀ ^ E_v) ^ (s - a) := by
              rw [pow_mul]
              exact pow_le_pow_left₀ (sq_nonneg _) (hphi_pow ℓ ⟨hℓ_lo, hℓ_hi⟩) (s - a)
            have hQ_le_M : quadSecantConst LBar L m γ δLam ≤ M₁_raw :=
              le_mul_of_one_le_left (quadSecantConst_pos hm hLBar).le (le_max_left 1 δu)
            refine hdiff_ge.trans (hsec_s.trans ?_)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hQ_le_M (by positivity)) hω_pos.le)
                hphi_le (pow_nonneg (phiRatio_mem_Icc _ _ _ _).1 _) (by positivity))
              hℓ_pos.le
          have hδu_div : 1 ≤ (2 * (L / m) ^ 2 * M₁_raw * ω / δu) * (r₀ ^ E_v) ^ (s - a) := by
            have h1 : δu ≤ 2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) :=
              le_of_mul_le_mul_right hδu_le_sec hℓ_pos
            rw [div_mul_eq_mul_div, one_le_div hδu]; exact h1
          have hrpow_pos : 0 < (r₀ ^ E_v) ^ (s - a) :=
            pow_pos (Real.rpow_pos_of_pos hr₀_pos E_v) (s - a)
          have hlog_ineq := Real.log_le_log zero_lt_one hδu_div
          rw [Real.log_one, Real.log_mul (by positivity) hrpow_pos.ne', Real.log_pow,
            Real.rpow_def_of_pos hr₀_pos, Real.log_exp] at hlog_ineq
          have hsa_eq : ((s - a : ℕ) : ℝ) = ((F v).card : ℝ) - 2 := by
            have : s - a + 2 = (F v).card := by omega
            have hcast : ((s - a + 2 : ℕ) : ℝ) = ((F v).card : ℝ) := by exact_mod_cast this
            push_cast at hcast; linarith
          have hmul_sa : (((F v).card : ℝ) - 2) * (E_v * (-Real.log r₀)) ≤
              Real.log (2 * (L / m) ^ 2 * M₁_raw * ω / δu) := by rw [← hsa_eq]; linarith
          have h2pad : 2 * (E_v * (-Real.log r₀)) ≤ pad := by
            dsimp [pad]; linarith [mul_le_mul_of_nonneg_right hEv_ub hnlr₀.le]
          have hsum_log : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) ≤
              Real.log (2 * (L / m) ^ 2 * M₁_raw * ω / δu) + pad := by linarith
          have hlt4 : Real.log (2 * (L / m) ^ 2 * M₁_raw * ω / δu) + pad <
              Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) := by
            rw [← Real.log_exp pad, ← Real.log_mul (by positivity) (Real.exp_pos pad).ne']
            refine Real.log_lt_log (by positivity) ?_
            rw [show 4 * (L / m) ^ 2 * M₁ * ω / δu =
              2 * ((2 * (L / m) ^ 2 * M₁_raw * ω / δu) * Real.exp pad) by dsimp [M₁]; ring]
            linarith [mul_pos (show 0 < 2 * (L / m) ^ 2 * M₁_raw * ω / δu by positivity)
              (Real.exp_pos pad)]
          exact hsum_log.trans_lt hlt4
      have hdiv_r₀ : ((F v).card : ℝ) <
          (Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₀)) * (1 / E_v) := by
        rw [div_mul_div_comm, mul_one, lt_div_iff₀ (mul_pos hnlr₀ hEv_pos), mul_comm (-Real.log r₀)]
        exact hcard_log
      have hmono_r : Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₀) ≤ C_log := by
        dsimp [C_log]
        rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
          Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
        exact div_le_div_of_nonneg_left (hpad_pos.trans hlog_arg_gt).le hnlr' hnlr'_le
      exact hdiv_r₀.trans_le (mul_le_mul_of_nonneg_right hmono_r (by positivity))
    have ht_lt := geometric_antitone_plateau_sum_lt_of_one_lt hm hγ hδu hδm hC_log_pos hαPhi
      hant hm0_le hgeom ht_pos hgt_t hdur
    linarith
  · push Not at hL_reg
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro _ _ _ _ _ _ mEst htraj hgeom _ _ _ t _
    obtain ⟨_, _, _, hant, hm0_le, _, _, _⟩ :=
      (isNagFreeTrajectory_def L f LBar _ _ mEst).mp htraj
    exact ⟨(satisfiesGeometricUpdateWeak_iff.mp hgeom).2.1 t,
      (hant (Nat.zero_le t)).trans (hm0_le.trans hL_reg.le)⟩

/-- Curvature hitting-time bound (`\label{la:lem:ct}`, v3 form): for any `\gamma > 1`, there exist
`M₁ > 0` and `\nu \ge 1` (independent of the trajectory) such that
`mEst t \in [m / \gamma, (1 + \delta_m) m]` for all
`t \ge \nu \cdot (-\log(4 (LBar / m)^2 M₁ \omega / \delta_u) / \log r')`. -/
theorem quadratic_reach_neighborhood_v3 {d : ℕ} [NeZero d] {L m LBar δu δm γ δLam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hq : IsQuadraticObjective f) (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : δu < δm)
    (hγ : 1 < γ) :
    let δl := (1 + δm) / (1 + δu) - 1
    ∃ M₁ > 0, ∃ ν ≥ (1 : ℝ),
      ∀ {r' ω : ℝ},
        accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ≤ r' → r' < 1 →
        ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
          IsNagFreeTrajectory L f LBar x y mEst →
          SatisfiesGeometricUpdateWeak m γ mEst →
          HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
          HasInitialModeBound ω f (minimizer f) (x 0) →
          x 0 ≠ minimizer f →
          ∀ t : ℕ,
            (-Real.log (4 * (LBar / m) ^ 2 * M₁ * ω / δu) / Real.log r') * ν ≤ (t : ℝ) →
            mEst t ∈ Icc (m / γ) ((1 + δm) * m) := by
  have hm : 0 < m := hf.strong_pos; have hL : 0 < L := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth
  have hδu1 : 0 < 1 + δu := by linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  obtain ⟨M₁, hM₁, αPhi, hαPhi, hreach⟩ :=
    quadratic_reach_neighborhood_of_one_lt (δLam := δLam) hf hq hLLBar hδu hδm hγ
  set M₁' := max M₁ (2 * δu)
  have hM₁' : 0 < M₁' := lt_of_lt_of_le hM₁ (le_max_left _ _)
  have hM₁'_le : M₁ ≤ M₁' := le_max_left _ _
  have hM₁'_δu : 2 * δu ≤ M₁' := le_max_right _ _
  refine ⟨M₁', hM₁', quadNuV3 m γ αPhi, quadNuV3_ge_one hm hγ hαPhi, ?_⟩
  intro r' ω hr' hr'1 x y mEst htraj hgeom hsep hinit hx0 t ht_le
  by_cases hL_reg : (1 + δm) * m ≤ L
  · have hκBar_gt : 1 + δl < LBar / m := by
      rw [lt_div_iff₀ hm]
      have h1p : (1 + δu) * (1 + δl) = 1 + δm := by dsimp [δl]; field_simp [hδu1.ne']; ring
      have hlt_u : (1 + δl) * m < (1 + δu) * ((1 + δl) * m) :=
        lt_mul_of_one_lt_left (mul_pos (by linarith) hm) (by linarith)
      linarith [show (1 + δu) * ((1 + δl) * m) = (1 + δm) * m by rw [← mul_assoc, h1p]]
    obtain ⟨hω_pos, hinit_bd⟩ := (hasInitialModeBound_def ω f (minimizer f) (x 0)).mp hinit
    have hω_ge1 : 1 ≤ ω := by
      have h0_le : eigenCoord f (minimizer f) (x 0 - minimizer f) 0 ^ 2 ≤
          ‖x 0 - minimizer f‖ ^ 2 := by
        rw [← sum_eigenCoord_sq_eq_norm_sq f (minimizer f) (x 0 - minimizer f)]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      have h0_pos : 0 < eigenCoord f (minimizer f) (x 0 - minimizer f) 0 ^ 2 := by
        have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
        by_contra hle; push Not at hle
        rw [le_antisymm hle (sq_nonneg _), mul_zero] at hinit_bd; linarith
      by_contra hlt; push Not at hlt
      linarith [mul_lt_mul_of_pos_right hlt h0_pos]
    have harg_le : 4 * (L / m) ^ 2 * M₁ * ω / δu ≤ 4 * (LBar / m) ^ 2 * M₁' * ω / δu := by
      have hκ_sq : (L / m) ^ 2 ≤ (LBar / m) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hL.le hm.le) (div_le_div_of_nonneg_right hLLBar.le hm.le) 2
      gcongr
    set r₀ := accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))
    have hr₀_pos : 0 < r₀ := by
      dsimp [r₀]; rw [← rPhi_sq_eq_accRate hδu hδl_pos hκBar_gt.le]
      exact sq_pos_of_pos (rPhi_mem_Ioo hδu hδl_pos hκBar_gt).1
    have hr'_pos : 0 < r' := hr₀_pos.trans_le hr'
    have hnlr'_pos : 0 < -Real.log r' := neg_pos.mpr (Real.log_neg hr'_pos hr'1)
    have hsum_le := quadratic_tau_bound_of_one_lt (α := αPhi * m * (1 + δl)) hγ (mul_pos hαPhi hm)
      (le_mul_of_one_le_right (mul_nonneg hαPhi.le hm.le) (by linarith))
      (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one
        (by have : 1 ≤ γ ^ j := one_le_pow₀ hγ.le; positivity)
    have hτ_le : (-Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r') *
        (∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))) ≤ (t : ℝ) := by
      by_cases harg1 : 4 * (L / m) ^ 2 * M₁ * ω / δu ≤ 1
      · have hlog_np : -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' ≤ 0 := by
          rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
              Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) harg1)
            hnlr'_pos.le
        exact (mul_nonpos_of_nonpos_of_nonneg hlog_np hsum_nn).trans (Nat.cast_nonneg t)
      · push Not at harg1
        have hlog_le : -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' ≤
            -Real.log (4 * (LBar / m) ^ 2 * M₁' * ω / δu) / Real.log r' := by
          rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
              Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring,
            show -Real.log (4 * (LBar / m) ^ 2 * M₁' * ω / δu) / Real.log r' =
              Real.log (4 * (LBar / m) ^ 2 * M₁' * ω / δu) / (-Real.log r') by ring]
          exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) harg_le) hnlr'_pos.le
        have hlog_nn : 0 ≤ -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' := by
          rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
              Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
          exact div_nonneg (Real.log_nonneg harg1.le) hnlr'_pos.le
        exact (mul_le_mul hlog_le (hsum_le.trans_eq (quadNuV3_def m γ αPhi).symm) hsum_nn
          (hlog_nn.trans hlog_le)).trans ht_le
    exact hreach hr' hr'1 htraj hgeom hsep hinit hx0 t hτ_le
  · push Not at hL_reg
    obtain ⟨_, _, _, hant, hm0_le, _, _, _⟩ :=
      (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
    exact ⟨(satisfiesGeometricUpdateWeak_iff.mp hgeom).2.1 t,
      (hant (Nat.zero_le t)).trans (hm0_le.trans hL_reg.le)⟩

/-! ### Shifted-Trajectory Transfer for `\label{alg:nag-free}` (`m_0 = L_0 > L`) -/

/-- When `\label{alg:nag-free}` (`nagFreeAdaptiveX`) is initialized at `m_0 = L_0 > L` on a
quadratic objective, step `0 \to 1` preserves the initial-mode bound with the same `\omega`,
keeps `\Vert x_1 - x^\star \Vert \le \Vert x_0 - x^\star \Vert`, and either already enters
`[m / \gamma, m)` at `t = 1` (freezing thereafter) or shifts cleanly to a valid
`IsNagFreeTrajectory` starting at `t = 1`. -/
theorem IsSmoothStronglyConvex.nagFreeAdaptive_shift_properties {d : ℕ} [NeZero d]
    {L m L₀ γ γL δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hq : IsQuadraticObjective f)
    (hLL₀ : L < L₀) (hγ : 1 < γ) (hγL : 1 < γL) (x₀ : EuclideanSpace ℝ (Fin d))
    (hx₀ : x₀ ≠ minimizer f) :
    let x := nagFreeAdaptiveX f γ γL x₀ L₀
    let y := nagFreeAdaptiveY f γ γL x₀ L₀
    let mEst := nagFreeAdaptiveM f γ γL x₀ L₀
    let xStar := minimizer f
    (∀ k : ℕ, nagFreeAdaptiveLCur f γ γL x₀ L₀ k = L₀) ∧
      y 1 = x 1 ∧
      ‖x 1 - xStar‖ ≤ ‖x₀ - xStar‖ ∧
      x 1 ≠ xStar ∧
      mEst 1 ≤ L ∧
      SatisfiesGeometricUpdateWeak m γ (fun k ↦ mEst (k + 1)) ∧
      (HasInitialModeBound ω f xStar x₀ →
        HasEigenvalueSeparation δLam L m f xStar mEst →
        HasInitialModeBound ω f xStar (x 1)) ∧
      (m ≤ mEst 1 →
        IsNagFreeTrajectory L f L₀ (fun k ↦ x (k + 1)) (fun k ↦ y (k + 1))
          (fun k ↦ mEst (k + 1))) ∧
      (mEst 1 < m → ∀ k : ℕ, mEst (k + 1) = mEst 1) := by
  intro x y mEst xStar
  have hm := hf.strong_pos; have hL := hf.smooth_pos
  have hmL := hf.le_smooth; have hL₀ := hL.trans hLL₀
  have hprop := hf.nagFreeAdaptive_properties hγ hγL x₀ hL₀
  have hgeom_all : SatisfiesGeometricUpdateWeak m γ mEst := hprop.2.2.2 (hmL.trans hLL₀.le)
  have hLCur_eq : ∀ k : ℕ, nagFreeAdaptiveLCur f γ γL x₀ L₀ k = L₀ := fun k ↦
    (hf.nagFreeAdaptive_eq_nagFreeGeom_of_le γ γL x₀ hLL₀.le k).2.2.2.2
  have hy1_eq_x1 : y 1 = x 1 := by
    change nagFreeAdaptiveY f γ γL x₀ L₀ 1 = nagFreeAdaptiveX f γ γL x₀ L₀ 1
    rw [nagFreeAdaptiveX_succ, hLCur_eq 0, nagFreeAdaptiveM_zero,
      nagFreeExtrapStep_apply, nagFreeMomentum_self, zero_smul, add_zero]
  have hSym := hq.isSymmetric_hessianOp_at xStar
  have hgrad_eq := hq.grad_eq_hessianOp_sub hf
  have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
    fun i ↦ hf.hessianEigenvalues_mem_Icc (hq.differentiable_grad xStar) i
  have hcoord1 : ∀ i : Fin d,
      eigenCoord f xStar (x 1 - xStar) i =
        (1 - hessianEigenvalues f xStar i / L₀) * eigenCoord f xStar (x₀ - xStar) i := by
    intro i
    have h1 := eigenCoord_x_one (x := x) (y := y) (mEst := mEst) hSym hgrad_eq L₀
      (by dsimp only [x, y]; rw [nagFreeAdaptiveY_zero, nagFreeAdaptiveX_zero])
      (fun t ↦ by dsimp only [x, y]; rw [nagFreeAdaptiveY_succ, hLCur_eq t])
      (fun t ↦ by dsimp only [x, y, mEst]; rw [nagFreeAdaptiveX_succ, hLCur_eq t]) i
    simpa [x, mEst, nagFreeAdaptiveX_zero, nagFreeAdaptiveM_zero, nagFreeMomentum_self] using h1
  have hfactor_mem : ∀ i : Fin d, 1 - hessianEigenvalues f xStar i / L₀ ∈ Icc 0 (1 - m / L₀) :=
    fun i ↦ ⟨sub_nonneg.mpr ((div_le_one hL₀).mpr ((heig_mem i).2.trans hLL₀.le)),
      by linarith [div_le_div_of_nonneg_right (heig_mem i).1 hL₀.le]⟩
  have hm_L₀_le1 : 1 - m / L₀ ≤ 1 := by linarith [div_pos hm hL₀]
  have hx1_norm : ‖x 1 - xStar‖ ≤ ‖x₀ - xStar‖ := by
    have hsq : ‖x 1 - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 1 - xStar),
        ← sum_eigenCoord_sq_eq_norm_sq f xStar (x₀ - xStar)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hcoord1 i, mul_pow]
      have hfac_sq : (1 - hessianEigenvalues f xStar i / L₀) ^ 2 ≤ 1 :=
        pow_le_one₀ (hfactor_mem i).1 ((hfactor_mem i).2.trans hm_L₀_le1)
      nlinarith [sq_nonneg (eigenCoord f xStar (x₀ - xStar) i)]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  have hx1_ne : x 1 ≠ xStar := by
    intro hEq
    have hcoord0 : ∀ i : Fin d, eigenCoord f xStar (x₀ - xStar) i = 0 := fun i ↦ by
      have hc := hcoord1 i
      rw [hEq, sub_self, show eigenCoord f xStar (0 : EuclideanSpace ℝ (Fin d)) i = 0 by
        simp [eigenCoord_eq_inner]] at hc
      have hpos : 0 < 1 - hessianEigenvalues f xStar i / L₀ :=
        sub_pos.mpr ((div_lt_one hL₀).mpr ((heig_mem i).2.trans_lt hLL₀))
      exact (mul_eq_zero.mp hc.symm).resolve_left hpos.ne'
    have hnorm0 : ‖x₀ - xStar‖ ^ 2 = 0 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x₀ - xStar)]
      simp [hcoord0]
    exact hx₀ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)))
  have hm1_le : mEst 1 ≤ L := hf.nagFreeAdaptiveM_succ_le_of_lt x₀ hLL₀ hx₀
  have hgeom_shift : SatisfiesGeometricUpdateWeak m γ (fun k ↦ mEst (k + 1)) := by
    rw [satisfiesGeometricUpdateWeak_iff] at hgeom_all ⊢
    exact ⟨hgeom_all.1, fun k ↦ hgeom_all.2.1 (k + 1), fun k hk ↦ hgeom_all.2.2 (k + 1) hk⟩
  have hinit_shift : HasInitialModeBound ω f xStar x₀ →
      HasEigenvalueSeparation δLam L m f xStar mEst → HasInitialModeBound ω f xStar (x 1) := by
    intro hinit hsep
    obtain ⟨hω, hbd⟩ := (hasInitialModeBound_def ω f xStar x₀).mp hinit
    obtain ⟨_, hLam0, _⟩ := (hasEigenvalueSeparation_def δLam L m f xStar mEst).mp hsep
    rw [hasInitialModeBound_def]
    refine ⟨hω, ?_⟩
    have hsq : ‖x 1 - xStar‖ ^ 2 ≤ (1 - m / L₀) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 1 - xStar),
        ← sum_eigenCoord_sq_eq_norm_sq f xStar (x₀ - xStar), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hcoord1 i, mul_pow]
      have hpow : (1 - hessianEigenvalues f xStar i / L₀) ^ 2 ≤ (1 - m / L₀) ^ 2 :=
        pow_le_pow_left₀ (hfactor_mem i).1 (hfactor_mem i).2 2
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have h0_eq : eigenCoord f xStar (x 1 - xStar) 0 =
        (1 - m / L₀) * eigenCoord f xStar (x₀ - xStar) 0 := by
      simpa [hLam0] using hcoord1 0
    calc
      ‖x 1 - xStar‖ ^ 2 ≤ (1 - m / L₀) ^ 2 * ‖x₀ - xStar‖ ^ 2 := hsq
      _ ≤ (1 - m / L₀) ^ 2 * (ω * eigenCoord f xStar (x₀ - xStar) 0 ^ 2) :=
        mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ = ω * eigenCoord f xStar (x 1 - xStar) 0 ^ 2 := by rw [h0_eq]; ring
  have htraj_shift : m ≤ mEst 1 →
      IsNagFreeTrajectory L f L₀ (fun k ↦ x (k + 1)) (fun k ↦ y (k + 1))
        (fun k ↦ mEst (k + 1)) := by
    intro _
    obtain ⟨_, _, _, _, _, _, hant, hm_pos, _⟩ :=
      (isNagFreeAdaptiveTrajectory_def f x y _ mEst).mp hprop.1
    rw [isNagFreeTrajectory_def]
    refine ⟨hy1_eq_x1, fun k ↦ ?_, fun k ↦ ?_, fun a b hab ↦ hant (by omega), hm1_le,
      fun k ↦ hm_pos (k + 1), ?_, ?_⟩
    · dsimp only [x, y]; rw [nagFreeAdaptiveY_succ, hLCur_eq (k + 1)]
    · dsimp only [x, y, mEst]; rw [nagFreeAdaptiveX_succ, hLCur_eq (k + 1)]
    · intro k hlt
      classical
      have hlt' := hlt
      dsimp only [mEst] at hlt'
      conv_lhs at hlt' => rw [nagFreeAdaptiveM_succ]
      split_ifs at hlt' with hEq hclt
      · exact (lt_irrefl _ hlt').elim
      · refine ⟨hEq, hclt, ?_⟩
        dsimp only [mEst]
        conv_lhs => rw [nagFreeAdaptiveM_succ_of_ne f γ γL x₀ L₀ hEq]
        simp only [hclt, ↓reduceIte]
        exact min_le_right _ _
      · exact (lt_irrefl _ hlt').elim
    · intro k hne hclt
      classical
      dsimp only [mEst, x] at hclt ⊢
      rw [nagFreeAdaptiveM_succ_of_ne f γ γL x₀ L₀ hne]
      simp only [hclt, ↓reduceIte]
      exact min_le_right _ _
  have hfreeze : mEst 1 < m → ∀ k : ℕ, mEst (k + 1) = mEst 1 := by
    intro hm1_lt k
    induction k with
    | zero => rfl
    | succ k ih =>
      classical
      dsimp only [mEst] at ih ⊢
      rw [nagFreeAdaptiveM_succ]
      split_ifs with hEq hclt
      · exact ih
      · exfalso
        have hc := (hf.effectiveCurvature_mem_Icc hEq).1
        linarith [ih ▸ hclt]
      · exact ih
  exact ⟨hLCur_eq, hy1_eq_x1, hx1_norm, hx1_ne, hm1_le, hgeom_shift, hinit_shift, htraj_shift,
    hfreeze⟩

/-- Curvature hitting-time bound (`\label{la:lem:ct}`, v3 form) specialized to
`\label{alg:nag-free}` (`nagFreeAdaptiveM`) initialized at `m_0 = L_0 > L`. -/
theorem nagFreeAdaptive_reach_neighborhood_v3 {d : ℕ} [NeZero d] {L m L₀ δu δm γ γL δLam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hq : IsQuadraticObjective f) (hLL₀ : L < L₀) (hδu : 0 < δu) (hδm : δu < δm)
    (hγ : 1 < γ) (hγL : 1 < γL) :
    let δl := (1 + δm) / (1 + δu) - 1
    ∃ M₁ > 0, ∃ ν ≥ (1 : ℝ),
      ∀ {r' ω : ℝ},
        accRate (sigmaPhi δu δl (L₀ / m) * (L₀ / m)) ≤ r' → r' < 1 →
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          HasEigenvalueSeparation δLam L m f (minimizer f) (nagFreeAdaptiveM f γ γL x₀ L₀) →
          HasInitialModeBound ω f (minimizer f) x₀ →
          x₀ ≠ minimizer f →
          ∀ t : ℕ,
            (-Real.log (4 * (L₀ / m) ^ 2 * M₁ * ω / δu) / Real.log r') * ν ≤ (t : ℝ) →
            nagFreeAdaptiveM f γ γL x₀ L₀ (t + 1) ∈ Icc (m / γ) ((1 + δm) * m) := by
  have hm := hf.strong_pos; have hδm_pos := hδu.trans hδm
  obtain ⟨M₁, hM₁, ν, hν, hreach⟩ :=
    quadratic_reach_neighborhood_v3 (δLam := δLam) hf hq hLL₀ hδu hδm hγ
  refine ⟨M₁, hM₁, ν, hν, ?_⟩
  intro r' ω hr' hr'1 x₀ hsep hinit hx₀ t ht_le
  have hsh := hf.nagFreeAdaptive_shift_properties (δLam := δLam) (ω := ω) hq hLL₀ hγ hγL x₀ hx₀
  by_cases hm1 : m ≤ nagFreeAdaptiveM f γ γL x₀ L₀ 1
  · have hsep_shift : HasEigenvalueSeparation δLam L m f (minimizer f)
        (fun k ↦ nagFreeAdaptiveM f γ γL x₀ L₀ (k + 1)) := by
      rw [hasEigenvalueSeparation_def] at hsep ⊢
      exact ⟨hsep.1, hsep.2.1, fun k i hi ↦ hsep.2.2 (k + 1) i hi⟩
    exact hreach hr' hr'1 (hsh.2.2.2.2.2.2.2.1 hm1) hsh.2.2.2.2.2.1 hsep_shift
      (hsh.2.2.2.2.2.2.1 hinit hsep) hsh.2.2.2.1 t ht_le
  · push Not at hm1
    rw [hsh.2.2.2.2.2.2.2.2 hm1 t]
    have hlb := (satisfiesGeometricUpdateWeak_iff.mp hsh.2.2.2.2.2.1).2.1 0
    exact ⟨hlb, hm1.le.trans (by linarith [mul_pos hδm_pos hm])⟩

end

end Papers.arxiv_2506_13033

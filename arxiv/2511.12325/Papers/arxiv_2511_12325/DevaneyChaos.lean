module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Cherkaoui, Indrakshi Dey,
   "Dyadic-Chaotic Lifting S-Boxes for Enhanced Physical-Layer Security within 6G Networks",
   arXiv:2511.12325, https://arxiv.org/abs/2511.12325. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2511_12325.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Devaney Chaos of the `β`-Transformation (`arXiv:2511.12325`, Theorem 2.2)

This module formalizes Theorem 2.2 (`main.tex:109-115`) of Cherkaoui and Dey (`arXiv:2511.12325`),
proving unconditionally under standard Lean axioms that for every `β > 1` (and in particular every
`β ∈ ℬ`), the dynamical system `([0, 1), T_β)` is chaotic in the sense of Devaney:
topologically transitive (in fact topologically exact: every nonempty open set maps onto `[0, 1)`
under a finite iterate), having dense periodic points, and exhibiting sensitive dependence on
initial conditions with explicit sensitivity constant `δ = 1 / (2 β)`.

## Main definitions

- `Papers.arxiv_2511_12325.IsDevaneyChaotic`: Devaney chaos on a pseudo-metric space.

## Main results

- `Papers.arxiv_2511_12325.exists_affine_full_subinterval`: every nontrivial open interval in
  `[0, 1)` contains a half-open subinterval mapped affinely and bijectively onto `[0, 1)` by some
  positive iterate `T_β^[N]`.
- `Papers.arxiv_2511_12325.isDevaneyChaotic_betaTransformOnX`: Devaney chaos for all `β > 1`.
- `Papers.arxiv_2511_12325.theorem_2_2_devaney_chaotic`: Theorem 2.2 (`main.tex:109-111`) for
  `β ∈ ℬ`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2511_12325

/-- A dynamical system `(α, f)` on a pseudo-metric space is chaotic in the sense of Devaney if it
is topologically transitive, its periodic points are dense, and it has sensitive dependence on
initial conditions (`main.tex:109-115`). -/
structure IsDevaneyChaotic {α : Type*} [PseudoMetricSpace α] (f : α → α) : Prop where
  /-- Topological transitivity: for any nonempty open sets `U, V`, some forward iterate of `U`
  intersects `V`. -/
  topologicallyTransitive :
    ∀ U V : Set α, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, (f^[n] '' U ∩ V).Nonempty
  /-- Density of periodic points in `α`. -/
  densePeriodicPts : Dense (Function.periodicPts f)
  /-- Sensitive dependence on initial conditions. -/
  sensitiveDependence :
    ∃ δ > 0, ∀ x : α, ∀ ε > 0, ∃ y : α, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist (f^[n] x) (f^[n] y)

/-- Helper: if `0 < c₁` and `1 < β`, then `(betaTransform β)^[r] z = β ^ r * z` for `z ∈ [0, c₁)`
as long as `β ^ s * c₁ < 1 / β` for every `s < r`. -/
private lemma betaTransform_iterate_mul_of_small {β c₁ : ℝ} (hβ : 1 < β)
    (r : ℕ) (hsmall : ∀ s < r, β ^ s * c₁ < 1 / β) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < c₁) :
    (betaTransform β)^[r] z = β ^ r * z := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun s hs ↦ hsmall s (Nat.lt_succ_of_lt hs))
    have hlt : β ^ r * c₁ < 1 / β := hsmall r (Nat.lt_succ_self r)
    have hpow_pos : 0 < β ^ r := pow_pos hβpos r
    have hmul_lt : β * (β ^ r * z) < 1 := by
      have h1 : β ^ r * z < β ^ r * c₁ := mul_lt_mul_of_pos_left hz1 hpow_pos
      have h2 : β * (β ^ r * c₁) < 1 := by
        have := (lt_div_iff₀ hβpos).mp hlt
        linarith
      nlinarith
    rw [Function.iterate_succ_apply', hprev,
      betaTransform_eq_mul_of_lt_one (by positivity) hmul_lt]
    ring

/-- Every open interval `(a, b) ⊆ [0, 1)` contains a half-open subinterval `[p₀, q₀) ⊂ (a, b)`
mapped affinely (with slope `β ^ N`) and bijectively onto `[0, 1)` by some iterate `T_β^[N]`
with `N ≥ 1`. -/
theorem exists_affine_full_subinterval {β a b : ℝ} (hβ : 1 < β)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ p₀ q₀ : ℝ,
      a < p₀ ∧ p₀ < q₀ ∧ q₀ < b ∧ q₀ - p₀ = (β ^ N)⁻¹ ∧
      ∀ x ∈ Ico p₀ q₀, (betaTransform β)^[N] x = β ^ N * (x - p₀) := by
  classical
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  -- Step 1: Shrink `(a, b)` strictly inside `(a, b)`.
  set a₁ : ℝ := a + (b - a) / 4
  set b₁ : ℝ := b - (b - a) / 4
  have ha_lt_a₁ : a < a₁ := by dsimp only [a₁]; linarith
  have ha₁_lt_b₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
  have hb₁_lt_b : b₁ < b := by dsimp only [b₁]; linarith
  have ha₁_nonneg : 0 ≤ a₁ := le_trans ha ha_lt_a₁.le
  have hb₁_le_one : b₁ ≤ 1 := le_trans hb₁_lt_b.le hb.le
  -- Step 2: Find the first iterate where `T_β^[k]` ceases to be affine on `(a₁, b₁)`.
  let IsAffineOn (k : ℕ) : Prop :=
    ∃ c : ℝ, (∀ x ∈ Ioo a₁ b₁, (betaTransform β)^[k] x = β ^ k * x - c) ∧
      0 ≤ β ^ k * a₁ - c ∧ β ^ k * b₁ - c ≤ 1
  have hAff0 : IsAffineOn 0 := ⟨0, by simp, by simpa using ha₁_nonneg, by simpa using hb₁_le_one⟩
  have hNotAll : ∃ k : ℕ, ¬ IsAffineOn k := by
    by_contra hall
    push Not at hall
    have hpow : Tendsto (fun k : ℕ ↦ β ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hβ
    have hgt := (tendsto_atTop.mp hpow ((b₁ - a₁)⁻¹ + 1)).exists
    rcases hgt with ⟨k, hk⟩
    rcases hall k with ⟨c, _, hc0, hc1⟩
    have hdiff_pos : 0 < b₁ - a₁ := sub_pos.mpr ha₁_lt_b₁
    have hprod_gt : 1 < β ^ k * (b₁ - a₁) := by
      have h1 : (b₁ - a₁)⁻¹ < β ^ k := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hdiff_pos
      rwa [inv_mul_cancel₀ hdiff_pos.ne'] at h2
    linarith
  set k₀ : ℕ := Nat.find hNotAll
  have hk₀_not : ¬ IsAffineOn k₀ := Nat.find_spec hNotAll
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hk₀_not (h0 ▸ hAff0)
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
  have hk_lt : k < k₀ := by omega
  have hk_aff : IsAffineOn k := not_not.mp (Nat.find_min hNotAll hk_lt)
  have hk_succ_not : ¬ IsAffineOn (k + 1) := by
    rw [← Nat.succ_eq_add_one, ← hk_eq]
    exact hk₀_not
  rcases hk_aff with ⟨c, hc_eq, hu0, hv1⟩
  set u : ℝ := β ^ k * a₁ - c
  set v : ℝ := β ^ k * b₁ - c
  have hpow_k_pos : 0 < β ^ k := pow_pos hβpos k
  have huv : u < v := by
    dsimp only [u, v]
    nlinarith
  -- Step 3: `(u, v)` contains a discontinuity point `m / β`.
  have hcut : (⌊β * u⌋ : ℝ) + 1 < β * v := by
    by_contra hle
    push Not at hle
    apply hk_succ_not
    refine ⟨β * c + (⌊β * u⌋ : ℝ), ?_, ?_, ?_⟩
    · intro x hx
      have hy : (betaTransform β)^[k] x = β ^ k * x - c := hc_eq x hx
      have hyu : u < β ^ k * x - c := by
        dsimp only [u]; nlinarith [hx.1]
      have hyv : β ^ k * x - c < v := by
        dsimp only [v]; nlinarith [hx.2]
      have hm1 : (⌊β * u⌋ : ℝ) ≤ β * (β ^ k * x - c) := by
        have := Int.floor_le (β * u)
        nlinarith
      have hm2 : β * (β ^ k * x - c) < (⌊β * u⌋ : ℝ) + 1 := by
        nlinarith
      rw [Function.iterate_succ_apply', hy, betaTransform_eq_of_mem_Ico hm1 hm2]
      ring
    · have := Int.floor_le (β * u)
      dsimp only [u] at this
      have : β ^ (k + 1) * a₁ - (β * c + (⌊β * u⌋ : ℝ)) = β * (β ^ k * a₁ - c) - ⌊β * u⌋ := by
        ring
      linarith
    · have : β ^ (k + 1) * b₁ - (β * c + (⌊β * u⌋ : ℝ)) = β * v - ⌊β * u⌋ := by
        dsimp only [v]; ring
      linarith
  -- Step 4: Pull back `[m / β, min v ((m + 1) / β))` to `[p₁, q₁) ⊂ (a₁, b₁)`.
  set m : ℤ := ⌊β * u⌋ + 1
  have hmu : β * u < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Int.lt_floor_add_one (β * u)
  have hmv : (m : ℝ) < β * v := by
    dsimp only [m]
    push_cast
    exact hcut
  set w : ℝ := min v (((m : ℝ) + 1) / β)
  have hm_lt_w : (m : ℝ) / β < w := by
    dsimp only [w]
    rw [lt_min_iff]
    refine ⟨(div_lt_iff₀ hβpos).mpr (by linarith), ?_⟩
    exact div_lt_div_of_pos_right (by linarith) hβpos
  have hw_le_v : w ≤ v := min_le_left _ _
  have hβw_le : β * w ≤ (m : ℝ) + 1 := by
    have hw2 : w ≤ ((m : ℝ) + 1) / β := min_le_right _ _
    exact (le_div_iff₀' hβpos).mp (by simpa [mul_comm] using hw2)
  set c₁ : ℝ := β * w - (m : ℝ)
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have := (div_lt_iff₀ hβpos).mp hm_lt_w
    linarith
  set p₁ : ℝ := ((m : ℝ) / β + c) / β ^ k
  set q₁ : ℝ := (w + c) / β ^ k
  have ha₁_lt_p₁ : a₁ < p₁ := by
    dsimp only [p₁]
    rw [lt_div_iff₀ hpow_k_pos]
    have : u < (m : ℝ) / β := (lt_div_iff₀ hβpos).mpr (by linarith)
    dsimp only [u] at this
    linarith
  have hp₁_lt_q₁ : p₁ < q₁ := by
    dsimp only [p₁, q₁]
    exact div_lt_div_of_pos_right (by linarith) hpow_k_pos
  have hq₁_le_b₁ : q₁ ≤ b₁ := by
    dsimp only [q₁]
    rw [div_le_iff₀ hpow_k_pos]
    dsimp only [v] at hw_le_v
    linarith
  have hdiff₁ : β ^ (k + 1) * (q₁ - p₁) = c₁ := by
    dsimp only [p₁, q₁, c₁]
    field_simp [hβpos.ne', hpow_k_pos.ne']
    ring
  have hstep1 : ∀ x ∈ Ico p₁ q₁,
      (betaTransform β)^[k + 1] x = β ^ (k + 1) * (x - p₁) := by
    intro x hx
    have hx_mem : x ∈ Ioo a₁ b₁ := ⟨lt_of_lt_of_le ha₁_lt_p₁ hx.1, lt_of_lt_of_le hx.2 hq₁_le_b₁⟩
    have hy : (betaTransform β)^[k] x = β ^ k * x - c := hc_eq x hx_mem
    have hge : (m : ℝ) ≤ β * (β ^ k * x - c) := by
      have hp : β ^ k * p₁ = (m : ℝ) / β + c := by
        dsimp only [p₁]; field_simp [hpow_k_pos.ne']
      have : (m : ℝ) / β ≤ β ^ k * x - c := by nlinarith [hx.1]
      have := (div_le_iff₀ hβpos).mp this
      linarith
    have hlt : β * (β ^ k * x - c) < (m : ℝ) + 1 := by
      have hq : β ^ k * q₁ = w + c := by
        dsimp only [q₁]; field_simp [hpow_k_pos.ne']
      have : β ^ k * x - c < w := by nlinarith [hx.2]
      nlinarith
    rw [Function.iterate_succ_apply', hy, betaTransform_eq_of_mem_Ico hge hlt]
    have hp : β ^ (k + 1) * p₁ = (m : ℝ) + β * c := by
      dsimp only [p₁]
      field_simp [hβpos.ne', hpow_k_pos.ne']
      ring
    have halg : β * (β ^ k * x - c) - (m : ℝ) = β ^ (k + 1) * x - ((m : ℝ) + β * c) := by
      rw [pow_succ]; ring
    linarith
  -- Step 5: Expand `[0, c₁)` by powers of `β` until it covers `[0, 1 / β)`.
  have hex_j : ∃ r : ℕ, 1 / β ≤ β ^ r * c₁ := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt hβ
    rcases (tendsto_atTop.mp hpow ((1 / β) / c₁)).exists with ⟨r, hr⟩
    exact ⟨r, (div_le_iff₀ hc₁_pos).mp hr⟩
  set j : ℕ := Nat.find hex_j
  have hj_ge : 1 / β ≤ β ^ j * c₁ := Nat.find_spec hex_j
  have hj_small : ∀ s < j, β ^ s * c₁ < 1 / β := fun s hs ↦
    not_le.mp (Nat.find_min hex_j hs)
  -- Step 6: Set `N = k + 2 + j`, `p₀ = p₁`, `q₀ = p₁ + (β ^ N)⁻¹`.
  set N : ℕ := k + 2 + j
  set p₀ : ℝ := p₁
  set q₀ : ℝ := p₁ + (β ^ N)⁻¹
  have hpow_N_pos : 0 < β ^ N := pow_pos hβpos N
  have hq₀_le_q₁ : q₀ ≤ q₁ := by
    dsimp only [q₀]
    have hlen : (β ^ N)⁻¹ ≤ q₁ - p₁ := by
      have h1 : (β ^ N)⁻¹ * β ^ (k + 1) = (β ^ j)⁻¹ * (1 / β) := by
        have hN : N = (k + 1) + j + 1 := by omega
        rw [hN, pow_succ, pow_add]
        field_simp [hβpos.ne']
      have h2 : (β ^ j)⁻¹ * (1 / β) ≤ c₁ := by
        have hpow_j_pos : 0 < β ^ j := pow_pos hβpos j
        rw [inv_mul_eq_div, div_le_iff₀ hpow_j_pos]
        linarith
      have h3 : (β ^ N)⁻¹ * β ^ (k + 1) ≤ β ^ (k + 1) * (q₁ - p₁) := by
        linarith [hdiff₁]
      have hpow_k1_pos : 0 < β ^ (k + 1) := pow_pos hβpos (k + 1)
      nlinarith
    linarith
  refine ⟨N, by omega, p₀, q₀, lt_trans ha_lt_a₁ ha₁_lt_p₁, ?_, ?_, by ring, ?_⟩
  · dsimp only [p₀, q₀]
    linarith [inv_pos.mpr hpow_N_pos]
  · exact lt_of_le_of_lt (le_trans hq₀_le_q₁ hq₁_le_b₁) hb₁_lt_b
  · intro x hx
    have hx₁ : x ∈ Ico p₁ q₁ := ⟨hx.1, lt_of_lt_of_le hx.2 hq₀_le_q₁⟩
    have hz_eq : (betaTransform β)^[k + 1] x = β ^ (k + 1) * (x - p₀) := hstep1 x hx₁
    have hz0 : 0 ≤ β ^ (k + 1) * (x - p₀) :=
      mul_nonneg (pow_nonneg hβpos.le _) (sub_nonneg.mpr hx.1)
    have hz1 : β ^ (k + 1) * (x - p₀) < c₁ := by
      have : x - p₀ < q₁ - p₁ := by linarith [hx₁.2]
      have hpow_k1_pos : 0 < β ^ (k + 1) := pow_pos hβpos (k + 1)
      nlinarith [hdiff₁]
    have hj_eq : (betaTransform β)^[k + 1 + j] x = β ^ (k + 1 + j) * (x - p₀) := by
      rw [add_comm (k + 1) j, Function.iterate_add_apply, hz_eq,
        betaTransform_iterate_mul_of_small hβ j hj_small hz0 hz1]
      rw [← mul_assoc, ← pow_add, add_comm j (k + 1)]
    have hN_eq : N = (k + 1 + j) + 1 := by omega
    have hlt1 : β * (β ^ (k + 1 + j) * (x - p₀)) < 1 := by
      have hmul : β * (β ^ (k + 1 + j) * (x - p₀)) = β ^ N * (x - p₀) := by
        rw [hN_eq, pow_succ]; ring
      rw [hmul]
      have hxdiff : x - p₀ < (β ^ N)⁻¹ := by dsimp only [q₀] at hx; linarith [hx.2]
      have := mul_lt_mul_of_pos_left hxdiff hpow_N_pos
      rwa [mul_inv_cancel₀ hpow_N_pos.ne'] at this
    have hnonneg_last : 0 ≤ β * (β ^ (k + 1 + j) * (x - p₀)) :=
      mul_nonneg hβpos.le (mul_nonneg (pow_nonneg hβpos.le _) (sub_nonneg.mpr hx.1))
    rw [hN_eq, Function.iterate_succ_apply', hj_eq,
      betaTransform_eq_mul_of_lt_one hnonneg_last hlt1]
    rw [pow_succ]
    ring

/-- Every nonempty open set in `SeedSpace = [0, 1)` contains a nontrivial open interval `(a, b)`
strictly inside `(0, 1)`. -/
private lemma exists_Ioo_subset_open_seedSpace {U : Set SeedSpace}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b < 1 ∧
      ∀ x : ℝ, x ∈ Ioo a b → ∃ hx : x ∈ seedSpace, (⟨x, hx⟩ : SeedSpace) ∈ U := by
  rcases hUne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hU x₀ hx₀ with ⟨ε, hε, hball⟩
  have hx₀_mem := mem_seedSpace.mp x₀.property
  set a : ℝ := x₀.val
  set b : ℝ := x₀.val + min ε (1 - x₀.val) / 2
  have hgap : 0 < min ε (1 - x₀.val) := lt_min hε (sub_pos.mpr hx₀_mem.2)
  refine ⟨a, b, hx₀_mem.1, by dsimp only [a, b]; linarith, ?_, ?_⟩
  · have hle : min ε (1 - x₀.val) ≤ 1 - x₀.val := min_le_right _ _
    dsimp only [b]; linarith
  · intro x hx
    have hmem : x ∈ seedSpace := by
      rw [mem_seedSpace]
      refine ⟨le_trans hx₀_mem.1 hx.1.le, ?_⟩
      have hle : min ε (1 - x₀.val) ≤ 1 - x₀.val := min_le_right _ _
      have hx2 : x < x₀.val + min ε (1 - x₀.val) / 2 := hx.2
      linarith
    refine ⟨hmem, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    have hle : min ε (1 - x₀.val) ≤ ε := min_le_left _ _
    have hx2 : x < x₀.val + min ε (1 - x₀.val) / 2 := hx.2
    linarith

/-- Topological exactness of `T_β` on `[0, 1)`: for any `β > 1` and any nonempty open set
`U ⊆ [0, 1)`, there exists `N ≥ 1` such that `T_β^[N] '' U = Set.univ`. -/
theorem topologically_exact_betaTransformOnX {β : ℝ} (hβ : 1 < β)
    {U : Set SeedSpace} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ N : ℕ, 1 ≤ N ∧ (betaTransformOnX β)^[N] '' U = Set.univ := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  rcases exists_Ioo_subset_open_seedSpace hU hUne with ⟨a, b, ha, hab, hb, hsub⟩
  rcases exists_affine_full_subinterval hβ ha hab hb with
    ⟨N, hN, p₀, q₀, hap₀, hp₀q₀, hq₀b, hlen, haff⟩
  refine ⟨N, hN, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  have hy_mem := mem_seedSpace.mp y.property
  set x : ℝ := p₀ + (β ^ N)⁻¹ * y.val
  have hpow_pos : 0 < β ^ N := pow_pos hβpos N
  have hx_mem : x ∈ Ico p₀ q₀ := by
    refine ⟨?_, ?_⟩
    · dsimp only [x]
      have : 0 ≤ (β ^ N)⁻¹ * y.val := mul_nonneg (inv_nonneg.mpr hpow_pos.le) hy_mem.1
      linarith
    · dsimp only [x]
      have : (β ^ N)⁻¹ * y.val < (β ^ N)⁻¹ * 1 :=
        mul_lt_mul_of_pos_left hy_mem.2 (inv_pos.mpr hpow_pos)
      linarith
  have hx_Ioo : x ∈ Ioo a b := ⟨lt_of_lt_of_le hap₀ hx_mem.1, lt_trans hx_mem.2 hq₀b⟩
  rcases hsub x hx_Ioo with ⟨hx_seed, hxU⟩
  refine ⟨⟨x, hx_seed⟩, hxU, ?_⟩
  apply Subtype.ext
  rw [betaTransformOnX_iterate_val, haff x hx_mem]
  dsimp only [x]
  field_simp [hpow_pos.ne']
  ring

/-- For every `β > 1`, the `β`-transformation on `[0, 1)` is chaotic in the sense of Devaney. -/
theorem isDevaneyChaotic_betaTransformOnX {β : ℝ} (hβ : 1 < β) :
    IsDevaneyChaotic (betaTransformOnX β) := by
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  refine ⟨?_, ?_, ?_⟩
  · -- Topological transitivity (from topological exactness)
    intro U V hU hUne _ hVne
    rcases topologically_exact_betaTransformOnX hβ hU hUne with ⟨N, _, hfull⟩
    refine ⟨N, ?_⟩
    rw [hfull, Set.univ_inter]
    exact hVne
  · -- Density of periodic points
    rw [dense_iff_inter_open]
    intro U hU hUne
    rcases exists_Ioo_subset_open_seedSpace hU hUne with ⟨a, b, ha, hab, hb, hsub⟩
    rcases exists_affine_full_subinterval hβ ha hab hb with
      ⟨N, hN, p₀, q₀, hap₀, hp₀q₀, hq₀b, hlen, haff⟩
    have hpow_gt : 1 < β ^ N := one_lt_pow₀ hβ (by omega)
    have hpow_pos : 0 < β ^ N := lt_trans zero_lt_one hpow_gt
    have hden_pos : 0 < β ^ N - 1 := sub_pos.mpr hpow_gt
    set x : ℝ := β ^ N / (β ^ N - 1) * p₀
    have hp₀_nonneg : 0 ≤ p₀ := le_trans ha hap₀.le
    have hx_ge : p₀ ≤ x := by
      dsimp only [x]
      have h1 : 1 ≤ β ^ N / (β ^ N - 1) := (one_le_div hden_pos).mpr (by linarith)
      nlinarith
    have hx_lt : x < q₀ := by
      have hq₀_lt_one : q₀ < 1 := lt_trans hq₀b hb
      have hp₀_lt : p₀ < 1 - (β ^ N)⁻¹ := by linarith
      have hnum : β ^ N * p₀ < β ^ N - 1 := by
        have := mul_lt_mul_of_pos_left hp₀_lt hpow_pos
        rw [mul_sub, mul_one, mul_inv_cancel₀ hpow_pos.ne'] at this
        exact this
      have hstep : x - p₀ < (β ^ N)⁻¹ := by
        have hdiff : x - p₀ = p₀ / (β ^ N - 1) := by
          dsimp only [x]; field_simp [hden_pos.ne']; ring
        rw [hdiff, div_lt_iff₀ hden_pos]
        have := mul_lt_mul_of_pos_left hnum (inv_pos.mpr hpow_pos)
        rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul] at this
        linarith
      linarith
    have hx_Ioo : x ∈ Ioo a b := ⟨lt_of_lt_of_le hap₀ hx_ge, lt_trans hx_lt hq₀b⟩
    rcases hsub x hx_Ioo with ⟨hx_seed, hxU⟩
    refine ⟨⟨x, hx_seed⟩, hxU, ?_⟩
    refine ⟨N, by omega, ?_⟩
    apply Subtype.ext
    rw [betaTransformOnX_iterate_val, haff x ⟨hx_ge, hx_lt⟩]
    dsimp only [x]
    field_simp [hden_pos.ne']
    ring
  · -- Sensitive dependence on initial conditions with constant `δ = 1 / (2 β)`
    refine ⟨1 / (2 * β), by positivity, fun x ε hε ↦ ?_⟩
    have hU : IsOpen (Metric.ball x ε) := Metric.isOpen_ball
    have hUne : (Metric.ball x ε).Nonempty := ⟨x, Metric.mem_ball_self hε⟩
    rcases topologically_exact_betaTransformOnX hβ hU hUne with ⟨N, _, hfull⟩
    set z : ℝ := ((betaTransformOnX β)^[N] x).val
    have hz_mem := mem_seedSpace.mp ((betaTransformOnX β)^[N] x).property
    have hz0 : 0 ≤ z := hz_mem.1
    have hz1 : z < 1 := hz_mem.2
    have hδ_lt_half : 1 / (2 * β) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    -- Pick a target point `w ∈ [0, 1)` at distance `≥ 1 / (2 β)` from `z`.
    obtain ⟨w, hw_dist⟩ : ∃ w : SeedSpace, 1 / (2 * β) ≤ |z - w.val| := by
      by_cases hhalf : 1 / 2 ≤ z
      · refine ⟨⟨0, mem_seedSpace.mpr ⟨le_rfl, zero_lt_one⟩⟩, ?_⟩
        simp only [sub_zero, abs_of_nonneg hz0]
        linarith
      · push Not at hhalf
        have hw_mem : z + 1 / (2 * β) ∈ seedSpace :=
          mem_seedSpace.mpr ⟨by positivity, by linarith⟩
        refine ⟨⟨z + 1 / (2 * β), hw_mem⟩, ?_⟩
        have hsub_eq : z - (z + 1 / (2 * β)) = -(1 / (2 * β)) := by ring
        rw [hsub_eq, abs_neg, abs_of_pos (by positivity)]
    have hw_mem_img : w ∈ (betaTransformOnX β)^[N] '' Metric.ball x ε := by
      rw [hfull]; trivial
    rcases hw_mem_img with ⟨y, hy_ball, hy_eq⟩
    refine ⟨y, ?_, N, ?_⟩
    · rw [dist_comm]
      exact Metric.mem_ball.mp hy_ball
    · rw [hy_eq, Subtype.dist_eq, Real.dist_eq]
      exact hw_dist

/-- **Theorem 2.2** (`main.tex:109-111`): For every `β ∈ ℬ`, the dynamical system `([0, 1), T_β)`
is chaotic in the sense of Devaney. -/
theorem theorem_2_2_devaney_chaotic {β : ℝ} (hβ : β ∈ betaParamSpace) :
    IsDevaneyChaotic (betaTransformOnX β) :=
  isDevaneyChaotic_betaTransformOnX (betaParamSpace_one_lt hβ)

end Papers.arxiv_2511_12325

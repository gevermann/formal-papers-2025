module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "On the convergence of computational methods for the online bin stretching problem",
   arXiv:2506.17271, https://arxiv.org/abs/2506.17271. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17271.Defs
public import Papers.arxiv_2506_17271.Simulation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Papers.arxiv_2506_17271.GameBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Computational Upper and Lower Bound Methods

This module formalizes the main convergence theorems and quantitative gap bounds from Section 2 of
Lhomme, Catusse, and Brauner (arXiv:2506.17271):

* `ubAlgStretchingFactor_simulated_le` — Equation (2): stretching factor bound for the simulated
  upper-bound-game strategy `A^g`,
* `ubValue_bounds` — Equation (3): two-sided quantitative bound relating `v*` and `u_g`,
* `optStretchingFactor_ge_of_ubValue` — Corollary 2.3: lower bound on `v*` derived from `u_g`,
* `ubValue_tendsto` — Theorem 2.1: convergence `lim_{g → ∞} u_g = v*`,
* `lbValue_bounds_of_ge` and `lbValue_bounds` — Theorem 2.4 inequality relating `ℓ_{g'}` and `v*`,
* `lbValue_tendsto` and `lbValue_ceilScaledGranularity_tendsto` — Theorem 2.4 convergence
  `lim_{g' → ∞} ℓ_{g'} = v*`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_17271

public section

noncomputable section

/-! ### Quantitative upper-bound-game inequalities (Equations (2), (3) and Corollary 2.3) -/

private lemma nat_cast_ubAlgScoreNat_le {m g : ℕ} {A : UBAlgorithm m} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ P : List (ℕ × Bool), ValidUBPlay m g P → (ubPlayScoreNat A P : ℝ) ≤ c) :
    (ubAlgScoreNat g A : ℝ) ≤ c := by
  have hnat : ubAlgScoreNat g A ≤ ⌊c⌋₊ :=
    (ubAlgScoreNat_le_iff A ⌊c⌋₊).mpr fun P hP => Nat.le_floor (h P hP)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hc)

/-- Equation (2): the stretching factor of the simulated upper-bound-game strategy `A^g`
constructed from an online algorithm `A` satisfies
`r(A^g) ≤ (r(A) * g' + m √g + 2) / g`. -/
theorem ubAlgStretchingFactor_simulated_le {m g : ℕ} (hm : 0 < m) (hg : 0 < g)
    (A : OnlineAlgorithm m) :
    ubAlgStretchingFactor g (simulatedUBAlg g (scaledLBOfOnline (scaledGranularity m g) A)) ≤
      (stretchingFactor A * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2) / g := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hg'pos : 0 < scaledGranularity m g := scaledGranularity_pos (m := m) hg
  set B := scaledLBOfOnline (scaledGranularity m g) A
  have hc_nonneg : 0 ≤ stretchingFactor A * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2 := by
    have hsf := stretchingFactor_nonneg A
    positivity
  have hscore :
      (ubAlgScoreNat g (simulatedUBAlg g B) : ℝ) ≤
        stretchingFactor A * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2 := by
    refine nat_cast_ubAlgScoreNat_le hc_nonneg fun P hP => ?_
    have h1 := ubPlayScoreNat_simulated_le hm hg B hP
    have hmem : ValidInput m
        ((simMemory g B P).map (fun x : ℕ => (x : ℝ) / scaledGranularity m g)) :=
      simMemory_validInput hm hg B hP
    have h2 := lbMakespanNat_scaledLBOfOnline_le hm hg'pos A hmem
    linarith
  rw [ubAlgStretchingFactor_def]
  exact div_le_div_of_nonneg_right hscore hgR.le

/-- Equation (3): two-sided quantitative bound relating the optimal stretching factor `v*` and the
upper-bound-game minimax value `u_g`:
`v* ≤ u_g ≤ (v* * g' + m √g + 2) / g`. -/
theorem ubValue_bounds {m g : ℕ} (hm : 0 < m) (hg : 0 < g) :
    optStretchingFactor m ≤ ubValue m g ∧
      ubValue m g ≤
        (optStretchingFactor m * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2) / g := by
  refine ⟨optStretchingFactor_le_ubValue hm hg, ?_⟩
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hg'pos : 0 < scaledGranularity m g := scaledGranularity_pos (m := m) hg
  have hlow :
      (ubValue m g * g - ((m : ℝ) * Real.sqrt g + 2)) / scaledGranularity m g ≤
        optStretchingFactor m := by
    rw [le_optStretchingFactor_iff hm]
    intro A
    have h1 : ubValue m g ≤
        (stretchingFactor A * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2) / g :=
      (ubValue_le_ubAlgStretchingFactor _).trans
        (ubAlgStretchingFactor_simulated_le hm hg A)
    have h2 : ubValue m g * g ≤
        stretchingFactor A * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2 :=
      (le_div_iff₀ hgR).mp h1
    rw [div_le_iff₀ hg'pos]
    linarith
  have hmul :
      ubValue m g * g - ((m : ℝ) * Real.sqrt g + 2) ≤
        optStretchingFactor m * scaledGranularity m g :=
    (div_le_iff₀ hg'pos).mp hlow
  rw [le_div_iff₀ hgR]
  linarith

/-- Corollary 2.3: from the minimax value `u_g` of the upper bound game at granularity `g`, one
obtains the explicit lower bound `v* ≥ (u_g - (m √g + 2) / g) * (g / g')`. -/
theorem optStretchingFactor_ge_of_ubValue {m g : ℕ} (hm : 0 < m) (hg : 0 < g) :
    (ubValue m g - ((m : ℝ) * Real.sqrt g + 2) / g) * ((g : ℝ) / scaledGranularity m g) ≤
      optStretchingFactor m := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hg'pos : 0 < scaledGranularity m g := scaledGranularity_pos (m := m) hg
  have hup := (ubValue_bounds hm hg).2
  have hmul :
      ubValue m g * g ≤
        optStretchingFactor m * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2 :=
    (le_div_iff₀ hgR).mp hup
  have hrewrite :
      (ubValue m g - ((m : ℝ) * Real.sqrt g + 2) / g) * ((g : ℝ) / scaledGranularity m g) =
        (ubValue m g * g - ((m : ℝ) * Real.sqrt g + 2)) / scaledGranularity m g := by
    field_simp [hgR.ne', hg'pos.ne']
  rw [hrewrite, div_le_iff₀ hg'pos]
  linarith

/-! ### Asymptotic limits of the scaling parameters -/

private lemma tendsto_inv_natCast_atTop :
    Filter.Tendsto (fun g : ℕ => (1 : ℝ) / (g : ℝ)) Filter.atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun g =>
    (one_div (g : ℝ)).symm

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun g : ℕ => Real.sqrt (g : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⌈max b 0 ^ 2⌉₊, fun n hn => ?_⟩
  have hle : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hsq : max b 0 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (le_max_right b 0)]
    exact Real.sqrt_le_sqrt hle
  exact (le_max_left b 0).trans hsq

private lemma tendsto_inv_sqrt_atTop :
    Filter.Tendsto (fun g : ℕ => (1 : ℝ) / Real.sqrt (g : ℝ)) Filter.atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop).congr fun g =>
    (one_div (Real.sqrt (g : ℝ))).symm

private lemma tendsto_sqrt_div_self :
    Filter.Tendsto (fun g : ℕ => Real.sqrt (g : ℝ) / (g : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_inv_sqrt_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with g hg
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hsq : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgR).ne'
  have hsq2 : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hgR.le
  field_simp [hgR.ne', hsq]
  linarith

private lemma tendsto_scaledBase_div (m : ℕ) :
    Filter.Tendsto (fun g : ℕ => scaledBase m g / (g : ℝ)) Filter.atTop (nhds 1) := by
  have hlim :
      Filter.Tendsto
        (fun g : ℕ => (1 : ℝ) + (m : ℝ) * ((1 : ℝ) / Real.sqrt (g : ℝ)) + (1 : ℝ) / (g : ℝ))
        Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h2 := (tendsto_const_nhds (x := (m : ℝ)) (f := Filter.atTop)).mul tendsto_inv_sqrt_atTop
    have h3 := tendsto_inv_natCast_atTop
    simpa using (h1.add h2).add h3
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with g hg
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  rw [scaledBase_def]
  field_simp [hgR.ne']

private lemma tendsto_scaledGranularity_div (m : ℕ) :
    Filter.Tendsto (fun g : ℕ => scaledGranularity m g / (g : ℝ)) Filter.atTop (nhds 1) := by
  have hsqrt_base :
      Filter.Tendsto (fun g : ℕ => Real.sqrt (scaledBase m g / (g : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (tendsto_scaledBase_div m)
    rw [Real.sqrt_one] at h
    exact h
  have hterm :
      Filter.Tendsto
        (fun g : ℕ => Real.sqrt (scaledBase m g / (g : ℝ)) * ((1 : ℝ) / Real.sqrt (g : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using hsqrt_base.mul tendsto_inv_sqrt_atTop
  have hlim :
      Filter.Tendsto
        (fun g : ℕ =>
          scaledBase m g / (g : ℝ) +
            Real.sqrt (scaledBase m g / (g : ℝ)) * ((1 : ℝ) / Real.sqrt (g : ℝ)))
        Filter.atTop (nhds 1) := by
    simpa using (tendsto_scaledBase_div m).add hterm
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with g hg
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hsq_pos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hgR
  rw [scaledGranularity_def, add_div, Real.sqrt_div (scaledBase_pos (m := m) hg).le]
  congr 1
  field_simp [hgR.ne', hsq_pos.ne']
  rw [Real.sq_sqrt hgR.le]

/-! ### Theorem 2.1: Convergence of the upper bound method -/

/-- Theorem 2.1: the sequence `(u_g)` of upper-bound-game minimax values converges to the optimal
online bin stretching factor `v*` as `g → +∞`. -/
theorem ubValue_tendsto {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun g : ℕ => ubValue m g) Filter.atTop (nhds (optStretchingFactor m)) := by
  let upper : ℕ → ℝ := fun g =>
    optStretchingFactor m * (scaledGranularity m g / (g : ℝ)) +
      (m : ℝ) * (Real.sqrt (g : ℝ) / (g : ℝ)) + 2 * ((1 : ℝ) / (g : ℝ))
  have hupper_lim : Filter.Tendsto upper Filter.atTop (nhds (optStretchingFactor m)) := by
    have h1 := tendsto_const_nhds (x := optStretchingFactor m) |>.mul
      (tendsto_scaledGranularity_div m)
    have h2 := tendsto_const_nhds (x := (m : ℝ)) |>.mul tendsto_sqrt_div_self
    have h3 := tendsto_const_nhds (x := (2 : ℝ)) |>.mul tendsto_inv_natCast_atTop
    simpa [upper] using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with g hg
    exact (ubValue_bounds hm hg).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with g hg
    have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    have hup := (ubValue_bounds hm hg).2
    have heq :
        (optStretchingFactor m * scaledGranularity m g + (m : ℝ) * Real.sqrt g + 2) / (g : ℝ) =
          upper g := by
      simp only [upper]
      field_simp [hgR.ne']
    exact heq ▸ hup

/-! ### Theorem 2.4: Lower bound inequality and convergence of the lower bound method -/

/-- General quantitative bridge between the lower bound game at integer granularity
`G ≥ g'(m, g)` and the optimal stretching factor `v*`:
`ℓ_G ≤ v* ≤ (ℓ_G + (m √g + 2) / G) * (G / g)`. -/
theorem lbValue_bounds_of_ge {m g G : ℕ} (hm : 0 < m) (hg : 0 < g)
    (hG : scaledGranularity m g ≤ (G : ℝ)) :
    lbValue m G ≤ optStretchingFactor m ∧
      optStretchingFactor m ≤
        (lbValue m G + ((m : ℝ) * Real.sqrt g + 2) / (G : ℝ)) * ((G : ℝ) / (g : ℝ)) := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hGR : (0 : ℝ) < G := (scaledGranularity_pos (m := m) hg).trans_le hG
  have hGpos : 0 < G := Nat.cast_pos.mp hGR
  refine ⟨lbValue_le_optStretchingFactor hm hGpos, ?_⟩
  rcases exists_optimal_lbAlgorithm hm G with ⟨B, hB⟩
  have hc_nonneg : 0 ≤ (lbValueNat m G : ℝ) + (m : ℝ) * Real.sqrt g + 2 := by positivity
  have hscore :
      (ubAlgScoreNat g (simulatedUBAlg g B) : ℝ) ≤
        (lbValueNat m G : ℝ) + (m : ℝ) * Real.sqrt g + 2 := by
    refine nat_cast_ubAlgScoreNat_le hc_nonneg fun P hP => ?_
    have h1 := ubPlayScoreNat_simulated_le hm hg B hP
    have hmem : ValidLBInput m G (simMemory g B P) := simMemory_validLBInput hm hg hG B hP
    have h2 : lbMakespanNat B (simMemory g B P) ≤ lbValueNat m G :=
      (lbMakespanNat_le_lbAlgMakespanNat B hmem).trans hB.le
    have h2R : (lbMakespanNat B (simMemory g B P) : ℝ) ≤ (lbValueNat m G : ℝ) :=
      Nat.cast_le.mpr h2
    linarith
  have hub_le :
      ubValue m g ≤ ((lbValueNat m G : ℝ) + (m : ℝ) * Real.sqrt g + 2) / (g : ℝ) := by
    refine (ubValue_le_ubAlgStretchingFactor (simulatedUBAlg g B)).trans ?_
    rw [ubAlgStretchingFactor_def]
    exact div_le_div_of_nonneg_right hscore hgR.le
  have hrhs :
      ((lbValueNat m G : ℝ) + (m : ℝ) * Real.sqrt g + 2) / (g : ℝ) =
        (lbValue m G + ((m : ℝ) * Real.sqrt g + 2) / (G : ℝ)) * ((G : ℝ) / (g : ℝ)) := by
    rw [lbValue_def]
    field_simp [hgR.ne', hGR.ne']
    ring
  exact (optStretchingFactor_le_ubValue hm hg).trans (hrhs ▸ hub_le)

/-- Theorem 2.4 (inequality): for `g' = ⌈g'(m, g)⌉`, the lower-bound-game minimax value `ℓ_{g'}`
satisfies `ℓ_{g'} ≤ v* ≤ (ℓ_{g'} + (m √g + 2) / g') * (g' / g)`. -/
theorem lbValue_bounds {m g : ℕ} (hm : 0 < m) (hg : 0 < g) :
    let g' := ceilScaledGranularity m g
    lbValue m g' ≤ optStretchingFactor m ∧
      optStretchingFactor m ≤
        (lbValue m g' + ((m : ℝ) * Real.sqrt g + 2) / (g' : ℝ)) * ((g' : ℝ) / (g : ℝ)) :=
  lbValue_bounds_of_ge hm hg (scaledGranularity_le_ceil m g)

/-- Theorem 2.4 (convergence): the sequence `(ℓ_G)` of lower-bound-game minimax values converges
to the optimal online bin stretching factor `v*` as `G → +∞`. -/
theorem lbValue_tendsto {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun G : ℕ => lbValue m G) Filter.atTop (nhds (optStretchingFactor m)) := by
  let lower : ℕ → ℝ := fun G =>
    optStretchingFactor m *
        (1 - (((m : ℝ) + 2) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ)))) -
      ((m : ℝ) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ)))
  have hlower_lim : Filter.Tendsto lower Filter.atTop (nhds (optStretchingFactor m)) := by
    have h1 := (tendsto_const_nhds (x := (m : ℝ) + 2) (f := Filter.atTop)).mul
      tendsto_sqrt_div_self
    have h2 := (tendsto_const_nhds (x := (2 : ℝ)) (f := Filter.atTop)).mul
      tendsto_inv_natCast_atTop
    have h3 := (tendsto_const_nhds (x := (m : ℝ)) (f := Filter.atTop)).mul tendsto_sqrt_div_self
    have hinner :
        Filter.Tendsto
          (fun G : ℕ =>
            1 - (((m : ℝ) + 2) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ))))
          Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop)).sub (h1.add h2)
    have hprod := (tendsto_const_nhds (x := optStretchingFactor m) (f := Filter.atTop)).mul hinner
    simpa [lower] using hprod.sub (h3.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop ((m + 4) ^ 2)] with G hG_ge
    have hGpos : 0 < G := by nlinarith
    have hGR : (0 : ℝ) < G := Nat.cast_pos.mpr hGpos
    have hsq_ge : ((m + 4 : ℕ) : ℝ) ≤ Real.sqrt (G : ℝ) := by
      have hsq_le : (((m + 4 : ℕ) : ℝ)) ^ 2 ≤ (G : ℝ) := by
        exact_mod_cast hG_ge
      rw [← Real.sqrt_sq (Nat.cast_nonneg (m + 4))]
      exact Real.sqrt_le_sqrt hsq_le
    have hsq_ge4 : (4 : ℝ) ≤ Real.sqrt (G : ℝ) := by
      have h4 : (4 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 m
      exact h4.trans hsq_ge
    let k : ℕ := ⌈((m : ℝ) + 2) * Real.sqrt (G : ℝ) + 1⌉₊
    let g : ℕ := G - k
    have hk_lt_real : (k : ℝ) < ((m : ℝ) + 2) * Real.sqrt (G : ℝ) + 2 := by
      have hlt := Nat.ceil_lt_add_one (a := ((m : ℝ) + 2) * Real.sqrt (G : ℝ) + 1) (by positivity)
      linarith
    have hk_lt_G_real : (k : ℝ) < (G : ℝ) := by
      have hsq2 : Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ) = (G : ℝ) := Real.mul_self_sqrt hGR.le
      have hcast : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
      rw [hcast] at hsq_ge
      nlinarith
    have hk_lt_G : k < G := Nat.cast_lt.mp hk_lt_G_real
    have hg_pos : 0 < g := Nat.sub_pos_of_lt hk_lt_G
    have hg_le_G : g ≤ G := Nat.sub_le G k
    have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have hg_cast : (g : ℝ) = (G : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt_G.le
    have hbase_le : scaledBase m g ≤ 4 * (G : ℝ) := by
      rw [scaledBase_eq hg_pos]
      have hsq_mono : Real.sqrt (g : ℝ) ≤ Real.sqrt (G : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hg_le_G)
      have hsq2 : Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ) = (G : ℝ) := Real.mul_self_sqrt hGR.le
      have hm_le_sq : (m : ℝ) ≤ Real.sqrt (G : ℝ) := by
        have hcast : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
        linarith
      have h1_le_G : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hGpos
      have hg_le_GR : (g : ℝ) ≤ (G : ℝ) := Nat.cast_le.mpr hg_le_G
      have hmsq_le_G : (m : ℝ) * Real.sqrt (g : ℝ) ≤ (G : ℝ) := by
        calc (m : ℝ) * Real.sqrt (g : ℝ)
            ≤ Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ) :=
              mul_le_mul hm_le_sq hsq_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (G : ℝ) := hsq2
      linarith
    have hsqrt_base_le : Real.sqrt (scaledBase m g) ≤ 2 * Real.sqrt (G : ℝ) := by
      calc Real.sqrt (scaledBase m g)
          ≤ Real.sqrt (4 * (G : ℝ)) := Real.sqrt_le_sqrt hbase_le
        _ = Real.sqrt (2 ^ 2 * (G : ℝ)) := by norm_num
        _ = 2 * Real.sqrt (G : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hgran_le_G : scaledGranularity m g ≤ (G : ℝ) := by
      rw [scaledGranularity_def]
      have hbase_eq := scaledBase_eq (m := m) hg_pos
      have hsq_mono : Real.sqrt (g : ℝ) ≤ Real.sqrt (G : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hg_le_G)
      have hm_sq_le : (m : ℝ) * Real.sqrt (g : ℝ) ≤ (m : ℝ) * Real.sqrt (G : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_mono (Nat.cast_nonneg m)
      have hk_ge : ((m : ℝ) + 2) * Real.sqrt (G : ℝ) + 1 ≤ (k : ℝ) := Nat.le_ceil _
      linarith
    have hup := (lbValue_bounds_of_ge hm hg_pos hgran_le_G).2
    have hlb_ge :
        optStretchingFactor m * ((g : ℝ) / (G : ℝ)) -
            ((m : ℝ) * Real.sqrt (g : ℝ) + 2) / (G : ℝ) ≤ lbValue m G := by
      have h1 :
          optStretchingFactor m * ((g : ℝ) / (G : ℝ)) ≤
            lbValue m G + ((m : ℝ) * Real.sqrt (g : ℝ) + 2) / (G : ℝ) := by
        have hpos : 0 < (g : ℝ) / (G : ℝ) := div_pos hgR hGR
        have hmul := mul_le_mul_of_nonneg_right hup hpos.le
        have hcancel :
            (lbValue m G + ((m : ℝ) * Real.sqrt (g : ℝ) + 2) / (G : ℝ)) *
                ((G : ℝ) / (g : ℝ)) * ((g : ℝ) / (G : ℝ)) =
              lbValue m G + ((m : ℝ) * Real.sqrt (g : ℝ) + 2) / (G : ℝ) := by
          field_simp [hgR.ne', hGR.ne']
        linarith
      linarith
    have hratio_ge :
        1 - (((m : ℝ) + 2) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ))) ≤
          (g : ℝ) / (G : ℝ) := by
      have hrewrite :
          1 - (((m : ℝ) + 2) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ))) =
            ((G : ℝ) - (((m : ℝ) + 2) * Real.sqrt (G : ℝ) + 2)) / (G : ℝ) := by
        field_simp [hGR.ne']
      rw [hrewrite, hg_cast]
      exact div_le_div_of_nonneg_right (by linarith) hGR.le
    have herr_le :
        ((m : ℝ) * Real.sqrt (g : ℝ) + 2) / (G : ℝ) ≤
          (m : ℝ) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ)) := by
      have hsq_mono : Real.sqrt (g : ℝ) ≤ Real.sqrt (G : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hg_le_G)
      have hmul_le : (m : ℝ) * Real.sqrt (g : ℝ) ≤ (m : ℝ) * Real.sqrt (G : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_mono (Nat.cast_nonneg m)
      have hrewrite :
          (m : ℝ) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ)) =
            ((m : ℝ) * Real.sqrt (G : ℝ) + 2) / (G : ℝ) := by
        field_simp [hGR.ne']
      rw [hrewrite]
      exact div_le_div_of_nonneg_right (by linarith) hGR.le
    have hv_nonneg : 0 ≤ optStretchingFactor m :=
      le_trans zero_le_one (one_le_optStretchingFactor hm)
    have hprod_le :
        optStretchingFactor m *
            (1 - (((m : ℝ) + 2) * (Real.sqrt (G : ℝ) / (G : ℝ)) + 2 * ((1 : ℝ) / (G : ℝ)))) ≤
          optStretchingFactor m * ((g : ℝ) / (G : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio_ge hv_nonneg
    dsimp only [lower]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with G hG
    exact lbValue_le_optStretchingFactor hm hG

/-- Theorem 2.4 (subsequence convergence): the sequence `(ℓ_{⌈g'(m, g)⌉})` converges to `v*`
as `g → +∞`. -/
theorem lbValue_ceilScaledGranularity_tendsto {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun g : ℕ => lbValue m (ceilScaledGranularity m g))
      Filter.atTop (nhds (optStretchingFactor m)) := by
  have hceil_atTop :
      Filter.Tendsto (fun g : ℕ => ceilScaledGranularity m g) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨max N 1, fun g hg => ?_⟩
    have hg_pos : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hg)
    have hleR : (g : ℝ) ≤ (ceilScaledGranularity m g : ℝ) :=
      (nat_le_scaledGranularity (m := m) hg_pos).trans (scaledGranularity_le_ceil m g)
    have hle : g ≤ ceilScaledGranularity m g := Nat.cast_le.mp hleR
    exact (le_max_left N 1).trans (hg.trans hle)
  exact (lbValue_tendsto hm).comp hceil_atTop

end

end

end Papers.arxiv_2506_17271

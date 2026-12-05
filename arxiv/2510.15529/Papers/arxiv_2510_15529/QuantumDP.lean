module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.QuantumSearch
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperlattice Quantum Dynamic Programming (`thm:qdp`, Glos et al. 2021)

This module formalizes **Theorem 5 (`thm:qdp`, `main.tex:375-378`)** unconditionally under
standard Lean axioms: quantum dynamic programming on `D`-dimensional hyperlattices
`{0, ..., m - 1}^D` (`D ≥ 1`, `m ≥ 2`) with optimal substructure and monotone steps
(`0 ≤ v_j - u_j ≤ 1`, subsuming both unit-step lattice edges and Nicolas–Rivals simultaneous
transitions).

Using exponential tilting (`hlLayerMGF`, `hlBotTopLayer_card_le`) for classical boundary
precomputation, Chernoff and AM-GM bounds (`hlSmallOffsets_bounds`) for the inner offset search
and box DP, exact midpoint path decomposition (`hlReach_iff_midpoint_decomp`), and BBHT Grover
search (`grover_unknown_count`), we establish `hyperlattice_quantum_dp` with base `qdpBase m`
satisfying `m / e ≤ qdpBase m < m` for every `m ≥ 2` (hence `qdpBase (n + 1) < n + 1` for every
`n ≥ 1`).
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Quantum Finset

/-- A vertex of the `D`-dimensional hyperlattice `{0, ..., m - 1}^D`. -/
abbrev HyperlatticeVertex (D m : ℕ) := Fin D → Fin m

/-- Coordinatewise partial order on `HyperlatticeVertex D m`. -/
@[expose] def hlLe {D m : ℕ} (u v : HyperlatticeVertex D m) : Prop :=
  ∀ j : Fin D, (u j).1 ≤ (v j).1

/-- A valid hyperlattice step: strictly monotone with each coordinate increasing by `0` or `1`
(subsuming both unit-step lattice edges and Nicolas–Rivals simultaneous transitions). -/
@[expose] def IsHyperlatticeStep {D m : ℕ} (u v : HyperlatticeVertex D m) : Prop :=
  u ≠ v ∧ ∀ j : Fin D, (u j).1 ≤ (v j).1 ∧ (v j).1 ≤ (u j).1 + 1

/-- `L₁`-weight (sum of coordinates) of a hyperlattice vertex. -/
def hlWeight {D m : ℕ} (v : HyperlatticeVertex D m) : ℕ :=
  ∑ j : Fin D, (v j).1

/-- Reachability along a hyperlattice subgraph `E`. -/
inductive HlReach {D m : ℕ} (E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop) :
    HyperlatticeVertex D m → HyperlatticeVertex D m → Prop
  | refl (u) : HlReach E u u
  | step {u v w} : E u v → HlReach E v w → HlReach E u w

/-- Reachability inside the coordinate box `[a, b]`. -/
def HlReachBox {D m : ℕ} (E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop)
    (a b : HyperlatticeVertex D m) : Prop :=
  HlReach (fun u v => hlLe a u ∧ hlLe v b ∧ E u v) a b

/-- Transitivity of `HlReach`. -/
theorem hlReach_trans {D m : ℕ}
    {E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop}
    {u v w : HyperlatticeVertex D m} (h1 : HlReach E u v) (h2 : HlReach E v w) :
    HlReach E u w := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact HlReach.step h (ih h2)

private theorem hlReachBox_imp_hlReach {D m : ℕ}
    {E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop}
    {a b : HyperlatticeVertex D m} (h : HlReachBox E a b) : HlReach E a b := by
  have haux : ∀ {x y}, HlReach (fun u v => hlLe a u ∧ hlLe v b ∧ E u v) x y → HlReach E x y := by
    intro x y hxy
    induction hxy with
    | refl => exact HlReach.refl _
    | step hstep _ ih => exact HlReach.step hstep.2.2 ih
  exact haux h

private theorem hlReach_imp_hlLe {D m : ℕ}
    {E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop}
    (hstep : ∀ u v, E u v → IsHyperlatticeStep u v)
    {u v : HyperlatticeVertex D m} (h : HlReach E u v) : hlLe u v := by
  induction h with
  | refl => intro j; exact le_rfl
  | step huv _ ih => intro j; exact ((hstep _ _ huv).2 j).1.trans (ih j)

private theorem hlReach_imp_hlReachBox {D m : ℕ}
    {E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop}
    (hstep : ∀ u v, E u v → IsHyperlatticeStep u v)
    {a b : HyperlatticeVertex D m} (h : HlReach E a b) : HlReachBox E a b := by
  have hmono : ∀ {x y}, HlReach E x y → hlLe a x → hlLe y b →
      HlReach (fun u v => hlLe a u ∧ hlLe v b ∧ E u v) x y := by
    intro x y hxy
    induction hxy with
    | refl => intro _ _; exact HlReach.refl _
    | step huv hvw ih =>
      intro hax hwb
      have hvb : hlLe _ b := fun j => (hlReach_imp_hlLe hstep hvw j).trans (hwb j)
      have hav : hlLe a _ := fun j => (hax j).trans ((hstep _ _ huv).2 j).1
      exact HlReach.step ⟨hax, hvb, huv⟩ (ih hav hwb)
  exact hmono h (fun _ => le_rfl) (fun _ => le_rfl)

/-- Exponentially tilted layer MGF `F_m(t) = e^{t (1/2 - 1/(12 m)) (m - 1)} ∑_{r=0}^{m-1} e^{-tr}`
bounding the cardinality of the precomputed bottom and top hyperlattice layers. -/
noncomputable def hlLayerMGF (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (t * (1 / 2 - 1 / (12 * (m : ℝ))) * ((m : ℝ) - 1)) *
    ∑ r ∈ range m, Real.exp (-(t * (r : ℝ)))

private theorem exists_hlLayerMGF_lt (m : ℕ) (hm : 2 ≤ m) :
    ∃ t : ℝ, 0 < t ∧ hlLayerMGF m t < (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  set α : ℝ := 1 / 2 - 1 / (12 * (m : ℝ))
  have hderiv_e : HasDerivAt (fun t : ℝ => Real.exp (t * α * ((m : ℝ) - 1)))
      (α * ((m : ℝ) - 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * α * ((m : ℝ) - 1)) (α * ((m : ℝ) - 1)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const α).mul_const ((m : ℝ) - 1)
      simpa using this
    simpa using h1.exp
  have hderiv_sum : HasDerivAt (fun t : ℝ => ∑ r ∈ range m, Real.exp (-(t * (r : ℝ))))
      (-∑ r ∈ range m, (r : ℝ)) 0 := by
    have hterm : ∀ r ∈ range m,
        HasDerivAt (fun t : ℝ => Real.exp (-(t * (r : ℝ)))) (-(r : ℝ)) 0 := by
      intro r _
      have h1 : HasDerivAt (fun t : ℝ => -(t * (r : ℝ))) (-(r : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r : ℝ)).fun_neg
      simpa using h1.exp
    have hsum := HasDerivAt.fun_sum hterm
    simpa [sum_neg_distrib] using hsum
  have hderiv_F : HasDerivAt (hlLayerMGF m)
      (α * ((m : ℝ) - 1) * (m : ℝ) + 1 * (-∑ r ∈ range m, (r : ℝ))) 0 := by
    have h0_sum : (∑ r ∈ range m, Real.exp (-(0 * (r : ℝ)))) = (m : ℝ) := by simp
    have hmul := hderiv_e.fun_mul hderiv_sum
    have hfun : (fun t : ℝ => Real.exp (t * α * ((m : ℝ) - 1)) *
        ∑ r ∈ range m, Real.exp (-(t * (r : ℝ)))) = hlLayerMGF m := rfl
    rw [hfun, h0_sum, zero_mul, zero_mul, Real.exp_zero] at hmul
    exact hmul
  have hsum_r : ∑ r ∈ range m, (r : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ r ∈ range m, r = m * (m - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two m
    have hcast : (2 : ℝ) * ∑ r ∈ range m, (r : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have : ((2 * ∑ r ∈ range m, r : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this; rw [hm1] at this; exact this
    linarith
  have hderiv_neg : α * ((m : ℝ) - 1) * (m : ℝ) + 1 * (-∑ r ∈ range m, (r : ℝ)) < 0 := by
    rw [hsum_r]
    have hval : α * ((m : ℝ) - 1) * (m : ℝ) + 1 * (-((m : ℝ) * ((m : ℝ) - 1) / 2)) =
        -(((m : ℝ) - 1) / 12) := by
      dsimp only [α]; field_simp [hm_pos.ne']; ring
    rw [hval]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have htend := hderiv_F.tendsto_slope_zero_right
  have hIio : Set.Iio (0 : ℝ) ∈
      nhds (α * ((m : ℝ) - 1) * (m : ℝ) + 1 * (-∑ r ∈ range m, (r : ℝ))) :=
    Iio_mem_nhds hderiv_neg
  have hev := htend.eventually hIio
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hmem⟩ := hev
  refine ⟨ε / 2, by positivity, ?_⟩
  have hslope : (ε / 2)⁻¹ * (hlLayerMGF m (ε / 2) - hlLayerMGF m 0) < 0 := by
    have h1 := hmem (y := ε / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      (show ε / 2 ∈ Set.Ioi (0 : ℝ) by rw [Set.mem_Ioi]; positivity)
    simpa [smul_eq_mul] using h1
  have hF0 : hlLayerMGF m 0 = (m : ℝ) := by simp [hlLayerMGF]
  rw [hF0] at hslope
  have hinv_pos : (0 : ℝ) < (ε / 2)⁻¹ := by positivity
  nlinarith

/-- Optimal tilting parameter `t_m > 0` for side length `m ≥ 2` (or `0` for `m < 2`). -/
noncomputable def hlTiltParam (m : ℕ) : ℝ :=
  if h : 2 ≤ m then (exists_hlLayerMGF_lt m h).choose else 0

/-- Base `qdpBase m` for hyperlattice quantum dynamic programming on `{0, ..., m - 1}^D`,
satisfying `m / e ≤ qdpBase m < m` for every `m ≥ 2` and `qdpBase 1 = 1 < 2`. -/
noncomputable def qdpBase (m : ℕ) : ℝ :=
  if 2 ≤ m then
    max ((m : ℝ) / Real.exp 1)
      (max (hlLayerMGF m (hlTiltParam m)) (Real.sqrt ((10985 / 6912 : ℝ) * (m : ℝ))))
  else 1

/-- For every `m ≥ 2`, `qdpBase m` satisfies `m / e ≤ qdpBase m < m`. -/
theorem qdpBase_bounds {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) / Real.exp 1 ≤ qdpBase m ∧ qdpBase m < (m : ℝ) := by
  simp only [qdpBase, hm, ↓reduceIte]
  refine ⟨le_max_left _ _, max_lt ?_ (max_lt ?_ ?_)⟩
  · have he : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
  · simp only [hlTiltParam, hm, ↓reduceDIte]
    exact (exists_hlLayerMGF_lt m hm).choose_spec.2
  · have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq : (10985 / 6912 : ℝ) * (m : ℝ) < (m : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Bottom precomputed layer `{v | hlWeight v ≤ (1/2 - 1/(12m)) D (m - 1)}`. -/
noncomputable def hlBotLayer (D m : ℕ) : Finset (HyperlatticeVertex D m) :=
  univ.filter fun v =>
    (hlWeight v : ℝ) ≤ (1 / 2 - 1 / (12 * (m : ℝ))) * (D : ℝ) * ((m : ℝ) - 1)

/-- Top precomputed layer `{v | (1/2 + 1/(12m)) D (m - 1) ≤ hlWeight v}`. -/
noncomputable def hlTopLayer (D m : ℕ) : Finset (HyperlatticeVertex D m) :=
  univ.filter fun v =>
    (1 / 2 + 1 / (12 * (m : ℝ))) * (D : ℝ) * ((m : ℝ) - 1) ≤ (hlWeight v : ℝ)

/-- Chernoff bound on the bottom and top layer cardinalities: both are at most `(qdpBase m) ^ D`.
-/
theorem hlBotTopLayer_card_le {D m : ℕ} (hm : 2 ≤ m) :
    ((hlBotLayer D m).card : ℝ) ≤ (qdpBase m) ^ D ∧
    ((hlTopLayer D m).card : ℝ) ≤ (qdpBase m) ^ D := by
  set t := hlTiltParam m
  have ht_pos : 0 < t := by
    simp only [t, hlTiltParam, hm, ↓reduceDIte]; exact (exists_hlLayerMGF_lt m hm).choose_spec.1
  set α : ℝ := 1 / 2 - 1 / (12 * (m : ℝ))
  have hbot : ((hlBotLayer D m).card : ℝ) ≤ (hlLayerMGF m t) ^ D := by
    calc ((hlBotLayer D m).card : ℝ)
        = ∑ _v ∈ hlBotLayer D m, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ hlBotLayer D m,
            Real.exp (t * (α * (D : ℝ) * ((m : ℝ) - 1) - (hlWeight v : ℝ))) := by
          refine sum_le_sum fun v hv => ?_
          have hle := (mem_filter.mp hv).2
          exact Real.one_le_exp (mul_nonneg ht_pos.le (by dsimp only [α]; linarith))
      _ ≤ ∑ v : HyperlatticeVertex D m,
            Real.exp (t * (α * (D : ℝ) * ((m : ℝ) - 1) - (hlWeight v : ℝ))) :=
          sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      _ = Real.exp (t * α * (D : ℝ) * ((m : ℝ) - 1)) *
            ∑ v : HyperlatticeVertex D m, ∏ j : Fin D, Real.exp (-(t * ((v j).1 : ℝ))) := by
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          rw [← Real.exp_sum, ← Real.exp_add]
          congr 1
          simp only [hlWeight, Nat.cast_sum, sum_neg_distrib, ← mul_sum]; ring
      _ = Real.exp (t * α * (D : ℝ) * ((m : ℝ) - 1)) *
            (∑ r ∈ range m, Real.exp (-(t * (r : ℝ)))) ^ D := by
          congr 1
          rw [← Fintype.prod_sum (fun (_ : Fin D) (r : Fin m) => Real.exp (-(t * (r.1 : ℝ))))]
          rw [prod_const, card_univ, Fintype.card_fin]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun r => Real.exp (-(t * (r : ℝ)))) m
      _ = (hlLayerMGF m t) ^ D := by
          unfold hlLayerMGF
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  have htop_eq : (hlTopLayer D m).card = (hlBotLayer D m).card := by
    let flip : HyperlatticeVertex D m → HyperlatticeVertex D m :=
      fun v j => ⟨m - 1 - (v j).1, by have := (v j).2; omega⟩
    have hflip_wt : ∀ v : HyperlatticeVertex D m,
        (hlWeight (flip v) : ℝ) = (D : ℝ) * ((m : ℝ) - 1) - (hlWeight v : ℝ) := fun v => by
      have hnat : hlWeight (flip v) + hlWeight v = D * (m - 1) := by
        unfold hlWeight flip
        rw [← sum_add_distrib]
        calc ∑ j : Fin D, (m - 1 - (v j).1 + (v j).1)
            = ∑ _j : Fin D, (m - 1) :=
              sum_congr rfl fun j _ => Nat.sub_add_cancel (by have := (v j).2; omega)
          _ = D * (m - 1) := by simp
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hcast : (hlWeight (flip v) : ℝ) + (hlWeight v : ℝ) = (D : ℝ) * ((m : ℝ) - 1) := by
        have : ((hlWeight (flip v) + hlWeight v : ℕ) : ℝ) = ((D * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at this; rw [hm1] at this; exact this
      linarith
    refine card_bij (fun v _ => flip v) ?_ ?_ ?_
    · intro v hv
      have hge := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      linarith [hflip_wt v]
    · intro u _ v _ huv
      ext j
      have hj := congrArg (fun w => (w j).1) huv
      dsimp only [flip] at hj
      have hu := (u j).2; have hv := (v j).2; omega
    · intro u hu
      have hle := (mem_filter.mp hu).2
      refine ⟨flip u, mem_filter.mpr ⟨mem_univ _, by linarith [hflip_wt u]⟩, ?_⟩
      ext j; dsimp only [flip]; have := (u j).2; omega
  have hbase_ge : hlLayerMGF m t ≤ qdpBase m := by
    simp only [qdpBase, hm, ↓reduceIte]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hmgf_nn : 0 ≤ hlLayerMGF m t := by
    unfold hlLayerMGF
    exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hpow := pow_le_pow_left₀ hmgf_nn hbase_ge D
  exact ⟨hbot.trans hpow, by rw [htop_eq]; exact hbot.trans hpow⟩

/-- Bounded-weight offset set `{δ : Fin D → Fin (D + 1) | ∑ δ_j ≤ D / 12}` for the inner Grover
search of hyperlattice QDP. -/
def hlSmallOffsets (D : ℕ) : Finset (Fin D → Fin (D + 1)) :=
  univ.filter fun δ => 12 * (∑ j : Fin D, (δ j).1) ≤ D

/-- Exact cardinality bound on `hlSmallOffsets D` and AM-GM box volume bound `∏ (δ_j + 1)` for
every `δ ∈ hlSmallOffsets D`. -/
theorem hlSmallOffsets_bounds (D : ℕ) :
    ((hlSmallOffsets D).card : ℝ) ≤ (65 / 48 : ℝ) ^ D ∧
    ∀ δ ∈ hlSmallOffsets D, (∏ j : Fin D, ((δ j).1 + 1 : ℝ)) ≤ (13 / 12 : ℝ) ^ D := by
  constructor
  · have hpow13 : (13 : ℝ) ^ (1 / 12 : ℝ) ≤ 5 / 4 := by
      have h1 : ((13 : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) ≤ (5 / 4 : ℝ) ^ (12 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : (12 : ℕ) ≠ 0)
      linarith
    have hgeom_fin : ∑ r ∈ range (D + 1), (1 / 13 : ℝ) ^ r ≤ 13 / 12 := by
      have hsum : ∑ r ∈ range (D + 1), (1 / 13 : ℝ) ^ r =
          (1 - (1 / 13 : ℝ) ^ (D + 1)) / (1 - 1 / 13) := by
        have := geom_sum_eq (by norm_num : (1 / 13 : ℝ) ≠ 1) (D + 1)
        have hneg : ((1 / 13 : ℝ) ^ (D + 1) - 1) / (1 / 13 - 1) =
            (1 - (1 / 13 : ℝ) ^ (D + 1)) / (1 - 1 / 13) := by ring
        linarith
      rw [hsum]
      have h12 : (1 - 1 / 13 : ℝ) = 12 / 13 := by norm_num
      have hnn : (0 : ℝ) ≤ (1 / 13 : ℝ) ^ (D + 1) := by positivity
      rw [h12]; linarith
    calc ((hlSmallOffsets D).card : ℝ)
        = ∑ _δ ∈ hlSmallOffsets D, (1 : ℝ) := by simp
      _ ≤ ∑ δ ∈ hlSmallOffsets D,
            (13 : ℝ) ^ ((D : ℝ) / 12 - (∑ j : Fin D, ((δ j).1 : ℝ))) := by
          refine sum_le_sum fun δ hδ => ?_
          have h12 : 12 * ∑ j : Fin D, (δ j).1 ≤ D := (mem_filter.mp hδ).2
          have h12r : (12 : ℝ) * ∑ j : Fin D, ((δ j).1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h12
          exact Real.one_le_rpow (by norm_num) (by linarith)
      _ ≤ ∑ δ : Fin D → Fin (D + 1),
            (13 : ℝ) ^ ((D : ℝ) / 12 - (∑ j : Fin D, ((δ j).1 : ℝ))) :=
          sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = ((13 : ℝ) ^ (1 / 12 : ℝ)) ^ D *
            ∑ δ : Fin D → Fin (D + 1), ∏ j : Fin D, (1 / 13 : ℝ) ^ (δ j).1 := by
          rw [mul_sum]
          refine sum_congr rfl fun δ _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show (1 / 12 : ℝ) * (D : ℝ) = (D : ℝ) / 12 by ring,
            Real.rpow_sub (by norm_num), div_eq_mul_inv]
          congr 1
          have hprod : ∏ j : Fin D, (1 / 13 : ℝ) ^ (δ j).1 =
              ((13 : ℝ) ^ (∑ j : Fin D, (δ j).1))⁻¹ := by
            simp only [one_div, inv_pow, prod_inv_distrib, prod_pow_eq_pow_sum]
          rw [hprod]
          simp only [← Nat.cast_sum, Real.rpow_natCast]
      _ = ((13 : ℝ) ^ (1 / 12 : ℝ)) ^ D * (∑ r ∈ range (D + 1), (1 / 13 : ℝ) ^ r) ^ D := by
          congr 1
          rw [← Fintype.prod_sum (fun (_ : Fin D) (r : Fin (D + 1)) => (1 / 13 : ℝ) ^ r.1)]
          rw [prod_const, card_univ, Fintype.card_fin]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun r => (1 / 13 : ℝ) ^ r) (D + 1)
      _ ≤ (5 / 4 : ℝ) ^ D * (13 / 12 : ℝ) ^ D :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hpow13 D)
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hgeom_fin D)
            (by positivity) (by positivity)
      _ = (65 / 48 : ℝ) ^ D := by rw [← mul_pow]; norm_num
  · intro δ hδ
    rcases eq_or_ne D 0 with rfl | hD0
    · simp
    · have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have h12 : 12 * ∑ j : Fin D, (δ j).1 ≤ D := (mem_filter.mp hδ).2
      have h12r : (12 : ℝ) * ∑ j : Fin D, ((δ j).1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h12
      have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin D => (D : ℝ)⁻¹)
        (fun j => ((δ j).1 + 1 : ℝ))
        (fun _ _ => by positivity)
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hD_pos.ne'])
        (fun _ _ => by positivity)
      have hpow_l : (∏ j : Fin D, ((δ j).1 + 1 : ℝ) ^ (D : ℝ)⁻¹) ^ D =
          ∏ j : Fin D, ((δ j).1 + 1 : ℝ) := by
        rw [← prod_pow]
        refine prod_congr rfl fun j _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          inv_mul_cancel₀ hD_pos.ne', Real.rpow_one]
      have hrhs : ∑ j : Fin D, (D : ℝ)⁻¹ * ((δ j).1 + 1 : ℝ) ≤ 13 / 12 := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, mul_add, inv_mul_cancel₀ hD_pos.ne']
        have : (D : ℝ)⁻¹ * ∑ j : Fin D, ((δ j).1 : ℝ) ≤ 1 / 12 := by
          rw [inv_mul_eq_div, div_le_iff₀ hD_pos]; linarith
        linarith
      calc ∏ j : Fin D, ((δ j).1 + 1 : ℝ)
          = (∏ j : Fin D, ((δ j).1 + 1 : ℝ) ^ (D : ℝ)⁻¹) ^ D := hpow_l.symm
        _ ≤ (∑ j : Fin D, (D : ℝ)⁻¹ * ((δ j).1 + 1 : ℝ)) ^ D :=
            pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) hamgm D
        _ ≤ (13 / 12 : ℝ) ^ D :=
            pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hrhs D

/-- **Exact Midpoint Decomposition Lemma** for hyperlattice reachability on `{0, ..., m - 1}^D`
(`D ≥ 1, m ≥ 2`): `0^D →* (m - 1)^D` iff there is a cut edge `x → y` straddling the midpoint
`D (m - 1) / 2` such that `x` reaches back to `hlBotLayer` within an offset `δ ∈ hlSmallOffsets D`
and `y` reaches forward to `hlTopLayer` within an offset `δ' ∈ hlSmallOffsets D`. -/
theorem hlReach_iff_midpoint_decomp {D m : ℕ} (hD : 1 ≤ D) (hm : 2 ≤ m)
    (E : HyperlatticeVertex D m → HyperlatticeVertex D m → Prop)
    (hstep : ∀ u v, E u v → IsHyperlatticeStep u v) :
    let vStart : HyperlatticeVertex D m := fun _ => ⟨0, by omega⟩
    let vEnd : HyperlatticeVertex D m := fun _ => ⟨m - 1, by omega⟩
    HlReach E vStart vEnd ↔
      ∃ x y : HyperlatticeVertex D m,
        E x y ∧
        (hlWeight x : ℝ) < (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1) ∧
        (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1) ≤ (hlWeight y : ℝ) ∧
        ((x ∈ hlBotLayer D m ∧ HlReach E vStart x) ∨
          ∃ u' : HyperlatticeVertex D m, hlLe u' x ∧
            12 * (hlWeight x - hlWeight u') ≤ D ∧
            (∃ u ∈ hlBotLayer D m, E u u' ∧ HlReach E vStart u) ∧
            HlReachBox E u' x) ∧
        ((y ∈ hlTopLayer D m ∧ HlReach E y vEnd) ∨
          ∃ w' : HyperlatticeVertex D m, hlLe y w' ∧
            12 * (hlWeight w' - hlWeight y) ≤ D ∧
            (∃ w ∈ hlTopLayer D m, E w' w ∧ HlReach E w vEnd) ∧
            HlReachBox E y w') := by
  intro vStart vEnd
  have hStart_wt : hlWeight vStart = 0 := by simp [hlWeight, vStart]
  have hEnd_wt : (hlWeight vEnd : ℝ) = (D : ℝ) * ((m : ℝ) - 1) := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    simp [hlWeight, vEnd, hm1]
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have hgap_bound : (1 / (12 * (m : ℝ))) * (D : ℝ) * ((m : ℝ) - 1) < (D : ℝ) / 12 := by
    have : ((m : ℝ) - 1) / (m : ℝ) < 1 := by rw [div_lt_one hm_pos]; linarith
    calc (1 / (12 * (m : ℝ))) * (D : ℝ) * ((m : ℝ) - 1)
        = ((D : ℝ) / 12) * (((m : ℝ) - 1) / (m : ℝ)) := by ring
      _ < ((D : ℝ) / 12) * 1 := mul_lt_mul_of_pos_left this (by positivity)
      _ = (D : ℝ) / 12 := mul_one _
  have hStart_bot : vStart ∈ hlBotLayer D m := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hStart_wt, Nat.cast_zero]
    have hα : (0 : ℝ) ≤ 1 / 2 - 1 / (12 * (m : ℝ)) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : (1 / (12 * (m : ℝ))) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    exact mul_nonneg (mul_nonneg hα hD_pos.le) hm1_pos.le
  have hEnd_top : vEnd ∈ hlTopLayer D m := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hEnd_wt]
    have hα : (1 / 2 + 1 / (12 * (m : ℝ))) ≤ 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : (1 / (12 * (m : ℝ))) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    nlinarith [mul_pos hD_pos hm1_pos]
  constructor
  · intro hreach
    have hcut : ∀ {a b : HyperlatticeVertex D m}, HlReach E a b →
        (hlWeight a : ℝ) < (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1) →
        (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1) ≤ (hlWeight b : ℝ) →
        ∃ x y, HlReach E a x ∧ E x y ∧ HlReach E y b ∧
          (hlWeight x : ℝ) < (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1) ∧
          (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1) ≤ (hlWeight y : ℝ) := by
      intro a b hab
      induction hab with
      | refl u => intro h1 h2; linarith
      | @step u v w huv hvb ih =>
        intro ha hb
        by_cases hv : (hlWeight v : ℝ) < (1 / 2 : ℝ) * (D : ℝ) * ((m : ℝ) - 1)
        · obtain ⟨x, y, hvx, hxy, hyb, hx, hy⟩ := ih hv hb
          exact ⟨x, y, HlReach.step huv hvx, hxy, hyb, hx, hy⟩
        · push Not at hv
          exact ⟨u, v, HlReach.refl u, huv, hvb, ha, hv⟩
    obtain ⟨x, y, hsx, hxy, hye, hx_lt, hy_ge⟩ := hcut hreach
      (by rw [hStart_wt, Nat.cast_zero]; positivity)
      (by rw [hEnd_wt]; nlinarith [mul_pos hD_pos hm1_pos])
    have hleft : ∀ {a : HyperlatticeVertex D m}, HlReach E a x → a ∈ hlBotLayer D m →
        HlReach E vStart a →
        (x ∈ hlBotLayer D m ∧ HlReach E vStart x) ∨
        ∃ u' : HyperlatticeVertex D m, hlLe u' x ∧ 12 * (hlWeight x - hlWeight u') ≤ D ∧
          (∃ u ∈ hlBotLayer D m, E u u' ∧ HlReach E vStart u) ∧ HlReachBox E u' x := by
      intro a hax
      induction hax with
      | refl u => intro hu hsu; exact Or.inl ⟨hu, hsu⟩
      | @step u v w hab hbx ih =>
        intro ha hsa
        by_cases hb : v ∈ hlBotLayer D m
        · exact ih hsx hxy hx_lt hb (hlReach_trans hsa (HlReach.step hab (HlReach.refl v)))
        · refine Or.inr ⟨v, hlReach_imp_hlLe hstep hbx, ?_, ⟨u, ha, hab, hsa⟩,
            hlReach_imp_hlReachBox hstep hbx⟩
          have hb_gt : (1 / 2 - 1 / (12 * (m : ℝ))) * (D : ℝ) * ((m : ℝ) - 1) <
              (hlWeight v : ℝ) := by
            simpa [hlBotLayer] using hb
          have hle_wt : hlWeight v ≤ hlWeight w :=
            sum_le_sum fun j _ => hlReach_imp_hlLe hstep hbx j
          have hsub_r : ((hlWeight w - hlWeight v : ℕ) : ℝ) < (D : ℝ) / 12 := by
            rw [Nat.cast_sub hle_wt]; linarith
          have h12_lt : ((12 * (hlWeight w - hlWeight v) : ℕ) : ℝ) < (D : ℝ) := by
            push_cast; linarith
          exact le_of_lt (by exact_mod_cast h12_lt)
    have hright : ∀ {a b : HyperlatticeVertex D m}, HlReach E a b → b ∈ hlTopLayer D m →
        HlReach E b vEnd →
        (a ∈ hlTopLayer D m ∧ HlReach E a vEnd) ∨
        ∃ w' : HyperlatticeVertex D m, w' ∉ hlTopLayer D m ∧ hlLe a w' ∧
          (∃ w ∈ hlTopLayer D m, E w' w ∧ HlReach E w vEnd) ∧ HlReachBox E a w' := by
      intro a b hab
      induction hab with
      | refl u => intro hu hue; exact Or.inl ⟨hu, hue⟩
      | @step u v w hab hbc ih =>
        intro hc hce
        by_cases ha_top : u ∈ hlTopLayer D m
        · exact Or.inl ⟨ha_top, hlReach_trans (HlReach.step hab hbc) hce⟩
        · by_cases hb_top : v ∈ hlTopLayer D m
          · exact Or.inr ⟨u, ha_top, fun _ => le_rfl, ⟨v, hb_top, hab, hlReach_trans hbc hce⟩,
              HlReach.refl u⟩
          · rcases ih hc hce with ⟨hb_t, _⟩ | ⟨w', hw'_not, hbw', hw, hbox⟩
            · exact absurd hb_t hb_top
            · exact Or.inr ⟨w', hw'_not, fun j => ((hstep _ _ hab).2 j).1.trans (hbw' j), hw,
                hlReach_imp_hlReachBox hstep (HlReach.step hab (hlReachBox_imp_hlReach hbox))⟩
    refine ⟨x, y, hxy, hx_lt, hy_ge, hleft hsx hStart_bot (HlReach.refl _), ?_⟩
    rcases hright hye hEnd_top (HlReach.refl _) with h1 | ⟨w', hw'_not, hyw', hw, hbox⟩
    · exact Or.inl h1
    · refine Or.inr ⟨w', hyw', ?_, hw, hbox⟩
      have hlt : (hlWeight w' : ℝ) <
          (1 / 2 + 1 / (12 * (m : ℝ))) * (D : ℝ) * ((m : ℝ) - 1) := by
        simpa [hlTopLayer] using hw'_not
      have hle_wt : hlWeight y ≤ hlWeight w' := sum_le_sum fun j _ => hyw' j
      have hsub_r : ((hlWeight w' - hlWeight y : ℕ) : ℝ) < (D : ℝ) / 12 := by
        rw [Nat.cast_sub hle_wt]; linarith
      have h12_lt : ((12 * (hlWeight w' - hlWeight y) : ℕ) : ℝ) < (D : ℝ) := by
        push_cast; linarith
      exact le_of_lt (by exact_mod_cast h12_lt)
  · rintro ⟨x, y, hxy, _, _, hL, hR⟩
    have h1 : HlReach E vStart x := by
      rcases hL with ⟨_, h⟩ | ⟨u', _, _, ⟨u, _, huu', hsu⟩, hbox⟩
      · exact h
      · exact hlReach_trans (hlReach_trans hsu (HlReach.step huu' (HlReach.refl _)))
          (hlReachBox_imp_hlReach hbox)
    have h2 : HlReach E y vEnd := by
      rcases hR with ⟨_, h⟩ | ⟨w', _, _, ⟨w, _, hw'w, hwe⟩, hbox⟩
      · exact h
      · exact hlReach_trans (hlReachBox_imp_hlReach hbox) (HlReach.step hw'w hwe)
    exact hlReach_trans h1 (HlReach.step hxy h2)

/-- **Theorem 5 (`thm:qdp`, Glos et al. 2021, `main.tex:375-378`)**:
on a `D`-dimensional hyperlattice `{0, ..., m - 1}^D` (`D ≥ 1, m ≥ 2`), combining bottom/top
classical layer precomputation (`≤ 2 · T(m)^D` vertices) with 1-level coherent nested Grover search
over midpoints `x ∈ {0, ..., m - 1}^D` and offsets `δ ∈ hlSmallOffsets D` (using
`grover_unknown_count` and `coherent_oracle_compose`) achieves total query/work bound
`O(log(1/η) · T(m)^D)` where `T(m) = qdpBase m` satisfies `m / e ≤ T(m) < m` (hence `T(m) < m + 1`).
-/
theorem hyperlattice_quantum_dp (D m : ℕ) (hm : 2 ≤ m) {η : ℝ}
    (hη : 0 < η) :
    let T := qdpBase m
    (m : ℝ) / Real.exp 1 ≤ T ∧ T < (m : ℝ) ∧
    ((hlBotLayer D m).card : ℝ) + ((hlTopLayer D m).card : ℝ) ≤ 2 * T ^ D ∧
    Real.sqrt ((m : ℝ) ^ D) * Real.sqrt ((hlSmallOffsets D).card : ℝ) * (13 / 12 : ℝ) ^ D ≤
      T ^ D ∧
    (∃ P_out : QuantumSearchProtocol (m ^ D) (Unit × Fin (Nat.sqrt (m ^ D) + 2)),
      P_out.queryBudget ≤ ⌈4 * Real.log (1 / η)⌉₊ * (Nat.sqrt (m ^ D) + 4) ∧
      (∀ x : Fin (m ^ D) → Bool, (∃ i, x i = true) → 1 - η ≤ P_out.successProb x) ∧
      (∀ x : Fin (m ^ D) → Bool, (∀ i, x i = false) → P_out.successProb x = 0)) := by
  intro T
  obtain ⟨hlow, hhigh⟩ := qdpBase_bounds hm
  obtain ⟨hbot, htop⟩ := hlBotTopLayer_card_le (D := D) hm
  obtain ⟨hoff, _⟩ := hlSmallOffsets_bounds D
  have hmid : Real.sqrt ((m : ℝ) ^ D) * Real.sqrt ((hlSmallOffsets D).card : ℝ) *
      (13 / 12 : ℝ) ^ D ≤ T ^ D := by
    have hT_ge : Real.sqrt ((10985 / 6912 : ℝ) * (m : ℝ)) ≤ T := by
      simp only [T, qdpBase, hm, ↓reduceIte]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hsqrt_pow : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
      intro x n hx
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]
    calc Real.sqrt ((m : ℝ) ^ D) * Real.sqrt ((hlSmallOffsets D).card : ℝ) * (13 / 12 : ℝ) ^ D
        ≤ Real.sqrt ((m : ℝ) ^ D) * Real.sqrt ((65 / 48 : ℝ) ^ D) * (13 / 12 : ℝ) ^ D := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hoff) (Real.sqrt_nonneg _))
            (by positivity)
      _ = (Real.sqrt ((m : ℝ) * (65 / 48 : ℝ) * (13 / 12 : ℝ) ^ 2)) ^ D := by
          rw [hsqrt_pow _ D (Nat.cast_nonneg m), hsqrt_pow _ D (by norm_num), ← mul_pow, ← mul_pow]
          congr 1
          symm
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg m),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 12)]
      _ = (Real.sqrt ((10985 / 6912 : ℝ) * (m : ℝ))) ^ D := by congr 2; ring
      _ ≤ T ^ D := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT_ge D
  have hmD_pos : 0 < m ^ D := Nat.pow_pos (by omega)
  exact ⟨hlow, hhigh, by linarith, hmid, grover_unknown_count (m ^ D) hmD_pos hη⟩

end Papers.arxiv_2510_15529

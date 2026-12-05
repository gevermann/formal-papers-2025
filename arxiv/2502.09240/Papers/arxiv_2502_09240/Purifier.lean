module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacey Jeffery, "Composing Quantum
   Algorithms", arXiv:2502.09240, https://arxiv.org/abs/2502.09240, DOI:
   https://doi.org/10.1145/3710795.3710801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09240.ElectricalNetworks

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Quantum Walk Purifier on the Line Graph (Section 4)

This module formalizes the biased-coin toy problem, the classical line walk, and the simple
quantum-walk purifier analysis from Section 4 of Stacey Jeffery, *"Composing Quantum Algorithms"*
(`arXiv:2502.09240`):

- **Biased quantum coin state** (`main.tex:416`): `√p₀ e₀ + √(1 - p₀) e₁` (unit norm) and
  disjointness of the rejecting (`p₀ ≥ 1 - ε`) and accepting (`p₀ ≤ ε`) cases (`eq:p0`,
  `main.tex:419-424`, `coinCases_disjoint`).
- **Classical weighted walk on `ℤ`** (`main.tex:469-481`): edge weights `w_ℓ = ((1 - p₀) / p₀)^ℓ`,
  exact transition probabilities `q_L = p₀` and `q_R = 1 - p₀`, and equivalence between walk
  position sign and majority vote.
- **Purifier weighted line graph `G_D(p₀)`** (`main.tex:557-568`): genuine
  `SimpleGraph.WeightedGraph (Fin D)` with 1-indexed edge weights `w_ℓ = ((1 - p₀) / p₀)^ℓ`,
  exact positive scalar proportionality between the biased-coin state and the weighted step state
  (`eq:qw-line`, `main.tex:562-566`), and exponential decay of the boundary edge weight
  `w_D ≤ (ε / (1 - ε))^D → 0` (`main.tex:610`).
- **Uniqueness of unit `st`-flows on weighted paths** (`main.tex:620`) and exact path effective
  resistance `∑_{ℓ=1}^{D-1} w_ℓ⁻¹`.
- **Constant complexity independent of `D`** (`eq:case0`, `eq:case1`, `main.tex:615-627`):
  - Rejecting case (`p₀ ≥ 1 - ε`): `𝒲(G_D(p₀)) ≤ (1 - ε / (1 - ε))⁻¹ = (1 - ε) / (1 - 2 ε)`.
  - Accepting case (`p₀ ≤ ε`): `ℛ_{s,t}(G_D(p₀)) ≤ (1 - ε / (1 - ε))⁻¹ = (1 - ε) / (1 - 2 ε)`.
  - Combined walk complexity `≤ (1 - ε) / (1 - 2 ε)`, independent of `D ≥ 2`.
- **Exponential blowup of the opposite quantities** (`main.tex:629`): `ℛ_{s,t}(G_D)` in the
  rejecting case and `𝒲(G_D)` in the accepting case are both at least `((1 - ε) / ε)^(D - 1)`.
-/

public section

namespace Papers.arxiv_2502_09240

open Finset SimpleGraph
open scoped BigOperators

/-! ### Part 1: Biased quantum coin flip and classical line walk (`main.tex:414-482`) -/

/-- The biased quantum coin state `√p₀ e₀ + √(1 - p₀) e₁ ∈ ℂ²` (`main.tex:416`). -/
noncomputable def biasedCoinState (p₀ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i => if i = 0 then ((Real.sqrt p₀ : ℝ) : ℂ) else ((Real.sqrt (1 - p₀) : ℝ) : ℂ)

/-- For `p₀ ∈ [0, 1]`, `biasedCoinState p₀` is a unit vector. -/
theorem norm_biasedCoinState {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    ‖biasedCoinState p₀‖ = 1 := by
  have hsq : ‖biasedCoinState p₀‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [biasedCoinState, PiLp.toLp_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp₀,
      Real.sq_sqrt (sub_nonneg.mpr hp₁)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- For `ε ∈ [0, 1 / 2)`, the rejecting (`p₀ ≥ 1 - ε`) and accepting (`p₀ ≤ ε`) cases (`eq:p0`,
`main.tex:419-424`) are strictly separated. -/
theorem coinCases_disjoint {ε p₀ : ℝ} (hε : ε < 1 / 2) (hrej : 1 - ε ≤ p₀) (hacc : p₀ ≤ ε) :
    False := by
  linarith

/-- Edge weight `w_ℓ = ((1 - p₀) / p₀)^ℓ` on the integer line (`main.tex:471`). -/
noncomputable def lineEdgeWeight (p₀ : ℝ) (ℓ : ℤ) : ℝ :=
  ((1 - p₀) / p₀) ^ ℓ

/-- **Classical weighted line walk transition probabilities** (`main.tex:473-478`): from vertex
`v_ℓ` with incident edges `ℓ - 1` and `ℓ`, moving left has probability `p₀` and moving right has
probability `1 - p₀`. -/
theorem classicalWalk_transition_probs {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (ℓ : ℤ) :
    lineEdgeWeight p₀ (ℓ - 1) / (lineEdgeWeight p₀ (ℓ - 1) + lineEdgeWeight p₀ ℓ) = p₀ ∧
    lineEdgeWeight p₀ ℓ / (lineEdgeWeight p₀ (ℓ - 1) + lineEdgeWeight p₀ ℓ) = 1 - p₀ := by
  set r : ℝ := (1 - p₀) / p₀
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hp₁) hp₀
  have hw_pos : 0 < r ^ (ℓ - 1) := zpow_pos hr_pos (ℓ - 1)
  have hrel : r ^ ℓ = r ^ (ℓ - 1) * r := by
    rw [← zpow_add_one₀ hr_pos.ne', sub_add_cancel]
  have hden_pos : 0 < r ^ (ℓ - 1) + r ^ ℓ := by positivity
  simp only [lineEdgeWeight]
  change r ^ (ℓ - 1) / (r ^ (ℓ - 1) + r ^ ℓ) = p₀ ∧ r ^ ℓ / (r ^ (ℓ - 1) + r ^ ℓ) = 1 - p₀
  rw [hrel]
  constructor
  · rw [div_eq_iff (by positivity)]
    have : 1 + r = 1 / p₀ := by
      simp only [r]
      field_simp
      ring
    calc
      r ^ (ℓ - 1) = p₀ * (r ^ (ℓ - 1) * (1 / p₀)) := by field_simp
      _ = p₀ * (r ^ (ℓ - 1) * (1 + r)) := by rw [this]
      _ = p₀ * (r ^ (ℓ - 1) + r ^ (ℓ - 1) * r) := by ring
  · rw [div_eq_iff (by positivity)]
    have : 1 + r = 1 / p₀ := by
      simp only [r]
      field_simp
      ring
    calc
      r ^ (ℓ - 1) * r = (1 - p₀) * (r ^ (ℓ - 1) * (1 / p₀)) := by
        simp only [r]; field_simp
      _ = (1 - p₀) * (r ^ (ℓ - 1) * (1 + r)) := by rw [this]
      _ = (1 - p₀) * (r ^ (ℓ - 1) + r ^ (ℓ - 1) * r) := by ring

/-- Signed position on `ℤ` after `D` steps starting at `0`, moving `-1` on `false` and `+1` on
`true` (`main.tex:481`). -/
def walkPosition {D : ℕ} (c : Fin D → Bool) : ℤ :=
  ∑ i : Fin D, if c i then (1 : ℤ) else -1

/-- **Majority equivalence for the classical line walk** (`main.tex:481`): after `D` steps, the
position is positive iff `1`s are a strict majority, and negative iff `0`s are a strict majority.
-/
theorem walkPosition_sign_iff_majority {D : ℕ} (c : Fin D → Bool) :
    (0 < walkPosition c ↔
      (Finset.univ.filter fun i => c i = false).card <
        (Finset.univ.filter fun i => c i = true).card) ∧
    (walkPosition c < 0 ↔
      (Finset.univ.filter fun i => c i = true).card <
        (Finset.univ.filter fun i => c i = false).card) := by
  have hpos : walkPosition c =
      ((Finset.univ.filter fun i => c i = true).card : ℤ) -
        ((Finset.univ.filter fun i => c i = false).card : ℤ) := by
    simp only [walkPosition]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_neg, mul_one]
    have hflt : (Finset.univ.filter fun i : Fin D => ¬ c i = true) =
        Finset.univ.filter fun i : Fin D => c i = false := by
      ext i; simp
    rw [hflt]
    ring
  rw [hpos]
  constructor <;> omega

/-! ### Part 2: Step-state proportionality and weighted path graph (`main.tex:557-612`) -/

/-- **Proportionality of the quantum walk step state (`eq:qw-line`, `main.tex:562-566`)**: for
`0 < p₀ < 1` and any `ℓ : ℕ`, the edge-weighted superposition
`((1 - p₀) / p₀)^{ℓ/2} e₀ + ((1 - p₀) / p₀)^{(ℓ+1)/2} e₁` is a strictly positive real scalar
multiple of `biasedCoinState p₀`. -/
theorem purifierStep_proportional {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (ℓ : ℕ) :
    let r := (1 - p₀) / p₀
    let c := Real.sqrt (r ^ ℓ) / Real.sqrt p₀
    0 < c ∧
    (WithLp.toLp 2 fun i : Fin 2 =>
      if i = 0 then ((Real.sqrt (r ^ ℓ) : ℝ) : ℂ) else ((Real.sqrt (r ^ (ℓ + 1)) : ℝ) : ℂ)) =
    (c : ℂ) • biasedCoinState p₀ := by
  set r : ℝ := (1 - p₀) / p₀
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hp₁) hp₀
  have hsp : 0 < Real.sqrt p₀ := Real.sqrt_pos.mpr hp₀
  have hsr : 0 < Real.sqrt (r ^ ℓ) := Real.sqrt_pos.mpr (pow_pos hr_pos ℓ)
  refine ⟨div_pos hsr hsp, ?_⟩
  ext i
  fin_cases i
  · change ((Real.sqrt (r ^ ℓ) : ℝ) : ℂ) =
      ((Real.sqrt (r ^ ℓ) / Real.sqrt p₀ : ℝ) : ℂ) * ((Real.sqrt p₀ : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hsp.ne']
  · change ((Real.sqrt (r ^ (ℓ + 1)) : ℝ) : ℂ) =
      ((Real.sqrt (r ^ ℓ) / Real.sqrt p₀ : ℝ) : ℂ) * ((Real.sqrt (1 - p₀) : ℝ) : ℂ)
    rw [← Complex.ofReal_mul]
    congr 1
    rw [pow_succ, Real.sqrt_mul (pow_pos hr_pos ℓ).le, Real.sqrt_div (sub_pos.mpr hp₁).le]
    ring

/-- The simple path graph on `Fin D`, with edges `{k, k + 1}` for `k + 1 < D`. -/
def pathSimpleGraph (D : ℕ) : SimpleGraph (Fin D) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

/-- `pathSimpleGraph D` is connected for every `D > 0`. -/
theorem pathSimpleGraph_connected {D : ℕ} (hD : 0 < D) : (pathSimpleGraph D).Connected := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hreach0 : ∀ k : ℕ, ∀ hk : k < D, (pathSimpleGraph D).Reachable ⟨0, hD⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k < D := Nat.lt_of_succ_lt hk
      have hadj : (pathSimpleGraph D).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact (ih hk').trans hadj.reachable
  exact ⟨fun u v => (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)⟩

/-- **The purifier weighted line graph `G_D(p₀)`** (`main.tex:560, 568`): path on `Fin D` (`D ≥ 2`)
with 1-indexed edge weights `w_ℓ = ((1 - p₀) / p₀)^ℓ` on edge `{v_ℓ, v_{ℓ+1}}` (`ℓ = 1, …, D - 1`).
-/
noncomputable def purifierLineGraph (D : ℕ) (hD : 2 ≤ D) (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    SimpleGraph.WeightedGraph (Fin D) where
  graph := pathSimpleGraph D
  weight := Sym2.lift ⟨fun u v => ((1 - p₀) / p₀) ^ (min u.val v.val + 1),
    fun u v => by dsimp only; rw [min_comm]⟩
  weight_pos := fun u v _ => pow_pos (div_pos (sub_pos.mpr hp₁) hp₀) _
  connected := pathSimpleGraph_connected (by omega)

/-- Exact total weight of any weighted path graph on `Fin D`: `∑_{k=0}^{D-2} w(k, k + 1)`. -/
theorem totalWeight_path {D : ℕ} (hD : 2 ≤ D) (G : SimpleGraph.WeightedGraph (Fin D))
    (hG : G.graph = pathSimpleGraph D) :
    totalWeight G = ∑ k ∈ Finset.range (D - 1),
      if hk : k + 1 < D then G.weight s(⟨k, by omega⟩, ⟨k + 1, hk⟩) else 0 := by
  have h2 := sum_adjWeight_eq_two_mul_totalWeight G
  have hsum :
      ∑ u : Fin D, ∑ v : Fin D, adjWeight G u v =
        2 * ∑ k ∈ Finset.range (D - 1),
          if hk : k + 1 < D then G.weight s(⟨k, by omega⟩, ⟨k + 1, hk⟩) else 0 := by
    have hsplit : ∀ u : Fin D,
        ∑ v : Fin D, adjWeight G u v =
          (if hu : u.val + 1 < D then G.weight s(u, ⟨u.val + 1, hu⟩) else 0) +
          (if hu : 0 < u.val then G.weight s(⟨u.val - 1, by omega⟩, u) else 0) := fun u => by
      classical
      have hterm : ∀ v : Fin D, adjWeight G u v =
          (if u.val + 1 = v.val then G.weight s(u, v) else 0) +
          (if v.val + 1 = u.val then G.weight s(u, v) else 0) := fun v => by
        by_cases h1 : u.val + 1 = v.val
        · have h2 : ¬ v.val + 1 = u.val := by omega
          have hadj : G.graph.Adj u v := by rw [hG]; exact Or.inl h1
          rw [adjWeight_of_adj hadj]
          simp [h1, h2]
        · by_cases h2 : v.val + 1 = u.val
          · have hadj : G.graph.Adj u v := by rw [hG]; exact Or.inr h2
            rw [adjWeight_of_adj hadj]
            simp [h1, h2]
          · have hnadj : ¬ G.graph.Adj u v := by
              rw [hG]; simp only [pathSimpleGraph, not_or]; exact ⟨h1, h2⟩
            rw [adjWeight_of_not_adj hnadj]
            simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · by_cases hu : u.val + 1 < D
        · simp only [hu, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨u.val + 1, hu⟩]
          · simp
          · intro v _ hne
            have : u.val + 1 ≠ v.val := fun h => hne (Fin.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceDIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          have : u.val + 1 ≠ v.val := by omega
          simp [this]
      · by_cases hu : 0 < u.val
        · simp only [hu, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨u.val - 1, by omega⟩]
          · have hsub : u.val - 1 + 1 = u.val := by omega
            simp only [hsub, ↓reduceIte]
            rw [Sym2.eq_swap]
          · intro v _ hne
            have hv : v.val ≠ u.val - 1 := fun h => hne (Fin.ext h)
            have : v.val + 1 ≠ u.val := by omega
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceDIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          have : v.val + 1 ≠ u.val := by omega
          simp [this]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hrange : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range D, f k =
        (∑ k ∈ Finset.range (D - 1), f k) + f (D - 1) := fun f => by
      conv_lhs => rw [show D = (D - 1) + 1 by omega]
      exact Finset.sum_range_succ f (D - 1)
    have hrange' : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range D, f k =
        (∑ k ∈ Finset.range (D - 1), f (k + 1)) + f 0 := fun f => by
      conv_lhs => rw [show D = (D - 1) + 1 by omega]
      exact Finset.sum_range_succ' f (D - 1)
    have hA : (∑ u : Fin D, if hu : u.val + 1 < D then G.weight s(u, ⟨u.val + 1, hu⟩) else 0) =
        ∑ k ∈ Finset.range (D - 1),
          if hk : k + 1 < D then G.weight s(⟨k, by omega⟩, ⟨k + 1, hk⟩) else 0 := by
      have hrew :
          (∑ u : Fin D, if hu : u.val + 1 < D then G.weight s(u, ⟨u.val + 1, hu⟩) else 0) =
          ∑ u : Fin D,
            if hk : u.val < D then
              if hk1 : u.val + 1 < D then G.weight s(⟨u.val, hk⟩, ⟨u.val + 1, hk1⟩) else 0
            else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [u.isLt, ↓reduceDIte, Fin.eta]
      rw [hrew, Fin.sum_univ_eq_sum_range (fun k =>
        if hk : k < D then
          if hk1 : k + 1 < D then G.weight s(⟨k, hk⟩, ⟨k + 1, hk1⟩) else 0
        else 0), hrange]
      have hD1 : D - 1 < D := by omega
      have hlast : ¬ (D - 1) + 1 < D := by omega
      simp only [hD1, hlast, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < D - 1 := Finset.mem_range.mp hk
      have hkD : k < D := by omega
      simp only [hkD, ↓reduceDIte]
    have hB : (∑ u : Fin D, if hu : 0 < u.val then G.weight s(⟨u.val - 1, by omega⟩, u) else 0) =
        ∑ k ∈ Finset.range (D - 1),
          if hk : k + 1 < D then G.weight s(⟨k, by omega⟩, ⟨k + 1, hk⟩) else 0 := by
      have hrew :
          (∑ u : Fin D, if hu : 0 < u.val then G.weight s(⟨u.val - 1, by omega⟩, u) else 0) =
          ∑ u : Fin D,
            if hj : u.val < D then
              if hj0 : 0 < u.val then G.weight s(⟨u.val - 1, by omega⟩, ⟨u.val, hj⟩) else 0
            else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [u.isLt, ↓reduceDIte, Fin.eta]
      rw [hrew, Fin.sum_univ_eq_sum_range (fun j =>
        if hj : j < D then
          if hj0 : 0 < j then G.weight s(⟨j - 1, by omega⟩, ⟨j, hj⟩) else 0
        else 0), hrange']
      have h0D : 0 < D := by omega
      simp only [h0D, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < D - 1 := Finset.mem_range.mp hk
      have hk1 : k + 1 < D := by omega
      simp only [hk1, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel]
    rw [hA, hB]
    ring
  linarith

/-- Exact total weight of `purifierLineGraph`: `∑_{ℓ=1}^{D-1} ((1 - p₀) / p₀)^ℓ`
(`main.tex:617`). -/
theorem totalWeight_purifierLineGraph {D : ℕ} (hD : 2 ≤ D) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    totalWeight (purifierLineGraph D hD p₀ hp₀ hp₁) =
      ∑ k ∈ Finset.range (D - 1), ((1 - p₀) / p₀) ^ (k + 1) := by
  rw [totalWeight_path hD _ rfl]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : k + 1 < D := by have := Finset.mem_range.mp hk; omega
  simp [hk1, purifierLineGraph]

/-! ### Part 3: Unique path flow and exact effective resistance (`main.tex:620-623`) -/

/-- **Uniqueness of unit `st`-flows on weighted paths** (`main.tex:620`): every unit `st`-flow on
a weighted path graph on `Fin D` (`D ≥ 2`) from `s = 0` to `t = D - 1` has `θ(k, k + 1) = 1` on
every edge `k < D - 1`. -/
theorem path_unitFlow_val_succ {D : ℕ} (hD : 2 ≤ D) (G : SimpleGraph.WeightedGraph (Fin D))
    (hG : G.graph = pathSimpleGraph D)
    (θ : UnitFlow G ⟨0, by omega⟩ ⟨D - 1, by omega⟩) :
    ∀ k : ℕ, ∀ hk : k + 1 < D, θ.val ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hsrc := θ.source
    rw [Finset.sum_eq_single ⟨1, hk⟩] at hsrc
    · exact hsrc
    · intro v _ hne
      refine θ.support ⟨0, by omega⟩ v ?_
      rw [hG]; simp only [pathSimpleGraph]; intro h
      apply hne; exact Fin.ext (by dsimp only at h ⊢; omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    intro hk
    have hu_s : (⟨k + 1, by omega⟩ : Fin D) ≠ ⟨0, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hu_t : (⟨k + 1, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hcons := θ.conservation ⟨k + 1, by omega⟩ hu_s hu_t
    have hprev : θ.val ⟨k + 1, by omega⟩ ⟨k, by omega⟩ = -1 := by
      rw [θ.skew, ih (by omega)]
    have hpair : (∑ v : Fin D, θ.val ⟨k + 1, by omega⟩ v) =
        θ.val ⟨k + 1, by omega⟩ ⟨k, by omega⟩ + θ.val ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ := by
      have hne_pair : (⟨k, by omega⟩ : Fin D) ≠ ⟨k + 2, hk⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [← Finset.sum_subset (s₁ := {⟨k, by omega⟩, ⟨k + 2, hk⟩}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_pair]
      · intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        refine θ.support ⟨k + 1, by omega⟩ v ?_
        rw [hG]; simp only [pathSimpleGraph]; intro h
        rcases h with h1 | h2
        · exact hv.2 (Fin.ext h1.symm)
        · exact hv.1 (Fin.ext (by dsimp only at h2 ⊢; omega))
    linarith

/-- Exact effective resistance of any weighted path graph on `Fin D` (`D ≥ 2`) between endpoints
`s = 0` and `t = D - 1`: `ℛ_{s,t}(G) = ∑_{k=0}^{D-2} w(k, k + 1)⁻¹` (`main.tex:622`). -/
theorem effectiveResistance_path {D : ℕ} (hD : 2 ≤ D) (G : SimpleGraph.WeightedGraph (Fin D))
    (hG : G.graph = pathSimpleGraph D) :
    effectiveResistance G ⟨0, by omega⟩ ⟨D - 1, by omega⟩ =
      ∑ k ∈ Finset.range (D - 1),
        if hk : k + 1 < D then (G.weight s(⟨k, by omega⟩, ⟨k + 1, hk⟩))⁻¹ else 0 := by
  classical
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  have hst : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  rw [(thomson_principle G hst).1]
  set θ := harmonicFlow G hst
  have hsucc := path_unitFlow_val_succ hD G hG θ
  have hsq_one : ∀ u v : Fin D, G.graph.Adj u v → (θ.val u v) ^ 2 = 1 := fun u v huv => by
    rw [hG] at huv
    rcases huv with h1 | h2
    · have hv : v = ⟨u.val + 1, by omega⟩ := Fin.ext h1.symm
      rw [hv, hsucc u.val (by omega)]; ring
    · have hu : u = ⟨v.val + 1, by omega⟩ := Fin.ext h2.symm
      rw [hu, θ.skew, hsucc v.val (by omega)]; ring
  let Ginv : SimpleGraph.WeightedGraph (Fin D) :=
    { graph := G.graph
      weight := fun e => (G.weight e)⁻¹
      weight_pos := fun _ _ hadj => inv_pos.mpr (G.weight_pos hadj)
      connected := G.connected }
  have hE : flowEnergy θ = totalWeight Ginv := by
    have h2 := sum_adjWeight_eq_two_mul_totalWeight Ginv
    have hmatch :
        (∑ u : Fin D, ∑ v : Fin D,
          if G.graph.Adj u v then (θ.val u v) ^ 2 / G.weight s(u, v) else 0) =
        ∑ u : Fin D, ∑ v : Fin D, adjWeight Ginv u v := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.graph.Adj u v
      · have h' : Ginv.graph.Adj u v := h
        simp only [h, ↓reduceIte, adjWeight_of_adj h', hsq_one u v h, one_div]
        rfl
      · have h' : ¬ Ginv.graph.Adj u v := h
        simp only [h, ↓reduceIte, adjWeight_of_not_adj h']
    rw [flowEnergy_eq_half_sum θ, hmatch, h2]
    ring
  rw [hE, totalWeight_path hD Ginv hG]

/-- Exact effective resistance of `purifierLineGraph`: `∑_{ℓ=1}^{D-1} (p₀ / (1 - p₀))^ℓ`
(`main.tex:622`). -/
theorem effectiveResistance_purifierLineGraph {D : ℕ} (hD : 2 ≤ D) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    effectiveResistance (purifierLineGraph D hD p₀ hp₀ hp₁)
      ⟨0, by omega⟩ ⟨D - 1, by omega⟩ =
      ∑ k ∈ Finset.range (D - 1), (p₀ / (1 - p₀)) ^ (k + 1) := by
  rw [effectiveResistance_path hD _ rfl]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : k + 1 < D := by have := Finset.mem_range.mp hk; omega
  simp only [hk1, ↓reduceDIte, purifierLineGraph, Sym2.lift_mk, min_eq_left (Nat.le_succ k),
    ← inv_pow, inv_div]

/-! ### Part 4: Geometric-series bounds, constant complexity, and exponential blowup -/

/-- Finite geometric tail bound: for `0 ≤ r < 1`, `∑_{k=0}^{n-1} r^{k+1} ≤ (1 - r)⁻¹`. -/
private theorem sum_pow_succ_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
    have := geom_sum_eq hr1.ne n
    rw [this, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hshift : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hshift, hgeom, mul_div_assoc', div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith

/-- **Boundary edge weight exponential decay** (`main.tex:610`): in the rejecting case
`1 - ε ≤ p₀ < 1` (with `0 ≤ ε < 1 / 2`), `w_D = ((1 - p₀) / p₀)^D ≤ (ε / (1 - ε))^D → 0`. -/
theorem boundaryWeight_le {ε p₀ : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hp₀ : 1 - ε ≤ p₀) (hp₁ : p₀ < 1) (D : ℕ) :
    ((1 - p₀) / p₀) ^ D ≤ (ε / (1 - ε)) ^ D ∧
    Filter.Tendsto (fun n : ℕ => (ε / (1 - ε)) ^ n) Filter.atTop (nhds 0) := by
  have hp_pos : 0 < p₀ := by linarith
  have h1e_pos : 0 < 1 - ε := by linarith
  have hratio : (1 - p₀) / p₀ ≤ ε / (1 - ε) := by
    rw [div_le_div_iff₀ hp_pos h1e_pos]
    nlinarith
  have hlt1 : ε / (1 - ε) < 1 := by
    rw [div_lt_one h1e_pos]; linarith
  refine ⟨pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hp₁.le) hp_pos.le) hratio D, ?_⟩
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hε0 h1e_pos.le) hlt1

/-- **Rejecting-case total weight bound (`eq:case0`, `main.tex:617`)**: for `0 ≤ ε < 1 / 2`,
`1 - ε ≤ p₀ < 1`, and every `D ≥ 2`, `𝒲(G_D(p₀)) ≤ (1 - ε / (1 - ε))⁻¹ = (1 - ε) / (1 - 2 ε)`. -/
theorem purifier_rejecting_totalWeight_le {D : ℕ} (hD : 2 ≤ D) {ε p₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hp₀ : 1 - ε ≤ p₀) (hp₁ : p₀ < 1) :
    totalWeight (purifierLineGraph D hD p₀ (by linarith) hp₁) ≤ (1 - ε) / (1 - 2 * ε) := by
  have hp_pos : 0 < p₀ := by linarith
  have h1e_pos : 0 < 1 - ε := by linarith
  have hratio : (1 - p₀) / p₀ ≤ ε / (1 - ε) := by
    rw [div_le_div_iff₀ hp_pos h1e_pos]; nlinarith
  have hlt1 : ε / (1 - ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
  have hinv_eq : (1 - ε / (1 - ε))⁻¹ = (1 - ε) / (1 - 2 * ε) := by
    have h12 : 1 - 2 * ε ≠ 0 := by linarith
    field_simp
    ring
  rw [totalWeight_purifierLineGraph hD (by linarith) hp₁, ← hinv_eq]
  calc
    ∑ k ∈ Finset.range (D - 1), ((1 - p₀) / p₀) ^ (k + 1)
      ≤ ∑ k ∈ Finset.range (D - 1), (ε / (1 - ε)) ^ (k + 1) :=
        Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hp₁.le) hp_pos.le) hratio (k + 1)
    _ ≤ (1 - ε / (1 - ε))⁻¹ := sum_pow_succ_le_inv_one_sub (div_nonneg hε0 h1e_pos.le) hlt1 (D - 1)

/-- **Accepting-case effective resistance bound (`eq:case1`, `main.tex:622`)**: for `0 ≤ ε < 1 / 2`,
`0 < p₀ ≤ ε`, and every `D ≥ 2`,
`ℛ_{s,t}(G_D(p₀)) ≤ (1 - ε / (1 - ε))⁻¹ = (1 - ε) / (1 - 2 ε)`. -/
theorem purifier_accepting_effectiveResistance_le {D : ℕ} (hD : 2 ≤ D) {ε p₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hp₀ : 0 < p₀) (hp_le : p₀ ≤ ε) :
    effectiveResistance (purifierLineGraph D hD p₀ hp₀ (by linarith))
      ⟨0, by omega⟩ ⟨D - 1, by omega⟩ ≤ (1 - ε) / (1 - 2 * ε) := by
  have hp₁ : p₀ < 1 := by linarith
  have h1p_pos : 0 < 1 - p₀ := sub_pos.mpr hp₁
  have h1e_pos : 0 < 1 - ε := by linarith
  have hratio : p₀ / (1 - p₀) ≤ ε / (1 - ε) := by
    rw [div_le_div_iff₀ h1p_pos h1e_pos]; nlinarith
  have hlt1 : ε / (1 - ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
  have hinv_eq : (1 - ε / (1 - ε))⁻¹ = (1 - ε) / (1 - 2 * ε) := by
    have h12 : 1 - 2 * ε ≠ 0 := by linarith
    field_simp
    ring
  rw [effectiveResistance_purifierLineGraph hD hp₀ hp₁, ← hinv_eq]
  calc
    ∑ k ∈ Finset.range (D - 1), (p₀ / (1 - p₀)) ^ (k + 1)
      ≤ ∑ k ∈ Finset.range (D - 1), (ε / (1 - ε)) ^ (k + 1) :=
        Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (div_nonneg hp₀.le h1p_pos.le) hratio (k + 1)
    _ ≤ (1 - ε / (1 - ε))⁻¹ := sum_pow_succ_le_inv_one_sub (div_nonneg hε0 h1e_pos.le) hlt1 (D - 1)

/-- **Purifier constant quantum walk complexity (`main.tex:625-627`)**: for any finite input space
`X` with probabilities `p₀ : X → (0, 1)` satisfying `p₀(x) ≥ 1 - ε` (rejecting) or `p₀(x) ≤ ε`
(accepting) for `ε ∈ [0, 1 / 2)`, the electric-network quantum walk complexity on the length-`D`
line graph is bounded by `(1 - ε) / (1 - 2 ε)`, **completely independent of `D ≥ 2`**. -/
theorem purifier_electricWalkComplexity_le {X : Type*} [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (p₀ : X → ℝ) (hp_pos : ∀ x, 0 < p₀ x) (hp_lt : ∀ x, p₀ x < 1)
    (hpromise : ∀ x, 1 - ε ≤ p₀ x ∨ p₀ x ≤ ε)
    (h0 : (Finset.univ.filter fun x : X => decide (p₀ x ≤ ε) = false).Nonempty)
    (h1 : (Finset.univ.filter fun x : X => decide (p₀ x ≤ ε) = true).Nonempty) :
    electricWalkComplexity
      (fun x => purifierLineGraph D hD (p₀ x) (hp_pos x) (hp_lt x))
      (fun x => decide (p₀ x ≤ ε)) h0 h1 ⟨0, by omega⟩ ⟨D - 1, by omega⟩ ≤
      (1 - ε) / (1 - 2 * ε) := by
  set C : ℝ := (1 - ε) / (1 - 2 * ε)
  have hC_nn : 0 ≤ C := div_nonneg (by linarith) (by linarith)
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  have hst : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hW : ∀ x : X, decide (p₀ x ≤ ε) = false →
      totalWeight (purifierLineGraph D hD (p₀ x) (hp_pos x) (hp_lt x)) ≤ C := fun x hx => by
    have hnot : ¬ p₀ x ≤ ε := by simpa using hx
    exact purifier_rejecting_totalWeight_le hD hε0 hε ((hpromise x).resolve_right hnot) (hp_lt x)
  have hR : ∀ x : X, decide (p₀ x ≤ ε) = true →
      effectiveResistance (purifierLineGraph D hD (p₀ x) (hp_pos x) (hp_lt x))
        ⟨0, by omega⟩ ⟨D - 1, by omega⟩ ≤ C := fun x hx => by
    have hacc : p₀ x ≤ ε := by simpa using hx
    exact purifier_accepting_effectiveResistance_le hD hε0 hε (hp_pos x) hacc
  calc
    electricWalkComplexity
        (fun x => purifierLineGraph D hD (p₀ x) (hp_pos x) (hp_lt x))
        (fun x => decide (p₀ x ≤ ε)) h0 h1 ⟨0, by omega⟩ ⟨D - 1, by omega⟩
      ≤ Real.sqrt (C * C) :=
        electricWalkComplexity_le_of_bounds
          (fun x => purifierLineGraph D hD (p₀ x) (hp_pos x) (hp_lt x))
          (fun x => decide (p₀ x ≤ ε)) h0 h1 hst hC_nn hW hR
    _ = C := Real.sqrt_mul_self hC_nn

/-- **Opposite-case exponential blowup in the rejecting case (`main.tex:629`)**: when
`0 < ε < 1 / 2` and `1 - ε ≤ p₀ < 1`, the effective resistance `ℛ_{s,t}(G_D(p₀))` grows at least
exponentially as `((1 - ε) / ε)^(D - 1)`. -/
theorem purifier_rejecting_effectiveResistance_ge {D : ℕ} (hD : 2 ≤ D) {ε p₀ : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 2) (hp₀ : 1 - ε ≤ p₀) (hp₁ : p₀ < 1) :
    ((1 - ε) / ε) ^ (D - 1) ≤
      effectiveResistance (purifierLineGraph D hD p₀ (by linarith) hp₁)
        ⟨0, by omega⟩ ⟨D - 1, by omega⟩ := by
  have hp_pos : 0 < p₀ := by linarith
  have h1p_pos : 0 < 1 - p₀ := sub_pos.mpr hp₁
  rw [effectiveResistance_purifierLineGraph hD hp_pos hp₁]
  have hmem : D - 2 ∈ Finset.range (D - 1) := Finset.mem_range.mpr (by omega)
  have hterm : (p₀ / (1 - p₀)) ^ ((D - 2) + 1) ≤
      ∑ k ∈ Finset.range (D - 1), (p₀ / (1 - p₀)) ^ (k + 1) :=
    Finset.single_le_sum (f := fun k => (p₀ / (1 - p₀)) ^ (k + 1))
      (fun k _ => pow_nonneg (div_nonneg hp_pos.le h1p_pos.le) _) hmem
  have hbase : (1 - ε) / ε ≤ p₀ / (1 - p₀) := by
    rw [div_le_div_iff₀ hε0 h1p_pos]; nlinarith
  have hexp : D - 2 + 1 = D - 1 := by omega
  rw [hexp] at hterm
  exact (pow_le_pow_left₀ (div_nonneg (by linarith) hε0.le) hbase (D - 1)).trans hterm

/-- **Opposite-case exponential blowup in the accepting case (`main.tex:629`)**: when
`0 < ε < 1 / 2` and `0 < p₀ ≤ ε`, the total weight `𝒲(G_D(p₀))` grows at least exponentially as
`((1 - ε) / ε)^(D - 1)`. -/
theorem purifier_accepting_totalWeight_ge {D : ℕ} (hD : 2 ≤ D) {ε p₀ : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 2) (hp₀ : 0 < p₀) (hp_le : p₀ ≤ ε) :
    ((1 - ε) / ε) ^ (D - 1) ≤
      totalWeight (purifierLineGraph D hD p₀ hp₀ (by linarith)) := by
  have hp₁ : p₀ < 1 := by linarith
  rw [totalWeight_purifierLineGraph hD hp₀ hp₁]
  have hmem : D - 2 ∈ Finset.range (D - 1) := Finset.mem_range.mpr (by omega)
  have hterm : ((1 - p₀) / p₀) ^ ((D - 2) + 1) ≤
      ∑ k ∈ Finset.range (D - 1), ((1 - p₀) / p₀) ^ (k + 1) :=
    Finset.single_le_sum (f := fun k => ((1 - p₀) / p₀) ^ (k + 1))
      (fun k _ => pow_nonneg (div_nonneg (sub_nonneg.mpr hp₁.le) hp₀.le) _) hmem
  have hbase : (1 - ε) / ε ≤ (1 - p₀) / p₀ := by
    rw [div_le_div_iff₀ hε0 hp₀]; nlinarith
  have hexp : D - 2 + 1 = D - 1 := by omega
  rw [hexp] at hterm
  exact (pow_le_pow_left₀ (div_nonneg (by linarith) hε0.le) hbase (D - 1)).trans hterm

/-- **Concrete non-degenerate purifier instantiation witness**: for `ε = 1 / 4`,
`p₀(false) = 3 / 4`, `p₀(true) = 1 / 4`, and every `D ≥ 2`, the walk complexity is at most
`3 / 2` while the rejecting boundary edge weight is `(1 / 3)^D`. -/
theorem purifier_witness_quarter (D : ℕ) (hD : 2 ≤ D) :
    let p₀ : Bool → ℝ := fun x => if x then 1 / 4 else 3 / 4
    have hp_pos : ∀ x, 0 < p₀ x := fun x => by cases x <;> norm_num [p₀]
    have hp_lt : ∀ x, p₀ x < 1 := fun x => by cases x <;> norm_num [p₀]
    have h0 : (Finset.univ.filter fun x : Bool => decide (p₀ x ≤ (1 / 4 : ℝ)) = false).Nonempty :=
      ⟨false, by norm_num [p₀]⟩
    have h1 : (Finset.univ.filter fun x : Bool => decide (p₀ x ≤ (1 / 4 : ℝ)) = true).Nonempty :=
      ⟨true, by norm_num [p₀]⟩
    electricWalkComplexity
      (fun x => purifierLineGraph D hD (p₀ x) (hp_pos x) (hp_lt x))
      (fun x => decide (p₀ x ≤ (1 / 4 : ℝ))) h0 h1 ⟨0, by omega⟩ ⟨D - 1, by omega⟩ ≤ 3 / 2 ∧
    ((1 - p₀ false) / p₀ false) ^ D = (1 / 3 : ℝ) ^ D := by
  let p₀ : Bool → ℝ := fun x => if x then 1 / 4 else 3 / 4
  have hp_pos : ∀ x, 0 < p₀ x := fun x => by cases x <;> norm_num [p₀]
  have hp_lt : ∀ x, p₀ x < 1 := fun x => by cases x <;> norm_num [p₀]
  have hpromise : ∀ x, 1 - (1 / 4 : ℝ) ≤ p₀ x ∨ p₀ x ≤ 1 / 4 := fun x => by
    cases x <;> norm_num [p₀]
  have h0 : (Finset.univ.filter fun x : Bool => decide (p₀ x ≤ (1 / 4 : ℝ)) = false).Nonempty :=
    ⟨false, by norm_num [p₀]⟩
  have h1 : (Finset.univ.filter fun x : Bool => decide (p₀ x ≤ (1 / 4 : ℝ)) = true).Nonempty :=
    ⟨true, by norm_num [p₀]⟩
  refine ⟨?_, ?_⟩
  · have hb := purifier_electricWalkComplexity_le (X := Bool) hD (ε := 1 / 4)
      (by norm_num) (by norm_num) p₀ hp_pos hp_lt hpromise h0 h1
    have hC : (1 - (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ)) = 3 / 2 := by norm_num
    rwa [hC] at hb
  · norm_num [p₀]

end Papers.arxiv_2502_09240

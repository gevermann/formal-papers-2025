module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, "Spectral
   properties of distance Laplacian matrices of complex unit gain graphs", arXiv:2507.21345 (v1),
   https://arxiv.org/abs/2507.21345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Wielandt
public import Papers.arxiv_2507_21345.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases

/-!
# Switching Counterexample Without Distance Compatibility (`arXiv:2507.21345v1`)

This module formalizes the 5-vertex switching counterexample from Section 4 of `arXiv:2507.21345v1`
(*"Spectral properties of distance Laplacian matrices of complex unit gain graphs"* by Aniruddha
Samanta and Deepshikha):

1. Explicit 5-vertex connected simple graph `ex4_1_graph` on `Fin 5` with edges
   `{0, 1}, {0, 3}, {0, 4}, {1, 2}, {2, 3}`, exact pairwise shortest-path distances
   `ex4_1_graph_dist`, and vertex transmissions `![5, 6, 7, 6, 8]` (`ex4_1_graph_transmission`).
2. Complex unit gain graphs `ex4_1_phi` and `ex4_1_psi = ex4_1_phi.switch ex4_1_potential` on
   `ex4_1_graph` with switching potential `![1, e^{iπ/3}, e^{iπ/6}, 1, 1]`, demonstrating that
   `ex4_1_phi` is neither distance compatible (`ex4_1_not_isDistanceCompatible`) nor
   vertex-ordering independent (`ex4_1_not_isOrderingIndependent`).
3. Exact `5 × 5` matrix evaluations `gainDistLapMax_ex4_1_phi_eq` and `gainDistLapMax_ex4_1_psi_eq`,
   closed-form characteristic polynomials `ex4_1_charpoly_phi` and `ex4_1_charpoly_psi`, and proofs
   that switching equivalence without distance compatibility need not preserve characteristic
   polynomials (`ex4_1_charpoly_ne`) or complex spectra (`ex4_1_spectrum_ne`).
4. Entrywise comparison `ex4_1_psi_printed_discrepancy` and impossibility check
   `ex4_1_no_unitGain_eq_printed_matrix` against the printed matrix for
   $\mathcal{DL}^{\max}_{<}(\Psi)$ in the source paper.

## Main declarations

* `Papers.arxiv_2507_21345.zeta12`, `Papers.arxiv_2507_21345.zeta6`.
* `Papers.arxiv_2507_21345.ex4_1_graph`, `ex4_1_graph_connected`, `ex4_1_graph_dist`,
  `ex4_1_graph_transmission`.
* `Papers.arxiv_2507_21345.ex4_1_phi`, `ex4_1_potential`, `ex4_1_psi`, `ex4_1_isSwitchingEquiv`,
  `ex4_1_not_isDistanceCompatible`, `ex4_1_not_isOrderingIndependent`.
* `Papers.arxiv_2507_21345.ex4_1_phi_matrix`, `ex4_1_psi_matrix`, `ex4_1_psi_printed_matrix`,
  `gainDistLapMax_ex4_1_phi_eq`, `gainDistLapMax_ex4_1_psi_eq`.
* `Papers.arxiv_2507_21345.ex4_1_charpoly_phi`, `ex4_1_charpoly_psi`, `ex4_1_charpoly_ne`,
  `ex4_1_spectrum_ne`, `ex4_1_psi_printed_discrepancy`, `ex4_1_no_unitGain_eq_printed_matrix`.

## Source correspondence

Corresponds to `Gain_Distance_Laplacian__21-06-2022_.tex`
(`arXiv:2507.21345v1`), Section 4, `\label{ex4.1}` (lines 295–326).

## Formalization Notes

* In `\label{ex4.1}` (lines 317–321), the printed matrix for $\mathcal{DL}^{\max}_{<}(\Psi)$ lists
  entries $(1, 3) = -2e^{i\pi/3}$ and $(3, 5) = -3e^{i\pi/3}$ (0-based $(0, 2)$ and $(2, 4)$),
  together with their conjugates at $(3, 1)$ and $(5, 3)$, whereas for $\Psi = \Phi^\zeta$ with
  $\zeta = (1, e^{i\pi/3}, e^{i\pi/6}, 1, 1)$ (uniquely determined by the distance-1 entries of the
  printed matrix), the shortest paths $0 \to 3 \to 2$ and $2 \to 1 \to 0 \to 4$ have gain $1$
  (lexicographically greater than $e^{i\pi/3}$), yielding actual entries $-2$ and $-3$
  (`ex4_1_psi_printed_discrepancy`, `ex4_1_no_unitGain_eq_printed_matrix`).
-/

@[expose] public section

open Finset Function Polynomial
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2507_21345

section Example41

/-- Primitive 12th root of unity `e^{i π / 6}` on `Circle`. -/
noncomputable def zeta12 : Circle := Circle.exp (Real.pi / 6)

/-- Primitive 6th root of unity `e^{i π / 3}` on `Circle`. -/
noncomputable def zeta6 : Circle := Circle.exp (Real.pi / 3)

theorem zeta12_mul_zeta12 : zeta12 * zeta12 = zeta6 := by
  rw [zeta12, zeta6, ← Circle.exp_add]; congr 1; ring

theorem zeta12_inv_mul_zeta6 : zeta12⁻¹ * zeta6 = zeta12 := by
  rw [← zeta12_mul_zeta12, ← mul_assoc, inv_mul_cancel, one_mul]

theorem zeta12_mul_zeta6 : zeta12 * zeta6 = Circle.exp (Real.pi / 2) := by
  rw [zeta12, zeta6, ← Circle.exp_add]; congr 1; ring

theorem zeta12_re : (zeta12 : ℂ).re = Real.sqrt 3 / 2 := by
  have hexp : ((zeta12 : Circle) : ℂ) = Complex.exp (↑(Real.pi / 6) * Complex.I) :=
    Circle.coe_exp (Real.pi / 6)
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_six]

theorem zeta12_im : (zeta12 : ℂ).im = 1 / 2 := by
  have hexp : ((zeta12 : Circle) : ℂ) = Complex.exp (↑(Real.pi / 6) * Complex.I) :=
    Circle.coe_exp (Real.pi / 6)
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.sin_pi_div_six]

theorem zeta6_re : (zeta6 : ℂ).re = 1 / 2 := by
  have hexp : ((zeta6 : Circle) : ℂ) = Complex.exp (↑(Real.pi / 3) * Complex.I) :=
    Circle.coe_exp (Real.pi / 3)
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_three]

theorem zeta6_im : (zeta6 : ℂ).im = Real.sqrt 3 / 2 := by
  have hexp : ((zeta6 : Circle) : ℂ) = Complex.exp (↑(Real.pi / 3) * Complex.I) :=
    Circle.coe_exp (Real.pi / 3)
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp [Real.sin_pi_div_three]

theorem coe_zeta6_add_inv : (zeta6 : ℂ) + ((zeta6⁻¹ : Circle) : ℂ) = 1 := by
  rw [Circle.coe_inv_eq_conj]; apply Complex.ext; · simp [zeta6_re]; norm_num
  · simp [zeta6_im]

theorem coe_zeta6_sq : (zeta6 : ℂ) ^ 2 = (zeta6 : ℂ) - 1 := by
  have h := congrArg ((zeta6 : ℂ) * ·) coe_zeta6_add_inv
  simp only [mul_add, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one] at h
  linear_combination h

theorem coe_zeta6_inv_eq : ((zeta6⁻¹ : Circle) : ℂ) = 1 - (zeta6 : ℂ) := by
  linear_combination coe_zeta6_add_inv

/-- The 5-vertex underlying simple graph with edges `{0, 1}, {0, 3}, {0, 4}, {1, 2}, {2, 3}`
(0-based `Fin 5`). -/
def ex4_1_graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩

/-- Decidable adjacency relation on `ex4_1_graph`. -/
instance instDecidableRelEx41Adj : DecidableRel ex4_1_graph.Adj :=
  fun u v ↦ by unfold ex4_1_graph; infer_instance

/-- `ex4_1_graph` is connected. -/
theorem ex4_1_graph_connected : ex4_1_graph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have reach0 : ∀ w : Fin 5, ex4_1_graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : ex4_1_graph.Adj 0 1)
    · exact (SimpleGraph.Adj.reachable (by decide : ex4_1_graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : ex4_1_graph.Adj 1 2))
    · exact SimpleGraph.Adj.reachable (by decide : ex4_1_graph.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by decide : ex4_1_graph.Adj 0 4)
  exact (reach0 u).symm.trans (reach0 v)

private lemma ex4_1_dist_eq_two {u v : Fin 5} (hne : u ≠ v) (hnadj : ¬ ex4_1_graph.Adj u v)
    (hmid : ∃ k : Fin 5, ex4_1_graph.Adj u k ∧ ex4_1_graph.Adj k v) :
    ex4_1_graph.dist u v = 2 := by
  obtain ⟨k, h1, h2⟩ := hmid
  let p : ex4_1_graph.Walk u v := .cons h1 (.cons h2 .nil)
  have hle : ex4_1_graph.dist u v ≤ p.length := ex4_1_graph.dist_le p
  have hp_len : p.length = 2 := rfl
  have hpos : 1 ≤ ex4_1_graph.dist u v := ex4_1_graph_connected.pos_dist_of_ne hne
  have hne1 : ex4_1_graph.dist u v ≠ 1 := fun h ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega

private lemma ex4_1_adj_four_iff (x : Fin 5) : ex4_1_graph.Adj 4 x ↔ x = 0 := by
  fin_cases x <;> decide

private lemma ex4_1_dist_two_four : ex4_1_graph.dist 2 4 = 3 := by
  let p₀ : ex4_1_graph.Walk 2 4 :=
    .cons (by decide : ex4_1_graph.Adj 2 1)
      (.cons (by decide : ex4_1_graph.Adj 1 0) (.cons (by decide : ex4_1_graph.Adj 0 4) .nil))
  have hle : ex4_1_graph.dist 2 4 ≤ p₀.length := ex4_1_graph.dist_le p₀
  have hp₀_len : p₀.length = 3 := rfl
  have h02 : ex4_1_graph.dist 0 2 = 2 := ex4_1_dist_eq_two (by decide) (by decide) (by decide)
  obtain ⟨p, hp⟩ := ex4_1_graph_connected.exists_walk_length_eq_dist 2 4
  have hge : 3 ≤ p.length := by
    cases hrev : p.reverse with
    | @cons _ x _ hadj q =>
      have hx : x = 0 := (ex4_1_adj_four_iff x).mp hadj
      subst hx
      have hlen_rev : p.reverse.length = p.length := p.length_reverse
      rw [hrev, SimpleGraph.Walk.length_cons] at hlen_rev
      have hq : 2 ≤ q.length := h02 ▸ ex4_1_graph.dist_le q
      omega
  omega

/-- Explicit distance table for `ex4_1_graph` on `Fin 5`. -/
theorem ex4_1_graph_dist (u v : Fin 5) :
    ex4_1_graph.dist u v =
      if u = v then 0 else if ex4_1_graph.Adj u v then 1
      else if (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) then 3 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    by_cases hadj : ex4_1_graph.Adj u v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      by_cases h24 : (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h24 h]
        rcases h24 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ex4_1_dist_two_four
        · rw [SimpleGraph.dist_comm]; exact ex4_1_dist_two_four
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h24]
        refine ex4_1_dist_eq_two huv hadj ?_
        fin_cases u <;> fin_cases v <;>
          simp only [Fin.reduceFinMk, Fin.isValue] at huv hadj h24 ⊢ <;>
          first
            | exact absurd (by decide) hadj
            | exact absurd (by decide) h24
            | decide

/-- Vertex transmissions of `ex4_1_graph`: `(5, 6, 7, 6, 8)`. -/
theorem ex4_1_graph_transmission (v : Fin 5) :
    ex4_1_graph.transmission v = ![5, 6, 7, 6, 8] v := by
  rw [SimpleGraph.transmission_def, Fin.sum_univ_five]
  fin_cases v <;> simp only [ex4_1_graph_dist] <;> decide

/-- Directed gain lookup used to define `ex4_1_phi`. -/
noncomputable def ex4_1_edgeGainDir (u v : Fin 5) : Circle :=
  if u = 0 ∧ v = 4 then zeta6
  else if u = 1 ∧ v = 2 then zeta12
  else if u = 2 ∧ v = 3 then zeta12
  else 1

/-- Unit gain assignment `φ` on `ex4_1_graph`:
`(0, 1) ↦ 1`, `(0, 3) ↦ 1`, `(0, 4) ↦ e^{iπ/3}`, `(1, 2) ↦ e^{iπ/6}`, `(2, 3) ↦ e^{iπ/6}`. -/
noncomputable def ex4_1_phi : ex4_1_graph.UnitGain where
  toFun u v _ := if u < v then ex4_1_edgeGainDir u v else (ex4_1_edgeGainDir v u)⁻¹
  symm' u v _ := by fin_cases u <;> fin_cases v <;> simp [ex4_1_edgeGainDir]

@[simp]
theorem ex4_1_phi_apply {u v : Fin 5} (h : ex4_1_graph.Adj u v) :
    ex4_1_phi.toFun u v h = if u < v then ex4_1_edgeGainDir u v else (ex4_1_edgeGainDir v u)⁻¹ :=
  rfl

/-- Switching potential `ζ = (1, e^{iπ/3}, e^{iπ/6}, 1, 1)`. -/
noncomputable def ex4_1_potential : Fin 5 → Circle := ![1, zeta6, zeta12, 1, 1]

/-- Switched unit gain graph `ψ = φ.switch ζ`. -/
noncomputable def ex4_1_psi : ex4_1_graph.UnitGain := ex4_1_phi.switch ex4_1_potential

/-- `ex4_1_phi` and `ex4_1_psi` are switching equivalent. -/
theorem ex4_1_isSwitchingEquiv : ex4_1_phi.IsSwitchingEquiv ex4_1_psi := ⟨ex4_1_potential, rfl⟩

private lemma ex4_1_auxMaxCircle_of_adj (φ : ex4_1_graph.UnitGain) {u v : Fin 5}
    (h : ex4_1_graph.Adj u v) : auxMaxCircle φ u v = φ.toFun u v h := by
  simpa using congrArg (fun g : ex4_1_graph.UnitGain ↦ g.toFun u v h)
    (pullback_maxCompleteUnitGain_eq φ)

private lemma auxMaxCircle_eq_of_le_two {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (φ : G.UnitGain) {s t : V} (hst : s < t)
    (c₁ c₂ : Circle)
    (hall : ∀ p ∈ shortestWalkFinset G s t, p.gain φ = c₁ ∨ p.gain φ = c₂)
    (hc₁ : ∃ p ∈ shortestWalkFinset G s t, p.gain φ = c₁)
    (hlex : complexLexLE (c₂ : ℂ) (c₁ : ℂ)) :
    auxMaxCircle φ s t = c₁ := by
  have hc₁_maxRe : ∃ p ∈ shortestPathsMaxRe φ s t, p.gain φ = c₁ := by
    obtain ⟨p₁, hp₁, hp₁_eq⟩ := hc₁
    refine ⟨p₁, ⟨hp₁, fun q hq ↦ ?_⟩, hp₁_eq⟩
    rcases hall q hq with hq1 | hq2
    · rw [hq1, hp₁_eq]
    · rw [hq2, hp₁_eq]
      rcases (complexLexLE_iff (c₂ : ℂ) (c₁ : ℂ)).mp hlex with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
  obtain ⟨p₁, hp₁, hp₁_eq⟩ := hc₁_maxRe
  obtain ⟨p₀, hp₀, hp₀_eq, him⟩ := auxMaxCircle_spec_of_lt hG φ hst
  rcases hall p₀ hp₀.1 with h1 | h2
  · exact hp₀_eq.symm.trans h1
  · have hre_ge : (c₁ : ℂ).re ≤ (c₂ : ℂ).re := by
      have hle := hp₀.2 p₁ hp₁.1; rwa [hp₁_eq, h2] at hle
    have hre_eq : (c₂ : ℂ).re = (c₁ : ℂ).re := by
      rcases (complexLexLE_iff (c₂ : ℂ) (c₁ : ℂ)).mp hlex with hlt | ⟨heq, _⟩
      · exact absurd (lt_of_lt_of_le hlt hre_ge) (lt_irrefl _)
      · exact heq
    have him_le : (c₁ : ℂ).im ≤ (c₂ : ℂ).im := by
      have him' := him p₁ hp₁; rwa [hp₁_eq, ← hp₀_eq, h2] at him'
    have him_ge : (c₂ : ℂ).im ≤ (c₁ : ℂ).im := by
      rcases (complexLexLE_iff (c₂ : ℂ) (c₁ : ℂ)).mp hlex with hlt | ⟨_, him2⟩
      · exact absurd hre_eq hlt.ne
      · exact him2
    exact hp₀_eq.symm.trans
      (h2.trans (Circle.coe_inj.mp (Complex.ext hre_eq (le_antisymm him_ge him_le))))

private lemma ex4_1_auxMaxCircle_len2 (φ : ex4_1_graph.UnitGain)
    {s t : Fin 5} (hst : s < t) (hd : ex4_1_graph.dist s t = 2) (c₁ c₂ : Circle)
    (hall : ∀ v : Fin 5, ∀ (h1 : ex4_1_graph.Adj s v) (h2 : ex4_1_graph.Adj v t),
      φ.toFun s v h1 * φ.toFun v t h2 = c₁ ∨ φ.toFun s v h1 * φ.toFun v t h2 = c₂)
    (hc₁ : ∃ v : Fin 5, ∃ (h1 : ex4_1_graph.Adj s v) (h2 : ex4_1_graph.Adj v t),
      φ.toFun s v h1 * φ.toFun v t h2 = c₁)
    (hlex : complexLexLE (c₂ : ℂ) (c₁ : ℂ)) :
    auxMaxCircle φ s t = c₁ := by
  refine auxMaxCircle_eq_of_le_two ex4_1_graph_connected φ hst c₁ c₂ (fun p hp ↦ ?_) ?_ hlex
  · rw [mem_shortestWalkFinset_iff, hd] at hp
    cases p with
    | nil => simp at hp
    | cons h1 q => cases q with
      | nil => simp at hp
      | cons h2 r => cases r with
        | nil => simpa using hall _ h1 h2
        | cons _ _ => simp at hp
  · obtain ⟨v, h1, h2, hv⟩ := hc₁
    exact ⟨.cons h1 (.cons h2 .nil), (mem_shortestWalkFinset_iff _ _).mpr (by simp [hd]),
      by simpa using hv⟩

private lemma ex4_1_auxMaxCircle_len3 (φ : ex4_1_graph.UnitGain)
    {s t : Fin 5} (hst : s < t) (hd : ex4_1_graph.dist s t = 3) (c₁ c₂ : Circle)
    (hall : ∀ v w : Fin 5, ∀ (h1 : ex4_1_graph.Adj s v) (h2 : ex4_1_graph.Adj v w)
      (h3 : ex4_1_graph.Adj w t),
      φ.toFun s v h1 * (φ.toFun v w h2 * φ.toFun w t h3) = c₁ ∨
        φ.toFun s v h1 * (φ.toFun v w h2 * φ.toFun w t h3) = c₂)
    (hc₁ : ∃ v w : Fin 5, ∃ (h1 : ex4_1_graph.Adj s v) (h2 : ex4_1_graph.Adj v w)
      (h3 : ex4_1_graph.Adj w t), φ.toFun s v h1 * (φ.toFun v w h2 * φ.toFun w t h3) = c₁)
    (hlex : complexLexLE (c₂ : ℂ) (c₁ : ℂ)) :
    auxMaxCircle φ s t = c₁ := by
  refine auxMaxCircle_eq_of_le_two ex4_1_graph_connected φ hst c₁ c₂ (fun p hp ↦ ?_) ?_ hlex
  · rw [mem_shortestWalkFinset_iff, hd] at hp
    cases p with
    | nil => simp at hp
    | cons h1 q => cases q with
      | nil => simp at hp
      | cons h2 r => cases r with
        | nil => simp at hp
        | cons h3 u => cases u with
          | nil => simpa using hall _ _ h1 h2 h3
          | cons _ _ => simp at hp
  · obtain ⟨v, w, h1, h2, h3, hv⟩ := hc₁
    exact ⟨.cons h1 (.cons h2 (.cons h3 .nil)),
      (mem_shortestWalkFinset_iff _ _).mpr (by simp [hd]), by simpa using hv⟩

private lemma ex4_1_sqrt3_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- `ex4_1_phi` is not distance compatible (shortest paths `0 → 1 → 2` and `0 → 3 → 2` have
distinct gains `e^{iπ/6}` and `e^{-iπ/6}`). -/
theorem ex4_1_not_isDistanceCompatible : ¬ IsDistanceCompatible ex4_1_phi := by
  intro hdc
  have hall :=
    (isDistanceCompatible_iff_shortest_walk_gain_eq ex4_1_graph_connected ex4_1_phi).mp hdc
  let p₁ : ex4_1_graph.Walk 0 2 :=
    .cons (by decide : ex4_1_graph.Adj 0 1) (.cons (by decide : ex4_1_graph.Adj 1 2) .nil)
  let p₂ : ex4_1_graph.Walk 0 2 :=
    .cons (by decide : ex4_1_graph.Adj 0 3) (.cons (by decide : ex4_1_graph.Adj 3 2) .nil)
  have heq := hall p₁ p₂
    (by rw [mem_shortestWalkFinset_iff, ex4_1_graph_dist]; decide)
    (by rw [mem_shortestWalkFinset_iff, ex4_1_graph_dist]; decide)
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ).im) heq
  simp only [p₁, p₂, SimpleGraph.Walk.gain_cons, SimpleGraph.Walk.gain_nil, mul_one,
    ex4_1_phi_apply, ex4_1_edgeGainDir, Circle.coe_mul] at hcoe
  have h2 : (zeta12 : ℂ).im = ((zeta12⁻¹ : Circle) : ℂ).im := by simpa using hcoe
  rw [Circle.coe_inv_eq_conj, Complex.conj_im, zeta12_im] at h2
  norm_num at h2

/-- Explicit `5 × 5` matrix `\mathcal{DL}^{\max}_{<}(\Phi)`. -/
noncomputable def ex4_1_phi_matrix : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of
    ![![5, -1, -2 * (zeta12 : ℂ), -1, -(zeta6 : ℂ)],
      ![-1, 6, -(zeta12 : ℂ), -2, -2 * (zeta6 : ℂ)],
      ![-2 * ((zeta12⁻¹ : Circle) : ℂ), -((zeta12⁻¹ : Circle) : ℂ), 7, -(zeta12 : ℂ),
        -3 * (zeta12 : ℂ)],
      ![-1, -2, -((zeta12⁻¹ : Circle) : ℂ), 6, -2 * (zeta6 : ℂ)],
      ![-((zeta6⁻¹ : Circle) : ℂ), -2 * ((zeta6⁻¹ : Circle) : ℂ), -3 * ((zeta12⁻¹ : Circle) : ℂ),
        -2 * ((zeta6⁻¹ : Circle) : ℂ), 8]]

/-- Explicit `5 × 5` matrix `\mathcal{DL}^{\max}_{<}(\Psi)` (true switched matrix). -/
noncomputable def ex4_1_psi_matrix : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of
    ![![5, -(zeta6 : ℂ), -2, -1, -(zeta6 : ℂ)],
      ![-((zeta6⁻¹ : Circle) : ℂ), 6, -1, -2, -2],
      ![-2, -1, 7, -1, -3],
      ![-1, -2, -1, 6, -2 * (zeta6 : ℂ)],
      ![-((zeta6⁻¹ : Circle) : ℂ), -2, -3, -2 * ((zeta6⁻¹ : Circle) : ℂ), 8]]

/-- Printed matrix for `\mathcal{DL}^{\max}_{<}(\Psi)` from lines 317–321 of the source paper
(differs at entries `(0, 2)` and `(2, 4)` and their conjugates). -/
noncomputable def ex4_1_psi_printed_matrix : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of
    ![![5, -(zeta6 : ℂ), -2 * (zeta6 : ℂ), -1, -(zeta6 : ℂ)],
      ![-((zeta6⁻¹ : Circle) : ℂ), 6, -1, -2, -2],
      ![-2 * ((zeta6⁻¹ : Circle) : ℂ), -1, 7, -1, -3 * (zeta6 : ℂ)],
      ![-1, -2, -1, 6, -2 * (zeta6 : ℂ)],
      ![-((zeta6⁻¹ : Circle) : ℂ), -2, -3 * ((zeta6⁻¹ : Circle) : ℂ),
        -2 * ((zeta6⁻¹ : Circle) : ℂ), 8]]

private lemma auxMaxCircle_ex4_1_phi_lt {s t : Fin 5} (hst : s < t) :
    auxMaxCircle ex4_1_phi s t =
      if s = 0 ∧ t = 1 then 1 else if s = 0 ∧ t = 2 then zeta12
      else if s = 0 ∧ t = 3 then 1 else if s = 0 ∧ t = 4 then zeta6
      else if s = 1 ∧ t = 2 then zeta12 else if s = 1 ∧ t = 3 then 1
      else if s = 1 ∧ t = 4 then zeta6 else if s = 2 ∧ t = 3 then zeta12
      else if s = 2 ∧ t = 4 then zeta12 else zeta6 := by
  have hsqrt := ex4_1_sqrt3_bounds
  fin_cases s <;> fin_cases t <;> dsimp only <;> try exact absurd hst (by decide)
  · simp [ex4_1_auxMaxCircle_of_adj ex4_1_phi (by decide : ex4_1_graph.Adj 0 1), ex4_1_edgeGainDir]
  · refine ex4_1_auxMaxCircle_len2 ex4_1_phi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) zeta12 zeta12⁻¹
      (fun v h1 h2 ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
          simp [ex4_1_edgeGainDir])
      ⟨1, by decide, by decide, by simp [ex4_1_edgeGainDir]⟩
      (Or.inr ⟨by rw [Circle.coe_inv_eq_conj, Complex.conj_re],
        by rw [Circle.coe_inv_eq_conj, Complex.conj_im, zeta12_im]; norm_num⟩)
  · simp [ex4_1_auxMaxCircle_of_adj ex4_1_phi (by decide : ex4_1_graph.Adj 0 3), ex4_1_edgeGainDir]
  · simp [ex4_1_auxMaxCircle_of_adj ex4_1_phi (by decide : ex4_1_graph.Adj 0 4), ex4_1_edgeGainDir]
  · simp [ex4_1_auxMaxCircle_of_adj ex4_1_phi (by decide : ex4_1_graph.Adj 1 2), ex4_1_edgeGainDir]
  · refine ex4_1_auxMaxCircle_len2 ex4_1_phi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) 1 zeta6
      (fun v h1 _ ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) |
          simp [ex4_1_edgeGainDir, zeta12_mul_zeta12])
      ⟨0, by decide, by decide, by simp [ex4_1_edgeGainDir]⟩
      (Or.inl (by rw [Circle.coe_one, Complex.one_re, zeta6_re]; norm_num))
  · refine ex4_1_auxMaxCircle_len2 ex4_1_phi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) zeta6 zeta6
      (fun v _ h2 ↦ by
        fin_cases v <;> first | exact absurd h2 (by decide) | simp [ex4_1_edgeGainDir])
      ⟨0, by decide, by decide, by simp [ex4_1_edgeGainDir]⟩ (complexLexLE_refl _)
  · simp [ex4_1_auxMaxCircle_of_adj ex4_1_phi (by decide : ex4_1_graph.Adj 2 3), ex4_1_edgeGainDir]
  · refine ex4_1_auxMaxCircle_len3 ex4_1_phi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) zeta12 (Circle.exp (Real.pi / 2))
      (fun v w h1 h2 h3 ↦ by
        fin_cases v <;> fin_cases w <;> first
          | exact absurd h1 (by decide) | exact absurd h2 (by decide)
          | exact absurd h3 (by decide)
          | simp [ex4_1_edgeGainDir, zeta12_inv_mul_zeta6, zeta12_mul_zeta6])
      ⟨1, 0, by decide, by decide, by decide, by simp [ex4_1_edgeGainDir, zeta12_inv_mul_zeta6]⟩
      (Or.inl (by
        have hexp : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) =
            Complex.exp (↑(Real.pi / 2) * Complex.I) := Circle.coe_exp (Real.pi / 2)
        rw [hexp, Complex.exp_ofReal_mul_I]
        simp only [Complex.add_re, Complex.ofReal_re, Real.cos_pi_div_two, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          zeta12_re]
        linarith [hsqrt.1]))
  · refine ex4_1_auxMaxCircle_len2 ex4_1_phi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) zeta6 zeta6
      (fun v h1 h2 ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
          simp [ex4_1_edgeGainDir])
      ⟨0, by decide, by decide, by simp [ex4_1_edgeGainDir]⟩ (complexLexLE_refl _)

/-- `ex4_1_phi` is not vertex-ordering independent (`D_max^<(Φ) ≠ D_max^{<_r}(Φ)` at `(0, 2)`). -/
theorem ex4_1_not_isOrderingIndependent : ¬ IsOrderingIndependent ex4_1_phi := by
  intro hord
  have hmat := ((isOrderingIndependent_iff ex4_1_phi).mp hord).1
  have hmax :
      maxGainDistMatrix ex4_1_phi 0 2 =
        @maxGainDistMatrix (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 0 2 := by
    rw [hmat]
  have h02_lt : auxMaxCircle ex4_1_phi 0 2 = zeta12 := by
    simpa using auxMaxCircle_ex4_1_phi_lt (by decide : (0 : Fin 5) < 2)
  have hd20 : ex4_1_graph.dist 2 0 = 2 := by simp only [ex4_1_graph_dist]; decide
  have h20_dual :
      @auxMaxCircle (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 2 0 = zeta12 := by
    refine @auxMaxCircle_eq_of_le_two (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph
      ex4_1_graph_connected ex4_1_phi 2 0 (by decide) zeta12 zeta12⁻¹ (fun p hp ↦ ?_) ?_
      (Or.inr ⟨by rw [Circle.coe_inv_eq_conj, Complex.conj_re],
        by rw [Circle.coe_inv_eq_conj, Complex.conj_im, zeta12_im]; norm_num⟩)
    · rw [mem_shortestWalkFinset_iff, hd20] at hp
      cases p with
      | @cons _ v _ h1 q => cases q with
        | nil => simp at hp
        | cons h2 r => cases r with
          | nil =>
            change ex4_1_phi.toFun 2 v h1 * (ex4_1_phi.toFun v 0 h2 * 1) = zeta12 ∨
              ex4_1_phi.toFun 2 v h1 * (ex4_1_phi.toFun v 0 h2 * 1) = zeta12⁻¹
            fin_cases v <;> first | exact absurd h1 (by decide) | simp [ex4_1_edgeGainDir]
          | cons _ _ => simp at hp
    · exact ⟨.cons (by decide : ex4_1_graph.Adj 2 3) (.cons (by decide : ex4_1_graph.Adj 3 0) .nil),
        (mem_shortestWalkFinset_iff _ _).mpr (by simp [hd20]),
        by simp [ex4_1_edgeGainDir]⟩
  have h02_dual :
      @auxMaxCircle (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 0 2 =
        zeta12⁻¹ := by
    rw [@auxMaxCircle_symm (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 2 0,
      h20_dual]
  have hd02 : (ex4_1_graph.dist 0 2 : ℂ) ≠ 0 := by
    have : ex4_1_graph.dist 0 2 = 2 := by rw [ex4_1_graph_dist]; decide
    rw [this]; norm_num
  rw [maxGainDistMatrix_apply,
    @maxGainDistMatrix_apply (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 0 2]
    at hmax
  have h02_eq :
      auxMaxGain ex4_1_phi 0 2 =
        @auxMaxGain (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 0 2 :=
    mul_right_cancel₀ hd02 hmax
  rw [auxMaxGain_of_ne ex4_1_phi (by decide),
    @auxMaxGain_of_ne (Fin 5) _ (reverseLinearOrder (Fin 5)) ex4_1_graph ex4_1_phi 0 2 (by decide),
    h02_lt, h02_dual] at h02_eq
  have him := congrArg Complex.im h02_eq
  simp only [Circle.coe_inv_eq_conj, Complex.conj_im, zeta12_im] at him
  norm_num at him

private lemma ex4_1_psi_edge (u v : Fin 5) (h : ex4_1_graph.Adj u v) :
    ex4_1_psi.toFun u v h =
      if u = 0 ∧ v = 1 then zeta6 else if u = 1 ∧ v = 0 then zeta6⁻¹
      else if u = 0 ∧ v = 4 then zeta6 else if u = 4 ∧ v = 0 then zeta6⁻¹
      else 1 := by
  change (ex4_1_potential u)⁻¹ * ex4_1_phi.toFun u v h * ex4_1_potential v = _
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd h (by decide)
    | simp [ex4_1_phi_apply, ex4_1_potential, ex4_1_edgeGainDir, ← zeta12_mul_zeta12, mul_assoc]

private lemma auxMaxCircle_ex4_1_psi_lt {s t : Fin 5} (hst : s < t) :
    auxMaxCircle ex4_1_psi s t =
      if s = 0 ∧ t = 1 then zeta6 else if s = 0 ∧ t = 2 then 1
      else if s = 0 ∧ t = 3 then 1 else if s = 0 ∧ t = 4 then zeta6
      else if s = 1 ∧ t = 2 then 1 else if s = 1 ∧ t = 3 then 1
      else if s = 1 ∧ t = 4 then 1 else if s = 2 ∧ t = 3 then 1
      else if s = 2 ∧ t = 4 then 1 else zeta6 := by
  fin_cases s <;> fin_cases t <;> simp only [Fin.reduceFinMk, Fin.isValue] at hst ⊢ <;>
    try exact absurd hst (by decide)
  · rw [ex4_1_auxMaxCircle_of_adj ex4_1_psi (by decide : ex4_1_graph.Adj 0 1), ex4_1_psi_edge]; simp
  · refine (ex4_1_auxMaxCircle_len2 ex4_1_psi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) 1 zeta6
      (fun v h1 h2 ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
          (rw [ex4_1_psi_edge _ _ h1, ex4_1_psi_edge _ _ h2]; simp))
      ⟨3, by decide, by decide, by rw [ex4_1_psi_edge, ex4_1_psi_edge]; simp⟩
      (Or.inl (by rw [Circle.coe_one, Complex.one_re, zeta6_re]; norm_num))).trans (by simp)
  · rw [ex4_1_auxMaxCircle_of_adj ex4_1_psi (by decide : ex4_1_graph.Adj 0 3), ex4_1_psi_edge]; simp
  · rw [ex4_1_auxMaxCircle_of_adj ex4_1_psi (by decide : ex4_1_graph.Adj 0 4), ex4_1_psi_edge]; simp
  · rw [ex4_1_auxMaxCircle_of_adj ex4_1_psi (by decide : ex4_1_graph.Adj 1 2), ex4_1_psi_edge]; simp
  · refine (ex4_1_auxMaxCircle_len2 ex4_1_psi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) 1 zeta6⁻¹
      (fun v h1 h2 ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) |
          (rw [ex4_1_psi_edge _ _ h1, ex4_1_psi_edge _ _ h2]; simp))
      ⟨2, by decide, by decide, by rw [ex4_1_psi_edge, ex4_1_psi_edge]; simp⟩
      (Or.inl (by rw [Circle.coe_inv_eq_conj, Complex.conj_re, Circle.coe_one, Complex.one_re,
        zeta6_re]; norm_num))).trans (by simp)
  · refine (ex4_1_auxMaxCircle_len2 ex4_1_psi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) 1 1
      (fun v h1 _ ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) |
          (rw [ex4_1_psi_edge _ _ h1, ex4_1_psi_edge]; simp))
      ⟨0, by decide, by decide, by rw [ex4_1_psi_edge, ex4_1_psi_edge]; simp⟩
      (complexLexLE_refl _)).trans (by simp)
  · rw [ex4_1_auxMaxCircle_of_adj ex4_1_psi (by decide : ex4_1_graph.Adj 2 3), ex4_1_psi_edge]; simp
  · refine (ex4_1_auxMaxCircle_len3 ex4_1_psi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) 1 zeta6
      (fun v w h1 h2 h3 ↦ by
        fin_cases v <;> fin_cases w <;> first
          | exact absurd h1 (by decide) | exact absurd h2 (by decide)
          | exact absurd h3 (by decide)
          | (rw [ex4_1_psi_edge _ _ h1, ex4_1_psi_edge _ _ h2, ex4_1_psi_edge _ _ h3]; simp))
      ⟨1, 0, by decide, by decide, by decide,
        by rw [ex4_1_psi_edge, ex4_1_psi_edge, ex4_1_psi_edge]; simp⟩
      (Or.inl (by rw [Circle.coe_one, Complex.one_re, zeta6_re]; norm_num))).trans (by simp)
  · refine (ex4_1_auxMaxCircle_len2 ex4_1_psi (by decide)
      (by simp only [ex4_1_graph_dist]; decide) zeta6 zeta6
      (fun v h1 h2 ↦ by
        fin_cases v <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
          (rw [ex4_1_psi_edge _ _ h1, ex4_1_psi_edge _ _ h2]; simp))
      ⟨0, by decide, by decide, by rw [ex4_1_psi_edge, ex4_1_psi_edge]; simp⟩
      (complexLexLE_refl _)).trans (by simp)

private lemma ex4_1_graph_dist_eval (u v : Fin 5) :
    ex4_1_graph.dist u v =
      (Matrix.of ![![0, 1, 2, 1, 1], ![1, 0, 1, 2, 2], ![2, 1, 0, 1, 3],
        ![1, 2, 1, 0, 2], ![1, 2, 3, 2, 0]] : Matrix (Fin 5) (Fin 5) ℕ) u v := by
  rw [ex4_1_graph_dist]
  fin_cases u <;> fin_cases v <;> decide

/-- Exact evaluation of `gainDistLapMax ex4_1_phi`. -/
theorem gainDistLapMax_ex4_1_phi_eq : gainDistLapMax ex4_1_phi = ex4_1_phi_matrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [gainDistLapMax_apply_self, ex4_1_graph_transmission]
    fin_cases i <;> simp [ex4_1_phi_matrix]
  · rw [gainDistLapMax_apply_of_ne ex4_1_phi hij]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [auxMaxCircle_ex4_1_phi_lt hlt, ex4_1_graph_dist_eval]
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hlt ⊢ <;>
        first | exact absurd hlt (by decide) | simp [ex4_1_phi_matrix]
    · exact absurd rfl hij
    · rw [auxMaxCircle_symm, auxMaxCircle_ex4_1_phi_lt hgt, ex4_1_graph_dist_eval]
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hgt ⊢ <;>
        first | exact absurd hgt (by decide) | simp [ex4_1_phi_matrix]

/-- Exact evaluation of `gainDistLapMax ex4_1_psi`. -/
theorem gainDistLapMax_ex4_1_psi_eq : gainDistLapMax ex4_1_psi = ex4_1_psi_matrix := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [gainDistLapMax_apply_self, ex4_1_graph_transmission]
    fin_cases i <;> simp [ex4_1_psi_matrix]
  · rw [gainDistLapMax_apply_of_ne ex4_1_psi hij]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [auxMaxCircle_ex4_1_psi_lt hlt, ex4_1_graph_dist_eval]
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hlt ⊢ <;>
        first | exact absurd hlt (by decide) | simp [ex4_1_psi_matrix]
    · exact absurd rfl hij
    · rw [auxMaxCircle_symm, auxMaxCircle_ex4_1_psi_lt hgt, ex4_1_graph_dist_eval]
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hgt ⊢ <;>
        first | exact absurd hgt (by decide) | simp [ex4_1_psi_matrix]

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, show (3 : Fin 4).1 = 3 from rfl,
    show (-1 : R) ^ 3 = -1 from by norm_num]
  ring

private lemma det_fin_five {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det +
      M 0 4 * (M.submatrix Fin.succ (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, show (3 : Fin 5).1 = 3 from rfl,
    show (4 : Fin 5).1 = 4 from rfl, show (-1 : R) ^ 3 = -1 from by norm_num,
    show (-1 : R) ^ 4 = 1 from by norm_num]
  ring

private lemma poly_C_zeta6_sq :
    (Polynomial.C (zeta6 : ℂ)) ^ 2 = Polynomial.C (zeta6 : ℂ) - 1 := by
  rw [← map_pow, coe_zeta6_sq, map_sub, map_one]

/-- Characteristic polynomial of `gainDistLapMax ex4_1_phi`:
`X^5 - 32 * X^4 + 377 * X^3 - 1950 * X^2 + 3828 * X - 534`. -/
theorem ex4_1_charpoly_phi :
    (gainDistLapMax ex4_1_phi).charpoly =
      X ^ 5 - 32 * X ^ 4 + 377 * X ^ 3 - 1950 * X ^ 2 + 3828 * X - 534 := by
  rw [gainDistLapMax_ex4_1_phi_eq]
  let d : Fin 5 → Circle := ![1, 1, zeta12, 1, zeta6]
  let U : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Fin 5) ℂ := Matrix.diagonal_circle_mem_unitaryGroup d
  let z : ℂ := (zeta6 : ℂ)
  let A' : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of
      ![![5, -1, -2, -1, -1], ![-1, 6, -1, -2, -2], ![-2, -1, 7, -z, -3],
        ![-1, -2, -(1 - z), 6, -2], ![-1, -2, -3, -2, 8]]
  have hconj : U * ex4_1_phi_matrix * Uᴴ = A' := by
    have hz12_sq : (zeta12 : ℂ) ^ 2 = z := by
      rw [sq, ← Circle.coe_mul, zeta12_mul_zeta12]
    have hm12 : (zeta12 : ℂ) * (zeta12 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero _)
    have hm6 : (zeta6 : ℂ) * (zeta6 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero _)
    have hinv6 : (zeta6 : ℂ)⁻¹ = 1 - z := by rw [← Circle.coe_inv, coe_zeta6_inv_eq]
    have hsq_inv : ((zeta12 : ℂ)⁻¹) ^ 2 = 1 - z := by
      rw [sq, ← Circle.coe_inv, ← Circle.coe_mul, ← mul_inv_rev, zeta12_mul_zeta12,
        coe_zeta6_inv_eq]
    ext i j
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;>
      dsimp only [U, d, A', ex4_1_phi_matrix, Matrix.of_apply, Pi.star_apply] <;>
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_one,
        Circle.coe_inv, map_one]
    all_goals first
      | linear_combination
      | linear_combination 2 * hm12
      | linear_combination 7 * hm12
      | linear_combination 2 * hm6
      | linear_combination 8 * hm6
      | linear_combination -2 * hm12
      | linear_combination -hm6
      | linear_combination -hm12
      | linear_combination -2 * hm6
      | linear_combination hz12_sq
      | linear_combination -hz12_sq
      | linear_combination 3 * (zeta6 : ℂ)⁻¹ * hz12_sq + 3 * hm6
      | linear_combination -hsq_inv
      | linear_combination -3 * (zeta6 : ℂ)⁻¹ * hz12_sq - 3 * hm6
      | linear_combination -3 * (zeta6 : ℂ) * hsq_inv + 3 * (zeta6 : ℂ) * hinv6 - 3 * hm6
  rw [← Matrix.charpoly_conj_unitary hU, hconj, Matrix.charpoly, det_fin_five]
  let cz : ℂ[X] := Polynomial.C z
  have hcz2 : cz ^ 2 = cz - 1 := poly_C_zeta6_sq
  simp only [det_fin_four, Matrix.submatrix_apply, A', Matrix.of_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Matrix.det_fin_three, Matrix.charmatrix_apply]
  norm_num [Fin.lt_def, Fin.ext_iff]
  simp only [map_ofNat]
  change _ = X ^ 5 - 32 * X ^ 4 + 377 * X ^ 3 - 1950 * X ^ 2 + 3828 * X - 534
  linear_combination (X ^ 3 - 19 * X ^ 2 + 112 * X - 202) * hcz2

/-- Characteristic polynomial of `gainDistLapMax ex4_1_psi`:
`X^5 - 32 * X^4 + 377 * X^3 - 1964 * X^2 + 4032 * X - 1262`. -/
theorem ex4_1_charpoly_psi :
    (gainDistLapMax ex4_1_psi).charpoly =
      X ^ 5 - 32 * X ^ 4 + 377 * X ^ 3 - 1964 * X ^ 2 + 4032 * X - 1262 := by
  rw [gainDistLapMax_ex4_1_psi_eq, Matrix.charpoly, det_fin_five]
  let cz : ℂ[X] := Polynomial.C (zeta6 : ℂ)
  have hcz2 : cz ^ 2 = cz - 1 := poly_C_zeta6_sq
  have hcz_inv : Polynomial.C ((zeta6 : ℂ)⁻¹) = 1 - cz := by
    rw [← Circle.coe_inv, coe_zeta6_inv_eq, map_sub, map_one]
  simp only [det_fin_four, Matrix.submatrix_apply, ex4_1_psi_matrix, Matrix.of_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Matrix.det_fin_three,
    Matrix.charmatrix_apply]
  norm_num [Fin.lt_def, Fin.ext_iff]
  simp only [map_ofNat, hcz_inv]
  change _ = X ^ 5 - 32 * X ^ 4 + 377 * X ^ 3 - 1964 * X ^ 2 + 4032 * X - 1262
  linear_combination
    (6 * X ^ 3 - 120 * X ^ 2 + 4 * X * cz ^ 2 - 4 * X * cz + 784 * X - 28 * cz ^ 2 +
      28 * cz - 1670) * hcz2

/-- **Switching without cospectrality (characteristic polynomials)**: switching-equivalent
non-compatible gain graphs `ex4_1_phi` and `ex4_1_psi` have distinct characteristic polynomials. -/
theorem ex4_1_charpoly_ne :
    (gainDistLapMax ex4_1_phi).charpoly ≠ (gainDistLapMax ex4_1_psi).charpoly := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  rw [ex4_1_charpoly_phi, ex4_1_charpoly_psi] at h0
  norm_num at h0

/-- **Switching without cospectrality (spectra)**: switching-equivalent non-compatible gain graphs
`ex4_1_phi` and `ex4_1_psi` have distinct complex spectra (`spectrum ℂ`). -/
theorem ex4_1_spectrum_ne :
    spectrum ℂ (gainDistLapMax ex4_1_phi) ≠ spectrum ℂ (gainDistLapMax ex4_1_psi) := by
  intro hspec
  have hdeg : 0 < (gainDistLapMax ex4_1_phi).charpoly.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨μ, hμ_root⟩ := Complex.exists_root hdeg
  have hμ_spec : μ ∈ spectrum ℂ (gainDistLapMax ex4_1_phi) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ_root
  rw [hspec] at hμ_spec
  have hμ_root' := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ_spec
  have hA : μ ^ 5 - 32 * μ ^ 4 + 377 * μ ^ 3 - 1950 * μ ^ 2 + 3828 * μ - 534 = 0 := by
    have h := congrArg (Polynomial.eval μ) ex4_1_charpoly_phi
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] at h
    exact h.symm.trans hμ_root.eq_zero
  have hB : μ ^ 5 - 32 * μ ^ 4 + 377 * μ ^ 3 - 1964 * μ ^ 2 + 4032 * μ - 1262 = 0 := by
    have h := congrArg (Polynomial.eval μ) ex4_1_charpoly_psi
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] at h
    exact h.symm.trans hμ_root'.eq_zero
  have hQ : 7 * μ ^ 2 - 102 * μ + 364 = 0 := by linear_combination (hA - hB) / 2
  have hlin : 11188 * μ - 107443 = 0 := by
    linear_combination (2401 / 2 : ℂ) * hA -
      ((343 * μ ^ 3 - 5978 * μ ^ 2 + 24367 * μ - 2932) / 2) * hQ
  have hcon : (3758983991 : ℂ) = 0 := by
    linear_combination (11188 ^ 2 : ℂ) * hQ - (78316 * μ - 389075) * hlin
  norm_num at hcon

/-- **Printed-matrix comparison for `ex4_1_psi`**: `ex4_1_psi_printed_matrix` differs from
`gainDistLapMax ex4_1_psi` at entries `(0, 2)` and `(2, 4)` (and their conjugates `(2, 0)` and
`(4, 2)`). -/
theorem ex4_1_psi_printed_discrepancy :
    gainDistLapMax ex4_1_psi ≠ ex4_1_psi_printed_matrix ∧
      gainDistLapMax ex4_1_psi 0 2 = -2 ∧
      ex4_1_psi_printed_matrix 0 2 = -2 * (zeta6 : ℂ) ∧
      gainDistLapMax ex4_1_psi 0 2 ≠ ex4_1_psi_printed_matrix 0 2 ∧
      gainDistLapMax ex4_1_psi 2 4 = -3 ∧
      ex4_1_psi_printed_matrix 2 4 = -3 * (zeta6 : ℂ) ∧
      gainDistLapMax ex4_1_psi 2 4 ≠ ex4_1_psi_printed_matrix 2 4 := by
  have hz6_ne : (zeta6 : ℂ) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; rw [zeta6_re, Complex.one_re] at hre; norm_num at hre
  have h02 : gainDistLapMax ex4_1_psi 0 2 = -2 := by
    rw [gainDistLapMax_ex4_1_psi_eq]; simp [ex4_1_psi_matrix]
  have h02p : ex4_1_psi_printed_matrix 0 2 = -2 * (zeta6 : ℂ) := by
    simp [ex4_1_psi_printed_matrix]
  have h24 : gainDistLapMax ex4_1_psi 2 4 = -3 := by
    rw [gainDistLapMax_ex4_1_psi_eq]; simp [ex4_1_psi_matrix]
  have h24p : ex4_1_psi_printed_matrix 2 4 = -3 * (zeta6 : ℂ) := by
    simp [ex4_1_psi_printed_matrix]
  have h02_ne : gainDistLapMax ex4_1_psi 0 2 ≠ ex4_1_psi_printed_matrix 0 2 := by
    rw [h02, h02p]; intro h; exact hz6_ne (by linear_combination h / 2)
  have h24_ne : gainDistLapMax ex4_1_psi 2 4 ≠ ex4_1_psi_printed_matrix 2 4 := by
    rw [h24, h24p]; intro h; exact hz6_ne (by linear_combination h / 3)
  exact ⟨fun h ↦ h02_ne (congr_fun₂ h 0 2), h02, h02p, h02_ne, h24, h24p, h24_ne⟩

/-- No complex unit gain on `ex4_1_graph` produces `ex4_1_psi_printed_matrix` as its maximum gain
distance Laplacian (the distance-1 entries force `ψ = ex4_1_psi`, whose `(0, 2)` entry is `-2`). -/
theorem ex4_1_no_unitGain_eq_printed_matrix :
    ¬ ∃ ψ : ex4_1_graph.UnitGain, gainDistLapMax ψ = ex4_1_psi_printed_matrix := by
  rintro ⟨ψ, hψ⟩
  have hpsi_eq : ψ = ex4_1_psi := by
    refine SimpleGraph.UnitGain.ext_apply_iff.mpr fun u v hadj ↦ ?_
    have huv : u ≠ v := hadj.ne
    have hdist : ex4_1_graph.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have h1 : gainDistLapMax ψ u v = -(ψ.toFun u v hadj : ℂ) := by
      rw [gainDistLapMax_apply_of_ne ψ huv, hdist, ex4_1_auxMaxCircle_of_adj ψ hadj]
      simp
    have h2 : gainDistLapMax ex4_1_psi u v = -(ex4_1_psi.toFun u v hadj : ℂ) := by
      rw [gainDistLapMax_apply_of_ne ex4_1_psi huv, hdist, ex4_1_auxMaxCircle_of_adj ex4_1_psi hadj]
      simp
    have hmat : ex4_1_psi_printed_matrix u v = ex4_1_psi_matrix u v := by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | simp [ex4_1_psi_printed_matrix, ex4_1_psi_matrix]
    have hent : gainDistLapMax ψ u v = gainDistLapMax ex4_1_psi u v := by
      rw [hψ, gainDistLapMax_ex4_1_psi_eq, hmat]
    rw [h1, h2, neg_inj] at hent
    exact Circle.coe_inj.mp hent
  subst hpsi_eq
  exact ex4_1_psi_printed_discrepancy.1 hψ

end Example41

end Papers.arxiv_2507_21345

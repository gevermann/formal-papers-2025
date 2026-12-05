module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2509_21729.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Base Peeling Algorithm for Directed Densest Subgraph

Formalization of Section 3 ("The base algorithm") of
*New Parallel and Streaming Algorithms for Directed Densest Subgraph* (`arXiv:2509.21729`):

* **Lemma 3.1** (`lemma:existence`): `lemma_existence_self` and `lemma_existence` — the directed
  densest subgraph `(S*, T*)` satisfies `degLeft ≥ D/(2z)` on `S*` and `degRight ≥ Dz/2` on `T*`.
* **Lemma 3.2** (`lemma:approximation`): `lemma_approximation` — any nonempty induced subgraph
  satisfying those degree lower bounds has density at least `D/2`.
* **Algorithm 1** (`alg:base`): `algBase` — fixed-threshold iterative peeling with stopping rules.
* **Lemma 3.3** (unlabeled, `main.tex:513`): `lemma_base_iterations` — `algBase` executes at most
  `2 * ⌊log_{1+ε}(|S| + |T|)⌋ + 3` peeling iterations (`O(log_{1+ε} n)`).
* **Theorem 3.4** (`theorem:approx`): `theorem_approx` — for `D = ρ(S*, T*)` and
  `z = √(|S*| / |T*|)`, `algBase` outputs a `2(1+ε)`-approximate directed densest subgraph.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

section Lemmas31And32

variable {V : Type*}

/-- Elementary square-root inequality `√(1 - 1/k) ≤ 1 - 1/(2k)` for `k ≥ 1`. -/
private theorem sqrt_one_sub_inv_le {k : ℝ} (hk : 1 ≤ k) :
    Real.sqrt (1 - 1 / k) ≤ 1 - 1 / (2 * k) := by
  have hkpos : 0 < k := by linarith
  have hnonneg : 0 ≤ 1 - 1 / (2 * k) := by
    have : 1 / (2 * k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  rw [Real.sqrt_le_left hnonneg]
  have hsq : (1 - 1 / (2 * k)) ^ 2 - (1 - 1 / k) = 1 / (4 * k ^ 2) := by
    field_simp
    ring
  nlinarith [show (0 : ℝ) ≤ 1 / (4 * k ^ 2) by positivity]

/-- **Lemma 3.1 (`lemma:existence`, explicit form)**: in a directed densest subgraph `(S*, T*)`
with density `D = ρ(S*, T*)` and ratio `z = √(|S*| / |T*|)`, every `u ∈ S*` has
`degLeft G T* u ≥ D / (2z)` and every `v ∈ T*` has `degRight G S* v ≥ D * z / 2`. -/
theorem lemma_existence_self (G : Digraph V) {Sstar Tstar : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar) :
    let D := density G Sstar Tstar
    let z := ratio Sstar Tstar
    (∀ u ∈ Sstar, D / (2 * z) ≤ (degLeft G Tstar u : ℝ)) ∧
    (∀ v ∈ Tstar, D * z / 2 ≤ (degRight G Sstar v : ℝ)) := by
  classical
  intro D z
  have hS : Sstar.Nonempty := hstar.left_nonempty
  have hT : Tstar.Nonempty := hstar.right_nonempty
  have hSpos : (0 : ℝ) < Sstar.card := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < Tstar.card := Nat.cast_pos.mpr hT.card_pos
  have hDz : D / (2 * z) = ((edgesBetween G Sstar Tstar).card : ℝ) / (2 * (Sstar.card : ℝ)) := by
    rw [show D / (2 * z) = (D / z) / 2 by ring, density_div_ratio G hS hT]
    ring
  have hDz' : D * z / 2 = ((edgesBetween G Sstar Tstar).card : ℝ) / (2 * (Tstar.card : ℝ)) := by
    rw [density_mul_ratio G hS hT]
    ring
  constructor
  · intro u hu
    rw [hDz]
    by_cases h1 : Sstar.card = 1
    · have hSsing : Sstar = {u} := by
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simp only [mem_singleton] at hu
        rw [hu]
      have hdeg : (edgesBetween G Sstar Tstar).card = degLeft G Tstar u := by
        rw [← sum_degLeft_eq_card_edgesBetween, hSsing, sum_singleton]
      rw [h1, hdeg]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (degLeft G Tstar u)]
    · have h2 : 2 ≤ Sstar.card := by
        have := hS.card_pos
        omega
      have hcard_erase : ((Sstar.erase u).card : ℝ) = (Sstar.card : ℝ) - 1 := by
        rw [card_erase_of_mem hu, Nat.cast_sub hS.card_pos, Nat.cast_one]
      have hE_erase : ((edgesBetween G (Sstar.erase u) Tstar).card : ℝ) =
          ((edgesBetween G Sstar Tstar).card : ℝ) - (degLeft G Tstar u : ℝ) := by
        have := card_edgesBetween_erase_left G (T := Tstar) hu
        have hcast : ((edgesBetween G (Sstar.erase u) Tstar).card : ℝ) +
            (degLeft G Tstar u : ℝ) = ((edgesBetween G Sstar Tstar).card : ℝ) := by
          exact_mod_cast this
        linarith
      have hle := hstar.le_density (Sstar.erase u) Tstar
      rw [density_eq, density_eq, hcard_erase, hE_erase] at hle
      have hS1pos : (0 : ℝ) < (Sstar.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Sstar.card := by exact_mod_cast h2
        linarith
      have hsq1 : 0 < Real.sqrt (((Sstar.card : ℝ) - 1) * (Tstar.card : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos hS1pos hTpos)
      have hsq2 : 0 < Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
      rw [div_le_div_iff₀ hsq1 hsq2] at hle
      have hratio : Real.sqrt (((Sstar.card : ℝ) - 1) * (Tstar.card : ℝ)) /
          Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) =
          Real.sqrt (1 - 1 / (Sstar.card : ℝ)) := by
        rw [Real.sqrt_mul hS1pos.le, Real.sqrt_mul hSpos.le,
          mul_div_mul_right _ _ (Real.sqrt_pos.mpr hTpos).ne',
          ← Real.sqrt_div hS1pos.le,
          show ((Sstar.card : ℝ) - 1) / (Sstar.card : ℝ) = 1 - 1 / (Sstar.card : ℝ) by
            field_simp [hSpos.ne']]
      have hmul : ((edgesBetween G Sstar Tstar).card : ℝ) - (degLeft G Tstar u : ℝ) ≤
          Real.sqrt (1 - 1 / (Sstar.card : ℝ)) * ((edgesBetween G Sstar Tstar).card : ℝ) := by
        rw [← hratio]
        have hdiv := (le_div_iff₀ hsq2).mpr hle
        linarith [show ((edgesBetween G Sstar Tstar).card : ℝ) *
            Real.sqrt (((Sstar.card : ℝ) - 1) * (Tstar.card : ℝ)) /
            Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) =
          (Real.sqrt (((Sstar.card : ℝ) - 1) * (Tstar.card : ℝ)) /
            Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ))) *
            ((edgesBetween G Sstar Tstar).card : ℝ) by ring]
      have hsqrt_bound :=
        sqrt_one_sub_inv_le (show (1 : ℝ) ≤ Sstar.card by exact_mod_cast hS.card_pos)
      have hE_nonneg : (0 : ℝ) ≤ (edgesBetween G Sstar Tstar).card := Nat.cast_nonneg _
      have hstep : Real.sqrt (1 - 1 / (Sstar.card : ℝ)) * ((edgesBetween G Sstar Tstar).card : ℝ) ≤
          (1 - 1 / (2 * (Sstar.card : ℝ))) * ((edgesBetween G Sstar Tstar).card : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_bound hE_nonneg
      have hfinal : ((edgesBetween G Sstar Tstar).card : ℝ) - (degLeft G Tstar u : ℝ) ≤
          ((edgesBetween G Sstar Tstar).card : ℝ) -
            ((edgesBetween G Sstar Tstar).card : ℝ) / (2 * (Sstar.card : ℝ)) := by
        linarith [show (1 - 1 / (2 * (Sstar.card : ℝ))) * ((edgesBetween G Sstar Tstar).card : ℝ) =
          ((edgesBetween G Sstar Tstar).card : ℝ) -
            ((edgesBetween G Sstar Tstar).card : ℝ) / (2 * (Sstar.card : ℝ)) by ring]
      linarith
  · intro v hv
    rw [hDz']
    by_cases h1 : Tstar.card = 1
    · have hTsing : Tstar = {v} := by
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        simp only [mem_singleton] at hv
        rw [hv]
      have hdeg : (edgesBetween G Sstar Tstar).card = degRight G Sstar v := by
        rw [← sum_degRight_eq_card_edgesBetween, hTsing, sum_singleton]
      rw [h1, hdeg]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (degRight G Sstar v)]
    · have h2 : 2 ≤ Tstar.card := by
        have := hT.card_pos
        omega
      have hcard_erase : ((Tstar.erase v).card : ℝ) = (Tstar.card : ℝ) - 1 := by
        rw [card_erase_of_mem hv, Nat.cast_sub hT.card_pos, Nat.cast_one]
      have hE_erase : ((edgesBetween G Sstar (Tstar.erase v)).card : ℝ) =
          ((edgesBetween G Sstar Tstar).card : ℝ) - (degRight G Sstar v : ℝ) := by
        have := card_edgesBetween_erase_right G (S := Sstar) hv
        have hcast : ((edgesBetween G Sstar (Tstar.erase v)).card : ℝ) +
            (degRight G Sstar v : ℝ) = ((edgesBetween G Sstar Tstar).card : ℝ) := by
          exact_mod_cast this
        linarith
      have hle := hstar.le_density Sstar (Tstar.erase v)
      rw [density_eq, density_eq, hcard_erase, hE_erase] at hle
      have hT1pos : (0 : ℝ) < (Tstar.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Tstar.card := by exact_mod_cast h2
        linarith
      have hsq1 : 0 < Real.sqrt ((Sstar.card : ℝ) * ((Tstar.card : ℝ) - 1)) :=
        Real.sqrt_pos.mpr (mul_pos hSpos hT1pos)
      have hsq2 : 0 < Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
      rw [div_le_div_iff₀ hsq1 hsq2] at hle
      have hratio : Real.sqrt ((Sstar.card : ℝ) * ((Tstar.card : ℝ) - 1)) /
          Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) =
          Real.sqrt (1 - 1 / (Tstar.card : ℝ)) := by
        rw [Real.sqrt_mul hSpos.le, Real.sqrt_mul hSpos.le,
          mul_div_mul_left _ _ (Real.sqrt_pos.mpr hSpos).ne',
          ← Real.sqrt_div hT1pos.le,
          show ((Tstar.card : ℝ) - 1) / (Tstar.card : ℝ) = 1 - 1 / (Tstar.card : ℝ) by
            field_simp [hTpos.ne']]
      have hmul : ((edgesBetween G Sstar Tstar).card : ℝ) - (degRight G Sstar v : ℝ) ≤
          Real.sqrt (1 - 1 / (Tstar.card : ℝ)) * ((edgesBetween G Sstar Tstar).card : ℝ) := by
        rw [← hratio]
        have hdiv := (le_div_iff₀ hsq2).mpr hle
        linarith [show ((edgesBetween G Sstar Tstar).card : ℝ) *
            Real.sqrt ((Sstar.card : ℝ) * ((Tstar.card : ℝ) - 1)) /
            Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) =
          (Real.sqrt ((Sstar.card : ℝ) * ((Tstar.card : ℝ) - 1)) /
            Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ))) *
            ((edgesBetween G Sstar Tstar).card : ℝ) by ring]
      have hsqrt_bound :=
        sqrt_one_sub_inv_le (show (1 : ℝ) ≤ Tstar.card by exact_mod_cast hT.card_pos)
      have hE_nonneg : (0 : ℝ) ≤ (edgesBetween G Sstar Tstar).card := Nat.cast_nonneg _
      have hstep : Real.sqrt (1 - 1 / (Tstar.card : ℝ)) * ((edgesBetween G Sstar Tstar).card : ℝ) ≤
          (1 - 1 / (2 * (Tstar.card : ℝ))) * ((edgesBetween G Sstar Tstar).card : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_bound hE_nonneg
      have hfinal : ((edgesBetween G Sstar Tstar).card : ℝ) - (degRight G Sstar v : ℝ) ≤
          ((edgesBetween G Sstar Tstar).card : ℝ) -
            ((edgesBetween G Sstar Tstar).card : ℝ) / (2 * (Tstar.card : ℝ)) := by
        linarith [show (1 - 1 / (2 * (Tstar.card : ℝ))) * ((edgesBetween G Sstar Tstar).card : ℝ) =
          ((edgesBetween G Sstar Tstar).card : ℝ) -
            ((edgesBetween G Sstar Tstar).card : ℝ) / (2 * (Tstar.card : ℝ)) by ring]
      linarith

/-- **Lemma 3.1 (`lemma:existence`, existential form)**: there exists a nonempty induced subgraph
`(S, T)` whose left vertices have degree at least `D/(2z)` and whose right vertices have degree
at least `Dz/2`. -/
theorem lemma_existence (G : Digraph V) {Sstar Tstar : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar) :
    let D := density G Sstar Tstar
    let z := ratio Sstar Tstar
    ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧
      (∀ u ∈ S, D / (2 * z) ≤ (degLeft G T u : ℝ)) ∧
      (∀ v ∈ T, D * z / 2 ≤ (degRight G S v : ℝ)) :=
  ⟨Sstar, Tstar, hstar.left_nonempty, hstar.right_nonempty, lemma_existence_self G hstar⟩

/-- General density lower bound from left and right minimum degree conditions (parameterized by
arbitrary `D ≥ 0` and `z > 0`). -/
theorem density_ge_half_of_min_degrees (G : Digraph V) {S T : Finset V} {D z : ℝ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hD : 0 ≤ D) (hz : 0 < z)
    (hdegS : ∀ u ∈ S, D / (2 * z) ≤ (degLeft G T u : ℝ))
    (hdegT : ∀ v ∈ T, D * z / 2 ≤ (degRight G S v : ℝ)) :
    D / 2 ≤ density G S T := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hsqpos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
  have hE1 : (S.card : ℝ) * (D / (2 * z)) ≤ ((edgesBetween G S T).card : ℝ) := by
    rw [← sum_degLeft_eq_card_edgesBetween, Nat.cast_sum]
    calc (S.card : ℝ) * (D / (2 * z))
        = ∑ _u ∈ S, (D / (2 * z)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ S, (degLeft G T u : ℝ) := sum_le_sum fun u hu ↦ hdegS u hu
  have hE2 : (T.card : ℝ) * (D * z / 2) ≤ ((edgesBetween G S T).card : ℝ) := by
    rw [← sum_degRight_eq_card_edgesBetween, Nat.cast_sum]
    calc (T.card : ℝ) * (D * z / 2)
        = ∑ _v ∈ T, (D * z / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, (degRight G S v : ℝ) := sum_le_sum fun v hv ↦ hdegT v hv
  rw [le_density_iff G hS hT]
  rcases le_total (z ^ 2 * (T.card : ℝ)) (S.card : ℝ) with hcase | hcase
  · have hstep : D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤
        (S.card : ℝ) * (D / (2 * z)) := by
      have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ (S.card : ℝ) / z := by
        rw [Real.sqrt_le_left (by positivity)]
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hz)]
        nlinarith
      calc D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
          ≤ D / 2 * ((S.card : ℝ) / z) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (S.card : ℝ) * (D / (2 * z)) := by ring
    exact hstep.trans hE1
  · have hstep : D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤
        (T.card : ℝ) * (D * z / 2) := by
      have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ z * (T.card : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      calc D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
          ≤ D / 2 * (z * (T.card : ℝ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (T.card : ℝ) * (D * z / 2) := by ring
    exact hstep.trans hE2

/-- **Lemma 3.2 (`lemma:approximation`)**: any nonempty induced subgraph `(S, T)` with
`degLeft G T u ≥ D/(2z)` for all `u ∈ S` and `degRight G S v ≥ Dz/2` for all `v ∈ T`
has density at least `D/2`, i.e., is a `2`-approximation of the directed densest subgraph. -/
theorem lemma_approximation (G : Digraph V) {Sstar Tstar S T : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar) (hS : S.Nonempty) (hT : T.Nonempty)
    (hdegS : ∀ u ∈ S, density G Sstar Tstar / (2 * ratio Sstar Tstar) ≤ (degLeft G T u : ℝ))
    (hdegT : ∀ v ∈ T, density G Sstar Tstar * ratio Sstar Tstar / 2 ≤ (degRight G S v : ℝ)) :
    density G Sstar Tstar / 2 ≤ density G S T ∧ IsApproxDensestSubgraph G 2 S T := by
  have hden := density_ge_half_of_min_degrees G hS hT (density_nonneg G Sstar Tstar)
    (ratio_pos hstar.left_nonempty hstar.right_nonempty) hdegS hdegT
  refine ⟨hden, ?_⟩
  rw [isApproxDensestSubgraph_iff_of_isDensestSubgraph hstar]
  exact ⟨hS, hT, by linarith⟩

end Lemmas31And32

section Algorithm1

variable {V : Type*}

/-- Output of Algorithm 1 (`alg:base`): final vertex subsets `(left, right)` and the number of
peeling iterations executed (`iters`). -/
@[ext]
structure BaseAlgResult (V : Type*) where
  /-- Surviving left vertex subset `S`. -/
  left : Finset V
  /-- Surviving right vertex subset `T`. -/
  right : Finset V
  /-- Number of peeling iterations (while-loop iterations) executed before returning. -/
  iters : ℕ

/-- The set `A = {u ∈ S | degLeft G T u < k_S}` computed at Line 3 of Algorithm 1. -/
noncomputable def peelSetLeft (G : Digraph V) (S T : Finset V) (kS : ℝ) : Finset V :=
  let _ : DecidablePred (fun u ↦ (degLeft G T u : ℝ) < kS) :=
    Classical.decPred (fun u ↦ (degLeft G T u : ℝ) < kS)
  S.filter fun u ↦ (degLeft G T u : ℝ) < kS

/-- The set `B = {v ∈ T | degRight G S v < k_T}` computed at Line 4 of Algorithm 1. -/
noncomputable def peelSetRight (G : Digraph V) (S T : Finset V) (kT : ℝ) : Finset V :=
  let _ : DecidablePred (fun v ↦ (degRight G S v : ℝ) < kT) :=
    Classical.decPred (fun v ↦ (degRight G S v : ℝ) < kT)
  T.filter fun v ↦ (degRight G S v : ℝ) < kT

/-- Stopping predicate of Algorithm 1 (`alg:base`, Lines 5 and 7). -/
def baseStopCond (S T A B : Finset V) (ε z : ℝ) : Prop :=
  ((S.card : ℝ) ≥ z ^ 2 * (T.card : ℝ) ∧ (A.card : ℝ) ≤ ε / (1 + ε) * (S.card : ℝ)) ∨
  ((S.card : ℝ) ≤ z ^ 2 * (T.card : ℝ) ∧ (B.card : ℝ) ≤ ε / (1 + ε) * (T.card : ℝ))

/-- When `baseStopCond` fails and `ε > 0`, either `S \ A` shrinks by more than `1 + ε` or
`T \ B` shrinks by more than `1 + ε` (and in particular `|S \ A| + |T \ B| < |S| + |T|`). -/
private theorem card_peel_shrink_of_not_stop [DecidableEq V] {S T A B : Finset V} {ε z : ℝ}
    (hε : 0 < ε) (hA : A ⊆ S) (hB : B ⊆ T) (hnot : ¬baseStopCond S T A B ε z) :
    (((S.card : ℝ) ≥ z ^ 2 * (T.card : ℝ) ∧
        ((S \ A).card : ℝ) < (S.card : ℝ) / (1 + ε)) ∨
      ((S.card : ℝ) < z ^ 2 * (T.card : ℝ) ∧
        ((T \ B).card : ℝ) < (T.card : ℝ) / (1 + ε))) ∧
    (S \ A).card + (T \ B).card < S.card + T.card := by
  have h1ε : 0 < 1 + ε := by linarith
  have hcardA : ((S \ A).card : ℝ) = (S.card : ℝ) - (A.card : ℝ) := by
    rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
  have hcardB : ((T \ B).card : ℝ) = (T.card : ℝ) - (B.card : ℝ) := by
    rw [card_sdiff_of_subset hB, Nat.cast_sub (card_le_card hB)]
  have hSAle : (S \ A).card ≤ S.card := card_le_card sdiff_subset
  have hTBle : (T \ B).card ≤ T.card := card_le_card sdiff_subset
  rcases le_or_gt (z ^ 2 * (T.card : ℝ)) (S.card : ℝ) with hge | hlt
  · have hAgt : ε / (1 + ε) * (S.card : ℝ) < (A.card : ℝ) := by
      by_contra hle
      exact hnot (Or.inl ⟨hge, not_lt.mp hle⟩)
    have hSpos : (0 : ℝ) < S.card := by
      by_contra hle
      have h0 : S.card = 0 := by
        have : (S.card : ℝ) ≤ 0 := not_lt.mp hle
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ card_le_card hA)
      simp [h0, hA0] at hAgt
    have hshr : ((S \ A).card : ℝ) < (S.card : ℝ) / (1 + ε) := by
      rw [hcardA]
      have hid : (S.card : ℝ) - ε / (1 + ε) * (S.card : ℝ) = (S.card : ℝ) / (1 + ε) := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hltS : (S \ A).card < S.card := by
      have : ((S \ A).card : ℝ) < (S.card : ℝ) :=
        hshr.trans (div_lt_self hSpos (by linarith))
      exact_mod_cast this
    exact ⟨Or.inl ⟨hge, hshr⟩, by omega⟩
  · have hBgt : ε / (1 + ε) * (T.card : ℝ) < (B.card : ℝ) := by
      by_contra hle
      exact hnot (Or.inr ⟨hlt.le, not_lt.mp hle⟩)
    have hTpos : (0 : ℝ) < T.card := by
      by_contra hle
      have h0 : T.card = 0 := by
        have : (T.card : ℝ) ≤ 0 := not_lt.mp hle
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hB0 : B.card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ card_le_card hB)
      simp [h0, hB0] at hBgt
    have hshr : ((T \ B).card : ℝ) < (T.card : ℝ) / (1 + ε) := by
      rw [hcardB]
      have hid : (T.card : ℝ) - ε / (1 + ε) * (T.card : ℝ) = (T.card : ℝ) / (1 + ε) := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hltT : (T \ B).card < T.card := by
      have : ((T \ B).card : ℝ) < (T.card : ℝ) :=
        hshr.trans (div_lt_self hTpos (by linarith))
      exact_mod_cast this
    exact ⟨Or.inr ⟨hlt, hshr⟩, by omega⟩

/-- Internal well-founded loop of Algorithm 1 (`alg:base`). -/
private noncomputable def algBaseLoop [DecidableEq V] (G : Digraph V) (ε D z : ℝ)
    (hε : 0 < ε) (S T : Finset V) : BaseAlgResult V :=
  let kS := D / (2 * z)
  let kT := D * z / 2
  let A := peelSetLeft G S T kS
  let B := peelSetRight G S T kT
  let _ := Classical.propDecidable (baseStopCond S T A B ε z)
  if h : baseStopCond S T A B ε z then
    ⟨S, T, 1⟩
  else
    have hA : A ⊆ S := filter_subset _ S
    have hB : B ⊆ T := filter_subset _ T
    have _hdec : (S \ A).card + (T \ B).card < S.card + T.card :=
      (card_peel_shrink_of_not_stop hε hA hB h).2
    let res := algBaseLoop G ε D z hε (S \ A) (T \ B)
    ⟨res.left, res.right, res.iters + 1⟩
termination_by S.card + T.card

/-- **Algorithm 1 (`alg:base`)**: fixed-threshold peeling with stopping rules on bipartite input
`(S, T)` and parameters `ε > 0`, `D`, `z`. -/
noncomputable def algBase (G : Digraph V) (S T : Finset V) (ε D z : ℝ)
    (hε : 0 < ε) : BaseAlgResult V :=
  let _ : DecidableEq V := Classical.decEq V
  algBaseLoop G ε D z hε S T

/-- Step counts `cS`, `cT` of `S`-shrinking and `T`-shrinking iterations in `algBaseLoop`. -/
private theorem algBaseLoop_iters_decomp [DecidableEq V] (G : Digraph V) (ε D z : ℝ)
    (hε : 0 < ε) (S T : Finset V) :
    ∃ cS cT : ℕ,
      (algBaseLoop G ε D z hε S T).iters = cS + cT + 1 ∧
      (cS = 0 ∨ (1 + ε) ^ (cS - 1) ≤ (S.card : ℝ)) ∧
      (cT = 0 ∨ (1 + ε) ^ (cT - 1) ≤ (T.card : ℝ)) := by
  induction hn : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | ind m ih =>
    unfold algBaseLoop
    dsimp only
    set kS := D / (2 * z)
    set kT := D * z / 2
    set A := peelSetLeft G S T kS
    set B := peelSetRight G S T kT
    split_ifs with hstop
    · exact ⟨0, 0, rfl, Or.inl rfl, Or.inl rfl⟩
    · have hA : A ⊆ S := filter_subset _ S
      have hB : B ⊆ T := filter_subset _ T
      have hsh := card_peel_shrink_of_not_stop hε hA hB hstop
      have hlt : (S \ A).card + (T \ B).card < m := hn ▸ hsh.2
      obtain ⟨cS, cT, hiters, hSbound, hTbound⟩ := ih _ hlt (S \ A) (T \ B) rfl
      have h1ε : 0 < 1 + ε := by linarith
      have hSAle : ((S \ A).card : ℝ) ≤ (S.card : ℝ) :=
        Nat.cast_le.mpr (card_le_card sdiff_subset)
      have hTBle : ((T \ B).card : ℝ) ≤ (T.card : ℝ) :=
        Nat.cast_le.mpr (card_le_card sdiff_subset)
      rcases hsh.1 with ⟨_, hSshr⟩ | ⟨_, hTshr⟩
      · refine ⟨cS + 1, cT, by dsimp only; omega, Or.inr ?_, ?_⟩
        · rcases hSbound with rfl | hSb
          · simp only [add_tsub_cancel_right, pow_zero]
            have hSpos : 0 < S.card := by
              by_contra h0
              have h0' : S.card = 0 := by omega
              have hSA0 : (S \ A).card = 0 :=
                Nat.eq_zero_of_le_zero (h0' ▸ card_le_card sdiff_subset)
              simp [h0', hSA0] at hSshr
            exact Nat.one_le_cast.mpr hSpos
          · have hmul : (1 + ε) * ((S \ A).card : ℝ) < (S.card : ℝ) :=
              (lt_div_iff₀' h1ε).mp hSshr
            rcases Nat.eq_zero_or_pos cS with rfl | hcS
            · simp only [add_tsub_cancel_right, pow_zero]
              have hSpos : (0 : ℝ) < (S.card : ℝ) :=
                lt_of_le_of_lt (by positivity) hmul
              exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hSpos)
            · have hpow : (1 + ε) ^ cS = (1 + ε) * (1 + ε) ^ (cS - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hcS]
              simp only [add_tsub_cancel_right]
              rw [hpow]
              exact (mul_le_mul_of_nonneg_left hSb h1ε.le).trans hmul.le
        · rcases hTbound with rfl | hTb
          · exact Or.inl rfl
          · exact Or.inr (hTb.trans hTBle)
      · refine ⟨cS, cT + 1, by dsimp only; omega, ?_, Or.inr ?_⟩
        · rcases hSbound with rfl | hSb
          · exact Or.inl rfl
          · exact Or.inr (hSb.trans hSAle)
        · rcases hTbound with rfl | hTb
          · simp only [add_tsub_cancel_right, pow_zero]
            have hTpos : 0 < T.card := by
              by_contra h0
              have h0' : T.card = 0 := by omega
              have hTB0 : (T \ B).card = 0 :=
                Nat.eq_zero_of_le_zero (h0' ▸ card_le_card sdiff_subset)
              simp [h0', hTB0] at hTshr
            exact Nat.one_le_cast.mpr hTpos
          · have hmul : (1 + ε) * ((T \ B).card : ℝ) < (T.card : ℝ) :=
              (lt_div_iff₀' h1ε).mp hTshr
            rcases Nat.eq_zero_or_pos cT with rfl | hcT
            · simp only [add_tsub_cancel_right, pow_zero]
              have hTpos : (0 : ℝ) < (T.card : ℝ) :=
                lt_of_le_of_lt (by positivity) hmul
              exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hTpos)
            · have hpow : (1 + ε) ^ cT = (1 + ε) * (1 + ε) ^ (cT - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hcT]
              simp only [add_tsub_cancel_right]
              rw [hpow]
              exact (mul_le_mul_of_nonneg_left hTb h1ε.le).trans hmul.le

/-- **Lemma 3.3 (unlabeled, `main.tex:513`)**: Algorithm 1 (`alg:base`) executes at most
`2 * ⌊log_{1+ε}(|S| + |T|)⌋ + 3` peeling iterations, i.e., `O(log_{1+ε} n)` iterations. -/
theorem lemma_base_iterations (G : Digraph V) (S T : Finset V) (ε D z : ℝ) (hε : 0 < ε) :
    (algBase G S T ε D z hε).iters ≤
      2 * ⌊Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ)⌋₊ + 3 := by
  unfold algBase
  dsimp only
  obtain ⟨cS, cT, hiters, hSbound, hTbound⟩ :=
    @algBaseLoop_iters_decomp V (Classical.decEq V) G ε D z hε S T
  have h1ε : 1 < 1 + ε := by linarith
  have hlogS : cS ≤ ⌊Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ)⌋₊ + 1 := by
    rcases hSbound with rfl | hSb
    · omega
    · have hle : (1 + ε) ^ (cS - 1) ≤ ((S.card + T.card : ℕ) : ℝ) := by
        refine hSb.trans ?_
        exact_mod_cast Nat.le_add_right S.card T.card
      have hpos : (0 : ℝ) < ((S.card + T.card : ℕ) : ℝ) :=
        lt_of_lt_of_le (pow_pos (by linarith) _) hle
      have hlog : ((cS - 1 : ℕ) : ℝ) ≤ Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ) := by
        rw [Real.le_logb_iff_rpow_le h1ε hpos, Real.rpow_natCast]
        exact hle
      have hfl : cS - 1 ≤ ⌊Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ)⌋₊ :=
        Nat.le_floor hlog
      omega
  have hlogT : cT ≤ ⌊Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ)⌋₊ + 1 := by
    rcases hTbound with rfl | hTb
    · omega
    · have hle : (1 + ε) ^ (cT - 1) ≤ ((S.card + T.card : ℕ) : ℝ) := by
        refine hTb.trans ?_
        exact_mod_cast Nat.le_add_left T.card S.card
      have hpos : (0 : ℝ) < ((S.card + T.card : ℕ) : ℝ) :=
        lt_of_lt_of_le (pow_pos (by linarith) _) hle
      have hlog : ((cT - 1 : ℕ) : ℝ) ≤ Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ) := by
        rw [Real.le_logb_iff_rpow_le h1ε hpos, Real.rpow_natCast]
        exact hle
      have hfl : cT - 1 ≤ ⌊Real.logb (1 + ε) ((S.card + T.card : ℕ) : ℝ)⌋₊ :=
        Nat.le_floor hlog
      omega
  omega

/-- Loop invariant of `algBaseLoop`: if `(H_S, H_T) ⊆ (S, T)` satisfies the degree lower bounds
`kS = D/(2z)` and `kT = Dz/2`, then the output `(S', T')` contains `(H_S, H_T)` and satisfies
`baseStopCond`. -/
private theorem algBaseLoop_spec [DecidableEq V] (G : Digraph V) (ε D z : ℝ) (hε : 0 < ε)
    {HS HT S T : Finset V} (hHS : HS ⊆ S) (hHT : HT ⊆ T)
    (hdegHS : ∀ u ∈ HS, D / (2 * z) ≤ (degLeft G HT u : ℝ))
    (hdegHT : ∀ v ∈ HT, D * z / 2 ≤ (degRight G HS v : ℝ)) :
    let res := algBaseLoop G ε D z hε S T
    HS ⊆ res.left ∧ HT ⊆ res.right ∧
    baseStopCond res.left res.right
      (peelSetLeft G res.left res.right (D / (2 * z)))
      (peelSetRight G res.left res.right (D * z / 2)) ε z := by
  induction hn : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | ind m ih =>
    unfold algBaseLoop
    dsimp only
    set kS := D / (2 * z)
    set kT := D * z / 2
    set A := peelSetLeft G S T kS
    set B := peelSetRight G S T kT
    split_ifs with hstop
    · exact ⟨hHS, hHT, hstop⟩
    · have hA : A ⊆ S := filter_subset _ S
      have hB : B ⊆ T := filter_subset _ T
      have hsh := card_peel_shrink_of_not_stop hε hA hB hstop
      have hlt : (S \ A).card + (T \ B).card < m := hn ▸ hsh.2
      have hHS' : HS ⊆ S \ A := by
        intro u hu
        rw [mem_sdiff]
        refine ⟨hHS hu, ?_⟩
        simp only [A, peelSetLeft, mem_filter, not_and, not_lt]
        intro _
        exact (hdegHS u hu).trans (Nat.cast_le.mpr (degLeft_mono hHT u))
      have hHT' : HT ⊆ T \ B := by
        intro v hv
        rw [mem_sdiff]
        refine ⟨hHT hv, ?_⟩
        simp only [B, peelSetRight, mem_filter, not_and, not_lt]
        intro _
        exact (hdegHT v hv).trans (Nat.cast_le.mpr (degRight_mono hHS v))
      exact ih _ hlt hHS' hHT' rfl

/-- Density lower bound whenever `(S, T)` is nonempty and satisfies `baseStopCond` with `kS, kT`. -/
theorem density_of_baseStopCond (G : Digraph V) {S T : Finset V} {ε D z : ℝ}
    (hε : 0 < ε) (hD : 0 ≤ D) (hz : 0 < z) (hS : S.Nonempty) (hT : T.Nonempty)
    (hstop : baseStopCond S T (peelSetLeft G S T (D / (2 * z)))
      (peelSetRight G S T (D * z / 2)) ε z) :
    D / (2 * (1 + ε)) ≤ density G S T := by
  classical
  have h1ε : 0 < 1 + ε := by linarith
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hsqpos : 0 < Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
  rw [le_density_iff G hS hT]
  rcases hstop with ⟨hge, hAle⟩ | ⟨hle, hBle⟩
  · set A := peelSetLeft G S T (D / (2 * z))
    have hAsub : A ⊆ S := filter_subset _ S
    have hSAcard : (S.card : ℝ) / (1 + ε) ≤ ((S \ A).card : ℝ) := by
      rw [card_sdiff_of_subset hAsub, Nat.cast_sub (card_le_card hAsub)]
      have hid : (S.card : ℝ) - ε / (1 + ε) * (S.card : ℝ) = (S.card : ℝ) / (1 + ε) := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hE : ((S \ A).card : ℝ) * (D / (2 * z)) ≤ ((edgesBetween G S T).card : ℝ) := by
      rw [← sum_degLeft_eq_card_edgesBetween, Nat.cast_sum]
      calc ((S \ A).card : ℝ) * (D / (2 * z))
          = ∑ _u ∈ S \ A, (D / (2 * z)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S \ A, (degLeft G T u : ℝ) := by
            refine sum_le_sum fun u hu ↦ ?_
            rw [mem_sdiff] at hu
            have hnot : ¬((degLeft G T u : ℝ) < D / (2 * z)) := by
              intro hlt
              exact hu.2 (by simp [A, peelSetLeft, hu.1, hlt])
            exact not_lt.mp hnot
        _ ≤ ∑ u ∈ S, (degLeft G T u : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ (S.card : ℝ) / z := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (sq_pos_of_pos hz)]
      nlinarith
    calc D / (2 * (1 + ε)) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
        ≤ D / (2 * (1 + ε)) * ((S.card : ℝ) / z) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((S.card : ℝ) / (1 + ε)) * (D / (2 * z)) := by field_simp [h1ε.ne', hz.ne']
      _ ≤ ((S \ A).card : ℝ) * (D / (2 * z)) :=
          mul_le_mul_of_nonneg_right hSAcard (by positivity)
      _ ≤ ((edgesBetween G S T).card : ℝ) := hE
  · set B := peelSetRight G S T (D * z / 2)
    have hBsub : B ⊆ T := filter_subset _ T
    have hTBcard : (T.card : ℝ) / (1 + ε) ≤ ((T \ B).card : ℝ) := by
      rw [card_sdiff_of_subset hBsub, Nat.cast_sub (card_le_card hBsub)]
      have hid : (T.card : ℝ) - ε / (1 + ε) * (T.card : ℝ) = (T.card : ℝ) / (1 + ε) := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hE : ((T \ B).card : ℝ) * (D * z / 2) ≤ ((edgesBetween G S T).card : ℝ) := by
      rw [← sum_degRight_eq_card_edgesBetween, Nat.cast_sum]
      calc ((T \ B).card : ℝ) * (D * z / 2)
          = ∑ _v ∈ T \ B, (D * z / 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ T \ B, (degRight G S v : ℝ) := by
            refine sum_le_sum fun v hv ↦ ?_
            rw [mem_sdiff] at hv
            have hnot : ¬((degRight G S v : ℝ) < D * z / 2) := by
              intro hlt
              exact hv.2 (by simp [B, peelSetRight, hv.1, hlt])
            exact not_lt.mp hnot
        _ ≤ ∑ v ∈ T, (degRight G S v : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ z * (T.card : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc D / (2 * (1 + ε)) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
        ≤ D / (2 * (1 + ε)) * (z * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((T.card : ℝ) / (1 + ε)) * (D * z / 2) := by field_simp [h1ε.ne']
      _ ≤ ((T \ B).card : ℝ) * (D * z / 2) :=
          mul_le_mul_of_nonneg_right hTBcard (by positivity)
      _ ≤ ((edgesBetween G S T).card : ℝ) := hE

/-- **Theorem 3.4 (`theorem:approx`)**: for a directed densest subgraph `(S*, T*)` contained in
the initial vertex sets `(S₀, T₀)` (in particular `S₀ = T₀ = Finset.univ`), with
`D = ρ(S*, T*)` and `z = √(|S*| / |T*|)`, Algorithm 1 (`algBase`) outputs a
`2(1+ε)`-approximate directed densest subgraph. -/
theorem theorem_approx (G : Digraph V) {Sstar Tstar S₀ T₀ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hS₀ : Sstar ⊆ S₀) (hT₀ : Tstar ⊆ T₀) {ε : ℝ} (hε : 0 < ε) :
    let res := algBase G S₀ T₀ ε (density G Sstar Tstar) (ratio Sstar Tstar) hε
    IsApproxDensestSubgraph G (2 * (1 + ε)) res.left res.right := by
  classical
  intro res
  obtain ⟨hdegS, hdegT⟩ := lemma_existence_self G hstar
  have hspec := algBaseLoop_spec G ε (density G Sstar Tstar) (ratio Sstar Tstar) hε
    hS₀ hT₀ hdegS hdegT
  have hresL : res.left = (algBaseLoop G ε (density G Sstar Tstar)
      (ratio Sstar Tstar) hε S₀ T₀).left := rfl
  have hresR : res.right = (algBaseLoop G ε (density G Sstar Tstar)
      (ratio Sstar Tstar) hε S₀ T₀).right := rfl
  rw [hresL, hresR]
  have hS_ne : (algBaseLoop G ε (density G Sstar Tstar)
      (ratio Sstar Tstar) hε S₀ T₀).left.Nonempty := hstar.left_nonempty.mono hspec.1
  have hT_ne : (algBaseLoop G ε (density G Sstar Tstar)
      (ratio Sstar Tstar) hε S₀ T₀).right.Nonempty := hstar.right_nonempty.mono hspec.2.1
  have hden := density_of_baseStopCond G hε (density_nonneg G Sstar Tstar)
    (ratio_pos hstar.left_nonempty hstar.right_nonempty) hS_ne hT_ne hspec.2.2
  rw [isApproxDensestSubgraph_iff_of_isDensestSubgraph hstar]
  refine ⟨hS_ne, hT_ne, ?_⟩
  have h2ε : 0 < 2 * (1 + ε) := by linarith
  have := (div_le_iff₀' h2ε).mp hden
  linarith

end Algorithm1

end Papers.arxiv_2509_21729

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Meaza
   Bogale, "Common Fixed Points of Cq-Commuting Maps via Generalized Gregus-Type Inequalities",
   arXiv:2507.02881 (v1), https://arxiv.org/abs/2507.02881v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gregús Fixed Point Theorem

This module formalizes Theorem 1.1 (Gregús, 1980) as stated in Babu, Negash, and Bogale
(`arXiv:2507.02881v1`, Section 1), together with a non-vacuity witness on $[0, 1]$ and a
counterexample showing that the self-mapping condition $T(E) \subseteq E$ omitted from the
literal statement of Theorem 1.1 is essential. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_02881.gregus_fixedPt`: Theorem 1.1 (Gregús, 1980), proving existence and
  uniqueness of a fixed point in a nonempty closed convex subset $E$ of a Banach space for a
  self-mapping $T$ satisfying $\|Tx - Ty\| \le a\|x - y\| + b\|Tx - x\| + c\|Ty - y\|$ with
  $0 < a < 1$, $b, c \ge 0$, and $a + b + c = 1$.
- `Papers.arxiv_2507_02881.nonvacuous_gregus_fixedPt`: unconditional non-degenerate witness on
  $E = [0, 1]$ with $T(x) = (1 - x) / 2$ and $(a, b, c) = (1/2, 1/4, 1/4)$.
- `Papers.arxiv_2507_02881.gregus1980_fails_without_mapsTo`: counterexample showing that without
  $T(E) \subseteq E$, the constant map $T(x) = -1$ on $E = [0, 1]$ satisfies all remaining
  hypotheses of Theorem 1.1 while having no fixed point in $E$.
-/

public section

namespace Papers.arxiv_2507_02881

open Filter Topology

private lemma gregus_symm_ineq {X : Type*} [NormedAddCommGroup X]
    {E : Set X} {T : X → X} {a b c : ℝ}
    (hineq : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + b * ‖T x - x‖ + c * ‖T y - y‖)
    {x y : X} (hx : x ∈ E) (hy : y ∈ E) :
    ‖T x - T y‖ ≤
      a * ‖x - y‖ + ((b + c) / 2) * ‖T x - x‖ + ((b + c) / 2) * ‖T y - y‖ := by
  have h1 := hineq x hx y hy
  have h2 := hineq y hy x hx
  rw [norm_sub_rev (T y) (T x), norm_sub_rev y x] at h2
  linarith

private lemma gregus_step_norm_le {X : Type*} [NormedAddCommGroup X]
    {E : Set X} {T : X → X} (hT_maps : Set.MapsTo T E E) {a p : ℝ}
    (ha0 : 0 < a) (hap : a + 2 * p = 1)
    (hsymm : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + p * ‖T x - x‖ + p * ‖T y - y‖)
    {x : X} (hx : x ∈ E) :
    ‖T (T x) - T x‖ ≤ ‖T x - x‖ := by
  have hTx : T x ∈ E := hT_maps hx
  have h1 := hsymm (T x) hTx x hx
  have hpos : 0 < 1 - p := by linarith
  have hap_eq : a + p = 1 - p := by linarith
  have hmul : (1 - p) * ‖T (T x) - T x‖ ≤ (1 - p) * ‖T x - x‖ := by
    calc
      (1 - p) * ‖T (T x) - T x‖
        = ‖T (T x) - T x‖ - p * ‖T (T x) - T x‖ := by ring
      _ ≤ (a * ‖T x - x‖ + p * ‖T (T x) - T x‖ + p * ‖T x - x‖) -
            p * ‖T (T x) - T x‖ := sub_le_sub_right h1 _
      _ = (a + p) * ‖T x - x‖ := by ring
      _ = (1 - p) * ‖T x - x‖ := by rw [hap_eq]
  exact le_of_mul_le_mul_left hmul hpos

private lemma gregus_iter3_sub_iter1_le {X : Type*} [NormedAddCommGroup X]
    {E : Set X} {T : X → X} (hT_maps : Set.MapsTo T E E) {a p : ℝ}
    (ha0 : 0 < a) (hp0 : 0 ≤ p) (hap : a + 2 * p = 1)
    (hsymm : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + p * ‖T x - x‖ + p * ‖T y - y‖)
    {x : X} (hx : x ∈ E) :
    ‖T (T (T x)) - T x‖ ≤ (1 + a) * ‖T x - x‖ := by
  have hTx : T x ∈ E := hT_maps hx
  have hTTx : T (T x) ∈ E := hT_maps hTx
  have hstep1 : ‖T (T x) - T x‖ ≤ ‖T x - x‖ :=
    gregus_step_norm_le hT_maps ha0 hap hsymm hx
  have hstep2 : ‖T (T (T x)) - T (T x)‖ ≤ ‖T x - x‖ :=
    (gregus_step_norm_le hT_maps ha0 hap hsymm hTx).trans hstep1
  have htri : ‖T (T x) - x‖ ≤ 2 * ‖T x - x‖ := by
    calc
      ‖T (T x) - x‖ = ‖(T (T x) - T x) + (T x - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖T (T x) - T x‖ + ‖T x - x‖ := norm_add_le _ _
      _ ≤ ‖T x - x‖ + ‖T x - x‖ := add_le_add hstep1 le_rfl
      _ = 2 * ‖T x - x‖ := by ring
  have hsymm2 := hsymm (T (T x)) hTTx x hx
  calc
    ‖T (T (T x)) - T x‖
      ≤ a * ‖T (T x) - x‖ + p * ‖T (T (T x)) - T (T x)‖ + p * ‖T x - x‖ := hsymm2
    _ ≤ a * (2 * ‖T x - x‖) + p * ‖T x - x‖ + p * ‖T x - x‖ := by gcongr
    _ = (a + (a + 2 * p)) * ‖T x - x‖ := by ring
    _ = (1 + a) * ‖T x - x‖ := by rw [hap]; ring

private lemma gregus_midpoint_contract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Set X} (hE_conv : Convex ℝ E) {T : X → X} (hT_maps : Set.MapsTo T E E)
    {a p : ℝ} (ha0 : 0 < a) (hp0 : 0 ≤ p) (hap : a + 2 * p = 1)
    (hsymm : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + p * ‖T x - x‖ + p * ‖T y - y‖)
    {x : X} (hx : x ∈ E) :
    let z : X := (1 / 2 : ℝ) • T (T x) + (1 / 2 : ℝ) • T (T (T x))
    z ∈ E ∧ (1 + a) * ‖T z - z‖ ≤ (1 + a / 2 + a ^ 2 / 2) * ‖T x - x‖ := by
  intro z
  have hTx : T x ∈ E := hT_maps hx
  have hTTx : T (T x) ∈ E := hT_maps hTx
  have hTTTx : T (T (T x)) ∈ E := hT_maps hTTx
  have hzE : z ∈ E := hE_conv hTTx hTTTx (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hzE, ?_⟩
  have hstep1 : ‖T (T x) - T x‖ ≤ ‖T x - x‖ :=
    gregus_step_norm_le hT_maps ha0 hap hsymm hx
  have hstep2 : ‖T (T (T x)) - T (T x)‖ ≤ ‖T x - x‖ :=
    (gregus_step_norm_le hT_maps ha0 hap hsymm hTx).trans hstep1
  have hiter3 : ‖T (T (T x)) - T x‖ ≤ (1 + a) * ‖T x - x‖ :=
    gregus_iter3_sub_iter1_le hT_maps ha0 hp0 hap hsymm hx
  have hvec : T z - z =
      (1 / 2 : ℝ) • (T z - T (T x)) + (1 / 2 : ℝ) • (T z - T (T (T x))) := by
    have h1 : T z - ((1 / 2 : ℝ) • T (T x) + (1 / 2 : ℝ) • T (T (T x))) =
        (1 / 2 : ℝ) • (T z - T (T x)) + (1 / 2 : ℝ) • (T z - T (T (T x))) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]
      norm_num
    exact h1
  have hnorm_half : ‖T z - z‖ ≤
      (1 / 2 : ℝ) * ‖T z - T (T x)‖ + (1 / 2 : ℝ) * ‖T z - T (T (T x))‖ := by
    rw [hvec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2norm : 2 * ‖T z - z‖ ≤ ‖T z - T (T x)‖ + ‖T z - T (T (T x))‖ := by linarith
  have hz_sub_Tx : z - T x =
      (1 / 2 : ℝ) • (T (T x) - T x) + (1 / 2 : ℝ) • (T (T (T x)) - T x) := by
    have h1 : ((1 / 2 : ℝ) • T (T x) + (1 / 2 : ℝ) • T (T (T x))) - T x =
        (1 / 2 : ℝ) • (T (T x) - T x) + (1 / 2 : ℝ) • (T (T (T x)) - T x) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]
      norm_num
    exact h1
  have hnorm_z_Tx : ‖z - T x‖ ≤ (1 + a / 2) * ‖T x - x‖ := by
    have hle : ‖z - T x‖ ≤
        (1 / 2 : ℝ) * ‖T (T x) - T x‖ + (1 / 2 : ℝ) * ‖T (T (T x)) - T x‖ := by
      rw [hz_sub_Tx]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      ‖z - T x‖ ≤ (1 / 2 : ℝ) * ‖T (T x) - T x‖ + (1 / 2 : ℝ) * ‖T (T (T x)) - T x‖ := hle
      _ ≤ (1 / 2 : ℝ) * ‖T x - x‖ + (1 / 2 : ℝ) * ((1 + a) * ‖T x - x‖) := by gcongr
      _ = (1 + a / 2) * ‖T x - x‖ := by ring
  have hz_sub_TTx : z - T (T x) = (1 / 2 : ℝ) • (T (T (T x)) - T (T x)) := by
    have h1 : ((1 / 2 : ℝ) • T (T x) + (1 / 2 : ℝ) • T (T (T x))) - T (T x) =
        (1 / 2 : ℝ) • (T (T (T x)) - T (T x)) := by
      have hhalf : (1 / 2 : ℝ) • T (T x) + (1 / 2 : ℝ) • T (T x) = T (T x) := by
        rw [← add_smul]
        norm_num
      conv_lhs => arg 2; rw [← hhalf]
      rw [smul_sub]
      abel
    exact h1
  have hnorm_z_TTx : ‖z - T (T x)‖ ≤ (1 / 2 : ℝ) * ‖T x - x‖ := by
    rw [hz_sub_TTx, norm_smul, Real.norm_of_nonneg (by norm_num)]
    gcongr
  have hTz_TTx : ‖T z - T (T x)‖ ≤
      (a * (1 + a / 2) + p) * ‖T x - x‖ + p * ‖T z - z‖ := by
    calc
      ‖T z - T (T x)‖
        ≤ a * ‖z - T x‖ + p * ‖T z - z‖ + p * ‖T (T x) - T x‖ := hsymm z hzE (T x) hTx
      _ ≤ a * ((1 + a / 2) * ‖T x - x‖) + p * ‖T z - z‖ + p * ‖T x - x‖ := by gcongr
      _ = (a * (1 + a / 2) + p) * ‖T x - x‖ + p * ‖T z - z‖ := by ring
  have hTz_TTTx : ‖T z - T (T (T x))‖ ≤
      (a * (1 / 2) + p) * ‖T x - x‖ + p * ‖T z - z‖ := by
    calc
      ‖T z - T (T (T x))‖
        ≤ a * ‖z - T (T x)‖ + p * ‖T z - z‖ + p * ‖T (T (T x)) - T (T x)‖ :=
            hsymm z hzE (T (T x)) hTTx
      _ ≤ a * ((1 / 2 : ℝ) * ‖T x - x‖) + p * ‖T z - z‖ + p * ‖T x - x‖ := by gcongr
      _ = (a * (1 / 2) + p) * ‖T x - x‖ + p * ‖T z - z‖ := by ring
  have h2p : 2 * p = 1 - a := by linarith
  calc
    (1 + a) * ‖T z - z‖
      = (2 - (1 - a)) * ‖T z - z‖ := by ring
    _ = 2 * ‖T z - z‖ - 2 * p * ‖T z - z‖ := by rw [← h2p]; ring
    _ ≤ (‖T z - T (T x)‖ + ‖T z - T (T (T x))‖) - 2 * p * ‖T z - z‖ := by linarith
    _ ≤ (((a * (1 + a / 2) + p) * ‖T x - x‖ + p * ‖T z - z‖) +
          ((a * (1 / 2) + p) * ‖T x - x‖ + p * ‖T z - z‖)) - 2 * p * ‖T z - z‖ := by
        gcongr
    _ = (a + a ^ 2 / 2 + a / 2 + 2 * p) * ‖T x - x‖ := by ring
    _ = (1 + a / 2 + a ^ 2 / 2) * ‖T x - x‖ := by rw [h2p]; ring

private lemma gregus_cauchy_bound {X : Type*} [NormedAddCommGroup X]
    {E : Set X} {T : X → X} {a p : ℝ}
    (hsymm : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + p * ‖T x - x‖ + p * ‖T y - y‖)
    {u v : X} (hu : u ∈ E) (hv : v ∈ E) :
    (1 - a) * ‖u - v‖ ≤ (1 + p) * (‖T u - u‖ + ‖T v - v‖) := by
  have htri : ‖u - v‖ ≤ ‖T u - u‖ + ‖T u - T v‖ + ‖T v - v‖ := by
    calc
      ‖u - v‖ = ‖((u - T u) + (T u - T v)) + (T v - v)‖ := by
          rw [sub_add_sub_cancel, sub_add_sub_cancel]
      _ ≤ ‖(u - T u) + (T u - T v)‖ + ‖T v - v‖ := norm_add_le _ _
      _ ≤ (‖u - T u‖ + ‖T u - T v‖) + ‖T v - v‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖T u - u‖ + ‖T u - T v‖ + ‖T v - v‖ := by rw [norm_sub_rev u (T u)]
  have hst := hsymm u hu v hv
  calc
    (1 - a) * ‖u - v‖
      = ‖u - v‖ - a * ‖u - v‖ := by ring
    _ ≤ (‖T u - u‖ + (a * ‖u - v‖ + p * ‖T u - u‖ + p * ‖T v - v‖) + ‖T v - v‖) -
          a * ‖u - v‖ := by linarith
    _ = (1 + p) * (‖T u - u‖ + ‖T v - v‖) := by ring

private lemma gregus_limit_bound {X : Type*} [NormedAddCommGroup X]
    {E : Set X} {T : X → X} {a p : ℝ}
    (hsymm : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + p * ‖T x - x‖ + p * ‖T y - y‖)
    {z u : X} (hz : z ∈ E) (hu : u ∈ E) :
    (1 - p) * ‖T z - z‖ ≤ (1 + a) * ‖z - u‖ + (1 + p) * ‖T u - u‖ := by
  have htri : ‖T z - z‖ ≤ ‖T z - T u‖ + ‖T u - u‖ + ‖z - u‖ := by
    calc
      ‖T z - z‖ = ‖((T z - T u) + (T u - u)) + (u - z)‖ := by
          rw [sub_add_sub_cancel, sub_add_sub_cancel]
      _ ≤ ‖(T z - T u) + (T u - u)‖ + ‖u - z‖ := norm_add_le _ _
      _ ≤ (‖T z - T u‖ + ‖T u - u‖) + ‖u - z‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖T z - T u‖ + ‖T u - u‖ + ‖z - u‖ := by rw [norm_sub_rev u z]
  have hst := hsymm z hz u hu
  calc
    (1 - p) * ‖T z - z‖
      = ‖T z - z‖ - p * ‖T z - z‖ := by ring
    _ ≤ ((a * ‖z - u‖ + p * ‖T z - z‖ + p * ‖T u - u‖) + ‖T u - u‖ + ‖z - u‖) -
          p * ‖T z - z‖ := by linarith
    _ = (1 + a) * ‖z - u‖ + (1 + p) * ‖T u - u‖ := by ring

/-- **Theorem 1.1 (Gregús, 1980)**: Let $E$ be a nonempty closed convex subset of a Banach space $X$
and let $T : X \to X$ map $E$ into $E$ such that
$$\|Tx - Ty\| \le a\|x - y\| + b\|Tx - x\| + c\|Ty - y\|$$
for all $x, y \in E$, where $0 < a < 1$, $b \ge 0$, $c \ge 0$, and $a + b + c = 1$. Then $T$ has a
unique fixed point in $E$. -/
theorem gregus_fixedPt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {E : Set X} (hE_ne : E.Nonempty) (hE_closed : IsClosed E) (hE_conv : Convex ℝ E)
    {T : X → X} (hT_maps : Set.MapsTo T E E) {a b c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    (hineq : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + b * ‖T x - x‖ + c * ‖T y - y‖) :
    ∃! z : X, z ∈ E ∧ T z = z := by
  let p : ℝ := (b + c) / 2
  have hp0 : 0 ≤ p := by positivity
  have hap : a + 2 * p = 1 := by dsimp [p]; linarith
  have hsymm : ∀ x ∈ E, ∀ y ∈ E,
      ‖T x - T y‖ ≤ a * ‖x - y‖ + p * ‖T x - x‖ + p * ‖T y - y‖ :=
    fun x hx y hy ↦ gregus_symm_ineq hineq hx hy
  let q : ℝ := (1 + a / 2 + a ^ 2 / 2) / (1 + a)
  have h1a_pos : 0 < 1 + a := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one h1a_pos]
    have hdiff : (1 + a) - (1 + a / 2 + a ^ 2 / 2) = a * (1 - a) / 2 := by ring
    have hpos : 0 < a * (1 - a) / 2 := by
      have h1ma : 0 < 1 - a := sub_pos.mpr ha1
      positivity
    linarith
  let step : X → X := fun x ↦ (1 / 2 : ℝ) • T (T x) + (1 / 2 : ℝ) • T (T (T x))
  have hstep : ∀ x ∈ E, step x ∈ E ∧ ‖T (step x) - step x‖ ≤ q * ‖T x - x‖ := by
    intro x hx
    obtain ⟨hzE, hmul⟩ := gregus_midpoint_contract hE_conv hT_maps ha0 hp0 hap hsymm hx
    refine ⟨hzE, ?_⟩
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀' h1a_pos]
    exact hmul
  rcases hE_ne with ⟨x₀, hx₀⟩
  let u : ℕ → X := Nat.rec x₀ (fun _ x ↦ step x)
  have hu : ∀ n : ℕ, u n ∈ E ∧ ‖T (u n) - u n‖ ≤ q ^ n * ‖T x₀ - x₀‖ := by
    intro n
    induction n with
    | zero =>
      simp [u, hx₀]
    | succ n ih =>
      obtain ⟨hunE, hnorm_n⟩ := ih
      obtain ⟨hsuccE, hsucc_le⟩ := hstep (u n) hunE
      refine ⟨hsuccE, ?_⟩
      change ‖T (step (u n)) - step (u n)‖ ≤ q ^ (n + 1) * ‖T x₀ - x₀‖
      calc
        ‖T (step (u n)) - step (u n)‖
          ≤ q * ‖T (u n) - u n‖ := hsucc_le
        _ ≤ q * (q ^ n * ‖T x₀ - x₀‖) := by gcongr
        _ = q ^ (n + 1) * ‖T x₀ - x₀‖ := by ring
  have hu_mem : ∀ n : ℕ, u n ∈ E := fun n ↦ (hu n).1
  have hu_disp : ∀ n : ℕ, ‖T (u n) - u n‖ ≤ q ^ n * ‖T x₀ - x₀‖ := fun n ↦ (hu n).2
  have hq_tendsto : Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
  let C : ℝ := ((1 + p) / (1 - a)) * ‖T x₀ - x₀‖
  have hC0 : 0 ≤ C := by positivity
  have hC_tendsto : Tendsto (fun n : ℕ ↦ C * q ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hq_tendsto
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hC_tendsto) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_lt : C * q ^ m < ε / 2 := by
      have hdist := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hq0 m))] at hdist
    have hn_lt : C * q ^ n < ε / 2 := by
      have hdist := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hq0 n))] at hdist
    have hcb := gregus_cauchy_bound hsymm (hu_mem m) (hu_mem n)
    have hdist_le : dist (u m) (u n) ≤ C * q ^ m + C * q ^ n := by
      rw [dist_eq_norm]
      have hdiv : ‖u m - u n‖ ≤
          ((1 + p) / (1 - a)) * (‖T (u m) - u m‖ + ‖T (u n) - u n‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' h1ma_pos]
        exact hcb
      calc
        ‖u m - u n‖
          ≤ ((1 + p) / (1 - a)) * (‖T (u m) - u m‖ + ‖T (u n) - u n‖) := hdiv
        _ ≤ ((1 + p) / (1 - a)) * (q ^ m * ‖T x₀ - x₀‖ + q ^ n * ‖T x₀ - x₀‖) := by
            have hcoeff : 0 ≤ (1 + p) / (1 - a) := by positivity
            gcongr
            · exact hu_disp m
            · exact hu_disp n
        _ = C * q ^ m + C * q ^ n := by dsimp [C]; ring
    linarith
  obtain ⟨z, hz_tendsto⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hzE : z ∈ E := hE_closed.mem_of_tendsto hz_tendsto (Eventually.of_forall hu_mem)
  have hTz : T z = z := by
    have h1mp_pos : 0 < 1 - p := by linarith
    have hzu_tendsto : Tendsto (fun n : ℕ ↦ ‖z - u n‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ z - u n) atTop (𝓝 (z - z)) :=
        tendsto_const_nhds.sub hz_tendsto
      simpa using hsub.norm
    have hdisp_tendsto : Tendsto (fun n : ℕ ↦ ‖T (u n) - u n‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hq_tendsto.mul_const ‖T x₀ - x₀‖)
        (fun n ↦ norm_nonneg _) hu_disp
    have hrhs_tendsto :
        Tendsto (fun n : ℕ ↦ (1 + a) * ‖z - u n‖ + (1 + p) * ‖T (u n) - u n‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hzu_tendsto).add (tendsto_const_nhds.mul hdisp_tendsto)
    have hle_zero : (1 - p) * ‖T z - z‖ ≤ 0 :=
      ge_of_tendsto hrhs_tendsto (Eventually.of_forall fun n ↦
        gregus_limit_bound hsymm hzE (hu_mem n))
    have hnorm_le : ‖T z - z‖ ≤ 0 := nonpos_of_mul_nonpos_right hle_zero h1mp_pos
    have hnorm_zero : ‖T z - z‖ = 0 := le_antisymm hnorm_le (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  refine ⟨z, ⟨hzE, hTz⟩, fun w ⟨hwE, hTw⟩ ↦ ?_⟩
  have hwz := hsymm w hwE z hzE
  simp only [hTw, hTz, sub_self, norm_zero, mul_zero, add_zero] at hwz
  have hmul : (1 - a) * ‖w - z‖ ≤ 0 := by linarith
  have hnorm_le : ‖w - z‖ ≤ 0 := nonpos_of_mul_nonpos_right hmul h1ma_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _)))

/-- Unconditional non-degenerate witness for `gregus_fixedPt` on $E = [0, 1]$ with
$T(x) = (1 - x) / 2$ and $(a, b, c) = (1/2, 1/4, 1/4)$. -/
theorem nonvacuous_gregus_fixedPt :
    ∃! z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - z) / 2 = z := by
  refine gregus_fixedPt (X := ℝ) (E := Set.Icc (0 : ℝ) 1) ⟨0, by simp⟩ isClosed_Icc
    (convex_Icc 0 1) (T := fun x : ℝ ↦ (1 - x) / 2) ?_ (a := 1 / 2) (b := 1 / 4) (c := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · intro x hx
    rw [Set.mem_Icc] at hx ⊢
    constructor <;> linarith
  · intro x _ y _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hdiff : |(1 - x) / 2 - (1 - y) / 2| = (1 / 2 : ℝ) * |x - y| := by
      rw [show (1 - x) / 2 - (1 - y) / 2 = -(1 / 2 : ℝ) * (x - y) by ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num)]
    have hnonneg : 0 ≤ (1 / 4 : ℝ) * |(1 - x) / 2 - x| + (1 / 4 : ℝ) * |(1 - y) / 2 - y| := by
      positivity
    linarith

/-- Counterexample to the literal statement of Theorem 1.1 in `arXiv:2507.02881v1` (lines 62–68),
which writes $T : X \to X$ without requiring $T(E) \subseteq E$: on $E = [0, 1]$, the constant map
$T(x) = -1$ satisfies all remaining hypotheses with $(a, b, c) = (1/2, 1/4, 1/4)$ yet has no
fixed point in $E$. -/
theorem gregus1980_fails_without_mapsTo :
    let E : Set ℝ := Set.Icc 0 1
    let T : ℝ → ℝ := fun _ ↦ -1
    let a : ℝ := 1 / 2
    let b : ℝ := 1 / 4
    let c : ℝ := 1 / 4
    E.Nonempty ∧ IsClosed E ∧ Convex ℝ E ∧
      0 < a ∧ a < 1 ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      (∀ x ∈ E, ∀ y ∈ E,
        ‖T x - T y‖ ≤ a * ‖x - y‖ + b * ‖T x - x‖ + c * ‖T y - y‖) ∧
      ¬ ∃ z ∈ E, T z = z := by
  intro E T a b c
  refine ⟨⟨0, by simp [E]⟩, isClosed_Icc, convex_Icc 0 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro x _ y _
    have hlhs : ‖T x - T y‖ = 0 := by simp [T]
    rw [hlhs]
    positivity
  · rintro ⟨z, hzE, hTz⟩
    rw [Set.mem_Icc] at hzE
    dsimp [T] at hTz
    linarith

end Papers.arxiv_2507_02881

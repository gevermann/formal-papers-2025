module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2512_17790.AlgebraBasics
public import Papers.arxiv_2512_17790.Blueprints

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Well-Behaved Colorings and Phase 0 (Sections 7.1–7.2)

Formalization of `κ`-well-behaved tuples (`\label{well-behaved}`), coset normalization
(`Remark \ref{T_size}`), shifting and minimal well-behaved tuples (`\label{phase0}`),
the vertex pools `phase1Pool` and `phase2Pool` with their bounds (`Remark \ref{R'R_size}`),
and the shifted edge coloring `shiftedEdgeColoring` (`\cref{newcol}`) from Sections 7.1–7.2 of
Katz, Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`). All results are proved under
standard Lean axioms.

## Source correspondence

- `\label{well-behaved}`, `\label{C_correct}`, `\label{T_order}`, `\label{R_size}`:
  `WellBehavedTuple`, `WellBehavedTuple.size`, `WellBehavedTuple.size_def`.
- `\label{T_size}`: `exists_wellBehavedTuple_card_T_mul_le`.
- `\label{phase0}`: `initialWellBehavedTuple`, `WellBehavedTuple.shift`,
  `exists_min_wellBehavedTuple`.
- `\label{R'R_size}`: `phase1Pool`, `phase2Pool`, `card_phase1Pool_ge`, `card_phase2Pool_ge`.
- `\cref{newcol}`: `shiftedEdgeColoring`, `shiftedEdgeColoring_get_coe`,
  `kappa_nsmul_mem_of_mem_R`.

Note that `Remark \ref{R'R_size}` states strict inequalities `>` in prose; the sharp forms proved
here are non-strict `≤` (equality can hold when all classes in `T` have the same size in Phase 1,
or when `R` and `T` are empty in Phase 2), which suffices for all downstream vertex bounds.
Similarly, `\label{R_size}` is strengthened by including `- 6Δ²(n/|Γ|)` in the `|Γ| ≥ n/α`
branch as well (an intermediate-step repair) so the invariant remains preserved across the Phase 1
to Phase 2 pool reset when `|H'| ≥ n/α` while `|Γ/H'| < n/α`.
-/

public section

namespace Papers.arxiv_2512_17790

open Finset

/-! ### 1. Well-Behaved Tuples (`\label{well-behaved}`) -/

/-- A `κ`-well-behaved tuple `(R, Γ, T, C, s)` relative to the edge coloring `c₀` and maximum
degree bound `Δ` (`\label{well-behaved}`). -/
structure WellBehavedTuple {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀]
    [Finite Γ₀] (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ) where
  /-- The surviving vertex subset `R ⊆ R₀`. -/
  R : Finset R₀
  /-- The working subgroup `Γ ≤ Γ₀`. -/
  Γ : AddSubgroup Γ₀
  /-- The finite subset `T ⊆ Γ₀` of allowed vertex colors. -/
  T : Finset Γ₀
  /-- The vertex coloring `C : R₀ → Γ₀` (constrained on `R`). -/
  C : R₀ → Γ₀
  /-- The constant shift `s ∈ Γ₀`. -/
  s : Γ₀
  /-- Every vertex in `R` receives a color in `T`. -/
  C_mem : ∀ x ∈ R, C x ∈ T
  /-- On `R`, the edge coloring `c₀` matches `s + C x + C y` modulo `Γ` (`\label{C_correct}`). -/
  c_correct : ∀ x ∈ R, ∀ y ∈ R, ∀ hxy : x ≠ y,
    QuotientAddGroup.mk' Γ (c₀.get x y hxy) = QuotientAddGroup.mk' Γ (s + C x + C y)
  /-- Every color `t ∈ T` satisfies `κ • t ∈ Γ` (`\label{T_order}`). -/
  T_order : ∀ t ∈ T, κ • t ∈ Γ
  /-- Lower bound on `|R|` in terms of `|R₀|`, `|Γ₀|`, `|Γ|`, and `Δ` (`\label{R_size}`). -/
  R_size : let n := Nat.card Γ₀
    if (n : ℝ) ≤ (alpha Δ : ℝ) * (Nat.card Γ : ℝ) then
      (Fintype.card R₀ : ℝ) - 14 * (Δ : ℝ) ^ 3 * ((n : ℝ) - (Nat.card Γ : ℝ)) -
        6 * (Δ : ℝ) ^ 2 * ((n : ℝ) / (Nat.card Γ : ℝ)) ≤ (R.card : ℝ)
    else
      (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
        14 * (Δ : ℝ) ^ 3 * ((n : ℝ) - (Nat.card Γ : ℝ)) -
        6 * (Δ : ℝ) ^ 2 * ((n : ℝ) / (Nat.card Γ : ℝ)) ≤ (R.card : ℝ)

section WellBehavedAPI

variable {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}

/-- The size `σ(R, Γ, T, C, s) := |Γ|` of a well-behaved tuple (`\label{well-behaved}`). -/
noncomputable def WellBehavedTuple.size (wb : WellBehavedTuple c₀ Δ κ) : ℕ := Nat.card wb.Γ

/-- Definitional unfolding of `WellBehavedTuple.size`. -/
theorem WellBehavedTuple.size_def (wb : WellBehavedTuple c₀ Δ κ) :
    wb.size = Nat.card wb.Γ := by rfl

/-- The subgroup order `wb.size = |wb.Γ|` is strictly positive. -/
theorem WellBehavedTuple.size_pos (wb : WellBehavedTuple c₀ Δ κ) : 0 < wb.size := by
  rw [WellBehavedTuple.size_def]; exact Nat.card_pos

/-- The subgroup order `wb.size` is at most `|Γ₀|`. -/
theorem WellBehavedTuple.size_le_natCard (wb : WellBehavedTuple c₀ Δ κ) :
    wb.size ≤ Nat.card Γ₀ := by
  let _ := Fintype.ofFinite Γ₀; let _ := Fintype.ofFinite wb.Γ
  rw [WellBehavedTuple.size_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- For any `x ∈ wb.R`, `κ • wb.C x ∈ wb.Γ` (`\label{T_order}`). -/
theorem kappa_nsmul_mem_of_mem_R (wb : WellBehavedTuple c₀ Δ κ) {x : R₀} (hx : x ∈ wb.R) :
    κ • wb.C x ∈ wb.Γ :=
  wb.T_order (wb.C x) (wb.C_mem x hx)

/-- If `κ ∣ d` and `x ∈ wb.R`, then `d • wb.C x ∈ wb.Γ`. -/
theorem nsmul_mem_of_dvd_of_mem_R (wb : WellBehavedTuple c₀ Δ κ) {x : R₀} (hx : x ∈ wb.R)
    {d : ℕ} (hd : κ ∣ d) : d • wb.C x ∈ wb.Γ := by
  obtain ⟨m, rfl⟩ := hd; rw [mul_nsmul]
  exact wb.Γ.nsmul_mem (kappa_nsmul_mem_of_mem_R wb hx) m

/-- For `x, y ∈ wb.R` distinct, `c₀.get x y hxy - wb.s - wb.C x - wb.C y ∈ wb.Γ`. -/
theorem WellBehavedTuple.sub_s_C_mem_Γ (wb : WellBehavedTuple c₀ Δ κ) {x y : R₀}
    (hx : x ∈ wb.R) (hy : y ∈ wb.R) (hxy : x ≠ y) :
    c₀.get x y hxy - wb.s - wb.C x - wb.C y ∈ wb.Γ := by
  have hsub : c₀.get x y hxy - (wb.s + wb.C x + wb.C y) ∈ wb.Γ := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' wb.Γ (c₀.get x y hxy - (wb.s + wb.C x + wb.C y)) = 0
    rw [map_sub, wb.c_correct x hx y hy hxy, sub_self]
  rwa [show c₀.get x y hxy - wb.s - wb.C x - wb.C y =
      c₀.get x y hxy - (wb.s + wb.C x + wb.C y) by abel]

/-- The color set `wb.T` has cardinality at most `|Γ₀|`. -/
theorem WellBehavedTuple.card_T_le_natCard (wb : WellBehavedTuple c₀ Δ κ) :
    wb.T.card ≤ Nat.card Γ₀ := by
  let _ := Fintype.ofFinite Γ₀
  rw [Nat.card_eq_fintype_card]; exact wb.T.card_le_univ

/-- If `QuotientAddGroup.mk' wb.Γ` is injective on `wb.T`, then `wb.T.card * wb.size ≤ |Γ₀|`
(`Remark \ref{T_size}`). -/
theorem WellBehavedTuple.card_T_mul_size_le_of_injOn (wb : WellBehavedTuple c₀ Δ κ)
    (hinj : Set.InjOn (QuotientAddGroup.mk' wb.Γ) wb.T) :
    wb.T.card * wb.size ≤ Nat.card Γ₀ := by
  classical
  let _ := Fintype.ofFinite (Γ₀ ⧸ wb.Γ)
  have hle : wb.T.card ≤ Nat.card (Γ₀ ⧸ wb.Γ) := by
    calc wb.T.card = (wb.T.image (QuotientAddGroup.mk' wb.Γ)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Γ₀ ⧸ wb.Γ) := Finset.card_le_univ _
      _ = Nat.card (Γ₀ ⧸ wb.Γ) := (Nat.card_eq_fintype_card).symm
  have hmul : Nat.card (Γ₀ ⧸ wb.Γ) * Nat.card wb.Γ = Nat.card Γ₀ := by
    rw [← AddSubgroup.index_eq_card, mul_comm, AddSubgroup.card_mul_index]
  rw [WellBehavedTuple.size_def]
  exact (Nat.mul_le_mul_right _ hle).trans_eq hmul

/-- Phase-1 vertex-count lower bound extracted from `wb.R_size` when `|Γ₀| ≤ α(Δ) * wb.size`. -/
theorem WellBehavedTuple.card_R_ge_of_le_alpha_mul (wb : WellBehavedTuple c₀ Δ κ)
    (h : Nat.card Γ₀ ≤ alpha Δ * wb.size) :
    (Fintype.card R₀ : ℝ) -
      14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) -
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) ≤ (wb.R.card : ℝ) := by
  have hR := wb.R_size
  have hreal : (Nat.card Γ₀ : ℝ) ≤ (alpha Δ : ℝ) * (Nat.card wb.Γ : ℝ) := by
    rw [WellBehavedTuple.size_def] at h; exact_mod_cast h
  dsimp only at hR; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hreal hn)] at hR
  simpa [WellBehavedTuple.size_def] using hR

/-- Phase-2 vertex-count lower bound extracted from `wb.R_size` when `α(Δ) * wb.size < |Γ₀|`. -/
theorem WellBehavedTuple.card_R_ge_of_alpha_mul_lt (wb : WellBehavedTuple c₀ Δ κ)
    (h : alpha Δ * wb.size < Nat.card Γ₀) :
    (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
      14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) -
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) ≤ (wb.R.card : ℝ) := by
  have hR := wb.R_size
  have hreal : ¬ (Nat.card Γ₀ : ℝ) ≤ (alpha Δ : ℝ) * (Nat.card wb.Γ : ℝ) := by
    rw [WellBehavedTuple.size_def] at h; exact not_le.mpr (by exact_mod_cast h)
  dsimp only at hR; rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hreal)] at hR
  simpa [WellBehavedTuple.size_def] using hR

/-- Uniform Phase-2-style lower bound holding in both branches of `wb.R_size` for `1 ≤ Δ`. -/
theorem WellBehavedTuple.card_R_ge_div (wb : WellBehavedTuple c₀ Δ κ) (hΔ : 1 ≤ Δ) :
    (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) -
      14 * (Δ : ℝ) ^ 3 * ((Nat.card Γ₀ : ℝ) - (wb.size : ℝ)) -
      6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (wb.size : ℝ)) ≤ (wb.R.card : ℝ) := by
  by_cases h : Nat.card Γ₀ ≤ alpha Δ * wb.size
  · have h1 := wb.card_R_ge_of_le_alpha_mul h
    have hα : (1 : ℝ) ≤ (alpha Δ : ℝ) := by exact_mod_cast alpha_pos hΔ
    have hβ : (1 : ℝ) ≤ (beta Δ : ℝ) := by exact_mod_cast beta_pos hΔ
    have hden : (1 : ℝ) ≤ (alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ) := by
      nlinarith [one_le_pow₀ (n := 2 * Δ) hβ]
    have hdiv : (Fintype.card R₀ : ℝ) / ((alpha Δ : ℝ) * (beta Δ : ℝ) ^ (2 * Δ)) ≤
        (Fintype.card R₀ : ℝ) := div_le_self (Nat.cast_nonneg _) hden
    linarith
  · exact wb.card_R_ge_of_alpha_mul_lt (lt_of_not_ge h)

end WellBehavedAPI

/-! ### 2. Initial Tuple, Cosets (`\label{T_size}`), and Shifting (`\label{phase0}`) -/

section Phase0Setup

variable {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]

/-- The trivial initial `κ`-well-behaved tuple `(R₀, Γ₀, {0}, 0, 0)` of size `|Γ₀|`
(`\label{phase0}`). -/
def initialWellBehavedTuple (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : WellBehavedTuple c₀ Δ κ where
  R := Finset.univ
  Γ := ⊤
  T := {0}
  C := fun _ ↦ 0
  s := 0
  C_mem := fun _ _ ↦ Finset.mem_singleton_self 0
  c_correct := fun _ _ _ _ _ ↦ QuotientAddGroup.eq.mpr (AddSubgroup.mem_top _)
  T_order := fun _ _ ↦ AddSubgroup.mem_top _
  R_size := by
    have hcard : Nat.card (⊤ : AddSubgroup Γ₀) = Nat.card Γ₀ :=
      Nat.card_congr AddSubgroup.topEquiv.toEquiv
    have hα : (1 : ℝ) ≤ (alpha Δ : ℝ) := by exact_mod_cast alpha_pos hΔ
    have hn : (Nat.card Γ₀ : ℝ) ≤ (alpha Δ : ℝ) * (Nat.card (⊤ : AddSubgroup Γ₀) : ℝ) := by
      rw [hcard]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) hα
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, hcard, sub_self, mul_zero, sub_zero,
      Finset.card_univ]
    have hnonneg : 0 ≤ 6 * (Δ : ℝ) ^ 2 * ((Nat.card Γ₀ : ℝ) / (Nat.card Γ₀ : ℝ)) := by
      positivity
    linarith

/-- The vertex set of `initialWellBehavedTuple` is `Finset.univ`. -/
@[simp] theorem initialWellBehavedTuple_R (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : (initialWellBehavedTuple c₀ Δ κ hΔ).R = Finset.univ := by rfl
/-- The subgroup of `initialWellBehavedTuple` is `⊤`. -/
@[simp] theorem initialWellBehavedTuple_Γ (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : (initialWellBehavedTuple c₀ Δ κ hΔ).Γ = ⊤ := by rfl
/-- The color set of `initialWellBehavedTuple` is `{0}`. -/
@[simp] theorem initialWellBehavedTuple_T (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : (initialWellBehavedTuple c₀ Δ κ hΔ).T = {0} := by rfl
/-- Definitional characterization of `(initialWellBehavedTuple c₀ Δ κ hΔ).C`. -/
theorem initialWellBehavedTuple_C_def (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : (initialWellBehavedTuple c₀ Δ κ hΔ).C = fun _ ↦ 0 := by rfl
/-- Every vertex receives color `0` under `initialWellBehavedTuple`. -/
@[simp] theorem initialWellBehavedTuple_C_apply (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) (x : R₀) : (initialWellBehavedTuple c₀ Δ κ hΔ).C x = 0 := by rfl
/-- The constant shift of `initialWellBehavedTuple` is `0`. -/
@[simp] theorem initialWellBehavedTuple_s (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : (initialWellBehavedTuple c₀ Δ κ hΔ).s = 0 := by rfl
/-- The size of `initialWellBehavedTuple` equals `Nat.card Γ₀`. -/
@[simp] theorem initialWellBehavedTuple_size (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ)
    (hΔ : 1 ≤ Δ) : (initialWellBehavedTuple c₀ Δ κ hΔ).size = Nat.card Γ₀ := by
  rw [WellBehavedTuple.size_def, initialWellBehavedTuple_Γ]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

/-- Coset normalization (`Remark \ref{T_size}`): given any `wb`, choosing one representative per
`wb.Γ`-coset yields a well-behaved tuple `wb'` with the same `R`, `Γ`, `s`, injective quotient
map on `wb'.T`, and `wb'.T.card * Nat.card wb'.Γ ≤ Nat.card Γ₀`. -/
theorem exists_wellBehavedTuple_card_T_mul_le {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀}
    {Δ κ : ℕ} (wb : WellBehavedTuple c₀ Δ κ) :
    ∃ wb' : WellBehavedTuple c₀ Δ κ,
      wb'.R = wb.R ∧ wb'.Γ = wb.Γ ∧ wb'.s = wb.s ∧
      Set.InjOn (QuotientAddGroup.mk' wb'.Γ) wb'.T ∧
      wb'.T.card * Nat.card wb'.Γ ≤ Nat.card Γ₀ := by
  classical
  let π := QuotientAddGroup.mk' wb.Γ
  let Q : Finset (Γ₀ ⧸ wb.Γ) := wb.T.image π
  let rep : (Γ₀ ⧸ wb.Γ) → Γ₀ := fun q ↦
    if h : q ∈ Q then Classical.choose (Finset.mem_image.mp h) else 0
  have hrep_mem : ∀ q, ∀ h : q ∈ Q, rep q ∈ wb.T := fun q h ↦ by
    dsimp only [rep]; split_ifs
    exact (Classical.choose_spec (Finset.mem_image.mp h)).1
  have hrep_π : ∀ q, ∀ h : q ∈ Q, π (rep q) = q := fun q h ↦ by
    dsimp only [rep]; split_ifs
    exact (Classical.choose_spec (Finset.mem_image.mp h)).2
  let wb' : WellBehavedTuple c₀ Δ κ :=
    { R := wb.R, Γ := wb.Γ, T := Q.image rep, C := fun x ↦ rep (π (wb.C x)), s := wb.s
      C_mem := fun x hx ↦
        Finset.mem_image_of_mem rep (Finset.mem_image_of_mem π (wb.C_mem x hx))
      c_correct := fun x hx y hy hxy ↦ by
        have hxQ : π (wb.C x) ∈ Q := Finset.mem_image_of_mem π (wb.C_mem x hx)
        have hyQ : π (wb.C y) ∈ Q := Finset.mem_image_of_mem π (wb.C_mem y hy)
        change π (c₀.get x y hxy) = π (wb.s + rep (π (wb.C x)) + rep (π (wb.C y)))
        rw [map_add, map_add, hrep_π _ hxQ, hrep_π _ hyQ, ← map_add, ← map_add]
        exact wb.c_correct x hx y hy hxy
      T_order := fun t ht ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht; exact wb.T_order _ (hrep_mem q hq)
      R_size := wb.R_size }
  have hinj : Set.InjOn (QuotientAddGroup.mk' wb'.Γ) wb'.T := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp ht₂
    rw [(hrep_π q₁ hq₁).symm.trans (heq.trans (hrep_π q₂ hq₂))]
  exact ⟨wb', rfl, rfl, rfl, hinj,
    by simpa [WellBehavedTuple.size_def] using wb'.card_T_mul_size_le_of_injOn hinj⟩

/-- Shifting a well-behaved tuple by a color `r ∈ wb.T` (`\label{phase0}`, `zero_sum.tex:849`):
replaces `T ↦ T.image (· - r)`, `C ↦ fun x ↦ C x - r`, and `s ↦ s + 2 • r`, preserving `R`,
`Γ`, and `size`. -/
noncomputable def WellBehavedTuple.shift {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
    (wb : WellBehavedTuple c₀ Δ κ) (r : Γ₀) (hr : r ∈ wb.T) : WellBehavedTuple c₀ Δ κ :=
  let _ := Classical.decEq Γ₀
  { R := wb.R, Γ := wb.Γ, T := wb.T.image (· - r), C := fun x ↦ wb.C x - r, s := wb.s + 2 • r
    C_mem := fun x hx ↦ Finset.mem_image_of_mem (· - r) (wb.C_mem x hx)
    c_correct := fun x hx y hy hxy ↦ by
      rw [show wb.s + 2 • r + (wb.C x - r) + (wb.C y - r) = wb.s + wb.C x + wb.C y by
        rw [two_nsmul]; abel]
      exact wb.c_correct x hx y hy hxy
    T_order := fun t' ht' ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'; rw [nsmul_sub]
      exact wb.Γ.sub_mem (wb.T_order t ht) (wb.T_order r hr)
    R_size := wb.R_size }

section ShiftAPI

variable {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}
  (wb : WellBehavedTuple c₀ Δ κ) (r : Γ₀) (hr : r ∈ wb.T)

/-- Shifting preserves the vertex set `R`. -/
@[simp] theorem WellBehavedTuple.shift_R : (wb.shift r hr).R = wb.R := by rfl
/-- Shifting preserves the subgroup `Γ`. -/
@[simp] theorem WellBehavedTuple.shift_Γ : (wb.shift r hr).Γ = wb.Γ := by rfl
/-- Definitional description of the shifted color set `(wb.shift r hr).T`. -/
theorem WellBehavedTuple.shift_T_def [DecidableEq Γ₀] :
    (wb.shift r hr).T = wb.T.image (· - r) := by ext t; simp [WellBehavedTuple.shift]
/-- Membership characterization for `(wb.shift r hr).T`. -/
@[simp] theorem WellBehavedTuple.mem_shift_T (t : Γ₀) :
    t ∈ (wb.shift r hr).T ↔ ∃ a ∈ wb.T, a - r = t := by
  classical
  rw [WellBehavedTuple.shift_T_def, Finset.mem_image]
/-- Zero lies in `(wb.shift r hr).T`. -/
theorem WellBehavedTuple.zero_mem_shift_T : (0 : Γ₀) ∈ (wb.shift r hr).T :=
  (wb.mem_shift_T r hr 0).mpr ⟨r, hr, sub_self r⟩
/-- Shifting preserves the cardinality of `T`. -/
@[simp] theorem WellBehavedTuple.card_shift_T : (wb.shift r hr).T.card = wb.T.card := by
  classical
  rw [WellBehavedTuple.shift_T_def]; exact Finset.card_image_of_injective wb.T sub_left_injective
/-- Definitional unfolding of `(wb.shift r hr).C`. -/
theorem WellBehavedTuple.shift_C_def : (wb.shift r hr).C = fun x ↦ wb.C x - r := by rfl
/-- Pointwise evaluation of `(wb.shift r hr).C`. -/
@[simp] theorem WellBehavedTuple.shift_C_apply (x : R₀) :
    (wb.shift r hr).C x = wb.C x - r := by rfl
/-- Shifting updates `s` to `s + 2 • r`. -/
@[simp] theorem WellBehavedTuple.shift_s : (wb.shift r hr).s = wb.s + 2 • r := by rfl
/-- Shifting preserves `size`. -/
@[simp] theorem WellBehavedTuple.shift_size : (wb.shift r hr).size = wb.size := by rfl

/-- Shifting preserves injectivity of `QuotientAddGroup.mk' wb.Γ` on `T`. -/
theorem WellBehavedTuple.injOn_shift_T
    (hinj : Set.InjOn (QuotientAddGroup.mk' wb.Γ) wb.T) :
    Set.InjOn (QuotientAddGroup.mk' (wb.shift r hr).Γ) (wb.shift r hr).T := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨a₁, ha₁, rfl⟩ := (wb.mem_shift_T r hr t₁).mp ht₁
  obtain ⟨a₂, ha₂, rfl⟩ := (wb.mem_shift_T r hr t₂).mp ht₂
  have h := congrArg (· + QuotientAddGroup.mk' wb.Γ r) heq
  change QuotientAddGroup.mk' wb.Γ (a₁ - r) + QuotientAddGroup.mk' wb.Γ r =
    QuotientAddGroup.mk' wb.Γ (a₂ - r) + QuotientAddGroup.mk' wb.Γ r at h
  rw [map_sub, map_sub, sub_add_cancel, sub_add_cancel] at h
  rw [hinj ha₁ ha₂ h]

end ShiftAPI

/-- Existence of a minimal-size `κ`-well-behaved tuple (`\label{phase0}`) with coset-normalized
`|T| * size ≤ |Γ₀|` and `0 ∈ T` maximizing the color-class cardinality whenever `R.Nonempty`. -/
theorem exists_min_wellBehavedTuple [DecidableEq Γ₀]
    (c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (Δ κ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ wb : WellBehavedTuple c₀ Δ κ,
      (∀ wb' : WellBehavedTuple c₀ Δ κ, wb.size ≤ wb'.size) ∧
      wb.T.card * wb.size ≤ Nat.card Γ₀ ∧
      (wb.R.Nonempty → (0 : Γ₀) ∈ wb.T ∧
        ∀ t ∈ wb.T, (wb.R.filter fun x ↦ wb.C x = t).card ≤
          (wb.R.filter fun x ↦ wb.C x = 0).card) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ wb : WellBehavedTuple c₀ Δ κ, wb.size = m
  have hex : ∃ m, P m :=
    ⟨(initialWellBehavedTuple c₀ Δ κ hΔ).size, initialWellBehavedTuple c₀ Δ κ hΔ, rfl⟩
  obtain ⟨wb₀, hwb₀⟩ := Nat.find_spec hex
  have hmin₀ : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb₀.size ≤ wb'.size := fun wb' ↦ by
    rw [hwb₀]; exact Nat.find_min' hex ⟨wb', rfl⟩
  obtain ⟨wb₁, _, hΓ₁, _, _, hmul₁⟩ := exists_wellBehavedTuple_card_T_mul_le wb₀
  have hmin₁ : ∀ wb' : WellBehavedTuple c₀ Δ κ, wb₁.size ≤ wb'.size := fun wb' ↦ by
    rw [WellBehavedTuple.size_def, hΓ₁, ← WellBehavedTuple.size_def]; exact hmin₀ wb'
  have hmul₁' : wb₁.T.card * wb₁.size ≤ Nat.card Γ₀ := by
    simpa [WellBehavedTuple.size_def] using hmul₁
  by_cases hR : wb₁.R.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hR
    have hTne : wb₁.T.Nonempty := ⟨wb₁.C x₀, wb₁.C_mem x₀ hx₀⟩
    obtain ⟨r, hrT, hr_max⟩ :=
      Finset.exists_max_image wb₁.T (fun t ↦ (wb₁.R.filter fun x ↦ wb₁.C x = t).card) hTne
    let wb := wb₁.shift r hrT
    refine ⟨wb, fun wb' ↦ ?_, ?_, fun _ ↦ ⟨wb₁.zero_mem_shift_T r hrT, fun t' ht' ↦ ?_⟩⟩
    · rw [wb₁.shift_size r hrT]; exact hmin₁ wb'
    · rw [wb₁.shift_size r hrT, wb₁.card_shift_T r hrT]; exact hmul₁'
    · obtain ⟨t, ht, rfl⟩ := (wb₁.mem_shift_T r hrT t').mp ht'
      have hft : (wb.R.filter fun x ↦ wb.C x = t - r) = wb₁.R.filter fun x ↦ wb₁.C x = t := by
        ext x; simp [wb]
      have hf0 : (wb.R.filter fun x ↦ wb.C x = 0) = wb₁.R.filter fun x ↦ wb₁.C x = r := by
        ext x; simp [wb, sub_eq_zero]
      rw [hft, hf0]; exact hr_max t ht
  · exact ⟨wb₁, hmin₁, hmul₁', fun h ↦ absurd h hR⟩

end Phase0Setup

/-! ### 3. Phase 0 Pools (`\label{R'R_size}`) and Shifted Edge Coloring (`\cref{newcol}`) -/

section PoolsAndColoring

variable {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ κ : ℕ}

/-- The Phase 1 vertex pool `R₁ := {x ∈ R : C(x) = 0}` (`\label{phase0}`). -/
noncomputable def phase1Pool (wb : WellBehavedTuple c₀ Δ κ) : Finset R₀ :=
  let _ := Classical.decEq Γ₀
  wb.R.filter fun x ↦ wb.C x = 0

/-- Definitional characterization of `phase1Pool`. -/
theorem phase1Pool_def [DecidableEq Γ₀] (wb : WellBehavedTuple c₀ Δ κ) :
    phase1Pool wb = wb.R.filter fun x ↦ wb.C x = 0 := by ext x; simp [phase1Pool]

/-- Membership characterization for `phase1Pool`. -/
@[simp] theorem mem_phase1Pool (wb : WellBehavedTuple c₀ Δ κ) (x : R₀) :
    x ∈ phase1Pool wb ↔ x ∈ wb.R ∧ wb.C x = 0 := by
  classical
  rw [phase1Pool_def, Finset.mem_filter]

/-- `phase1Pool wb` is a subset of `wb.R`. -/
theorem phase1Pool_subset_R (wb : WellBehavedTuple c₀ Δ κ) : phase1Pool wb ⊆ wb.R :=
  fun _ hx ↦ ((mem_phase1Pool wb _).mp hx).1

/-- Every vertex in `phase1Pool wb` has color `0` under `wb.C`. -/
theorem C_eq_zero_of_mem_phase1Pool (wb : WellBehavedTuple c₀ Δ κ) {x : R₀}
    (hx : x ∈ phase1Pool wb) : wb.C x = 0 := ((mem_phase1Pool wb x).mp hx).2

/-- The Phase 2 vertex pool `R₁ := ⋃_{i ∈ T : |C_i| ≥ 2Δ²} C_i` (`\label{phase0}`). -/
noncomputable def phase2Pool {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) : Finset R₀ :=
  let _ := Classical.decEq Γ₀
  wb.R.filter fun x ↦ 2 * Δ ^ 2 ≤ (wb.R.filter fun y ↦ wb.C y = wb.C x).card

/-- Definitional characterization of `phase2Pool`. -/
theorem phase2Pool_def [DecidableEq Γ₀] {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) :
    phase2Pool wb Δ =
      wb.R.filter fun x ↦ 2 * Δ ^ 2 ≤ (wb.R.filter fun y ↦ wb.C y = wb.C x).card := by
  ext x; simp only [phase2Pool, Finset.mem_filter]
  refine and_congr_right fun _ ↦ iff_of_eq ?_
  congr 2; ext y; simp

/-- Membership characterization for `phase2Pool`. -/
@[simp] theorem mem_phase2Pool [DecidableEq Γ₀] {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ)
    (x : R₀) :
    x ∈ phase2Pool wb Δ ↔
      x ∈ wb.R ∧ 2 * Δ ^ 2 ≤ (wb.R.filter fun y ↦ wb.C y = wb.C x).card := by
  rw [phase2Pool_def, Finset.mem_filter]

/-- `phase2Pool wb Δ` is a subset of `wb.R`. -/
theorem phase2Pool_subset_R {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) :
    phase2Pool wb Δ ⊆ wb.R := by
  classical
  intro x hx; exact ((mem_phase2Pool wb Δ x).mp hx).1

/-- Phase 1 vertex-pool lower bound (`Remark \ref{R'R_size}` (1)):
`|R| / |T| ≤ |phase1Pool wb|` and `|R| / α(Δ) ≤ |phase1Pool wb|`. -/
theorem card_phase1Pool_ge [DecidableEq Γ₀] (wb : WellBehavedTuple c₀ Δ κ)
    (hR : wb.R.Nonempty) (hT : wb.T.card * wb.size ≤ Nat.card Γ₀)
    (hα : Nat.card Γ₀ ≤ alpha Δ * wb.size)
    (hmax : ∀ t ∈ wb.T,
      (wb.R.filter fun x ↦ wb.C x = t).card ≤ (wb.R.filter fun x ↦ wb.C x = 0).card) :
    (wb.R.card : ℝ) / (wb.T.card : ℝ) ≤ ((phase1Pool wb).card : ℝ) ∧
      (wb.R.card : ℝ) / (alpha Δ : ℝ) ≤ ((phase1Pool wb).card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hR
  have hTpos : 0 < wb.T.card := Finset.card_pos.mpr ⟨wb.C x₀, wb.C_mem x₀ hx₀⟩
  have hα_nat : wb.T.card ≤ alpha Δ := Nat.le_of_mul_le_mul_right (hT.trans hα) wb.size_pos
  have hα_pos : 0 < alpha Δ := lt_of_lt_of_le hTpos hα_nat
  have hsum : wb.R.card ≤ wb.T.card * (phase1Pool wb).card := by
    calc wb.R.card = ∑ t ∈ wb.T, (wb.R.filter fun x ↦ wb.C x = t).card :=
          Finset.card_eq_sum_card_fiberwise wb.C_mem
      _ ≤ ∑ _t ∈ wb.T, (wb.R.filter fun x ↦ wb.C x = 0).card :=
          Finset.sum_le_sum fun t ht ↦ hmax t ht
      _ = wb.T.card * (phase1Pool wb).card := by
          rw [Finset.sum_const, smul_eq_mul, phase1Pool_def]
  have hsum_real : (wb.R.card : ℝ) ≤ (wb.T.card : ℝ) * ((phase1Pool wb).card : ℝ) := by
    exact_mod_cast hsum
  have hTpos_real : (0 : ℝ) < (wb.T.card : ℝ) := by exact_mod_cast hTpos
  have hαpos_real : (0 : ℝ) < (alpha Δ : ℝ) := by exact_mod_cast hα_pos
  have hTle_real : (wb.T.card : ℝ) ≤ (alpha Δ : ℝ) := by exact_mod_cast hα_nat
  refine ⟨(div_le_iff₀ hTpos_real).mpr (by linarith), (div_le_iff₀ hαpos_real).mpr ?_⟩
  exact hsum_real.trans
    ((mul_le_mul_of_nonneg_right hTle_real (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))

private lemma card_sdiff_phase2Pool_le {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) :
    (wb.R \ phase2Pool wb Δ).card ≤ 2 * Δ ^ 2 * wb.T.card := by
  classical
  let S := wb.R \ phase2Pool wb Δ
  have hS_mem : ∀ x ∈ S, wb.C x ∈ wb.T := fun x hx ↦ wb.C_mem x (Finset.sdiff_subset hx)
  have hfiber : ∀ t ∈ wb.T, (S.filter fun x ↦ wb.C x = t).card ≤ 2 * Δ ^ 2 := by
    intro t _
    by_cases hne : (S.filter fun x ↦ wb.C x = t).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨hx₀S, hx₀C⟩ := Finset.mem_filter.mp hx₀
      have hlt : (wb.R.filter fun y ↦ wb.C y = wb.C x₀).card < 2 * Δ ^ 2 := by
        by_contra hge
        exact (Finset.mem_sdiff.mp hx₀S).2
          ((mem_phase2Pool wb Δ x₀).mpr ⟨(Finset.mem_sdiff.mp hx₀S).1, Nat.le_of_not_lt hge⟩)
      have hsub : S.filter (fun x ↦ wb.C x = t) ⊆ wb.R.filter (fun y ↦ wb.C y = wb.C x₀) := by
        intro x hx; obtain ⟨hxS, hxC⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxS).1, hxC.trans hx₀C.symm⟩
      exact (Finset.card_le_card hsub).trans hlt.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  calc S.card = ∑ t ∈ wb.T, (S.filter fun x ↦ wb.C x = t).card :=
        Finset.card_eq_sum_card_fiberwise hS_mem
    _ ≤ ∑ _t ∈ wb.T, 2 * Δ ^ 2 := Finset.sum_le_sum hfiber
    _ = 2 * Δ ^ 2 * wb.T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Additive Phase 2 vertex-pool lower bound (`Remark \ref{R'R_size}` (2)):
`|R| ≤ |phase2Pool wb Δ| + 2Δ²|T|`. -/
theorem card_le_card_phase2Pool_add {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) :
    wb.R.card ≤ (phase2Pool wb Δ).card + 2 * Δ ^ 2 * wb.T.card := by
  have hsplit := Finset.card_sdiff_add_card_eq_card (phase2Pool_subset_R wb Δ)
  have hle := card_sdiff_phase2Pool_le wb Δ; omega

/-- Phase 2 vertex-pool lower bound in `ℕ` (`Remark \ref{R'R_size}` (2)):
`|R| - 2Δ²|T| ≤ |phase2Pool wb Δ|` and `|R| - 2Δ²|Γ₀| ≤ |phase2Pool wb Δ|`. -/
theorem card_phase2Pool_ge {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) :
    wb.R.card - 2 * Δ ^ 2 * wb.T.card ≤ (phase2Pool wb Δ).card ∧
      wb.R.card - 2 * Δ ^ 2 * Nat.card Γ₀ ≤ (phase2Pool wb Δ).card := by
  have h1 := card_le_card_phase2Pool_add wb Δ
  have hmul : 2 * Δ ^ 2 * wb.T.card ≤ 2 * Δ ^ 2 * Nat.card Γ₀ :=
    Nat.mul_le_mul_left _ wb.card_T_le_natCard
  exact ⟨by omega, by omega⟩

/-- Phase 2 vertex-pool lower bound in `ℝ` (`Remark \ref{R'R_size}` (2)). -/
theorem card_phase2Pool_ge_real {Δ' : ℕ} (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) :
    (wb.R.card : ℝ) - 2 * (Δ : ℝ) ^ 2 * (wb.T.card : ℝ) ≤ ((phase2Pool wb Δ).card : ℝ) ∧
      (wb.R.card : ℝ) - 2 * (Δ : ℝ) ^ 2 * (Nat.card Γ₀ : ℝ) ≤ ((phase2Pool wb Δ).card : ℝ) := by
  have h1 :
      (wb.R.card : ℝ) ≤ ((phase2Pool wb Δ).card : ℝ) + 2 * (Δ : ℝ) ^ 2 * (wb.T.card : ℝ) := by
    exact_mod_cast card_le_card_phase2Pool_add wb Δ
  have hT : (wb.T.card : ℝ) ≤ (Nat.card Γ₀ : ℝ) := by exact_mod_cast wb.card_T_le_natCard
  have h2 : 2 * (Δ : ℝ) ^ 2 * (wb.T.card : ℝ) ≤ 2 * (Δ : ℝ) ^ 2 * (Nat.card Γ₀ : ℝ) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- Every color class in `phase2Pool wb Δ` coincides with the full color class in `wb.R`
whenever it is nonempty. -/
theorem filter_phase2Pool_eq_filter_R [DecidableEq Γ₀] {Δ' : ℕ}
    (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) {t : Γ₀}
    (hne : ((phase2Pool wb Δ).filter fun x ↦ wb.C x = t).Nonempty) :
    (phase2Pool wb Δ).filter (fun x ↦ wb.C x = t) = wb.R.filter (fun x ↦ wb.C x = t) := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨hx₀P, hx₀C⟩ := Finset.mem_filter.mp hx₀
  have hcard : 2 * Δ ^ 2 ≤ (wb.R.filter fun y ↦ wb.C y = t).card := by
    simpa [hx₀C] using ((mem_phase2Pool wb Δ x₀).mp hx₀P).2
  ext x; simp only [Finset.mem_filter, mem_phase2Pool]
  exact ⟨fun ⟨⟨hxR, _⟩, hxC⟩ ↦ ⟨hxR, hxC⟩,
    fun ⟨hxR, hxC⟩ ↦ ⟨⟨hxR, by simpa [hxC] using hcard⟩, hxC⟩⟩

/-- Every nonempty color class in `phase2Pool wb Δ` has size at least `2Δ²`
(`Remark \ref{R'R_size}` (2)). -/
theorem card_colorClass_phase2Pool_ge [DecidableEq Γ₀] {Δ' : ℕ}
    (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) {t : Γ₀}
    (hne : ((phase2Pool wb Δ).filter fun x ↦ wb.C x = t).Nonempty) :
    2 * Δ ^ 2 ≤ ((phase2Pool wb Δ).filter fun x ↦ wb.C x = t).card := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨hx₀P, hx₀C⟩ := Finset.mem_filter.mp hx₀
  rw [filter_phase2Pool_eq_filter_R wb Δ ⟨x₀, hx₀⟩]
  simpa [hx₀C] using ((mem_phase2Pool wb Δ x₀).mp hx₀P).2

/-- The shifted edge coloring `c₁(xy) := c₀(xy) - wb.s - wb.C x - wb.C y ∈ wb.Γ` for
`x, y ∈ wb.R` (and `0` outside `wb.R`) (`\cref{newcol}`). -/
noncomputable def shiftedEdgeColoring (wb : WellBehavedTuple c₀ Δ κ) :
    SimpleGraph.TopEdgeLabeling R₀ wb.Γ :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y hxy ↦
      if h : x ∈ wb.R ∧ y ∈ wb.R then
        ⟨c₀.get x y hxy - wb.s - wb.C x - wb.C y, wb.sub_s_C_mem_Γ h.1 h.2 hxy⟩
      else 0)
    (fun x y hxy ↦ by
      by_cases h : x ∈ wb.R ∧ y ∈ wb.R
      · have hyx : y ∈ wb.R ∧ x ∈ wb.R := ⟨h.2, h.1⟩
        rw [dite_eq_left_of_eq_true (eq_true hyx), dite_eq_left_of_eq_true (eq_true h)]
        refine Subtype.ext ?_
        change c₀.get y x hxy.symm - wb.s - wb.C y - wb.C x =
          c₀.get x y hxy - wb.s - wb.C x - wb.C y
        rw [SimpleGraph.EdgeLabeling.get_comm]; abel
      · have hyx : ¬ (y ∈ wb.R ∧ x ∈ wb.R) := fun h' ↦ h ⟨h'.2, h'.1⟩
        rw [dite_eq_right_of_eq_false (eq_false hyx), dite_eq_right_of_eq_false (eq_false h)])

/-- Definitional formula for `(shiftedEdgeColoring wb).get` on edges within `wb.R`. -/
@[simp]
theorem shiftedEdgeColoring_get_coe (wb : WellBehavedTuple c₀ Δ κ) {x y : R₀}
    (hx : x ∈ wb.R) (hy : y ∈ wb.R) (hxy : x ≠ y) :
    ((shiftedEdgeColoring wb).get x y hxy : Γ₀) =
      c₀.get x y hxy - wb.s - wb.C x - wb.C y := by
  change (Subtype.val ((SimpleGraph.EdgeLabeling.mk _ _).get x y hxy)) = _
  rw [SimpleGraph.EdgeLabeling.get_mk, dite_eq_left_of_eq_true (eq_true ⟨hx, hy⟩)]

/-- Outside `wb.R × wb.R`, `shiftedEdgeColoring` assigns color `0`. -/
theorem shiftedEdgeColoring_get_of_not_mem (wb : WellBehavedTuple c₀ Δ κ) {x y : R₀}
    (h : ¬ (x ∈ wb.R ∧ y ∈ wb.R)) (hxy : x ≠ y) :
    (shiftedEdgeColoring wb).get x y hxy = 0 := by
  change (SimpleGraph.EdgeLabeling.mk _ _).get x y hxy = 0
  rw [SimpleGraph.EdgeLabeling.get_mk, dite_eq_right_of_eq_false (eq_false h)]

/-- Inverse relation recovering `c₀.get x y hxy` from `shiftedEdgeColoring` on `wb.R`. -/
theorem c₀_get_eq_shiftedEdgeColoring (wb : WellBehavedTuple c₀ Δ κ) {x y : R₀}
    (hx : x ∈ wb.R) (hy : y ∈ wb.R) (hxy : x ≠ y) :
    c₀.get x y hxy =
      ((shiftedEdgeColoring wb).get x y hxy : Γ₀) + wb.s + wb.C x + wb.C y := by
  rw [shiftedEdgeColoring_get_coe wb hx hy hxy]; abel

/-- On `phase1Pool wb`, `shiftedEdgeColoring` simplifies to `c₀.get x y hxy - wb.s`
(`\cref{newcol}`). -/
theorem shiftedEdgeColoring_get_coe_of_mem_phase1Pool (wb : WellBehavedTuple c₀ Δ κ)
    {x y : R₀} (hx : x ∈ phase1Pool wb) (hy : y ∈ phase1Pool wb) (hxy : x ≠ y) :
    ((shiftedEdgeColoring wb).get x y hxy : Γ₀) = c₀.get x y hxy - wb.s := by
  rw [shiftedEdgeColoring_get_coe wb (phase1Pool_subset_R wb hx)
      (phase1Pool_subset_R wb hy) hxy,
    C_eq_zero_of_mem_phase1Pool wb hx, C_eq_zero_of_mem_phase1Pool wb hy, sub_zero, sub_zero]

end PoolsAndColoring

end Papers.arxiv_2512_17790

end

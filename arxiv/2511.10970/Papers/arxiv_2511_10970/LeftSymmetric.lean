module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Papers.arxiv_2511_10970.GradedAnsatz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Classification of Graded Compatible Left-Symmetric Extensions

This module completes the classification of compatible left-symmetric algebraic structures of
graded form on the generalized loop Heisenberg-Virasoro algebra $\mathcal{L}(\Gamma)$ over
$\mathbb{C}$ extending the Virasoro-sector ansatz `virAnsatz34 ε`, under standard Lean axioms.
Compiling counterexamples for the Section 3 source discrepancies live in
`GradedCounterexamples.lean`.

## Main declarations

- `gradedCompatibleSystem_virAnsatz34_iff`: for any nontrivial additive subgroup
  $\Gamma \le \mathbb{C}$ and any $\varepsilon \in \mathbb{C} \setminus \{0\}$ with
  $1 + \varepsilon\mu \neq 0$ for all $\mu \in \Gamma$, `GradedCompatibleSystem
  (virAnsatz34 ε) b c d e` holds if and only if $(b, c, d, e)$ belongs to the unified
  `(m, κ, λ)` family with `(∀ s, m s = 0) ∨ (κ = 0 ∧ λ = 0)`.
- `isCompatibleLeftSymmetric_virAnsatz34_iff`: operator-level classification of all graded
  compatible left-symmetric multiplications extending `virAnsatz34 ε`.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3:
  - Lines 645–762 (eq. (3.4) and the second lemma of Section 3.1, 15th theorem-like environment):
    `gradedCompatibleSystem_virAnsatz34_iff`, `isCompatibleLeftSymmetric_virAnsatz34_iff`.

## Formalization Notes

All Section 3 source discrepancies are documented with compiling counterexamples in
`Papers/arxiv_2511_10970/GradedCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2511_10970

/-! ### 3. Classification of Graded Extensions of `virAnsatz34` -/

section ClassificationVirAnsatz34

noncomputable section

variable {Γ : AddSubgroup ℂ}

private def BNorm (ε : ℂ) (b : Γ → ℤ → Γ → ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) : ℂ :=
  (1 + ε * ((α : ℂ) + (β : ℂ))) / (1 + ε * (β : ℂ)) * b α i β j

private def CNorm (ε : ℂ) (c : Γ → ℤ → Γ → ℤ → ℂ) (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) : ℂ :=
  (1 + ε * ((α : ℂ) + (β : ℂ))) / (1 + ε * (β : ℂ)) * c α i β j

private theorem eq37_of_sys {ε : ℂ} (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0)
    {b c d e : Γ → ℤ → Γ → ℤ → ℂ} (hsys : GradedCompatibleSystem (virAnsatz34 ε) b c d e)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    (1 + ε * (β : ℂ)) * BNorm ε b α i β j - (1 + ε * (α : ℂ)) * CNorm ε c β j α i =
      -(β : ℂ) * (1 + ε * ((α : ℂ) + (β : ℂ))) := by
  have hα : 1 + ε * (α : ℂ) ≠ 0 := hε α
  have hβ : 1 + ε * (β : ℂ) ≠ 0 := hε β
  have h2 := hsys.eq2 α i β j
  simp only [BNorm, CNorm]
  field_simp [hα, hβ]
  rw [add_comm (β : ℂ) (α : ℂ)]
  linear_combination (1 + ε * ((α : ℂ) + (β : ℂ))) * h2

private theorem eq39_of_sys {ε : ℂ} (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0)
    {b c d e : Γ → ℤ → Γ → ℤ → ℂ} (hsys : GradedCompatibleSystem (virAnsatz34 ε) b c d e)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ) :
    CNorm ε c β j γ k * BNorm ε b α i (β + γ) (j + k) +
      (γ : ℂ) * CNorm ε c β j (α + γ) (i + k) =
      -(β : ℂ) * CNorm ε c (α + β) (i + j) γ k := by
  have hγ : 1 + ε * (γ : ℂ) ≠ 0 := hε γ
  have hβγ : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := by
    simpa [AddSubgroup.coe_add] using hε (β + γ)
  have hαγ : 1 + ε * ((α : ℂ) + (γ : ℂ)) ≠ 0 := by
    simpa [AddSubgroup.coe_add] using hε (α + γ)
  have h6 := hsys.eq6 α i β j γ k
  simp only [virAnsatz34_apply, CNorm, BNorm, AddSubgroup.coe_add] at h6 ⊢
  have h6_mul :
      c β j γ k * b α i (β + γ) (j + k) * (1 + ε * ((α : ℂ) + (γ : ℂ))) +
        (γ : ℂ) * (1 + ε * (γ : ℂ)) * c β j (α + γ) (i + k) =
      -(β : ℂ) * c (α + β) (i + j) γ k * (1 + ε * ((α : ℂ) + (γ : ℂ))) := by
    have hz := congr_arg (fun z ↦ z * (1 + ε * ((α : ℂ) + (γ : ℂ)))) h6
    field_simp [hαγ] at hz
    linear_combination hz
  have hL :
      CNorm ε c β j γ k * BNorm ε b α i (β + γ) (j + k) +
        (γ : ℂ) * CNorm ε c β j (α + γ) (i + k) =
      ((1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) /
          ((1 + ε * (γ : ℂ)) * (1 + ε * ((α : ℂ) + (γ : ℂ))))) *
        (c β j γ k * b α i (β + γ) (j + k) * (1 + ε * ((α : ℂ) + (γ : ℂ))) +
          (γ : ℂ) * (1 + ε * (γ : ℂ)) * c β j (α + γ) (i + k)) := by
    simp only [CNorm, BNorm, AddSubgroup.coe_add]
    have h1 : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
    have h2 : (β : ℂ) + ((α : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
    rw [h1, h2]
    field_simp [hγ, hβγ, hαγ]
  have hR :
      -(β : ℂ) * CNorm ε c (α + β) (i + j) γ k =
      ((1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) /
          ((1 + ε * (γ : ℂ)) * (1 + ε * ((α : ℂ) + (γ : ℂ))))) *
        (-(β : ℂ) * c (α + β) (i + j) γ k * (1 + ε * ((α : ℂ) + (γ : ℂ)))) := by
    simp only [CNorm, AddSubgroup.coe_add]
    field_simp [hγ, hαγ]
  simp only [CNorm, BNorm, AddSubgroup.coe_add] at hL hR
  rw [hL, hR, h6_mul]

/-- Pure-`CNorm` master identity obtained by eliminating `BNorm` via `eq37_of_sys` in
`eq39_of_sys`. -/
private theorem cNorm_master {ε : ℂ} (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0)
    {b c d e : Γ → ℤ → Γ → ℤ → ℂ} (hsys : GradedCompatibleSystem (virAnsatz34 ε) b c d e)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ) :
    CNorm ε c β j γ k *
        ((1 + ε * (α : ℂ)) * CNorm ε c (β + γ) (j + k) α i -
          ((β : ℂ) + (γ : ℂ)) * (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)))) +
      (1 + ε * ((β : ℂ) + (γ : ℂ))) *
        ((γ : ℂ) * CNorm ε c β j (α + γ) (i + k) +
          (β : ℂ) * CNorm ε c (α + β) (i + j) γ k) = 0 := by
  have hβγ : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := by
    simpa [AddSubgroup.coe_add] using hε (β + γ)
  have h37 := eq37_of_sys hε hsys α i (β + γ) (j + k)
  have h39 := eq39_of_sys hε hsys α i β j γ k
  simp only [AddSubgroup.coe_add] at h37
  have h37' : (1 + ε * ((β : ℂ) + (γ : ℂ))) * BNorm ε b α i (β + γ) (j + k) =
      (1 + ε * (α : ℂ)) * CNorm ε c (β + γ) (j + k) α i -
        ((β : ℂ) + (γ : ℂ)) * (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
    linear_combination h37
  have hmul : (1 + ε * ((β : ℂ) + (γ : ℂ))) *
      (CNorm ε c β j γ k * BNorm ε b α i (β + γ) (j + k) +
        (γ : ℂ) * CNorm ε c β j (α + γ) (i + k) -
        (-(β : ℂ) * CNorm ε c (α + β) (i + j) γ k)) = 0 := by
    rw [sub_eq_zero.mpr h39, mul_zero]
  linear_combination hmul - CNorm ε c β j γ k * h37'

private theorem cNorm_master_scaled {ε : ℂ} (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0)
    {b c d e : Γ → ℤ → Γ → ℤ → ℂ} (hsys : GradedCompatibleSystem (virAnsatz34 ε) b c d e)
    (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ) :
    let Ψ : Γ → ℤ → Γ → ℤ → ℂ := fun x p y q ↦
      CNorm ε c x p y q / (1 + ε * ((x : ℂ) + (y : ℂ)))
    Ψ β j γ k * ((1 + ε * (α : ℂ)) * Ψ (β + γ) (j + k) α i - ((β : ℂ) + (γ : ℂ))) +
      (γ : ℂ) * Ψ β j (α + γ) (i + k) + (β : ℂ) * Ψ (α + β) (i + j) γ k = 0 := by
  intro Ψ
  have hβγ : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := by
    simpa [AddSubgroup.coe_add] using hε (β + γ)
  have hαβγ : 1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)) ≠ 0 := by
    simpa [AddSubgroup.coe_add, add_assoc] using hε (α + (β + γ))
  have hm := cNorm_master hε hsys α i β j γ k
  have hC1 : CNorm ε c β j γ k = (1 + ε * ((β : ℂ) + (γ : ℂ))) * Ψ β j γ k := by
    simp only [Ψ]
    field_simp [hβγ]
  have hC2 : CNorm ε c (β + γ) (j + k) α i =
      (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) * Ψ (β + γ) (j + k) α i := by
    simp only [Ψ, AddSubgroup.coe_add]
    have hsum : (β : ℂ) + (γ : ℂ) + (α : ℂ) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
    rw [hsum]
    field_simp [hαβγ]
  have hC3 : CNorm ε c β j (α + γ) (i + k) =
      (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) * Ψ β j (α + γ) (i + k) := by
    simp only [Ψ, AddSubgroup.coe_add]
    have hsum : (β : ℂ) + ((α : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
    rw [hsum]
    field_simp [hαβγ]
  have hC4 : CNorm ε c (α + β) (i + j) γ k =
      (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) * Ψ (α + β) (i + j) γ k := by
    simp only [Ψ, AddSubgroup.coe_add]
    field_simp [hαβγ]
  rw [hC1, hC2, hC3, hC4] at hm
  have hfac :
      (1 + ε * ((β : ℂ) + (γ : ℂ))) * (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) *
        (Ψ β j γ k * ((1 + ε * (α : ℂ)) * Ψ (β + γ) (j + k) α i - ((β : ℂ) + (γ : ℂ))) +
          (γ : ℂ) * Ψ β j (α + γ) (i + k) + (β : ℂ) * Ψ (α + β) (i + j) γ k) = 0 := by
    linear_combination hm
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hβγ hαβγ)

/-- Helper: every `Ψ : Γ → ℤ → Γ → ℤ → ℂ` solving the normalized master equation with `ε ≠ 0`
satisfies `Ψ α i β j = 0` for `α + β ≠ 0` and depends on `-(γ : ℂ) * m (i + j)` on `α + β = 0`. -/
private theorem psi_classification {ε : ℂ} (hε0 : ε ≠ 0) (hΓ : ∃ γ₀ : Γ, γ₀ ≠ 0)
    (Ψ : Γ → ℤ → Γ → ℤ → ℂ)
    (hΨ : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
      Ψ β j γ k * ((1 + ε * (α : ℂ)) * Ψ (β + γ) (j + k) α i - ((β : ℂ) + (γ : ℂ))) +
        (γ : ℂ) * Ψ β j (α + γ) (i + k) + (β : ℂ) * Ψ (α + β) (i + j) γ k = 0) :
    ∃ m : ℤ → ℂ, ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      Ψ α i β j = if α + β = 0 then (β : ℂ) * m (i + j) else 0 := by
  have hright0 : ∀ (x : Γ) (p : ℤ), Ψ x p 0 0 = 0 := by
    intro x p
    have hm' := hΨ 0 0 x p 0 0
    simp only [zero_add, add_zero, ZeroMemClass.coe_zero, zero_mul, mul_zero, one_mul] at hm'
    have hm0 : Ψ x p 0 0 * Ψ x p 0 0 = 0 := by linear_combination hm'
    exact mul_self_eq_zero.mp hm0
  have hstep_cancel : ∀ (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
      Ψ β j γ k * ((1 - ε * (γ : ℂ)) * Ψ (β + γ) (j + k) (-γ) (-k) - ((β : ℂ) + (γ : ℂ))) +
        (β : ℂ) * Ψ (β - γ) (j - k) γ k = 0 := by
    intro β j γ k
    have hm := hΨ (-γ) (-k) β j γ k
    have h00 : Ψ β j (-γ + γ) (-k + k) = 0 := by
      rw [neg_add_cancel, neg_add_cancel]
      exact hright0 β j
    simp only [AddSubgroup.coe_neg, mul_neg, ← sub_eq_add_neg] at hm
    have heq1 : Ψ β j (-γ + γ) (-k + k) = 0 := h00
    rw [heq1, mul_zero, add_zero] at hm
    simpa [sub_eq_add_neg, add_comm] using hm
  have hzero_left_ne : ∀ {x : Γ}, x ≠ 0 → ∀ (p q : ℤ), Ψ 0 p x q = 0 := by
    intro x hx p q
    by_contra hne
    have hxC : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have hrel1 : (1 - ε * (x : ℂ)) * Ψ x (p + q) (-x) (-q) = (x : ℂ) := by
      have hs := hstep_cancel 0 p x q
      simp only [ZeroMemClass.coe_zero, zero_add, zero_sub, zero_mul, add_zero] at hs
      have hmul : Ψ 0 p x q * ((1 - ε * (x : ℂ)) * Ψ x (p + q) (-x) (-q) - (x : ℂ)) = 0 := by
        simpa [sub_eq_add_neg] using hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
    have hdbl : Ψ x (p + q) (-(2 • x)) (-2 * q) = 2 * Ψ 0 p (-x) (-q) := by
      have hm := hΨ (-x) (-q) x (p + q) (-x) (-q)
      have h1 : x + -x = 0 := add_neg_cancel x
      have h2 : p + q + -q = p := by omega
      have h3 : -x + x = 0 := neg_add_cancel x
      have h4 : -q + (p + q) = p := by omega
      have h5 : -x + -x = -(2 • x) := by rw [two_nsmul]; abel
      have h6 : (-q : ℤ) + (-q : ℤ) = -2 * q := by omega
      simp only [AddSubgroup.coe_neg, h1, h2, h3, h4, h5, h6] at hm
      have hfac : ((1 - ε * (x : ℂ)) * Ψ x (p + q) (-x) (-q)) * Ψ 0 p (-x) (-q) -
          (x : ℂ) * Ψ x (p + q) (-(2 • x)) (-2 * q) + (x : ℂ) * Ψ 0 p (-x) (-q) = 0 := by
        calc
          ((1 - ε * (x : ℂ)) * Ψ x (p + q) (-x) (-q)) * Ψ 0 p (-x) (-q) -
              (x : ℂ) * Ψ x (p + q) (-(2 • x)) (-2 * q) + (x : ℂ) * Ψ 0 p (-x) (-q)
            = Ψ x (p + q) (-x) (-q) * ((1 + ε * -(x : ℂ)) * Ψ 0 p (-x) (-q) -
                ((x : ℂ) + -(x : ℂ))) + -(x : ℂ) * Ψ x (p + q) (-(2 • x)) (-2 * q) +
                (x : ℂ) * Ψ 0 p (-x) (-q) := by ring
          _ = 0 := hm
      rw [hrel1] at hfac
      have hxmul : (x : ℂ) * (2 * Ψ 0 p (-x) (-q) - Ψ x (p + q) (-(2 • x)) (-2 * q)) = 0 := by
        linear_combination hfac
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hxmul).resolve_left hxC)).symm
    have heq_uv : 2 * (1 - 2 * ε * (x : ℂ)) * Ψ 0 p x q * Ψ 0 p (-x) (-q) =
        (x : ℂ) * (Ψ 0 p x q - Ψ 0 p (-x) (-q)) := by
      have hm := hΨ (-(2 • x)) (-2 * q) 0 p x q
      have h3 : -(2 • x) + x = -x := by rw [two_nsmul]; abel
      have h5 : -2 * q + q = -q := by omega
      have hcoe : ((-(2 • x) : Γ) : ℂ) = -2 * (x : ℂ) := by
        simp only [AddSubgroup.coe_neg, two_nsmul, AddSubgroup.coe_add]; ring
      simp only [zero_add, ZeroMemClass.coe_zero, zero_mul, add_zero, h3, h5, hcoe] at hm
      rw [hdbl] at hm
      linear_combination hm
    have hvne : Ψ 0 p (-x) (-q) ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero, sub_zero] at heq_uv
      exact hne ((mul_eq_zero.mp heq_uv.symm).resolve_left hxC)
    have hrel2 : (1 + ε * (x : ℂ)) * Ψ (-x) (p - q) x q = -(x : ℂ) := by
      have hs := hstep_cancel 0 p (-x) (-q)
      simp only [ZeroMemClass.coe_zero, zero_add, zero_sub, zero_mul, add_zero, neg_neg,
        AddSubgroup.coe_neg, mul_neg] at hs
      have hstep : Ψ 0 p (-x) (-q) * ((1 + ε * (x : ℂ)) * Ψ (-x) (p - q) x q + (x : ℂ)) = 0 := by
        have hstep' : Ψ 0 p (-x) (-q) *
            ((1 + ε * (x : ℂ)) * Ψ (-x) (p - q) x q + (x : ℂ)) =
            Ψ 0 p (-x) (-q) *
            ((1 - -(ε * (x : ℂ))) * Ψ (-x) (p + -q) x q - -(x : ℂ)) := by
          rw [sub_eq_add_neg p q]; ring
        rw [hstep']; exact hs
      have hsum : (1 + ε * (x : ℂ)) * Ψ (-x) (p - q) x q + (x : ℂ) = 0 :=
        (mul_eq_zero.mp hstep).resolve_left hvne
      exact eq_neg_of_add_eq_zero_left hsum
    have hdbl2 : Ψ (-x) (p - q) (2 • x) (2 * q) = 2 * Ψ 0 p x q := by
      have hm := hΨ x q (-x) (p - q) x q
      have h1 : -x + x = 0 := neg_add_cancel x
      have h2 : p - q + q = p := by omega
      have h3 : x + -x = 0 := add_neg_cancel x
      have h4 : x + x = 2 • x := (two_nsmul x).symm
      have h5 : q + q = 2 * q := by omega
      have h6 : q + (p - q) = p := by omega
      have h7 : p - q = p + -q := sub_eq_add_neg p q
      simp only [h1, h2, h3, h4, h5, h6] at hm
      have hfac : ((1 + ε * (x : ℂ)) * Ψ (-x) (p - q) x q) * Ψ 0 p x q +
          (x : ℂ) * Ψ (-x) (p - q) (2 • x) (2 * q) - (x : ℂ) * Ψ 0 p x q = 0 := by
        rw [h7]
        calc
          ((1 + ε * (x : ℂ)) * Ψ (-x) (p + -q) x q) * Ψ 0 p x q +
              (x : ℂ) * Ψ (-x) (p + -q) (2 • x) (2 * q) - (x : ℂ) * Ψ 0 p x q
            = Ψ (-x) (p + -q) x q * ((1 + ε * (x : ℂ)) * Ψ 0 p x q -
                ((-x : Γ) + (x : ℂ))) + (x : ℂ) * Ψ (-x) (p + -q) (2 • x) (2 * q) +
                ((-x : Γ) : ℂ) * Ψ 0 p x q := by simp only [AddSubgroup.coe_neg]; ring
          _ = 0 := hm
      rw [hrel2] at hfac
      have hxmul : (x : ℂ) * (Ψ (-x) (p - q) (2 • x) (2 * q) - 2 * Ψ 0 p x q) = 0 := by
        linear_combination hfac
      exact sub_eq_zero.mp ((mul_eq_zero.mp hxmul).resolve_left hxC)
    have heq_vu : 2 * (1 + 2 * ε * (x : ℂ)) * Ψ 0 p x q * Ψ 0 p (-x) (-q) =
        (x : ℂ) * (Ψ 0 p x q - Ψ 0 p (-x) (-q)) := by
      have hm := hΨ (2 • x) (2 * q) 0 p (-x) (-q)
      have h3 : 2 • x + -x = x := by rw [two_nsmul]; abel
      have h5 : 2 * q + -q = q := by omega
      have hcoe : ((2 • x : Γ) : ℂ) = 2 * (x : ℂ) := by
        simp only [two_nsmul, AddSubgroup.coe_add]; ring
      simp only [zero_add, ZeroMemClass.coe_zero, zero_mul, add_zero, AddSubgroup.coe_neg,
        h3, h5, hcoe] at hm
      rw [sub_eq_add_neg p q] at hdbl2
      rw [hdbl2] at hm
      linear_combination hm
    have hcontra : 8 * ε * (x : ℂ) * Ψ 0 p x q * Ψ 0 p (-x) (-q) = 0 := by
      linear_combination heq_vu - heq_uv
    have h4 : 8 * ε * (x : ℂ) * Ψ 0 p x q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε0) hxC) hne
    exact hvne ((mul_eq_zero.mp hcontra).resolve_left h4)
  have hleft_all : ∀ (x : Γ) (p q : ℤ), Ψ 0 p x q = 0 := by
    intro x p q
    rcases eq_or_ne x 0 with rfl | hx
    · rcases hΓ with ⟨γ₀, hγ₀⟩
      have hγ₀C : (γ₀ : ℂ) ≠ 0 := fun h ↦ hγ₀ (Subtype.ext h)
      have hm := hΨ (-γ₀) 0 0 p γ₀ q
      simp only [zero_add, neg_add_cancel, add_zero] at hm
      rw [hzero_left_ne hγ₀ p q] at hm
      simp only [zero_mul, zero_add, ZeroMemClass.coe_zero, add_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_left hγ₀C
    · exact hzero_left_ne hx p q
  have hright_all : ∀ (x : Γ) (p q : ℤ), Ψ x p 0 q = 0 := by
    intro x p q
    rcases eq_or_ne x 0 with rfl | hx
    · exact hleft_all 0 p q
    · by_contra hne
      have hxC : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
      have hR1 : (1 - ε * (x : ℂ)) * Ψ x (p + q) (-x) 0 = (x : ℂ) := by
        have hm := hΨ (-x) 0 x p 0 q
        simp only [add_zero, ZeroMemClass.coe_zero, zero_mul, neg_add_cancel, AddSubgroup.coe_neg,
          mul_neg, hleft_all 0 (0 + p) q] at hm
        have hmul : Ψ x p 0 q * ((1 - ε * (x : ℂ)) * Ψ x (p + q) (-x) 0 - (x : ℂ)) = 0 := by
          linear_combination hm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
      have hR2 : ∀ s : ℤ, Ψ (2 • x) s (-x) 0 = 0 := by
        intro s
        have hm := hΨ x 0 x s (-x) 0
        have h1 : x + -x = 0 := add_neg_cancel x
        have h2 : x + x = 2 • x := (two_nsmul x).symm
        rw [h1, h2, zero_add, add_zero] at hm
        rw [hright0 x s, hleft_all x s 0] at hm
        simp only [AddSubgroup.coe_neg, mul_zero, zero_sub, zero_add] at hm
        have hxmul : (x : ℂ) * Ψ (2 • x) s (-x) 0 = 0 := by linear_combination hm
        exact (mul_eq_zero.mp hxmul).resolve_left hxC
      have hR4 : Ψ x (p + q) x 0 = 0 := by
        have hm := hΨ (-x) 0 x (p + q) x 0
        have h1 : x + x = 2 • x := (two_nsmul x).symm
        have h2 : -x + x = 0 := neg_add_cancel x
        rw [h1, h2, zero_add, add_zero] at hm
        rw [hR2 (p + q), hright0 x (p + q), hleft_all x (0 + (p + q)) 0] at hm
        simp only [AddSubgroup.coe_neg, mul_zero, add_zero] at hm
        have hxmul : 2 * (x : ℂ) * Ψ x (p + q) x 0 = 0 := by linear_combination -hm
        exact (mul_eq_zero.mp hxmul).resolve_left (mul_ne_zero two_ne_zero hxC)
      have hR5 : Ψ (2 • x) p 0 q = Ψ x p 0 q := by
        have hm := hΨ x 0 x p 0 q
        have h1 : x + 0 = x := add_zero x
        have h2 : x + x = 2 • x := (two_nsmul x).symm
        simp only [add_zero, zero_add, h1, h2, ZeroMemClass.coe_zero, zero_mul, hR4, mul_zero,
          zero_sub] at hm
        have hxmul : (x : ℂ) * (Ψ (2 • x) p 0 q - Ψ x p 0 q) = 0 := by linear_combination hm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hxmul).resolve_left hxC)
      have hR6 : (1 - 2 * ε * (x : ℂ)) * Ψ (2 • x) (p + q) (-(2 • x)) 0 = 2 * (x : ℂ) := by
        have hm := hΨ (-(2 • x)) 0 (2 • x) p 0 q
        have h2 : -(2 • x) + 2 • x = 0 := neg_add_cancel (2 • x)
        have hcoe1 : ((2 • x : Γ) : ℂ) = 2 * (x : ℂ) := by
          simp only [two_nsmul, AddSubgroup.coe_add]; ring
        have hcoe2 : ((-(2 • x) : Γ) : ℂ) = -2 * (x : ℂ) := by
          simp only [AddSubgroup.coe_neg, two_nsmul, AddSubgroup.coe_add]; ring
        rw [h2, add_zero, zero_add, hleft_all 0 (0 + p) q, hR5] at hm
        simp only [ZeroMemClass.coe_zero, zero_mul, add_zero, hcoe1, hcoe2] at hm
        have hmul : Ψ x p 0 q * ((1 - 2 * ε * (x : ℂ)) * Ψ (2 • x) (p + q) (-(2 • x)) 0 -
            2 * (x : ℂ)) = 0 := by
          linear_combination hm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
      have hR7 : Ψ (2 • x) (p + q) (-(2 • x)) 0 = 2 * Ψ x (p + q) (-x) 0 := by
        have hm := hΨ (-x) 0 (2 • x) (p + q) (-x) 0
        have h1 : 2 • x + -x = x := by rw [two_nsmul]; abel
        have h2 : -x + -x = -(2 • x) := by rw [two_nsmul]; abel
        have h3 : -x + 2 • x = x := by rw [two_nsmul]; abel
        have hcoe1 : ((2 • x : Γ) : ℂ) = 2 * (x : ℂ) := by
          simp only [two_nsmul, AddSubgroup.coe_add]; ring
        rw [h1, h2, h3] at hm
        simp only [zero_add, add_zero] at hm
        rw [hR2 (p + q)] at hm
        simp only [AddSubgroup.coe_neg, zero_mul, hcoe1] at hm
        have hxmul : (x : ℂ) * (2 * Ψ x (p + q) (-x) 0 - Ψ (2 • x) (p + q) (-(2 • x)) 0) = 0 := by
          linear_combination hm
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hxmul).resolve_left hxC)).symm
      have hcontra : 2 * ε * (x : ℂ) ^ 2 = 0 := by
        have h1' : (1 - 2 * ε * (x : ℂ)) * (1 - ε * (x : ℂ)) * Ψ (2 • x) (p + q) (-(2 • x)) 0 =
            2 * (x : ℂ) * (1 - ε * (x : ℂ)) := by
          linear_combination (1 - ε * (x : ℂ)) * hR6
        have h2' : (1 - 2 * ε * (x : ℂ)) * (1 - ε * (x : ℂ)) * Ψ (2 • x) (p + q) (-(2 • x)) 0 =
            2 * (1 - 2 * ε * (x : ℂ)) * (x : ℂ) := by
          rw [hR7]
          linear_combination 2 * (1 - 2 * ε * (x : ℂ)) * hR1
        linear_combination h2' - h1'
      exact (mul_ne_zero (mul_ne_zero two_ne_zero hε0) (pow_ne_zero 2 hxC)) hcontra
  have hT1 : ∀ {u : Γ}, u ≠ 0 → ∀ (α : Γ) (i j k : ℤ),
      Ψ (-u) j (α + u) (i + k) = Ψ (α - u) (i + j) u k := by
    intro u hu α i j k
    have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
    have hm := hΨ α i (-u) j u k
    have h1 : -u + u = 0 := neg_add_cancel u
    have h2 : α + -u = α - u := (sub_eq_add_neg α u).symm
    rw [h1, hleft_all α (j + k) i, h2] at hm
    simp only [mul_zero, zero_sub, AddSubgroup.coe_neg] at hm
    have humul : (u : ℂ) * (Ψ (-u) j (α + u) (i + k) - Ψ (α - u) (i + j) u k) = 0 := by
      linear_combination hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left huC)
  have hdiag_cancel : ∀ (u : Γ) (p q : ℤ), Ψ (-u) p (2 • u) q = 0 := by
    intro u p q
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hleft_all]
    · have h := hT1 hu u 0 p q
      simpa [two_nsmul, sub_self, hleft_all] using h
  have hT2 : ∀ {u : Γ}, u ≠ 0 → ∀ (α : Γ) (i j k : ℤ),
      2 * Ψ (-u) j (α + 2 • u) (i + k) = Ψ (α - u) (i + j) (2 • u) k := by
    intro u hu α i j k
    have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
    have hm := hΨ α i (-u) j (2 • u) k
    have hdiag := hdiag_cancel u j k
    have h2 : α + -u = α - u := (sub_eq_add_neg α u).symm
    have hcoe : ((2 • u : Γ) : ℂ) = 2 * (u : ℂ) := by
      simp only [two_nsmul, AddSubgroup.coe_add]; ring
    simp only [hdiag, zero_mul, zero_add, AddSubgroup.coe_neg, h2, hcoe] at hm
    have humul : (u : ℂ) *
        (2 * Ψ (-u) j (α + 2 • u) (i + k) - Ψ (α - u) (i + j) (2 • u) k) = 0 := by
      linear_combination hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left huC)
  let F : Γ → ℤ → ℂ := fun u s ↦ Ψ (-u) 0 u s
  have hdiag_mode : ∀ (u : Γ) (p q : ℤ), Ψ (-u) p u q = F u (p + q) := by
    intro u p q
    rcases eq_or_ne u 0 with rfl | hu
    · simp [F, hleft_all]
    · have h := hT1 hu 0 p 0 q
      simpa [F, zero_add, zero_sub] using h.symm
  have hsame_zero : ∀ (u : Γ) (s : ℤ), Ψ u 0 u s = 0 := by
    intro u s
    rcases eq_or_ne u 0 with rfl | hu
    · exact hleft_all 0 0 s
    · have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
      have h2u : Ψ (2 • u) s (-u) 0 = 0 := by
        have hm := hΨ u 0 u s (-u) 0
        have h1 : u + -u = 0 := add_neg_cancel u
        have h2 : u + u = 2 • u := (two_nsmul u).symm
        rw [h1, h2, zero_add, add_zero, hright_all u s 0, hleft_all u s 0] at hm
        simp only [AddSubgroup.coe_neg, mul_zero, zero_sub, zero_add] at hm
        have humul : (u : ℂ) * Ψ (2 • u) s (-u) 0 = 0 := by linear_combination hm
        exact (mul_eq_zero.mp humul).resolve_left huC
      have hm := hΨ (-u) 0 u 0 u s
      have h1 : u + u = 2 • u := (two_nsmul u).symm
      have h2 : -u + u = 0 := neg_add_cancel u
      rw [h1, h2, zero_add, add_zero, h2u, hright_all u 0 s, hleft_all u 0 s] at hm
      simp only [AddSubgroup.coe_neg, mul_zero, add_zero] at hm
      have humul : 2 * (u : ℂ) * Ψ u 0 u s = 0 := by linear_combination -hm
      exact (mul_eq_zero.mp humul).resolve_left (mul_ne_zero two_ne_zero huC)
  have hF_dbl : ∀ (u : Γ) (s : ℤ), F (2 • u) s = 2 * F u s := by
    intro u s
    rcases eq_or_ne u 0 with rfl | hu
    · simp [F, hleft_all]
    · have h := hT2 hu (-u) 0 0 s
      have h1 : -u + 2 • u = u := by rw [two_nsmul]; abel
      have h2 : -u - u = -(2 • u) := by rw [two_nsmul]; abel
      simp only [zero_add, h1, h2] at h
      exact h.symm
  have hF_neg : ∀ (u : Γ) (s : ℤ), F (-u) s = -F u s := by
    intro u s
    rcases eq_or_ne u 0 with rfl | hu
    · simp [F, hleft_all]
    · have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
      have hm := hΨ (-(2 • u)) 0 u 0 u s
      have h1 : u + u = 2 • u := (two_nsmul u).symm
      have h2 : -(2 • u) + u = -u := by rw [two_nsmul]; abel
      simp only [zero_add, h1, h2, hsame_zero u s, zero_mul, zero_add] at hm
      have hdiag1 : Ψ u 0 (-u) s = F (-u) s := by simp [F]
      have hdiag2 : Ψ (-u) 0 u s = F u s := rfl
      rw [hdiag1, hdiag2] at hm
      have humul : (u : ℂ) * (F (-u) s + F u s) = 0 := by linear_combination hm
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp humul).resolve_left huC)
  have hmaster : ∀ (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ) (s : ℤ),
      Ψ β j γ k * ((1 - ε * ((β : ℂ) + (γ : ℂ))) * F (β + γ) s + ((β : ℂ) + (γ : ℂ))) =
        (β : ℂ) * F γ s - (γ : ℂ) * F β s := by
    intro β j γ k s
    have hm := hΨ (-(β + γ)) (s - j - k) β j γ k
    have h1 : Ψ (β + γ) (j + k) (-(β + γ)) (s - j - k) = F (-(β + γ)) s := by
      simpa [show j + k + (s - j - k) = s by omega] using
        hdiag_mode (-(β + γ)) (j + k) (s - j - k)
    have h2 : Ψ β j (-(β + γ) + γ) (s - j - k + k) = F (-β) s := by
      have heq : -(β + γ) + γ = -β := by abel
      rw [heq]
      simpa [show j + (s - j - k + k) = s by omega] using
        hdiag_mode (-β) j (s - j - k + k)
    have h3 : Ψ (-(β + γ) + β) (s - j - k + j) γ k = F γ s := by
      have heq : -(β + γ) + β = -γ := by abel
      rw [heq]
      simpa [show s - j - k + j + k = s by omega] using
        hdiag_mode γ (s - j - k + j) k
    rw [h1, h2, h3, hF_neg (β + γ) s, hF_neg β s] at hm
    simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add, mul_neg] at hm
    linear_combination -hm
  have hF_add : ∀ (w u : Γ) (s : ℤ), F (w + u) s = F w s + F u s := by
    intro w u s
    rcases eq_or_ne u 0 with rfl | hu
    · simp [F, hleft_all]
    have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
    have h2step : ∀ x : Γ, F (x + 2 • u) s = F x s + 2 * F u s := by
      intro x
      let v := x + 2 • u
      have ht := hT1 hu (v - u) 0 0 s
      have h1 : v - u + u = v := sub_add_cancel v u
      have h2 : v - u - u = x := by simp only [v, two_nsmul]; abel
      simp only [zero_add, h1, h2] at ht
      let M : ℂ := (1 - ε * ((x + u : Γ) : ℂ)) * F (x + u) s + ((x + u : Γ) : ℂ)
      have hL : Ψ (-u) 0 v s * M = (v : ℂ) * F u s - (u : ℂ) * F v s := by
        have hm := hmaster (-u) 0 v s s
        have hsum : -u + v = x + u := by simp only [v, two_nsmul]; abel
        have hcoe : ((-(u : ℂ)) + (v : ℂ)) = ((x + u : Γ) : ℂ) := by
          rw [← AddSubgroup.coe_neg, ← AddSubgroup.coe_add, hsum]
        rw [hsum, hF_neg u s] at hm
        simp only [AddSubgroup.coe_neg] at hm
        have hm' : Ψ (-u) 0 v s *
            ((1 - ε * ((-(u : ℂ)) + (v : ℂ))) * F (x + u) s + ((-(u : ℂ)) + (v : ℂ))) =
            (v : ℂ) * F u s - (u : ℂ) * F v s := by
          linear_combination hm
        rw [hcoe] at hm'
        exact hm'
      have hR : Ψ x 0 u s * M = (x : ℂ) * F u s - (u : ℂ) * F x s := by
        have hm := hmaster x 0 u s s
        simpa [M, AddSubgroup.coe_add] using hm
      have hLR : Ψ (-u) 0 v s * M = Ψ x 0 u s * M := by rw [ht]
      rw [hL, hR] at hLR
      have hvcoe : (v : ℂ) = (x : ℂ) + 2 * (u : ℂ) := by
        simp only [v, two_nsmul, AddSubgroup.coe_add]; ring
      rw [hvcoe] at hLR
      have humul : (u : ℂ) * (F v s - (F x s + 2 * F u s)) = 0 := by linear_combination -hLR
      exact sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left huC)
    have h3step : ∀ x : Γ, F (x + 3 • u) s = F x s + 3 * F u s := by
      intro x
      let v := x + 3 • u
      have ht := hT2 hu (v - 2 • u) 0 0 s
      have h1 : v - 2 • u + 2 • u = v := sub_add_cancel v (2 • u)
      have h3u : (3 : ℕ) • u = u + 2 • u := by
        rw [two_nsmul]; change (2 + 1) • u = _; rw [add_nsmul, one_nsmul]; abel
      have h2 : v - 2 • u - u = x := by simp only [v, h3u, two_nsmul]; abel
      simp only [zero_add, h1, h2] at ht
      let M : ℂ := (1 - ε * ((v - u : Γ) : ℂ)) * F (v - u) s + ((v - u : Γ) : ℂ)
      have hL : 2 * Ψ (-u) 0 v s * M = 2 * ((v : ℂ) * F u s - (u : ℂ) * F v s) := by
        have hm := hmaster (-u) 0 v s s
        have hsum : -u + v = v - u := by abel
        have hcoe : ((-(u : ℂ)) + (v : ℂ)) = ((v - u : Γ) : ℂ) := by
          rw [← AddSubgroup.coe_neg, ← AddSubgroup.coe_add, hsum]
        rw [hsum, hF_neg u s] at hm
        simp only [AddSubgroup.coe_neg] at hm
        have hm' : 2 * Ψ (-u) 0 v s *
            ((1 - ε * ((-(u : ℂ)) + (v : ℂ))) * F (v - u) s + ((-(u : ℂ)) + (v : ℂ))) =
            2 * ((v : ℂ) * F u s - (u : ℂ) * F v s) := by
          linear_combination 2 * hm
        rw [hcoe] at hm'
        exact hm'
      have hR : Ψ x 0 (2 • u) s * M = (x : ℂ) * F (2 • u) s - ((2 • u : Γ) : ℂ) * F x s := by
        have hm := hmaster x 0 (2 • u) s s
        have hsum : x + 2 • u = v - u := by simp only [v, h3u, two_nsmul]; abel
        rw [hsum] at hm
        have hm' : Ψ x 0 (2 • u) s *
            ((1 - ε * ((v - u : Γ) : ℂ)) * F (v - u) s + ((v - u : Γ) : ℂ)) =
            (x : ℂ) * F (2 • u) s - ((2 • u : Γ) : ℂ) * F x s := by
          have hc : (x : ℂ) + ((2 • u : Γ) : ℂ) = ((v - u : Γ) : ℂ) := by
            rw [← hsum, AddSubgroup.coe_add]
          rw [← hc]
          exact hm
        exact hm'
      have hLR : 2 * Ψ (-u) 0 v s * M = Ψ x 0 (2 • u) s * M := by rw [ht]
      rw [hL, hR, hF_dbl u s] at hLR
      have h2uC : ((2 • u : Γ) : ℂ) = 2 * (u : ℂ) := by
        simp only [two_nsmul, AddSubgroup.coe_add]; ring
      have hvcoe : (v : ℂ) = (x : ℂ) + 3 * (u : ℂ) := by
        simp only [v, h3u, two_nsmul, AddSubgroup.coe_add]; ring
      rw [h2uC, hvcoe] at hLR
      have humul : 2 * (u : ℂ) * (F v s - (F x s + 3 * F u s)) = 0 := by linear_combination -hLR
      exact sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left (mul_ne_zero two_ne_zero huC))
    have h2' := h2step (w + u)
    have h3' := h3step w
    have hadd : w + u + 2 • u = w + 3 • u := by
      have h3u : (3 : ℕ) • u = u + 2 • u := by
        rw [two_nsmul]; change (2 + 1) • u = _; rw [add_nsmul, one_nsmul]; abel
      rw [h3u]; abel
    rw [hadd, h3'] at h2'
    linear_combination -h2'
  have hF_prop : ∀ (u v : Γ) (s : ℤ), (u : ℂ) * F v s = (v : ℂ) * F u s := by
    intro u v s
    by_contra hD
    let M : Γ → ℂ := fun x ↦ (1 - ε * (x : ℂ)) * F x s + (x : ℂ)
    let D : Γ → Γ → ℂ := fun x y ↦ (x : ℂ) * F y s - (y : ℂ) * F x s
    have hD_rel : ∀ x y : Γ, Ψ x 0 y s * M (x + y) = D x y := fun x y ↦ by
      simpa [M, D, AddSubgroup.coe_add] using hmaster x 0 y s s
    have hkey : ∀ a b : Γ, D a b ≠ 0 → (a : ℂ) ^ 2 * F b s + (b : ℂ) ^ 2 * F a s = 0 := by
      intro a b hab
      have hMa : M a ≠ 0 := by
        intro ha0
        have hm := hD_rel (a - b) b
        have hsum : a - b + b = a := sub_add_cancel a b
        have hDab : D (a - b) b = D a b := by
          have hc : ((a - b : Γ) : ℂ) = (a : ℂ) - (b : ℂ) := by simp
          have hFs : F (a - b) s = F a s - F b s := by
            rw [sub_eq_add_neg a b, hF_add, hF_neg, ← sub_eq_add_neg]
          dsimp only [D]
          rw [hc, hFs]
          ring
        rw [hsum, ha0, mul_zero, hDab] at hm
        exact hab hm.symm
      have hMb : M b ≠ 0 := by
        intro hb0
        have hm := hD_rel (b - a) a
        have hsum : b - a + a = b := sub_add_cancel b a
        have hDba : D (b - a) a = -D a b := by
          have hc : ((b - a : Γ) : ℂ) = (b : ℂ) - (a : ℂ) := by simp
          have hFs : F (b - a) s = F b s - F a s := by
            rw [sub_eq_add_neg b a, hF_add, hF_neg, ← sub_eq_add_neg]
          dsimp only [D]
          rw [hc, hFs]
          ring
        rw [hsum, hb0, mul_zero, hDba] at hm
        exact hab (neg_eq_zero.mp hm.symm)
      have hm := hΨ (-a) 0 a 0 b s
      have h1a : -a + a = 0 := neg_add_cancel a
      rw [h1a, zero_add, add_zero, hleft_all b 0 s] at hm
      simp only [AddSubgroup.coe_neg, mul_zero, add_zero] at hm
      have hm_mul := congr_arg (fun z ↦ z * (M b * M (a + b))) hm
      have h1 : Ψ a 0 b s * M (a + b) = D a b := hD_rel a b
      have h2 : Ψ (a + b) s (-a) 0 * M b = D (a + b) (-a) := by
        have hm' := hmaster (a + b) s (-a) 0 s
        have hsum : a + b + -a = b := by abel
        have hc : ((a + b : Γ) : ℂ) + ((-a : Γ) : ℂ) = (b : ℂ) := by simp
        rw [hsum, hc] at hm'
        exact hm'
      have h3 : Ψ a 0 (-a + b) s * M b = D a (-a + b) := by
        have hm' := hmaster a 0 (-a + b) s s
        have hsum : a + (-a + b) = b := by abel
        have hc : (a : ℂ) + ((-a + b : Γ) : ℂ) = (b : ℂ) := by simp
        rw [hsum, hc] at hm'
        exact hm'
      have hD2 : D (a + b) (-a) = D a b := by
        simp only [D, AddSubgroup.coe_add, AddSubgroup.coe_neg, hF_add, hF_neg]
        ring
      have hD3 : D a (-a + b) = D a b := by
        simp only [D, AddSubgroup.coe_add, AddSubgroup.coe_neg, hF_add, hF_neg]
        ring
      have hcomb : D a b * ((1 - ε * (a : ℂ)) * D a b -
          ((a : ℂ) + (b : ℂ)) * M b + (b : ℂ) * M (a + b)) = 0 := by
        have hmul0 :
            (Ψ a 0 b s * ((1 - ε * (a : ℂ)) * Ψ (a + b) s (-a) 0 - ((a : ℂ) + (b : ℂ))) +
              (b : ℂ) * Ψ a 0 (-a + b) s) * (M b * M (a + b)) = 0 := by
          have hlhs :
              (Ψ a 0 b s * ((1 - ε * (a : ℂ)) * Ψ (a + b) s (-a) 0 - ((a : ℂ) + (b : ℂ))) +
                (b : ℂ) * Ψ a 0 (-a + b) s) * (M b * M (a + b)) =
              (Ψ a 0 b s * ((1 + ε * -(a : ℂ)) * Ψ (a + b) s (-a) 0 - ((a : ℂ) + (b : ℂ))) +
                (b : ℂ) * Ψ a 0 (-a + b) s) * (M b * M (a + b)) := by ring
          rw [hlhs]
          simpa using hm_mul
        have hsub :
            (Ψ a 0 b s * ((1 - ε * (a : ℂ)) * Ψ (a + b) s (-a) 0 - ((a : ℂ) + (b : ℂ))) +
              (b : ℂ) * Ψ a 0 (-a + b) s) * (M b * M (a + b)) =
            (Ψ a 0 b s * M (a + b)) * ((1 - ε * (a : ℂ)) * (Ψ (a + b) s (-a) 0 * M b) -
              ((a : ℂ) + (b : ℂ)) * M b) +
            (b : ℂ) * (Ψ a 0 (-a + b) s * M b) * M (a + b) := by ring
        rw [hsub, h1, h2, h3, hD2, hD3] at hmul0
        linear_combination hmul0
      have hbr : (1 - ε * (a : ℂ)) * D a b - ((a : ℂ) + (b : ℂ)) * M b +
          (b : ℂ) * M (a + b) = 0 := (mul_eq_zero.mp hcomb).resolve_left hab
      have hsimp : -ε * ((a : ℂ) ^ 2 * F b s + (b : ℂ) ^ 2 * F a s) = 0 := by
        simp only [D, M, AddSubgroup.coe_add, hF_add] at hbr
        linear_combination hbr
      exact (mul_eq_zero.mp hsimp).resolve_left (neg_ne_zero.mpr hε0)
    have hDuv : D u v ≠ 0 := sub_ne_zero.mpr hD
    have hD2uv : D (2 • u) v ≠ 0 := by
      have heq : D (2 • u) v = 2 * D u v := by
        simp only [D, two_nsmul, AddSubgroup.coe_add, hF_add]
        ring
      rw [heq]
      exact mul_ne_zero two_ne_zero hDuv
    have heq1 := hkey u v hDuv
    have heq2 := hkey (2 • u) v hD2uv
    have h2uC : ((2 • u : Γ) : ℂ) = 2 * (u : ℂ) := by
      simp only [two_nsmul, AddSubgroup.coe_add]; ring
    rw [h2uC, hF_dbl u s] at heq2
    have hFu0 : 2 * (u : ℂ) ^ 2 * F v s = 0 := by linear_combination heq2 - 2 * heq1
    have huC : (u : ℂ) ≠ 0 := by
      rintro hu0
      have huG : u = 0 := Subtype.ext hu0
      subst huG
      apply hD
      simp [F, hleft_all]
    have hFv0 : F v s = 0 :=
      (mul_eq_zero.mp hFu0).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 huC))
    have hFa0 : (v : ℂ) ^ 2 * F u s = 0 := by simpa [hFv0] using heq1
    have hvC : (v : ℂ) ≠ 0 := by
      rintro hv0
      have hvG : v = 0 := Subtype.ext hv0
      subst hvG
      apply hD
      simp [F, hleft_all]
    have hFu0' : F u s = 0 := (mul_eq_zero.mp hFa0).resolve_left (pow_ne_zero 2 hvC)
    exact hD (by simp [hFu0', hFv0])
  rcases hΓ with ⟨γ₀, hγ₀⟩
  have hγ₀C : (γ₀ : ℂ) ≠ 0 := fun h ↦ hγ₀ (Subtype.ext h)
  let m : ℤ → ℂ := fun s ↦ F γ₀ s / (γ₀ : ℂ)
  have hF_eq : ∀ (x : Γ) (s : ℤ), F x s = (x : ℂ) * m s := by
    intro x s
    have hp := hF_prop γ₀ x s
    simp only [m]
    field_simp [hγ₀C]
    linear_combination hp
  have hoff_diag : ∀ (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ), β + γ ≠ 0 → Ψ β j γ k = 0 := by
    intro β j γ k hne
    let sig : Γ := β + γ
    have hsigC : (sig : ℂ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
    have hm_all : ∀ s : ℤ, Ψ β j γ k * (1 + (1 - ε * (sig : ℂ)) * m s) = 0 := by
      intro s
      have hm := hmaster β j γ k s
      rw [hF_eq sig s, hF_eq γ s, hF_eq β s] at hm
      have hmul : (sig : ℂ) * (Ψ β j γ k * (1 + (1 - ε * (sig : ℂ)) * m s)) = 0 := by
        simp only [sig, AddSubgroup.coe_add] at hm ⊢
        linear_combination hm
      exact (mul_eq_zero.mp hmul).resolve_left hsigC
    by_cases hroot : ∀ s : ℤ, 1 + (1 - ε * (sig : ℂ)) * m s = 0
    · have hother : ∀ (x : Γ) (p : ℤ) (y : Γ) (q : ℤ),
          x + y ≠ 0 → x + y ≠ sig → Ψ x p y q = 0 := by
        intro x p y q hxy0 hxy_sig
        have hxyC : ((x + y : Γ) : ℂ) ≠ 0 := fun h ↦ hxy0 (Subtype.ext h)
        have hneq_C : ((x + y : Γ) : ℂ) ≠ (sig : ℂ) := fun h ↦ hxy_sig (Subtype.ext h)
        have hm0 := hmaster x p y q 0
        rw [hF_eq (x + y) 0, hF_eq y 0, hF_eq x 0] at hm0
        have hfac : ((x + y : Γ) : ℂ) *
            (1 + (1 - ε * ((x + y : Γ) : ℂ)) * m 0) * Ψ x p y q = 0 := by
          simp only [AddSubgroup.coe_add] at hm0 ⊢
          linear_combination hm0
        have h10 : 1 + (1 - ε * (sig : ℂ)) * m 0 = 0 := hroot 0
        have hm0_ne : m 0 ≠ 0 := by
          intro hz
          rw [hz, mul_zero, add_zero] at h10
          exact one_ne_zero h10
        have h1xy : 1 + (1 - ε * ((x + y : Γ) : ℂ)) * m 0 ≠ 0 := by
          intro h1xy0
          have hsub : ε * (((x + y : Γ) : ℂ) - (sig : ℂ)) * m 0 = 0 := by
            linear_combination h10 - h1xy0
          have hdiff : ((x + y : Γ) : ℂ) - (sig : ℂ) ≠ 0 := sub_ne_zero.mpr hneq_C
          exact (mul_ne_zero (mul_ne_zero hε0 hdiff) hm0_ne) hsub
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hxyC h1xy)
      have hm := hΨ sig 0 β j γ k
      have hsum1 : β + γ = sig := rfl
      have h2sig0 : 2 • sig ≠ 0 := by
        intro hz
        have h2C : 2 * (sig : ℂ) = 0 := by
          have hv : ((2 • sig : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
          simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hv
        exact hsigC ((mul_eq_zero.mp h2C).resolve_left two_ne_zero)
      have h2sig_sig : 2 • sig ≠ sig := by
        intro hz
        have h0 : sig = 0 := by
          have hz' : sig + sig = sig + 0 := by simpa [two_nsmul] using hz
          exact add_left_cancel hz'
        exact hne h0
      have hterm1 : Ψ sig (j + k) sig 0 = 0 := by
        refine hother sig (j + k) sig 0 ?_ ?_
        · rw [← two_nsmul]; exact h2sig0
        · rw [← two_nsmul]; exact h2sig_sig
      have hterm2 : Ψ β j (sig + γ) (0 + k) = 0 := by
        refine hother β j (sig + γ) (0 + k) ?_ ?_
        · have : β + (sig + γ) = 2 • sig := by rw [two_nsmul]; simp only [sig]; abel
          rw [this]; exact h2sig0
        · have : β + (sig + γ) = 2 • sig := by rw [two_nsmul]; simp only [sig]; abel
          rw [this]; exact h2sig_sig
      have hterm3 : Ψ (sig + β) (0 + j) γ k = 0 := by
        refine hother (sig + β) (0 + j) γ k ?_ ?_
        · have : sig + β + γ = 2 • sig := by rw [two_nsmul]; simp only [sig]; abel
          rw [this]; exact h2sig0
        · have : sig + β + γ = 2 • sig := by rw [two_nsmul]; simp only [sig]; abel
          rw [this]; exact h2sig_sig
      rw [hsum1, hterm1, hterm2, hterm3] at hm
      have hsigmul : (sig : ℂ) * Ψ β j γ k = 0 := by
        simp only [sig, AddSubgroup.coe_add, mul_zero, zero_sub, mul_neg, add_zero] at hm ⊢
        linear_combination -hm
      exact (mul_eq_zero.mp hsigmul).resolve_left hsigC
    · push Not at hroot
      rcases hroot with ⟨s, hs⟩
      exact (mul_eq_zero.mp (hm_all s)).resolve_right hs
  refine ⟨m, fun α i β j ↦ ?_⟩
  split_ifs with h
  · have hα : α = -β := eq_neg_of_add_eq_zero_left h
    subst hα
    rw [hdiag_mode β i j, hF_eq β (i + j)]
  · exact hoff_diag α i β j h

/-- Any symmetric function `G : Γ → ℤ → Γ → ℤ → ℂ` vanishing when its first weight argument is `0`
and solving the linear functional equation `-(β + γ) G(β, j, γ, k) + γ G(β, j, α + γ, i + k) +
β G(α + β, i + j, γ, k) = 0` must vanish identically. -/
private theorem zero_of_symm_linear {Γ : AddSubgroup ℂ}
    (G : Γ → ℤ → Γ → ℤ → ℂ)
    (hsym : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), G α i β j = G β j α i)
    (h0 : ∀ (i : ℤ) (β : Γ) (j : ℤ), G 0 i β j = 0)
    (hlin : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
      -((β : ℂ) + (γ : ℂ)) * G β j γ k + (γ : ℂ) * G β j (α + γ) (i + k) +
        (β : ℂ) * G (α + β) (i + j) γ k = 0) :
    ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), G α i β j = 0 := by
  have h0_right : ∀ (α : Γ) (i j : ℤ), G α i 0 j = 0 := fun α i j ↦ by
    rw [hsym]; exact h0 j α i
  have htrans : ∀ {u : Γ}, u ≠ 0 → ∀ (α : Γ) (i j k : ℤ),
      G (-u) j (α + u) (i + k) = G (α - u) (i + j) u k := by
    intro u hu α i j k
    have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
    have hl := hlin α i (-u) j u k
    have hsub : α + -u = α - u := (sub_eq_add_neg α u).symm
    simp only [AddSubgroup.coe_neg, neg_add_cancel, neg_mul, zero_mul, hsub] at hl
    have humul : (u : ℂ) * (G (-u) j (α + u) (i + k) - G (α - u) (i + j) u k) = 0 := by
      linear_combination hl
    exact sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left huC)
  have h2u_zero : ∀ (u : Γ) (p q : ℤ), G (-u) p (2 • u) q = 0 := by
    intro u p q
    rcases eq_or_ne u 0 with rfl | hu
    · simp [h0]
    · have h := htrans hu u 0 p q
      simpa [two_nsmul, sub_self, h0] using h
  have hsame : ∀ (u : Γ) (p q : ℤ), G u p u q = 0 := by
    intro u p q
    rcases eq_or_ne u 0 with rfl | hu
    · exact h0 p 0 q
    · have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
      have hl := hlin (-u) 0 u p u q
      have h1 : (-u : Γ) + u = 0 := neg_add_cancel u
      have hcoe : (u : ℂ) + (u : ℂ) = 2 * (u : ℂ) := by ring
      rw [h1, h0_right u p (0 + q), h0 (0 + p) u q] at hl
      simp only [mul_zero, add_zero, hcoe] at hl
      have humul : -(2 * (u : ℂ)) * G u p u q = 0 := by linear_combination hl
      exact (mul_eq_zero.mp humul).resolve_left (neg_ne_zero.mpr (mul_ne_zero two_ne_zero huC))
  have hdiag : ∀ (u : Γ) (p q : ℤ), G (-u) p u q = 0 := by
    intro u p q
    rcases eq_or_ne u 0 with rfl | hu
    · simp [h0]
    · have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
      have hmode : ∀ a b : ℤ, G (-u) a u b = G (-u) (a + b) u 0 := by
        intro a b
        have hl := hlin 0 b (-u) a u 0
        have h2 : (0 : Γ) + u = u := zero_add u
        have h3 : (0 : Γ) + -u = -u := zero_add (-u)
        rw [h2, h3] at hl
        simp only [AddSubgroup.coe_neg, neg_add_cancel, neg_mul, zero_mul, add_zero] at hl
        have humul : (u : ℂ) * (G (-u) a u b - G (-u) (b + a) u 0) = 0 := by
          linear_combination hl
        rw [add_comm a b]
        exact sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left huC)
      have hswap : G u p (-u) (0 + q) = G (-u) p u q := by
        rw [zero_add, hsym, hmode q p, add_comm q p, ← hmode p q]
      have hl := hlin (-(2 • u)) 0 u p u q
      have h1 : -(2 • u) + u = -u := by rw [two_nsmul]; abel
      have hcoe : (u : ℂ) + (u : ℂ) = 2 * (u : ℂ) := by ring
      rw [h1, hsame u p q, hswap] at hl
      simp only [mul_zero, zero_add, hcoe] at hl
      have humul : 2 * (u : ℂ) * G (-u) p u q = 0 := by linear_combination hl
      exact (mul_eq_zero.mp humul).resolve_left (mul_ne_zero two_ne_zero huC)
  intro α i β j
  rcases eq_or_ne (α + β) 0 with hsum | hne
  · have hα : α = -β := eq_neg_of_add_eq_zero_left hsum
    subst hα
    exact hdiag β i j
  · have hsumC : (α : ℂ) + (β : ℂ) ≠ 0 := by
      intro hz
      apply hne
      ext
      simpa using hz
    have h1 : -(α + β) + β = -α := by abel
    have h2 : -(α + β) + α = -β := by abel
    have hkill1 : G α i (-α) (0 + j) = 0 := by
      rw [hsym]
      exact hdiag α (0 + j) i
    have hkill2 : G (-β) (0 + i) β j = 0 := hdiag β (0 + i) j
    have hl' := hlin (-(α + β)) 0 α i β j
    rw [h1, h2, hkill1, hkill2, mul_zero, mul_zero, add_zero, add_zero] at hl'
    exact (mul_eq_zero.mp hl').resolve_left (neg_ne_zero.mpr hsumC)

/-- Helper: when $m \neq 0$ identically and $\varepsilon \neq 0$, both `d` and `e` vanish
identically. -/
private theorem de_eq_zero_of_m_ne_zero {ε : ℂ} (hε0 : ε ≠ 0)
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (hΓ : ∃ γ₀ : Γ, γ₀ ≠ 0)
    {m : ℤ → ℂ} (hm : ∃ s₀ : ℤ, m s₀ ≠ 0) {d e : Γ → ℤ → Γ → ℤ → ℂ}
    (hsys : GradedCompatibleSystem (virAnsatz34 ε) (heisLeftCoeff ε m) (heisRightCoeff ε m) d e) :
    d = 0 ∧ e = 0 := by
  rcases hm with ⟨s₀, hs₀⟩
  rcases hΓ with ⟨γ₀, hγ₀⟩
  have hγ₀C : (γ₀ : ℂ) ≠ 0 := fun h ↦ hγ₀ (Subtype.ext h)
  have hd_s0 : ∀ (α : Γ) (i : ℤ), d α i 0 s₀ = 0 := by
    intro α i
    have hv : ∃ v : Γ, v ≠ 0 ∧ α + v ≠ 0 := by
      by_cases h1 : α + γ₀ = 0
      · refine ⟨2 • γ₀, ?_, ?_⟩
        · intro hz
          have h2C : 2 * (γ₀ : ℂ) = 0 := by
            have hval : ((2 • γ₀ : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
            simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hval
          exact hγ₀C ((mul_eq_zero.mp h2C).resolve_left two_ne_zero)
        · intro hz
          have hsubC : (γ₀ : ℂ) = 0 := by
            have h1C : (α : ℂ) + (γ₀ : ℂ) = 0 := congr_arg Subtype.val h1
            have h2C : (α : ℂ) + 2 * (γ₀ : ℂ) = 0 := by
              have hval : ((α + 2 • γ₀ : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
              simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hval
            linear_combination h2C - h1C
          exact hγ₀ (Subtype.ext hsubC)
      · exact ⟨γ₀, hγ₀, h1⟩
    rcases hv with ⟨v, hv0, hav0⟩
    have hvC : (v : ℂ) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have h9 := hsys.eq9 α i (-v) s₀ v 0
    simp only [heisRightCoeff_apply, neg_add_cancel, ↓reduceIte, add_zero, hav0, mul_zero] at h9
    have hcne : (v : ℂ) * (1 + ε * (v : ℂ)) * m s₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hvC (hε v)) hs₀
    have h9' : (v : ℂ) * (1 + ε * (v : ℂ)) * m s₀ * d α i 0 s₀ = 0 := by
      simpa [sub_eq_add_neg] using h9
    exact (mul_eq_zero.mp h9').resolve_left hcne
  have he_s0 : ∀ (α : Γ) (i : ℤ), e α i 0 s₀ = 0 := by
    intro α i
    have hv : ∃ v : Γ, v ≠ 0 ∧ α + v ≠ 0 := by
      by_cases h1 : α + γ₀ = 0
      · refine ⟨2 • γ₀, ?_, ?_⟩
        · intro hz
          have h2C : 2 * (γ₀ : ℂ) = 0 := by
            have hval : ((2 • γ₀ : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
            simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hval
          exact hγ₀C ((mul_eq_zero.mp h2C).resolve_left two_ne_zero)
        · intro hz
          have hsubC : (γ₀ : ℂ) = 0 := by
            have h1C : (α : ℂ) + (γ₀ : ℂ) = 0 := congr_arg Subtype.val h1
            have h2C : (α : ℂ) + 2 * (γ₀ : ℂ) = 0 := by
              have hval : ((α + 2 • γ₀ : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
              simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hval
            linear_combination h2C - h1C
          exact hγ₀ (Subtype.ext hsubC)
      · exact ⟨γ₀, hγ₀, h1⟩
    rcases hv with ⟨v, hv0, hav0⟩
    have hvC : (v : ℂ) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have h10 := hsys.eq10 α i (-v) s₀ v 0
    simp only [heisRightCoeff_apply, neg_add_cancel, ↓reduceIte, add_zero, hav0, mul_zero] at h10
    have hcne : (v : ℂ) * (1 + ε * (v : ℂ)) * m s₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hvC (hε v)) hs₀
    have h10' : (v : ℂ) * (1 + ε * (v : ℂ)) * m s₀ * e α i 0 s₀ = 0 := by
      simpa [sub_eq_add_neg] using h10
    exact (mul_eq_zero.mp h10').resolve_left hcne
  have hd_left_ne : ∀ {x : Γ}, x ≠ 0 → ∀ (p q : ℤ), d 0 p x q = 0 := by
    intro x hx p q
    have hxC : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have h7 := hsys.eq7 (-x) (s₀ - q) 0 p x q
    have hag : -x + x = 0 := neg_add_cancel x
    have hik : s₀ - q + q = s₀ := by omega
    rw [zero_add, hag, hik, hd_s0 0 p] at h7
    simp only [mul_zero, sub_zero, ZeroMemClass.coe_zero, neg_zero, zero_mul] at h7
    have ha : virAnsatz34 ε (-x) (s₀ - q) x (p + q) = -(x : ℂ) * (1 + ε * (x : ℂ)) := by
      simp [virAnsatz34_apply, neg_add_cancel]
    rw [ha] at h7
    have hane : -(x : ℂ) * (1 + ε * (x : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hxC) (hε x)
    exact (mul_eq_zero.mp h7).resolve_right hane
  have hd_left0 : ∀ (p : ℤ) (x : Γ) (q : ℤ), d 0 p x q = 0 := by
    intro p x q
    rcases eq_or_ne x 0 with rfl | hx
    · have h7 := hsys.eq7 γ₀ 0 (-γ₀) p 0 q
      have hzero : d (-γ₀) p 0 q = 0 := by
        rw [hsys.eq3a]
        exact hd_left_ne (neg_ne_zero.mpr hγ₀) q p
      rw [hzero, zero_mul, zero_sub] at h7
      have hb : heisLeftCoeff ε m γ₀ 0 0 q = 0 := by
        simp [heisLeftCoeff_apply, add_zero, hγ₀]
      rw [hb, zero_mul, neg_zero] at h7
      simp only [AddSubgroup.coe_neg, neg_neg, add_neg_cancel, zero_add] at h7
      exact (mul_eq_zero.mp h7.symm).resolve_left hγ₀C
    · exact hd_left_ne hx p q
  have he_left_of_ne : ∀ (p : ℤ) (x : Γ) (q : ℤ), x ≠ 0 →
      1 + (1 - ε * (x : ℂ)) * m (s₀ + p) ≠ 0 → e 0 p x q = 0 := by
    intro p x q hx hroot
    have hxC : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have h8 := hsys.eq8 (-x) (s₀ - q) 0 p x q
    have hag : -x + x = 0 := neg_add_cancel x
    have hik : s₀ - q + q = s₀ := by omega
    have hmode : s₀ - q + (p + q) = s₀ + p := by omega
    rw [zero_add, hag, hik, he_s0 0 p] at h8
    simp only [mul_zero, sub_zero, ZeroMemClass.coe_zero, neg_zero, zero_mul,
      heisLeftCoeff_apply] at h8
    rw [hmode] at h8
    have hbne : -(x : ℂ) * (1 + (1 - ε * (x : ℂ)) * m (s₀ + p)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hxC) hroot
    have h8' : e 0 p x q * (-(x : ℂ) * (1 + (1 - ε * (x : ℂ)) * m (s₀ + p))) = 0 := by
      simpa [mul_assoc, mul_comm, mul_left_comm, sub_eq_add_neg] using h8
    exact (mul_eq_zero.mp h8').resolve_right hbne
  have he_left_ne : ∀ {x : Γ}, x ≠ 0 → ∀ (p q : ℤ), e 0 p x q = 0 := by
    intro x hx p q
    have hxC : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    by_cases hroot : 1 + (1 - ε * (x : ℂ)) * m (s₀ + p) = 0
    · have h2x0 : 2 • x ≠ 0 := by
        intro hz
        have h2C : 2 * (x : ℂ) = 0 := by
          have hv : ((2 • x : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
          simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hv
        exact hxC ((mul_eq_zero.mp h2C).resolve_left two_ne_zero)
      have hroot2 : 1 + (1 - ε * ((2 • x : Γ) : ℂ)) * m (s₀ + p) ≠ 0 := by
        intro hroot'
        have hm0' : m (s₀ + p) ≠ 0 := by
          intro hz
          rw [hz, mul_zero, add_zero] at hroot
          exact one_ne_zero hroot
        have hsub : ε * (((2 • x : Γ) : ℂ) - (x : ℂ)) * m (s₀ + p) = 0 := by
          linear_combination hroot - hroot'
        have hdiff : ((2 • x : Γ) : ℂ) - (x : ℂ) ≠ 0 := by
          have hval : ((2 • x : Γ) : ℂ) - (x : ℂ) = (x : ℂ) := by
            simp only [two_nsmul, AddSubgroup.coe_add]; ring
          rw [hval]
          exact hxC
        exact (mul_ne_zero (mul_ne_zero hε0 hdiff) hm0') hsub
      have hxx : x + x = 2 • x := (two_nsmul x).symm
      have hb : heisLeftCoeff ε m x 0 x (p + q) = -(x : ℂ) := by
        have hx2ne : x + x ≠ 0 := by rw [hxx]; exact h2x0
        simp [heisLeftCoeff_apply, hx2ne]
      have h8' : e 0 p x q * heisLeftCoeff ε m x 0 x (p + q) = 0 := by
        have hxx' := hsys.eq8 x 0 0 p x q
        have he2x' : e 0 p (x + x) (0 + q) = 0 := by
          rw [hxx]; exact he_left_of_ne p (2 • x) (0 + q) h2x0 hroot2
        rw [zero_add, he2x'] at hxx'
        simp only [mul_zero, sub_zero, ZeroMemClass.coe_zero, neg_zero, zero_mul, zero_add] at hxx'
        exact hxx'
      rw [hb] at h8'
      exact (mul_eq_zero.mp h8').resolve_right (neg_ne_zero.mpr hxC)
    · exact he_left_of_ne p x q hx hroot
  have he_left0 : ∀ (p : ℤ) (x : Γ) (q : ℤ), e 0 p x q = 0 := by
    intro p x q
    rcases eq_or_ne x 0 with rfl | hx
    · have hne_g : e (-γ₀) p 0 q = 0 := by
        rw [hsys.eq3b]
        exact he_left_ne (neg_ne_zero.mpr hγ₀) q p
      have h8 := hsys.eq8 γ₀ 0 (-γ₀) p 0 q
      rw [hne_g, zero_mul, zero_sub] at h8
      have hb : heisLeftCoeff ε m γ₀ 0 0 q = 0 := by
        simp [heisLeftCoeff_apply, add_zero, hγ₀]
      rw [hb, zero_mul, neg_zero] at h8
      simp only [AddSubgroup.coe_neg, neg_neg, add_neg_cancel, zero_add] at h8
      exact (mul_eq_zero.mp h8.symm).resolve_left hγ₀C
    · exact he_left_ne hx p q
  have hd_zero : d = 0 := by
    let D : Γ → ℤ → Γ → ℤ → ℂ := fun x p y q ↦ (1 + ε * ((x : ℂ) + (y : ℂ))) * d x p y q
    have hD0 : ∀ (x : Γ) (i : ℤ) (y : Γ) (j : ℤ), D x i y j = 0 := by
      refine zero_of_symm_linear D
        (fun α i β j ↦ by simp [D, hsys.eq3a α i β j, add_comm])
        (fun i β j ↦ by simp [D, hd_left0 i β j])
        (fun α i β j γ k ↦ ?_)
      have hαβγ : 1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)) ≠ 0 := by
        simpa [AddSubgroup.coe_add, add_assoc] using hε (α + (β + γ))
      have hβγ : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := by
        simpa [AddSubgroup.coe_add] using hε (β + γ)
      have h7 := hsys.eq7 α i β j γ k
      have hb_kill : heisLeftCoeff ε m α i γ k * d β j (α + γ) (i + k) =
          -(γ : ℂ) * d β j (α + γ) (i + k) := by
        by_cases hαγ : α + γ = 0
        · have hd0 : d β j (α + γ) (i + k) = 0 := by
            rw [hαγ, hsys.eq3a]
            exact hd_left0 (i + k) β j
          simp [hd0]
        · simp [heisLeftCoeff_apply, hαγ]
      rw [hb_kill] at h7
      have hterm1 : d β j γ k * virAnsatz34 ε α i (β + γ) (j + k) =
          -((β : ℂ) + (γ : ℂ)) * D β j γ k / (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
        simp only [D, virAnsatz34_apply, AddSubgroup.coe_add]
        have hsum : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
        rw [hsum]
        field_simp [hβγ, hαβγ]
      have hterm2 : -(γ : ℂ) * d β j (α + γ) (i + k) =
          -(γ : ℂ) * D β j (α + γ) (i + k) / (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
        simp only [D, AddSubgroup.coe_add]
        have hsum : (β : ℂ) + ((α : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
        rw [hsum]
        field_simp [hαβγ]
      have hterm3 : -(β : ℂ) * d (α + β) (i + j) γ k =
          -(β : ℂ) * D (α + β) (i + j) γ k / (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
        simp only [D, AddSubgroup.coe_add]
        field_simp [hαβγ]
      rw [hterm1, hterm2, hterm3] at h7
      have hmul := congr_arg (fun z ↦ z * (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)))) h7
      field_simp [hαβγ] at hmul
      linear_combination hmul
    ext x p y q
    have hxy : 1 + ε * ((x : ℂ) + (y : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add] using hε (x + y)
    exact (mul_eq_zero.mp (hD0 x p y q)).resolve_left hxy
  have he_zero : e = 0 := by
    have he_right0 : ∀ (x : Γ) (p q : ℤ), e x p 0 q = 0 := fun x p q ↦ by
      rw [hsys.eq3b]; exact he_left0 q x p
    have he_lin_ne : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
        α + (β + γ) ≠ 0 →
        -((β : ℂ) + (γ : ℂ)) * e β j γ k + (γ : ℂ) * e β j (α + γ) (i + k) +
          (β : ℂ) * e (α + β) (i + j) γ k = 0 := by
      intro α i β j γ k hsum
      have h8 := hsys.eq8 α i β j γ k
      have hb1 : heisLeftCoeff ε m α i (β + γ) (j + k) = -((β : ℂ) + (γ : ℂ)) := by
        simp [heisLeftCoeff_apply, hsum, AddSubgroup.coe_add]
      have hb2 : heisLeftCoeff ε m α i γ k * e β j (α + γ) (i + k) =
          -(γ : ℂ) * e β j (α + γ) (i + k) := by
        by_cases hαγ : α + γ = 0
        · simp [hαγ, he_right0]
        · simp [heisLeftCoeff_apply, hαγ]
      rw [hb1, hb2] at h8
      linear_combination h8
    have he_same : ∀ (u : Γ) (p q : ℤ), e u p u q = 0 := by
      intro u p q
      rcases eq_or_ne u 0 with rfl | hu
      · exact he_left0 p 0 q
      · have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
        have hl := he_lin_ne (-u) 0 u p u q (by simpa using hu)
        have h1 : (-u : Γ) + u = 0 := neg_add_cancel u
        have hcoe : (u : ℂ) + (u : ℂ) = 2 * (u : ℂ) := by ring
        rw [h1, he_right0 u p (0 + q), he_left0 (0 + p) u q] at hl
        simp only [mul_zero, add_zero, hcoe] at hl
        have humul : -(2 * (u : ℂ)) * e u p u q = 0 := by linear_combination hl
        exact (mul_eq_zero.mp humul).resolve_left (neg_ne_zero.mpr (mul_ne_zero two_ne_zero huC))
    have he_diag : ∀ (u : Γ) (p q : ℤ), e (-u) p u q = 0 := by
      intro u p q
      rcases eq_or_ne u 0 with rfl | hu
      · simp [he_left0]
      · have huC : (u : ℂ) ≠ 0 := fun h ↦ hu (Subtype.ext h)
        have hmode : ∀ a b : ℤ, e (-u) a u b = e (-u) (a + b) u 0 := by
          intro a b
          have heq := hsys.eq8 0 b (-u) a u 0
          have hba : heisLeftCoeff ε m 0 b u 0 = -(u : ℂ) := by
            simp [heisLeftCoeff_apply, hu]
          have hzero : heisLeftCoeff ε m 0 b (-u + u) (a + 0) = 0 := by
            simp [heisLeftCoeff_apply]
          rw [hzero, hba, mul_zero, zero_sub] at heq
          simp only [zero_add, add_zero, AddSubgroup.coe_neg] at heq
          have humul : (u : ℂ) * (e (-u) (a + b) u 0 - e (-u) a u b) = 0 := by
            rw [add_comm a b]
            linear_combination -heq
          exact (sub_eq_zero.mp ((mul_eq_zero.mp humul).resolve_left huC)).symm
        have h8 := hsys.eq8 (-(2 • u)) 0 u p u q
        have h1 : -(2 • u) + u = -u := by rw [two_nsmul]; abel
        have hb2 : heisLeftCoeff ε m (-(2 • u)) 0 u q = -(u : ℂ) := by
          have hne : -(2 • u) + u ≠ 0 := by rw [h1]; exact neg_ne_zero.mpr hu
          simp [heisLeftCoeff_apply, hne]
        have hswap' : e u p (-u) (0 + q) = e (-u) p u q := by
          rw [zero_add, hsys.eq3b, hmode q p, add_comm q p, ← hmode p q]
        rw [h1, he_same u p q, hswap'] at h8
        simp only [zero_mul, zero_sub] at h8
        rw [hb2] at h8
        have h8' : 0 - -(u : ℂ) * e (-u) p u q = -(u : ℂ) * e (-u) p u q := by
          simpa [AddSubgroup.coe_neg, zero_add] using h8
        have humul : 2 * (u : ℂ) * e (-u) p u q = 0 := by linear_combination h8'
        exact (mul_eq_zero.mp humul).resolve_left (mul_ne_zero two_ne_zero huC)
    have he_off : ∀ (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ), β + γ ≠ 0 → e β j γ k = 0 := by
      intro β j γ k hne
      let sig : Γ := β + γ
      have hsigC : (sig : ℂ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
      have hroot_step : ∀ (x : Γ) (p : ℤ) (y : Γ) (q : ℤ),
          x + y ≠ 0 → 1 + (1 - ε * ((x + y : Γ) : ℂ)) * m (p + q) ≠ 0 → e x p y q = 0 := by
        intro x p y q hxy hmr
        let z := x + y
        have hzC : (z : ℂ) ≠ 0 := fun h ↦ hxy (Subtype.ext h)
        have hxz : -z + x = -y := by simp [z]
        have hyz : -z + y = -x := by simp [z]
        have hb : heisLeftCoeff ε m (-z) 0 (x + y) (p + q) =
            -(z : ℂ) * (1 + (1 - ε * (z : ℂ)) * m (p + q)) := by
          simp [z, heisLeftCoeff_apply, neg_add_cancel]
        have hkill1 : e x p (-z + y) (0 + q) = 0 := by
          rw [hyz, hsys.eq3b]
          exact he_diag x (0 + q) p
        have hkill2 : e (-z + x) (0 + p) y q = 0 := by
          rw [hxz]
          exact he_diag y (0 + p) q
        have h8' : e x p y q * heisLeftCoeff ε m (-z) 0 (x + y) (p + q) = 0 := by
          have hl := hsys.eq8 (-z) 0 x p y q
          rw [hkill1, hkill2, mul_zero, sub_zero, mul_zero] at hl
          exact hl
        rw [hb] at h8'
        exact (mul_eq_zero.mp h8').resolve_right (mul_ne_zero (neg_ne_zero.mpr hzC) hmr)
      by_cases hmr : 1 + (1 - ε * (sig : ℂ)) * m (j + k) = 0
      · have h2sig0 : 2 • sig ≠ 0 := by
          intro hz
          have h2C : 2 * (sig : ℂ) = 0 := by
            have hv : ((2 • sig : Γ) : ℂ) = 0 := congr_arg Subtype.val hz
            simpa [two_nsmul, AddSubgroup.coe_add, two_mul] using hv
          exact hsigC ((mul_eq_zero.mp h2C).resolve_left two_ne_zero)
        have hmjk : m (j + k) ≠ 0 := by
          intro hz
          rw [hz, mul_zero, add_zero] at hmr
          exact one_ne_zero hmr
        have hmr2 : 1 + (1 - ε * ((2 • sig : Γ) : ℂ)) * m (j + k) ≠ 0 := by
          intro hmr'
          have hsub : ε * (((2 • sig : Γ) : ℂ) - (sig : ℂ)) * m (j + k) = 0 := by
            linear_combination hmr - hmr'
          have hdiff : ((2 • sig : Γ) : ℂ) - (sig : ℂ) = (sig : ℂ) := by
            simp only [two_nsmul, AddSubgroup.coe_add]; ring
          rw [hdiff] at hsub
          exact (mul_ne_zero (mul_ne_zero hε0 hsigC) hmjk) hsub
        have hsum2 : sig + (β + γ) ≠ 0 := by
          have : sig + (β + γ) = 2 • sig := by rw [two_nsmul]
          rw [this]; exact h2sig0
        have hl := he_lin_ne sig 0 β j γ k hsum2
        have he1 : e β j (sig + γ) (0 + k) = 0 := by
          refine hroot_step β j (sig + γ) (0 + k) ?_ ?_
          · have : β + (sig + γ) = 2 • sig := by rw [two_nsmul]; simp only [sig]; abel
            rw [this]; exact h2sig0
          · have : ((β + (sig + γ) : Γ) : ℂ) = ((2 • sig : Γ) : ℂ) := by
              rw [two_nsmul]; simp only [sig]; congr 1; abel
            rw [this, zero_add]; exact hmr2
        have he2 : e (sig + β) (0 + j) γ k = 0 := by
          refine hroot_step (sig + β) (0 + j) γ k ?_ ?_
          · have : sig + β + γ = 2 • sig := by rw [two_nsmul]; simp only [sig]; abel
            rw [this]; exact h2sig0
          · have : ((sig + β + γ : Γ) : ℂ) = ((2 • sig : Γ) : ℂ) := by
              rw [two_nsmul]; simp only [sig]; congr 1; abel
            rw [this, zero_add]; exact hmr2
        rw [he1, he2, mul_zero, mul_zero, add_zero, add_zero] at hl
        exact (mul_eq_zero.mp hl).resolve_left (neg_ne_zero.mpr hsigC)
      · exact hroot_step β j γ k hne hmr
    ext x p y q
    rcases eq_or_ne (x + y) 0 with hsum | hne
    · have hx : x = -y := eq_neg_of_add_eq_zero_left hsum
      subst hx
      exact he_diag y p q
    · exact he_off x p y q hne
  exact ⟨hd_zero, he_zero⟩

/-- Helper: when $m = 0$ identically, `d = heisVirCoeff ε κ` and `e = heisHeisCoeff lam` for
uniquely determined constants `κ, lam : ℂ`. -/
private theorem de_eq_of_m_zero {ε : ℂ} (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0)
    (hΓ : ∃ γ₀ : Γ, γ₀ ≠ 0) {d e : Γ → ℤ → Γ → ℤ → ℂ}
    (hsys : GradedCompatibleSystem (virAnsatz34 ε) (heisLeftCoeff ε 0) (heisRightCoeff ε 0) d e) :
    ∃ κ lam : ℂ, d = heisVirCoeff ε κ ∧ e = heisHeisCoeff lam := by
  rcases hΓ with ⟨γ₀, hγ₀⟩
  have hγ₀C : (γ₀ : ℂ) ≠ 0 := fun h ↦ hγ₀ (Subtype.ext h)
  have hb0 : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), heisLeftCoeff ε 0 α i β j = -(β : ℂ) := by
    intro α i β j
    simp [heisLeftCoeff_apply]
  have hlin_D : ∀ (D : Γ → ℤ → Γ → ℤ → ℂ),
      (∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), D α i β j = D β j α i) →
      (∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
        -((β : ℂ) + (γ : ℂ)) * D β j γ k + (γ : ℂ) * D β j (α + γ) (i + k) +
          (β : ℂ) * D (α + β) (i + j) γ k = 0) →
      ∃ c : ℂ, ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), D α i β j = c := by
    intro D hsym hlin
    have hconst0 : ∀ (j : ℤ) (x : Γ) (q : ℤ), D 0 j x q = D 0 j γ₀ 0 := by
      intro j x q
      have hl := hlin (x - γ₀) q 0 j γ₀ 0
      have h1 : x - γ₀ + γ₀ = x := sub_add_cancel x γ₀
      have h2 : x - γ₀ + 0 = x - γ₀ := add_zero (x - γ₀)
      rw [h1, h2] at hl
      simp only [ZeroMemClass.coe_zero, zero_add, add_zero, zero_mul] at hl
      have hγmul : (γ₀ : ℂ) * (D 0 j x q - D 0 j γ₀ 0) = 0 := by linear_combination hl
      exact sub_eq_zero.mp ((mul_eq_zero.mp hγmul).resolve_left hγ₀C)
    let K : ℂ := D 0 0 γ₀ 0
    have hleft_K : ∀ (j : ℤ) (x : Γ) (q : ℤ), D 0 j x q = K := by
      intro j x q
      have h1 := hconst0 j x q
      have h2 := hconst0 j 0 0
      have h3 := hconst0 0 0 j
      have hs : D 0 j 0 0 = D 0 0 0 j := hsym 0 j 0 0
      rw [h1, ← h2, hs, h3]
    let G : Γ → ℤ → Γ → ℤ → ℂ := fun x p y q ↦ D x p y q - K
    have hG0 := zero_of_symm_linear G
      (fun α i β j ↦ by simp [G, hsym α i β j])
      (fun i β j ↦ by simp [G, hleft_K i β j])
      (fun α i β j γ k ↦ by
        have hl := hlin α i β j γ k
        simp only [G]
        linear_combination hl)
    refine ⟨K, fun α i β j ↦ sub_eq_zero.mp (hG0 α i β j)⟩
  let D : Γ → ℤ → Γ → ℤ → ℂ := fun x p y q ↦ (1 + ε * ((x : ℂ) + (y : ℂ))) * d x p y q
  have hD_const : ∃ κ : ℂ, ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), D α i β j = κ := by
    refine hlin_D D (fun α i β j ↦ by simp [D, hsys.eq3a α i β j, add_comm])
      (fun α i β j γ k ↦ ?_)
    have hαβγ : 1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add, add_assoc] using hε (α + (β + γ))
    have hβγ : 1 + ε * ((β : ℂ) + (γ : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add] using hε (β + γ)
    have h7 := hsys.eq7 α i β j γ k
    rw [hb0] at h7
    have hterm1 : d β j γ k * virAnsatz34 ε α i (β + γ) (j + k) =
        -((β : ℂ) + (γ : ℂ)) * D β j γ k / (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
      simp only [D, virAnsatz34_apply, AddSubgroup.coe_add]
      have hsum : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
      rw [hsum]
      field_simp [hβγ, hαβγ]
    have hterm2 : -(γ : ℂ) * d β j (α + γ) (i + k) =
        -(γ : ℂ) * D β j (α + γ) (i + k) / (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
      simp only [D, AddSubgroup.coe_add]
      have hsum : (β : ℂ) + ((α : ℂ) + (γ : ℂ)) = (α : ℂ) + (β : ℂ) + (γ : ℂ) := by ring
      rw [hsum]
      field_simp [hαβγ]
    have hterm3 : -(β : ℂ) * d (α + β) (i + j) γ k =
        -(β : ℂ) * D (α + β) (i + j) γ k / (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ))) := by
      simp only [D, AddSubgroup.coe_add]
      field_simp [hαβγ]
    rw [hterm1, hterm2, hterm3] at h7
    have hmul := congr_arg (fun z ↦ z * (1 + ε * ((α : ℂ) + (β : ℂ) + (γ : ℂ)))) h7
    field_simp [hαβγ] at hmul
    linear_combination hmul
  have he_const : ∃ lam : ℂ, ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ), e α i β j = lam := by
    refine hlin_D e hsys.eq3b (fun α i β j γ k ↦ ?_)
    have h8 := hsys.eq8 α i β j γ k
    rw [hb0, hb0] at h8
    simp only [AddSubgroup.coe_add] at h8
    linear_combination h8
  rcases hD_const with ⟨κ, hκ⟩
  rcases he_const with ⟨lam, hlam⟩
  refine ⟨κ, lam, ?_, ?_⟩
  · ext α i β j
    have hαβ : 1 + ε * ((α : ℂ) + (β : ℂ)) ≠ 0 := by
      simpa [AddSubgroup.coe_add] using hε (α + β)
    have hD := hκ α i β j
    simp only [D] at hD
    simp only [heisVirCoeff_apply]
    exact eq_div_of_mul_eq hαβ (by rw [mul_comm]; exact hD)
  · ext α i β j
    exact hlam α i β j

/-- For any nontrivial additive subgroup $\Gamma \le \mathbb{C}$, any $\varepsilon \in \mathbb{C}$
with $\varepsilon \neq 0$ and $1 + \varepsilon \mu \neq 0$ for all $\mu \in \Gamma$, and any
coefficient functions $b, c, d, e$, `GradedCompatibleSystem (virAnsatz34 ε) b c d e` holds if and
only if $(b, c, d, e)$ belongs to the unified `(m, κ, λ)` family with either $m = 0$ identically
or $\kappa = \lambda = 0$. -/
theorem gradedCompatibleSystem_virAnsatz34_iff (hΓ : ∃ γ₀ : Γ, γ₀ ≠ 0) {ε : ℂ} (hε0 : ε ≠ 0)
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    GradedCompatibleSystem (virAnsatz34 ε) b c d e ↔
      ∃ (m : ℤ → ℂ) (κ lam : ℂ),
        ((∀ s : ℤ, m s = 0) ∨ (κ = 0 ∧ lam = 0)) ∧
        b = heisLeftCoeff ε m ∧ c = heisRightCoeff ε m ∧
        d = heisVirCoeff ε κ ∧ e = heisHeisCoeff lam := by
  constructor
  · intro hsys
    let Ψ : Γ → ℤ → Γ → ℤ → ℂ := fun x p y q ↦
      CNorm ε c x p y q / (1 + ε * ((x : ℂ) + (y : ℂ)))
    have hΨ : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) (γ : Γ) (k : ℤ),
        Ψ β j γ k * ((1 + ε * (α : ℂ)) * Ψ (β + γ) (j + k) α i - ((β : ℂ) + (γ : ℂ))) +
          (γ : ℂ) * Ψ β j (α + γ) (i + k) + (β : ℂ) * Ψ (α + β) (i + j) γ k = 0 :=
      fun α i β j γ k ↦ cNorm_master_scaled hε hsys α i β j γ k
    obtain ⟨m, hm⟩ := psi_classification hε0 hΓ Ψ hΨ
    have hc : c = heisRightCoeff ε m := by
      ext α i β j
      have hαβ : 1 + ε * ((α : ℂ) + (β : ℂ)) ≠ 0 := by
        simpa [AddSubgroup.coe_add] using hε (α + β)
      have hβ : 1 + ε * (β : ℂ) ≠ 0 := hε β
      have hΨeq : Ψ α i β j = c α i β j / (1 + ε * (β : ℂ)) := by
        simp only [Ψ, CNorm]
        field_simp [hαβ, hβ]
      have hsol := hm α i β j
      rw [hΨeq] at hsol
      have hmul : c α i β j = (1 + ε * (β : ℂ)) * (if α + β = 0 then (β : ℂ) * m (i + j) else 0) :=
        (div_eq_iff hβ).mp hsol |>.trans (mul_comm _ _)
      simp only [heisRightCoeff_apply]
      split_ifs with h
      · simp [hmul, h]; ring
      · simp [hmul, h]
    have hb : b = heisLeftCoeff ε m := by
      ext α i β j
      have h2 := hsys.eq2 α i β j
      rw [hc] at h2
      simp only [heisLeftCoeff_apply]
      by_cases h : α + β = 0
      · have h' : β + α = 0 := by rw [add_comm]; exact h
        have hcval : heisRightCoeff ε m β j α i = (α : ℂ) * (1 + ε * (α : ℂ)) * m (j + i) := by
          simp [heisRightCoeff_apply, h']
        have hα : (α : ℂ) = -(β : ℂ) := by
          have hval : (α : ℂ) + (β : ℂ) = 0 := by
            simpa [AddSubgroup.coe_add] using congr_arg Subtype.val h
          exact eq_neg_of_add_eq_zero_left hval
        rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        rw [hcval, hα, add_comm j i] at h2
        linear_combination h2
      · have h' : β + α ≠ 0 := fun hba ↦ h (by rw [add_comm]; exact hba)
        have hcval : heisRightCoeff ε m β j α i = 0 := by simp [heisRightCoeff_apply, h']
        rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        rw [hcval] at h2
        linear_combination h2
    subst hc hb
    by_cases hm0 : ∀ s : ℤ, m s = 0
    · have hm_eq : m = 0 := funext hm0
      subst hm_eq
      obtain ⟨κ, lam, hd, he⟩ := de_eq_of_m_zero hε hΓ hsys
      exact ⟨0, κ, lam, Or.inl (fun _ ↦ rfl), rfl, rfl, hd, he⟩
    · have hm_ne : ∃ s₀ : ℤ, m s₀ ≠ 0 := by
        push Not at hm0
        exact hm0
      obtain ⟨hd, he⟩ := de_eq_zero_of_m_ne_zero hε0 hε hΓ hm_ne hsys
      refine ⟨m, 0, 0, Or.inr ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
      · rw [hd]; ext; simp [heisVirCoeff_apply]
      · rw [he]; ext; simp [heisHeisCoeff_apply]
  · rintro ⟨m, κ, lam, hbranch, rfl, rfl, rfl, rfl⟩
    exact gradedCompatibleSystem_unified hε m hbranch

/-- Graded compatible left-symmetric algebra classification on `GenLoopHeisenbergVirasoro Γ`
extending the Virasoro ansatz `virAnsatz34 ε`. -/
theorem isCompatibleLeftSymmetric_virAnsatz34_iff (hΓ : ∃ γ₀ : Γ, γ₀ ≠ 0) {ε : ℂ} (hε0 : ε ≠ 0)
    (hε : ∀ μ : Γ, 1 + ε * (μ : ℂ) ≠ 0) (b c d e : Γ → ℤ → Γ → ℤ → ℂ) :
    IsCompatibleLeftSymmetric (gradedMul (virAnsatz34 ε) b c d e) ↔
      ∃ (m : ℤ → ℂ) (κ lam : ℂ),
        ((∀ s : ℤ, m s = 0) ∨ (κ = 0 ∧ lam = 0)) ∧
        b = heisLeftCoeff ε m ∧ c = heisRightCoeff ε m ∧
        d = heisVirCoeff ε κ ∧ e = heisHeisCoeff lam :=
  (isCompatibleLeftSymmetric_gradedMul_iff _ _ _ _ _).trans
    (gradedCompatibleSystem_virAnsatz34_iff hΓ hε0 hε b c d e)

end

end ClassificationVirAnsatz34

end Papers.arxiv_2511_10970

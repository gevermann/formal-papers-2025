module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.Order.Compact

/-!
# Trigonometric Polynomials and Farkas Dual Certificates

This module formalizes the trigonometric polynomials `f_1` and `f_ℓ` (`ℓ ≥ 2`), their Fourier
decompositions with vanishing constant term, their sign patterns on `[0, 2^ℓ / (2^ℓ + 1)]`,
the coprimality observation of Footnote 8, and the shifted perturbations `\tilde f_1` and
`\tilde f_ℓ` yielding feasible Farkas dual certificates (Sections 2.3 and 3.3 of Noah Linden and
Ronald de Wolf, *Adaptive quantum phase estimation can be better than non-adaptive*,
`arXiv:2511.05372`):

- `trigPoly`: `f_1(x) = sin(3πx) sin(πx + 2π/3)` (eq. (21)) and
  `f_ℓ(x) = sin(π(x - 1/(2^ℓ + 1))) sin(π(2^ℓ + 1)x) ∏_{m=2}^{2^{ℓ-1}} (cos(2πm/(2^ℓ+1))`
  `- cos(2πx))` for `ℓ ≥ 2` (eq. (30)).
- `trigPoly_one_eq_fourier`: exact Fourier identity (eq. (21)).
- `trigPoly_fourier_rep`: pure-harmonic Fourier representation over `{1, …, 2^ℓ}` with zero
  constant term (eq. (29)).
- `trigPoly_nonneg`, `trigPoly_pos_of_ne_zero`, `trigPoly_three_pos_on_intervals`: nonnegativity
  on `[0, 2^ℓ / (2^ℓ + 1)]`, exact zero set, and explicit `ℓ = 3` illustration (eqs. (31)–(34)).
- `coprime_two_pow_add_one` (Footnote 8) and `shifted_trigPoly_pos_at_zeros` (shift `δ_ℓ`,
  specializing to `1 / 90` at `ℓ = 3`).
- `exists_farkas_dual_general` and `exists_farkas_dual_fourPhase`: perturbed dual polynomials
  `\tilde f_ℓ` satisfying both Farkas dual inequalities (eqs. (19), (23), (36)).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped BigOperators

section Definitions

/-- The base Farkas dual trigonometric polynomial `f_ℓ(x)` (eq. (21) for `ℓ = 1` and eq. (30) for
`ℓ ≥ 2`). -/
noncomputable def trigPoly (ℓ : ℕ) (x : ℝ) : ℝ :=
  if ℓ ≤ 1 then
    Real.sin (3 * Real.pi * x) * Real.sin (Real.pi * x + 2 * Real.pi / 3)
  else
    Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
      Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) *
      ∏ m ∈ Finset.Icc (2 : ℕ) (2 ^ (ℓ - 1)),
        (Real.cos (2 * Real.pi * (m : ℝ) / ((2 : ℝ) ^ ℓ + 1)) - Real.cos (2 * Real.pi * x))

/-- Formula for `trigPoly 1` (Section 2.3, eq. (21)). -/
theorem trigPoly_one (x : ℝ) :
    trigPoly 1 x = Real.sin (3 * Real.pi * x) * Real.sin (Real.pi * x + 2 * Real.pi / 3) := by
  unfold trigPoly; simp

/-- Formula for `trigPoly ℓ` when `2 ≤ ℓ` (Section 3.3, eq. (30)). -/
theorem trigPoly_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : ℝ) :
    trigPoly ℓ x =
      Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
        Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) *
        ∏ m ∈ Finset.Icc (2 : ℕ) (2 ^ (ℓ - 1)),
          (Real.cos (2 * Real.pi * (m : ℝ) / ((2 : ℝ) ^ ℓ + 1)) - Real.cos (2 * Real.pi * x)) := by
  unfold trigPoly
  have h : ¬ (ℓ ≤ 1) := by omega
  simp [h]

/-- Continuity of `trigPoly ℓ`. -/
@[fun_prop]
theorem continuous_trigPoly (ℓ : ℕ) : Continuous (trigPoly ℓ) := by
  by_cases h : ℓ ≤ 1
  · have hEq : trigPoly ℓ = fun x ↦
        Real.sin (3 * Real.pi * x) * Real.sin (Real.pi * x + 2 * Real.pi / 3) := by
      funext x; unfold trigPoly; simp [h]
    rw [hEq]
    fun_prop
  · have h2 : 2 ≤ ℓ := by omega
    have hEq : trigPoly ℓ = fun x ↦
        Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
          Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) *
          ∏ m ∈ Finset.Icc (2 : ℕ) (2 ^ (ℓ - 1)),
            (Real.cos (2 * Real.pi * (m : ℝ) / ((2 : ℝ) ^ ℓ + 1)) -
              Real.cos (2 * Real.pi * x)) := by
      funext x; exact trigPoly_of_two_le h2 x
    rw [hEq]
    fun_prop

end Definitions

section FourierRepresentation

/-- **Section 2.3 (eq. (21))**: exact Fourier expansion of `f_1(x)` with zero constant term:
`f_1(x) = -1/4 cos(2πx) + (√3/4) sin(2πx) + 1/4 cos(4πx) + (√3/4) sin(4πx)`. -/
theorem trigPoly_one_eq_fourier (x : ℝ) :
    trigPoly 1 x =
      -(1 / 4 : ℝ) * Real.cos (2 * Real.pi * x) +
        Real.sqrt 3 / 4 * Real.sin (2 * Real.pi * x) +
        (1 / 4 : ℝ) * Real.cos (4 * Real.pi * x) +
        Real.sqrt 3 / 4 * Real.sin (4 * Real.pi * x) := by
  rw [trigPoly_one]
  have hprod : Real.sin (3 * Real.pi * x) * Real.sin (Real.pi * x + 2 * Real.pi / 3) =
      (Real.cos (2 * Real.pi * x - 2 * Real.pi / 3) -
        Real.cos (4 * Real.pi * x + 2 * Real.pi / 3)) / 2 := by
    have h1 := Real.cos_sub (3 * Real.pi * x) (Real.pi * x + 2 * Real.pi / 3)
    have h2 := Real.cos_add (3 * Real.pi * x) (Real.pi * x + 2 * Real.pi / 3)
    have ha : 3 * Real.pi * x - (Real.pi * x + 2 * Real.pi / 3) =
        2 * Real.pi * x - 2 * Real.pi / 3 := by ring
    have hb : 3 * Real.pi * x + (Real.pi * x + 2 * Real.pi / 3) =
        4 * Real.pi * x + 2 * Real.pi / 3 := by ring
    rw [ha] at h1
    rw [hb] at h2
    linarith
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hprod, Real.cos_sub, Real.cos_add, hcos23, hsin23]
  ring

/-- A function is a pure trigonometric polynomial supported on frequencies `lo ≤ j ≤ hi`. -/
private def HasFreqRange (lo hi : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, ∀ x : ℝ,
    g x = ∑ j ∈ Finset.Icc lo hi,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
        b j * Real.sin (2 * Real.pi * (j : ℝ) * x))

private theorem hasFreqRange_mul_cos_sub {lo hi : ℕ} (hlo : 1 ≤ lo) {g : ℝ → ℝ}
    (hg : HasFreqRange lo hi g) (c : ℝ) :
    HasFreqRange (lo - 1) (hi + 1) (fun x ↦ g x * (c - Real.cos (2 * Real.pi * x))) := by
  rcases hg with ⟨a, b, hgab⟩
  let a' : ℕ → ℝ := fun j ↦
    (if j ∈ Finset.Icc lo hi then c * a j else 0) -
      (if j + 1 ∈ Finset.Icc lo hi then a (j + 1) / 2 else 0) -
      (if 1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi then a (j - 1) / 2 else 0)
  let b' : ℕ → ℝ := fun j ↦
    (if j ∈ Finset.Icc lo hi then c * b j else 0) -
      (if j + 1 ∈ Finset.Icc lo hi then b (j + 1) / 2 else 0) -
      (if 1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi then b (j - 1) / 2 else 0)
  refine ⟨a', b', fun x ↦ ?_⟩
  dsimp only
  rw [hgab x, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.Icc lo hi,
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
          b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) * (c - Real.cos (2 * Real.pi * x)) =
        (c * a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
          c * b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) -
        ((a j / 2) * Real.cos (2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x) +
          (b j / 2) * Real.sin (2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x)) -
        ((a j / 2) * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x) +
          (b j / 2) * Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x)) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hlo (Finset.mem_Icc.mp hj).1
    have hjm : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    have hjp : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hcc1 := Real.cos_add (2 * Real.pi * (j : ℝ) * x) (2 * Real.pi * x)
    have hcc2 := Real.cos_sub (2 * Real.pi * (j : ℝ) * x) (2 * Real.pi * x)
    have hsc1 := Real.sin_add (2 * Real.pi * (j : ℝ) * x) (2 * Real.pi * x)
    have hsc2 := Real.sin_sub (2 * Real.pi * (j : ℝ) * x) (2 * Real.pi * x)
    have h1 : 2 * Real.pi * (j : ℝ) * x + 2 * Real.pi * x =
        2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x := by rw [hjp]; ring
    have h2 : 2 * Real.pi * (j : ℝ) * x - 2 * Real.pi * x =
        2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x := by rw [hjm]; ring
    rw [h1] at hcc1 hsc1
    rw [h2] at hcc2 hsc2
    have hcos_prod : Real.cos (2 * Real.pi * (j : ℝ) * x) * Real.cos (2 * Real.pi * x) =
        (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x) +
          Real.cos (2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x)) / 2 := by linarith
    have hsin_prod : Real.sin (2 * Real.pi * (j : ℝ) * x) * Real.cos (2 * Real.pi * x) =
        (Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x) +
          Real.sin (2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x)) / 2 := by linarith
    calc
      (a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
          b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) * (c - Real.cos (2 * Real.pi * x))
        = c * a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
            c * b j * Real.sin (2 * Real.pi * (j : ℝ) * x) -
            a j * (Real.cos (2 * Real.pi * (j : ℝ) * x) * Real.cos (2 * Real.pi * x)) -
            b j * (Real.sin (2 * Real.pi * (j : ℝ) * x) * Real.cos (2 * Real.pi * x)) := by ring
      _ = _ := by rw [hcos_prod, hsin_prod]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  let S := Finset.Icc (lo - 1) (hi + 1)
  have hS0 : ∑ j ∈ Finset.Icc lo hi,
        (c * a j * Real.cos (2 * Real.pi * (j : ℝ) * x) +
          c * b j * Real.sin (2 * Real.pi * (j : ℝ) * x)) =
      ∑ j ∈ S,
        ((if j ∈ Finset.Icc lo hi then c * a j else 0) *
            Real.cos (2 * Real.pi * (j : ℝ) * x) +
          (if j ∈ Finset.Icc lo hi then c * b j else 0) *
            Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
    have hsub : Finset.Icc lo hi ⊆ S := by
      intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    · intro j _ hj; simp [hj]
  have hSminus : ∑ j ∈ Finset.Icc lo hi,
        ((a j / 2) * Real.cos (2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x) +
          (b j / 2) * Real.sin (2 * Real.pi * ((j - 1 : ℕ) : ℝ) * x)) =
      ∑ j ∈ S,
        ((if j + 1 ∈ Finset.Icc lo hi then a (j + 1) / 2 else 0) *
            Real.cos (2 * Real.pi * (j : ℝ) * x) +
          (if j + 1 ∈ Finset.Icc lo hi then b (j + 1) / 2 else 0) *
            Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
    symm
    have hfilt : S.filter (fun j ↦ j + 1 ∈ Finset.Icc lo hi) =
        (Finset.Icc lo hi).image (fun j ↦ j - 1) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨j + 1, ⟨h1, h2⟩, Nat.add_sub_cancel j 1⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        have hk1 : 1 ≤ k := le_trans hlo h1
        refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ j + 1 ∈ Finset.Icc lo hi) S)]
    · rw [hfilt, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := le_trans hlo (Finset.mem_Icc.mp hk).1
        have hka : k - 1 + 1 = k := Nat.sub_add_cancel hk1
        simp [hka, hk]
      · intro k₁ hk₁ k₂ hk₂ h
        have h1 : 1 ≤ k₁ := le_trans hlo (Finset.mem_Icc.mp hk₁).1
        have h2 : 1 ≤ k₂ := le_trans hlo (Finset.mem_Icc.mp hk₂).1
        dsimp only at h
        omega
    · intro j _ hj
      have hnot : j + 1 ∉ Finset.Icc lo hi := fun hmem ↦
        hj (Finset.mem_filter.mpr ⟨‹j ∈ S›, hmem⟩)
      simp [hnot]
  have hSplus : ∑ j ∈ Finset.Icc lo hi,
        ((a j / 2) * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x) +
          (b j / 2) * Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * x)) =
      ∑ j ∈ S,
        ((if 1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi then a (j - 1) / 2 else 0) *
            Real.cos (2 * Real.pi * (j : ℝ) * x) +
          (if 1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi then b (j - 1) / 2 else 0) *
            Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
    symm
    have hfilt : S.filter (fun j ↦ 1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi) =
        (Finset.Icc lo hi).image (fun j ↦ j + 1) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨_, h1, h2, h3⟩
        exact ⟨j - 1, ⟨h2, h3⟩, Nat.sub_add_cancel h1⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun j ↦ 1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi) S)]
    · rw [hfilt, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have h1 : 1 ≤ k + 1 := by omega
        simp [h1, hk]
      · intro k₁ _ k₂ _ h; dsimp only at h; omega
    · intro j hjS hj
      have hnot : ¬ (1 ≤ j ∧ j - 1 ∈ Finset.Icc lo hi) := fun hmem ↦
        hj (Finset.mem_filter.mpr ⟨hjS, hmem⟩)
      simp only [hnot, ↓reduceIte, zero_mul, add_zero]
  rw [hS0, hSminus, hSplus, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [a', b']
  ring

/-- **Section 3.3 (eq. (29))**: for every `1 ≤ ℓ`, `trigPoly ℓ` is a real linear combination of
`cos(2π j x)` and `sin(2π j x)` for `1 ≤ j ≤ 2^ℓ` with zero constant term (`y_0 = 0`). -/
theorem trigPoly_fourier_rep {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ a b : Fin (2 ^ ℓ) → ℝ, ∀ x : ℝ,
      trigPoly ℓ x = ∑ j : Fin (2 ^ ℓ),
        (a j * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x) +
          b j * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x)) := by
  by_cases h1 : ℓ = 1
  · subst h1
    refine ⟨fun j ↦ if j.1 = 0 then -(1 / 4 : ℝ) else 1 / 4,
      fun _ ↦ Real.sqrt 3 / 4, fun x ↦ ?_⟩
    rw [trigPoly_one_eq_fourier]
    have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [↓reduceIte, Nat.one_ne_zero, zero_add, Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat]
    have harg1 : 2 * Real.pi * (1 : ℝ) * x = 2 * Real.pi * x := by ring
    have harg2 : 2 * Real.pi * (2 : ℝ) * x = 4 * Real.pi * x := by ring
    rw [harg1, harg2]
    ring
  · have h2 : 2 ≤ ℓ := by omega
    let H : ℕ := 2 ^ (ℓ - 1)
    have hH2 : 2 ≤ H := by
      dsimp [H]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2H : 2 * H = 2 ^ ℓ := by
      dsimp [H]
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_comm]
    let M : ℝ := (2 : ℝ) ^ ℓ + 1
    -- Base factor `sin(π(x - 1/M)) sin(π M x)` has frequency support `[H, H + 1]`.
    have hbase : HasFreqRange H (H + 1)
        (fun x ↦ Real.sin (Real.pi * (x - 1 / M)) * Real.sin (Real.pi * M * x)) := by
      refine ⟨fun j ↦ if j = H then Real.cos (Real.pi / M) / 2
          else if j = H + 1 then -(Real.cos (Real.pi / M) / 2) else 0,
        fun j ↦ if j = H then -(Real.sin (Real.pi / M) / 2)
          else if j = H + 1 then -(Real.sin (Real.pi / M) / 2) else 0,
        fun x ↦ ?_⟩
      have hIcc : Finset.Icc H (H + 1) = {H, H + 1} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_pair (by omega : H ≠ H + 1)]
      simp only [↓reduceIte, one_ne_zero, Nat.add_eq_left]
      have hM_eq : M = 2 * (H : ℝ) + 1 := by
        dsimp [M]
        have : (2 : ℝ) ^ ℓ = 2 * (H : ℝ) := by exact_mod_cast h2H.symm
        linarith
      have h1 := Real.cos_sub (Real.pi * M * x) (Real.pi * (x - 1 / M))
      have h2 := Real.cos_add (Real.pi * M * x) (Real.pi * (x - 1 / M))
      have ha : Real.pi * M * x - Real.pi * (x - 1 / M) =
          2 * Real.pi * (H : ℝ) * x + Real.pi / M := by rw [hM_eq]; ring
      have hb : Real.pi * M * x + Real.pi * (x - 1 / M) =
          2 * Real.pi * ((H + 1 : ℕ) : ℝ) * x - Real.pi / M := by
        rw [hM_eq]; push_cast; ring
      rw [ha, Real.cos_add] at h1
      rw [hb, Real.cos_sub] at h2
      linarith
    -- Multiply inductively by `∏_{m=2}^{t+1} (cos(2πm/M) - cos(2πx))` for `t ≤ H - 1`.
    have hind : ∀ t ≤ H - 1, HasFreqRange (H - t) (H + 1 + t)
        (fun x ↦ Real.sin (Real.pi * (x - 1 / M)) * Real.sin (Real.pi * M * x) *
          ∏ m ∈ Finset.Icc 2 (t + 1), (Real.cos (2 * Real.pi * (m : ℝ) / M) -
            Real.cos (2 * Real.pi * x))) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hempty : Finset.Icc 2 (0 + 1) = ∅ := by decide
        simpa [hempty] using hbase
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hlo : 1 ≤ H - t := by omega
        have hstep := hasFreqRange_mul_cos_sub hlo hprev
          (Real.cos (2 * Real.pi * ((t + 2 : ℕ) : ℝ) / M))
        have hIcc_succ : Finset.Icc 2 (t + 1 + 1) = insert (t + 2) (Finset.Icc 2 (t + 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : t + 2 ∉ Finset.Icc 2 (t + 1) := by simp
        have hfun : (fun x ↦ Real.sin (Real.pi * (x - 1 / M)) * Real.sin (Real.pi * M * x) *
              ∏ m ∈ Finset.Icc 2 (t + 1 + 1),
                (Real.cos (2 * Real.pi * (m : ℝ) / M) - Real.cos (2 * Real.pi * x))) =
            (fun x ↦ (Real.sin (Real.pi * (x - 1 / M)) * Real.sin (Real.pi * M * x) *
              ∏ m ∈ Finset.Icc 2 (t + 1),
                (Real.cos (2 * Real.pi * (m : ℝ) / M) - Real.cos (2 * Real.pi * x))) *
              (Real.cos (2 * Real.pi * ((t + 2 : ℕ) : ℝ) / M) - Real.cos (2 * Real.pi * x))) := by
          funext x
          rw [hIcc_succ, Finset.prod_insert hnotmem]
          ring
        rw [hfun]
        have hlo_eq : H - (t + 1) = H - t - 1 := by omega
        have hhi_eq : H + 1 + (t + 1) = H + 1 + t + 1 := by omega
        rw [hlo_eq, hhi_eq]
        exact hstep
    have hfull := hind (H - 1) le_rfl
    have hlo1 : H - (H - 1) = 1 := by omega
    have hhi1 : H + 1 + (H - 1) = 2 ^ ℓ := by omega
    have htop : H - 1 + 1 = H := by omega
    rw [hlo1, hhi1, htop] at hfull
    rcases hfull with ⟨a, b, hab⟩
    refine ⟨fun j ↦ a (j.1 + 1), fun j ↦ b (j.1 + 1), fun x ↦ ?_⟩
    rw [trigPoly_of_two_le h2 x]
    dsimp only at hab
    rw [hab x]
    symm
    refine Finset.sum_bij (fun (j : Fin (2 ^ ℓ)) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro j _; rfl

/-- Shifting a pure-harmonic trigonometric polynomial by `δ` preserves its frequency support
(and keeps the constant term equal to `0`). -/
private theorem fourier_rep_shift {K : ℕ} (a b : Fin K → ℝ) (δ : ℝ) :
    ∃ a' b' : Fin K → ℝ, ∀ x : ℝ,
      ∑ j : Fin K, (a j * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (x + δ)) +
          b j * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (x + δ))) =
        ∑ j : Fin K, (a' j * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x) +
          b' j * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x)) := by
  refine ⟨fun j ↦ a j * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * δ) +
        b j * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * δ),
      fun j ↦ b j * Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * δ) -
        a j * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * δ),
      fun x ↦ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  have harg : 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (x + δ) =
      2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * x + 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * δ := by ring
  rw [harg, Real.cos_add, Real.sin_add]
  ring

end FourierRepresentation

section SignPatternAndZeros

/-- Sign of `sin(π (2^ℓ + 1) x)` on the open interval `(j / (2^ℓ + 1), (j + 1) / (2^ℓ + 1))`. -/
private theorem sin_mul_pi_sign {M j : ℕ} (hM : 0 < M) {x : ℝ}
    (hx1 : (j : ℝ) / (M : ℝ) < x) (hx2 : x < ((j + 1 : ℕ) : ℝ) / (M : ℝ)) :
    0 < (-1 : ℝ) ^ j * Real.sin (Real.pi * (M : ℝ) * x) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let t : ℝ := Real.pi * (M : ℝ) * x - (j : ℝ) * Real.pi
  have ht0 : 0 < t := by
    dsimp [t]
    have h1 : (j : ℝ) < (M : ℝ) * x := by
      have := (div_lt_iff₀ hMpos).mp hx1; linarith
    nlinarith [Real.pi_pos]
  have htpi : t < Real.pi := by
    dsimp [t]
    have h2 : (M : ℝ) * x < (j : ℝ) + 1 := by
      have := (lt_div_iff₀ hMpos).mp hx2; push_cast at this; linarith
    nlinarith [Real.pi_pos]
  have hsin_eq : Real.sin (Real.pi * (M : ℝ) * x) = (-1 : ℝ) ^ j * Real.sin t := by
    have harg : Real.pi * (M : ℝ) * x = t + (j : ℕ) * Real.pi := by dsimp [t]; ring
    rw [harg, Real.sin_add_nat_mul_pi, mul_comm]
  have h1 : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hsin_eq, ← mul_assoc, h1, one_mul]
  exact Real.sin_pos_of_pos_of_lt_pi ht0 htpi

/-- Sign of `cos(2π m / M) - cos(2π x)` for `0 < m / M < 1/2` and `x ∈ (0, 1)`. -/
private theorem cos_sub_cos_pos {M m : ℕ} (hM : 0 < M) (hm0 : 0 < m) (hmH : 2 * m < M)
    {x : ℝ} (hx1 : (m : ℝ) / (M : ℝ) < x) (hx2 : x < 1 - (m : ℝ) / (M : ℝ)) :
    0 < Real.cos (2 * Real.pi * (m : ℝ) / (M : ℝ)) - Real.cos (2 * Real.pi * x) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hhalf : (m : ℝ) / (M : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hMpos (by norm_num)]
    have : 2 * (m : ℝ) < (M : ℝ) := by exact_mod_cast hmH
    linarith
  have hm_nn : 0 ≤ 2 * Real.pi * (m : ℝ) / (M : ℝ) := by positivity
  by_cases hle : x ≤ 1 / 2
  · have hlt : 2 * Real.pi * (m : ℝ) / (M : ℝ) < 2 * Real.pi * x := by
      have := mul_lt_mul_of_pos_left hx1 (by positivity : (0 : ℝ) < 2 * Real.pi)
      rwa [← mul_div_assoc] at this
    have hpi : 2 * Real.pi * x ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hm_nn, by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith, hpi⟩) hlt
    linarith
  · push Not at hle
    have hcos_sym : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (1 - x)) := by
      have : 2 * Real.pi * x = 2 * Real.pi - 2 * Real.pi * (1 - x) := by ring
      rw [this, Real.cos_two_pi_sub]
    rw [hcos_sym]
    have hlt : 2 * Real.pi * (m : ℝ) / (M : ℝ) < 2 * Real.pi * (1 - x) := by
      have := mul_lt_mul_of_pos_left (by linarith : (m : ℝ) / (M : ℝ) < 1 - x)
        (by positivity : (0 : ℝ) < 2 * Real.pi)
      rwa [← mul_div_assoc] at this
    have hpi : 2 * Real.pi * (1 - x) ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hm_nn, by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith, hpi⟩) hlt
    linarith

private theorem cos_sub_cos_neg_left {M m : ℕ} (hM : 0 < M) (hmH : 2 * m < M)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < (m : ℝ) / (M : ℝ)) :
    Real.cos (2 * Real.pi * (m : ℝ) / (M : ℝ)) - Real.cos (2 * Real.pi * x) < 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt : 2 * Real.pi * x < 2 * Real.pi * (m : ℝ) / (M : ℝ) := by
    have := mul_lt_mul_of_pos_left hx1 (by positivity : (0 : ℝ) < 2 * Real.pi)
    rwa [← mul_div_assoc] at this
  have hpi : 2 * Real.pi * (m : ℝ) / (M : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hMpos]
    have : 2 * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hmH
    nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩)
    (Set.mem_Icc.mpr ⟨by positivity, hpi⟩) hlt
  linarith

private theorem cos_sub_cos_neg_right {M m : ℕ} (hM : 0 < M) (hmH : 2 * m < M)
    {x : ℝ} (hx1 : 1 - (m : ℝ) / (M : ℝ) < x) (hx2 : x < 1) :
    Real.cos (2 * Real.pi * (m : ℝ) / (M : ℝ)) - Real.cos (2 * Real.pi * x) < 0 := by
  have hcos_sym : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (1 - x)) := by
    have : 2 * Real.pi * x = 2 * Real.pi - 2 * Real.pi * (1 - x) := by ring
    rw [this, Real.cos_two_pi_sub]
  rw [hcos_sym]
  exact cos_sub_cos_neg_left hM hmH (by linarith) (by linarith)

/-- Strict positivity of `trigPoly ℓ` on each open subinterval
`(j / (2^ℓ + 1), (j + 1) / (2^ℓ + 1))` for `0 ≤ j < 2^ℓ` (Sections 2.3 and 3.3). -/
theorem trigPoly_pos_on_subinterval {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hj : j < 2 ^ ℓ) {x : ℝ}
    (hx1 : (j : ℝ) / ((2 : ℝ) ^ ℓ + 1) < x)
    (hx2 : x < ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1)) :
    0 < trigPoly ℓ x := by
  by_cases h1 : ℓ = 1
  · subst h1
    rw [trigPoly_one]
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · simp only [Nat.cast_zero, pow_one, zero_div, zero_add, Nat.cast_one] at hx1 hx2
      have h1 : 0 < Real.sin (3 * Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have h2 : 0 < Real.sin (Real.pi * x + 2 * Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      exact mul_pos h1 h2
    · simp only [Nat.cast_one, pow_one, Nat.reduceAdd, Nat.cast_ofNat] at hx1 hx2
      have h1 : Real.sin (3 * Real.pi * x) < 0 := by
        have harg : 3 * Real.pi * x = (3 * Real.pi * x - Real.pi) + Real.pi := by ring
        rw [harg, Real.sin_add_pi]
        have hp : 0 < Real.sin (3 * Real.pi * x - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        linarith
      have h2 : Real.sin (Real.pi * x + 2 * Real.pi / 3) < 0 := by
        have harg : Real.pi * x + 2 * Real.pi / 3 =
            (Real.pi * x - Real.pi / 3) + Real.pi := by ring
        rw [harg, Real.sin_add_pi]
        have hp : 0 < Real.sin (Real.pi * x - Real.pi / 3) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        linarith
      exact mul_pos_of_neg_of_neg h1 h2
  · have h2 : 2 ≤ ℓ := by omega
    rw [trigPoly_of_two_le h2 x]
    let M : ℕ := 2 ^ ℓ + 1
    let H : ℕ := 2 ^ (ℓ - 1)
    have hMpos : 0 < M := by positivity
    have hMcast : (M : ℝ) = (2 : ℝ) ^ ℓ + 1 := by dsimp [M]; push_cast; rfl
    have h2H : 2 * H = 2 ^ ℓ := by
      dsimp [H]
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_comm]
    have hHeven : Even H := by
      dsimp [H]
      have : ℓ - 1 = (ℓ - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
      exact even_two_mul _
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hx1' : (j : ℝ) / (M : ℝ) < x := by rwa [hMcast]
    have hx2' : x < ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by rwa [hMcast]
    have hsinM := sin_mul_pi_sign hMpos hx1' hx2'
    rw [hMcast] at hsinM
    -- Product of cosine differences `g_m(x)` for `m ∈ Icc 2 H`:
    let g : ℕ → ℝ := fun m ↦
      Real.cos (2 * Real.pi * (m : ℝ) / ((2 : ℝ) ^ ℓ + 1)) - Real.cos (2 * Real.pi * x)
    have h0lt : 0 < x := lt_of_le_of_lt (by positivity) hx1
    have hlt1 : x < 1 := by
      refine lt_of_lt_of_le hx2 ?_
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj)
    have hgm_pos : ∀ m ∈ Finset.Icc 2 H, m ≤ min j (2 ^ ℓ - j) → 0 < g m := by
      intro m hm hle
      rcases Finset.mem_Icc.mp hm with ⟨hm2, hmH⟩
      have hmj : m ≤ j := le_trans hle (min_le_left _ _)
      have hmR : m ≤ 2 ^ ℓ - j := le_trans hle (min_le_right _ _)
      have h1 : (m : ℝ) / (M : ℝ) < x :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hmj) hMposR.le) hx1'
      have h2 : x < 1 - (m : ℝ) / (M : ℝ) := by
        refine lt_of_lt_of_le hx2' ?_
        have hsub : 1 - (m : ℝ) / (M : ℝ) = ((M - m : ℕ) : ℝ) / (M : ℝ) := by
          have : m ≤ M := by omega
          rw [Nat.cast_sub this, sub_div, div_self hMposR.ne']
        rw [hsub]
        refine div_le_div_of_nonneg_right ?_ hMposR.le
        exact_mod_cast (by omega : j + 1 ≤ M - m)
      have hpos := cos_sub_cos_pos hMpos (by omega) (by omega : 2 * m < M) h1 h2
      simpa [g, hMcast] using hpos
    have hgm_neg : ∀ m ∈ Finset.Icc 2 H, min j (2 ^ ℓ - j) < m → g m < 0 := by
      intro m hm hgt
      rcases Finset.mem_Icc.mp hm with ⟨hm2, hmH⟩
      by_cases hcase : j < m
      · have h1 : x < (m : ℝ) / (M : ℝ) := by
          refine lt_of_lt_of_le hx2' ?_
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hcase) hMposR.le
        have hneg := cos_sub_cos_neg_left hMpos (by omega : 2 * m < M) h0lt h1
        simpa [g, hMcast] using hneg
      · have h2 : 2 ^ ℓ - j < m := by omega
        have h1 : 1 - (m : ℝ) / (M : ℝ) < x := by
          refine lt_of_le_of_lt ?_ hx1'
          have hsub : 1 - (m : ℝ) / (M : ℝ) = ((M - m : ℕ) : ℝ) / (M : ℝ) := by
            have : m ≤ M := by omega
            rw [Nat.cast_sub this, sub_div, div_self hMposR.ne']
          rw [hsub]
          refine div_le_div_of_nonneg_right ?_ hMposR.le
          exact_mod_cast (by omega : M - m ≤ j)
        have hneg := cos_sub_cos_neg_right hMpos (by omega : 2 * m < M) h1 hlt1
        simpa [g, hMcast] using hneg
    -- Split `Finset.Icc 2 H` into negative and positive indices.
    let k : ℕ := min j (2 ^ ℓ - j)
    let negSet := (Finset.Icc 2 H).filter (fun m ↦ k < m)
    let posSet := (Finset.Icc 2 H).filter (fun m ↦ ¬ (k < m))
    have hprod_split : (∏ m ∈ Finset.Icc 2 H, g m) =
        (∏ m ∈ negSet, g m) * (∏ m ∈ posSet, g m) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 H) (fun m ↦ k < m) g).symm
    have hpos_prod : 0 < ∏ m ∈ posSet, g m :=
      Finset.prod_pos fun m hm ↦
        hgm_pos m (Finset.mem_filter.mp hm).1 (not_lt.mp (Finset.mem_filter.mp hm).2)
    have hneg_prod : 0 < (-1 : ℝ) ^ negSet.card * ∏ m ∈ negSet, g m := by
      have hrewrite : (-1 : ℝ) ^ negSet.card * ∏ m ∈ negSet, g m =
          ∏ m ∈ negSet, (-g m) := by
        rw [Finset.prod_neg]
      rw [hrewrite]
      exact Finset.prod_pos fun m hm ↦
        neg_pos.mpr (hgm_neg m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
    by_cases hj0 : j = 0
    · subst hj0
      have hneg_eq : negSet = Finset.Icc 2 H := by
        ext m; simp only [negSet, k, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · exact fun h ↦ h.1
        · intro hm; exact ⟨hm, by omega⟩
      have hcard : negSet.card = H - 1 := by
        rw [hneg_eq, Nat.card_Icc]; omega
      have hodd : (-1 : ℝ) ^ negSet.card = -1 := by
        rw [hcard]
        rcases hHeven with ⟨q, hq⟩
        have hqpos : 1 ≤ q := by omega
        have : H - 1 = 2 * (q - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul]
        norm_num
      have hsin1_neg : Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) < 0 := by
        have harg : Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1)) =
            -(Real.pi * (1 / ((2 : ℝ) ^ ℓ + 1) - x)) := by ring
        rw [harg, Real.sin_neg]
        have hp : 0 < Real.sin (Real.pi * (1 / ((2 : ℝ) ^ ℓ + 1) - x)) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · simp only [zero_add, Nat.cast_one] at hx2
            have : 0 < 1 / ((2 : ℝ) ^ ℓ + 1) - x := by linarith
            exact mul_pos Real.pi_pos this
          · have h1 : 1 / ((2 : ℝ) ^ ℓ + 1) - x < 1 := by
              have : 1 / ((2 : ℝ) ^ ℓ + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]
                linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ ℓ by exact one_le_pow₀ (by norm_num)]
              linarith
            nlinarith [Real.pi_pos]
        linarith
      simp only [pow_zero, one_mul] at hsinM
      rw [hodd] at hneg_prod
      have hprod_neg : ∏ m ∈ Finset.Icc 2 H, g m < 0 := by
        rw [hprod_split]
        exact mul_neg_of_neg_of_pos (by linarith) hpos_prod
      have hfirst_neg :
          Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
            Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) < 0 :=
        mul_neg_of_neg_of_pos hsin1_neg hsinM
      exact mul_pos_of_neg_of_neg hfirst_neg hprod_neg
    · have hk1 : 1 ≤ k := by omega
      have hkH : k ≤ H := by omega
      have hneg_eq : negSet = Finset.Icc (k + 1) H := by
        ext m; simp only [negSet, Finset.mem_filter, Finset.mem_Icc]; omega
      have hcard : negSet.card = H - k := by
        rw [hneg_eq, Nat.card_Icc]; omega
      have hparity : Even (j + negSet.card) := by
        rw [hcard]
        rcases hHeven with ⟨q, hq⟩
        by_cases hjk : j ≤ H
        · have hk_eq : k = j := by dsimp [k]; omega
          rw [hk_eq]
          refine ⟨q, by omega⟩
        · have hk_eq : k = 2 ^ ℓ - j := by dsimp [k]; omega
          rw [hk_eq]
          refine ⟨j - q, by omega⟩
      have hsign_cancel : (-1 : ℝ) ^ j * (-1 : ℝ) ^ negSet.card = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow hparity
      have hsin1_pos : 0 < Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have h1 : 1 / ((2 : ℝ) ^ ℓ + 1) < x :=
            lt_of_le_of_lt
              (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ j)) (by positivity))
              hx1
          exact mul_pos Real.pi_pos (by linarith)
        · have h1 : x - 1 / ((2 : ℝ) ^ ℓ + 1) < 1 := by
            linarith [show (0 : ℝ) < 1 / ((2 : ℝ) ^ ℓ + 1) by positivity]
          nlinarith [Real.pi_pos]
      have hcomb : 0 < Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) *
          (∏ m ∈ negSet, g m) := by
        have hmul := mul_pos hsinM hneg_prod
        have heq : ((-1 : ℝ) ^ j * Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x)) *
            ((-1 : ℝ) ^ negSet.card * ∏ m ∈ negSet, g m) =
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ negSet.card) *
              (Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) * ∏ m ∈ negSet, g m) := by ring
        rw [heq, hsign_cancel, one_mul] at hmul
        exact hmul
      change 0 < Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
          Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) * (∏ m ∈ Finset.Icc 2 H, g m)
      rw [hprod_split]
      have hreassoc :
          Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
              Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) *
              ((∏ m ∈ negSet, g m) * (∏ m ∈ posSet, g m)) =
          Real.sin (Real.pi * (x - 1 / ((2 : ℝ) ^ ℓ + 1))) *
              (Real.sin (Real.pi * ((2 : ℝ) ^ ℓ + 1) * x) * (∏ m ∈ negSet, g m)) *
              (∏ m ∈ posSet, g m) := by ring
      rw [hreassoc]
      exact mul_pos (mul_pos hsin1_pos hcomb) hpos_prod

/-- `trigPoly ℓ` vanishes at every grid point `j / (2^ℓ + 1)`. -/
theorem trigPoly_eq_zero_at_grid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℕ) :
    trigPoly ℓ ((j : ℝ) / ((2 : ℝ) ^ ℓ + 1)) = 0 := by
  have hden : (2 : ℝ) ^ ℓ + 1 ≠ 0 := by positivity
  by_cases h1 : ℓ = 1
  · subst h1
    rw [trigPoly_one]
    have harg : 3 * Real.pi * ((j : ℝ) / ((2 : ℝ) ^ 1 + 1)) = (j : ℝ) * Real.pi := by
      norm_num; ring
    rw [harg, Real.sin_nat_mul_pi, zero_mul]
  · rw [trigPoly_of_two_le (by omega)]
    have harg : Real.pi * ((2 : ℝ) ^ ℓ + 1) * ((j : ℝ) / ((2 : ℝ) ^ ℓ + 1)) =
        (j : ℝ) * Real.pi := by
      field_simp
    rw [harg, Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- **Sections 2.3 and 3.3**: `trigPoly ℓ x ≥ 0` for all `x ∈ [0, 2^ℓ / (2^ℓ + 1)]`. -/
theorem trigPoly_nonneg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1))) :
    0 ≤ trigPoly ℓ x := by
  rcases hx with ⟨hx0, hx1⟩
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
  by_cases hgrid : ∃ j : ℕ, x = (j : ℝ) / ((2 : ℝ) ^ ℓ + 1)
  · rcases hgrid with ⟨j, rfl⟩
    rw [trigPoly_eq_zero_at_grid hℓ j]
  · let y : ℝ := x * ((2 : ℝ) ^ ℓ + 1)
    have hy0 : 0 ≤ y := mul_nonneg hx0 hMpos.le
    have hy_le : y ≤ (2 : ℝ) ^ ℓ := by
      have := (le_div_iff₀ hMpos).mp hx1
      linarith
    let j : ℕ := Nat.floor y
    have hj_le : (j : ℝ) ≤ y := Nat.floor_le hy0
    have hj_lt : y < (j : ℝ) + 1 := Nat.lt_floor_add_one y
    have hj_ne : (j : ℝ) ≠ y := by
      intro heq
      apply hgrid
      refine ⟨j, ?_⟩
      dsimp [y] at heq
      field_simp
      linarith
    have hj_lt_y : (j : ℝ) < y := lt_of_le_of_ne hj_le hj_ne
    have hj_lt_pow : j < 2 ^ ℓ := by
      have : (j : ℝ) < (2 : ℝ) ^ ℓ := lt_of_lt_of_le hj_lt_y hy_le
      exact_mod_cast this
    have hx_gt : (j : ℝ) / ((2 : ℝ) ^ ℓ + 1) < x := (div_lt_iff₀ hMpos).mpr hj_lt_y
    have hx_lt : x < ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1) := by
      rw [lt_div_iff₀ hMpos]
      push_cast
      exact hj_lt
    exact le_of_lt (trigPoly_pos_on_subinterval hℓ hj_lt_pow hx_gt hx_lt)

/-- Strict positivity of `trigPoly ℓ x` on `[0, 2^ℓ / (2^ℓ + 1)]` away from grid points
`j / (2^ℓ + 1)`. -/
theorem trigPoly_pos_of_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)))
    (hne : ∀ j : ℕ, x ≠ (j : ℝ) / ((2 : ℝ) ^ ℓ + 1)) :
    0 < trigPoly ℓ x := by
  rcases hx with ⟨hx0, hx1⟩
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
  let y : ℝ := x * ((2 : ℝ) ^ ℓ + 1)
  have hy0 : 0 ≤ y := mul_nonneg hx0 hMpos.le
  have hy_le : y ≤ (2 : ℝ) ^ ℓ := by
    have := (le_div_iff₀ hMpos).mp hx1
    linarith
  let j : ℕ := Nat.floor y
  have hj_le : (j : ℝ) ≤ y := Nat.floor_le hy0
  have hj_lt : y < (j : ℝ) + 1 := Nat.lt_floor_add_one y
  have hj_ne : (j : ℝ) ≠ y := by
    intro heq
    apply hne j
    dsimp [y] at heq
    field_simp
    linarith
  have hj_lt_y : (j : ℝ) < y := lt_of_le_of_ne hj_le hj_ne
  have hj_lt_pow : j < 2 ^ ℓ := by
    have : (j : ℝ) < (2 : ℝ) ^ ℓ := lt_of_lt_of_le hj_lt_y hy_le
    exact_mod_cast this
  have hx_gt : (j : ℝ) / ((2 : ℝ) ^ ℓ + 1) < x := (div_lt_iff₀ hMpos).mpr hj_lt_y
  have hx_lt : x < ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1) := by
    rw [lt_div_iff₀ hMpos]; push_cast; exact hj_lt
  exact trigPoly_pos_on_subinterval hℓ hj_lt_pow hx_gt hx_lt

/-- **Section 3.3 (`ℓ = 3` illustration, eqs. (31)–(34))**: `f_3(x)` is strictly positive on each
open ninth `(j / 9, (j + 1) / 9)` for `0 ≤ j < 8`, hence nonnegative on `[0, 8 / 9]`. -/
theorem trigPoly_three_pos_on_intervals {j : ℕ} (hj : j < 8) {x : ℝ}
    (hx1 : (j : ℝ) / 9 < x) (hx2 : x < ((j + 1 : ℕ) : ℝ) / 9) :
    0 < trigPoly 3 x := by
  have h1 : (j : ℝ) / ((2 : ℝ) ^ 3 + 1) < x := by norm_num; exact hx1
  have h2 : x < ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ 3 + 1) := by
    have h9 : (2 : ℝ) ^ 3 + 1 = 9 := by norm_num
    rw [h9]; exact hx2
  exact trigPoly_pos_on_subinterval (ℓ := 3) (by omega) (by omega) h1 h2

end SignPatternAndZeros

section ShiftedPositivityAndFarkasDual

/-- **Section 3.3 (Footnote 8)**: `2^ℓ + 1` and `2^{ℓ - 1} + 1` are coprime for all `1 ≤ ℓ`. -/
theorem coprime_two_pow_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Nat.Coprime (2 ^ ℓ + 1) (2 ^ (ℓ - 1) + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (2 ^ ℓ + 1) (2 ^ (ℓ - 1) + 1) ∣ 2 ^ ℓ + 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (2 ^ ℓ + 1) (2 ^ (ℓ - 1) + 1) ∣ 2 ^ (ℓ - 1) + 1 := Nat.gcd_dvd_right _ _
  have hrel : 2 * (2 ^ (ℓ - 1) + 1) = (2 ^ ℓ + 1) + 1 := by
    have : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      have h : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [h, pow_succ, mul_comm]
    omega
  have hd3 : Nat.gcd (2 ^ ℓ + 1) (2 ^ (ℓ - 1) + 1) ∣ 2 * (2 ^ (ℓ - 1) + 1) :=
    dvd_mul_of_dvd_right hd2 2
  rw [hrel] at hd3
  have hd_one : Nat.gcd (2 ^ ℓ + 1) (2 ^ (ℓ - 1) + 1) ∣ 1 :=
    (Nat.dvd_add_right hd1).mp hd3
  exact Nat.eq_one_of_dvd_one hd_one

/-- Half-minimal-gap shift `δ_ℓ = 1 / (2 (2^{ℓ - 1} + 1) (2^ℓ + 1))` used to shift `f_{ℓ - 1}`
in Section 3.3 (specializing to `δ_3 = 1 / 90` in eq. (36)). -/
noncomputable def farkasShift (ℓ : ℕ) : ℝ :=
  1 / (2 * ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1))

/-- Verification that `farkasShift 3 = 1 / 90` (Section 3.3, eq. (36)). -/
theorem farkasShift_three : farkasShift 3 = 1 / 90 := by
  unfold farkasShift; norm_num

/-- **Section 3.3**: for every `2 ≤ ℓ`, the shifted polynomial `f_{ℓ - 1}(x + δ_ℓ)` is strictly
positive at all `2^ℓ` zeros `j / (2^ℓ + 1)` (`0 ≤ j < 2^ℓ`) of `f_ℓ` in `[0, 2^ℓ / (2^ℓ + 1))`. -/
theorem shifted_trigPoly_pos_at_zeros {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin (2 ^ ℓ)) :
    0 < trigPoly (ℓ - 1) ((j.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1) + farkasShift ℓ) := by
  let A : ℕ := 2 ^ (ℓ - 1) + 1
  let B : ℕ := 2 ^ ℓ + 1
  have hApos : (0 : ℝ) < (A : ℝ) := by positivity
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hAcast : (A : ℝ) = (2 : ℝ) ^ (ℓ - 1) + 1 := by dsimp [A]; push_cast; rfl
  have hBcast : (B : ℝ) = (2 : ℝ) ^ ℓ + 1 := by dsimp [B]; push_cast; rfl
  have h2pow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    have : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  let u : ℝ := (j.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1) + farkasShift ℓ
  have hu_nn : 0 ≤ u := by
    dsimp [u, farkasShift]; positivity
  have hu_le : u ≤ (2 : ℝ) ^ (ℓ - 1) / ((2 : ℝ) ^ (ℓ - 1) + 1) := by
    dsimp [u, farkasShift]
    have hj_le : (j.1 : ℝ) ≤ (2 : ℝ) ^ ℓ - 1 := by
      have : j.1 + 1 ≤ 2 ^ ℓ := j.2
      have : (j.1 : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast this
      linarith
    have hstep : (j.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1) ≤ ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ ℓ + 1) :=
      div_le_div_of_nonneg_right hj_le (by positivity)
    have hgap : (2 : ℝ) ^ (ℓ - 1) / ((2 : ℝ) ^ (ℓ - 1) + 1) -
        ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ ℓ + 1) =
        1 / (((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1)) := by
      have h1 : (2 : ℝ) ^ (ℓ - 1) + 1 ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ ℓ + 1 ≠ 0 := by positivity
      field_simp
      rw [h2pow]
      ring
    have hhalf : 1 / (2 * ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1)) ≤
        1 / (((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1) by positivity]
    linarith
  have hu_ne : ∀ m : ℕ, u ≠ (m : ℝ) / ((2 : ℝ) ^ (ℓ - 1) + 1) := by
    intro m heq
    dsimp [u, farkasShift] at heq
    have h1 : (2 : ℝ) ^ (ℓ - 1) + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ ℓ + 1 ≠ 0 := by positivity
    have hmul := congr_arg (fun t ↦ t * (2 * ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1))) heq
    have hL : ((j.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1) +
        1 / (2 * ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1))) *
        (2 * ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1)) =
        2 * (j.1 : ℝ) * ((2 : ℝ) ^ (ℓ - 1) + 1) + 1 := by field_simp
    have hR : ((m : ℝ) / ((2 : ℝ) ^ (ℓ - 1) + 1)) *
        (2 * ((2 : ℝ) ^ (ℓ - 1) + 1) * ((2 : ℝ) ^ ℓ + 1)) =
        2 * (m : ℝ) * ((2 : ℝ) ^ ℓ + 1) := by field_simp
    rw [hL, hR] at hmul
    have hnat : 2 * j.1 * A + 1 = 2 * m * B := by
      exact Nat.cast_injective (R := ℝ) (by dsimp [A, B]; push_cast; linarith)
    rw [mul_assoc, mul_assoc] at hnat
    omega
  exact trigPoly_pos_of_ne_zero (by omega) ⟨hu_nn, hu_le⟩ hu_ne

/-- **Sections 2.3 and 3.3 (Farkas dual certificate existence)**: for every `1 ≤ ℓ` and every
`γ < 2^ℓ / (2^ℓ + 1)`, there exists a threshold `κ₀ > 0` such that whenever the perturbation
errors satisfy `|εc r|, |εs r| ≤ 2 √κ₀` for all `r : Fin (2^ℓ)`, there exist dual coefficients
`y0 : ℝ` and `yc ys : Fin (2^ℓ) → ℝ` satisfying both Farkas dual inequalities:
1. `0 ≤ y0 + ∑ r, (yc r cos(2π(r+1)x) + ys r sin(2π(r+1)x))` for all `x ∈ [0, γ]`, and
2. `y0 + ∑ r, (yc r εc r + ys r εs r) < 0`. -/
theorem exists_farkas_dual_general {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {γ : ℝ}
    (hγ : γ < (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (εc εs : Fin (2 ^ ℓ) → ℝ),
      (∀ r : Fin (2 ^ ℓ), |εc r| ≤ 2 * Real.sqrt κ₀ ∧ |εs r| ≤ 2 * Real.sqrt κ₀) →
      ∃ (y0 : ℝ) (yc ys : Fin (2 ^ ℓ) → ℝ),
        (∀ x ∈ Set.Icc (0 : ℝ) γ,
          0 ≤ y0 + ∑ r : Fin (2 ^ ℓ),
            (yc r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
              ys r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x))) ∧
        y0 + ∑ r : Fin (2 ^ ℓ), (yc r * εc r + ys r * εs r) < 0 := by
  obtain ⟨af, bf, hfab⟩ := trigPoly_fourier_rep hℓ
  -- Construct the lifting function `h` (eq. (23) for `ℓ = 1`, eq. (36) for `ℓ ≥ 2`), continuous,
  -- strictly positive at all `j / (2^ℓ + 1)` (`j < 2^ℓ`), with pure-harmonic Fourier rep.
  have hLift : ∃ (h : ℝ → ℝ) (ah bh : Fin (2 ^ ℓ) → ℝ),
      Continuous h ∧
      (∀ x : ℝ, h x = ∑ r : Fin (2 ^ ℓ),
        (ah r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
          bh r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x))) ∧
      (∀ j : Fin (2 ^ ℓ), 0 < h ((j.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1))) := by
    by_cases h1 : ℓ = 1
    · subst h1
      refine ⟨fun x ↦ Real.sin (2 * Real.pi * x + Real.pi / 6),
        fun r ↦ if r.1 = 0 then 1 / 2 else 0,
        fun r ↦ if r.1 = 0 then Real.sqrt 3 / 2 else 0,
        by fun_prop, fun x ↦ ?_, fun j ↦ ?_⟩
      · dsimp only
        have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
          decide
        rw [huniv, Finset.sum_pair (by decide)]
        simp only [↓reduceIte, Nat.one_ne_zero, zero_add, Nat.cast_one, mul_one, zero_mul, add_zero]
        rw [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
        ring
      · dsimp only
        have hj : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hj with hj0 | hj1
        · rw [hj0]; simp only [Nat.cast_zero, zero_div, mul_zero, zero_add, Real.sin_pi_div_six]
          norm_num
        · rw [hj1]
          have harg : 2 * Real.pi * ((1 : ℝ) / ((2 : ℝ) ^ 1 + 1)) + Real.pi / 6 =
              Real.pi - Real.pi / 6 := by norm_num; ring
          rw [Nat.cast_one, harg, Real.sin_pi_sub, Real.sin_pi_div_six]
          norm_num
    · have h2 : 2 ≤ ℓ := by omega
      obtain ⟨ap, bp, hpab⟩ := trigPoly_fourier_rep (ℓ := ℓ - 1) (by omega)
      obtain ⟨as, bs, hsab⟩ := fourier_rep_shift ap bp (farkasShift ℓ)
      have hpow_le : 2 ^ (ℓ - 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨fun x ↦ trigPoly (ℓ - 1) (x + farkasShift ℓ),
        fun r ↦ if hr : r.1 < 2 ^ (ℓ - 1) then as ⟨r.1, hr⟩ else 0,
        fun r ↦ if hr : r.1 < 2 ^ (ℓ - 1) then bs ⟨r.1, hr⟩ else 0,
        (continuous_trigPoly (ℓ - 1)).comp (continuous_id.add continuous_const),
        fun x ↦ ?_, fun j ↦ shifted_trigPoly_pos_at_zeros h2 j⟩
      dsimp only
      rw [hpab (x + farkasShift ℓ), hsab x]
      symm
      rw [← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun r : Fin (2 ^ ℓ) ↦ r.1 < 2 ^ (ℓ - 1)))]
      · refine Finset.sum_bij (fun (r : Fin (2 ^ ℓ)) hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h
          exact Fin.ext (Fin.mk.inj h)
        · intro q _
          exact ⟨⟨q.1, lt_of_lt_of_le q.2 hpow_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
        · intro r hr
          have hlt : r.1 < 2 ^ (ℓ - 1) := (Finset.mem_filter.mp hr).2
          simp only [hlt, ↓reduceDIte]
      · intro r _ hr
        have hnot : ¬ (r.1 < 2 ^ (ℓ - 1)) := fun hlt ↦
          hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [hnot]
  rcases hLift with ⟨h, ah, bh, hh_cont, hhab, hh_pos⟩
  -- Minimum `z_min > 0` of `h` over the `2^ℓ` zeros `j / (2^ℓ + 1)`
  have huniv_ne : (Finset.univ : Finset (Fin (2 ^ ℓ))).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  let zmin : ℝ := Finset.univ.inf' huniv_ne
    (fun j : Fin (2 ^ ℓ) ↦ h ((j.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1)))
  have hzmin_pos : 0 < zmin := by
    rw [Finset.lt_inf'_iff]
    intro j _; exact hh_pos j
  -- Lower bound `mK > 0` of `trigPoly ℓ` on compact `K = [0, γ] ∩ {h x ≤ zmin / 2}`
  let K : Set ℝ := Set.Icc (0 : ℝ) γ ∩ {x : ℝ | h x ≤ zmin / 2}
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le hh_cont continuous_const)
  have hK_pos : ∀ x ∈ K, 0 < trigPoly ℓ x := by
    intro x ⟨hxIcc, hxh⟩
    have hx_big : x ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1)) :=
      ⟨hxIcc.1, le_trans hxIcc.2 (le_of_lt hγ)⟩
    apply trigPoly_pos_of_ne_zero hℓ hx_big
    intro j heq
    have hj_lt : j < 2 ^ ℓ := by
      have h1 : (j : ℝ) / ((2 : ℝ) ^ ℓ + 1) < (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) := by
        linarith [hxIcc.2]
      have h2 : (j : ℝ) < (2 : ℝ) ^ ℓ := (div_lt_div_iff_of_pos_right (by positivity)).mp h1
      exact_mod_cast h2
    have hge : zmin ≤ h ((j : ℝ) / ((2 : ℝ) ^ ℓ + 1)) :=
      Finset.inf'_le (f := fun i : Fin (2 ^ ℓ) ↦ h ((i.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1)))
        (Finset.mem_univ (⟨j, hj_lt⟩ : Fin (2 ^ ℓ)))
    rw [← heq] at hge
    change h x ≤ zmin / 2 at hxh
    linarith
  have hmK_ex : ∃ mK : ℝ, 0 < mK ∧ ∀ x ∈ K, mK ≤ trigPoly ℓ x := by
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hK_compact.exists_isMinOn hne (continuous_trigPoly ℓ).continuousOn
      exact ⟨trigPoly ℓ x₀, hK_pos x₀ hx₀, fun x hx ↦ hmin hx⟩
    · refine ⟨1, by norm_num, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  rcases hmK_ex with ⟨mK, hmK_pos, hmK_le⟩
  -- Uniform bound `|h x| ≤ Mh` on `ℝ` from Fourier coefficients
  let Yf : ℝ := 1 + ∑ r : Fin (2 ^ ℓ), (|af r| + |bf r|)
  let Yh : ℝ := 1 + ∑ r : Fin (2 ^ ℓ), (|ah r| + |bh r|)
  have hYf_ge1 : 1 ≤ Yf := by
    dsimp [Yf]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun r : Fin (2 ^ ℓ) ↦ |af r| + |bf r|) (fun _ _ ↦ by positivity)]
  have hYh_ge1 : 1 ≤ Yh := by
    dsimp [Yh]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun r : Fin (2 ^ ℓ) ↦ |ah r| + |bh r|) (fun _ _ ↦ by positivity)]
  have hh_bound : ∀ x : ℝ, |h x| ≤ Yh := by
    intro x
    rw [hhab x]
    calc
      |∑ r : Fin (2 ^ ℓ),
          (ah r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
            bh r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x))|
        ≤ ∑ r : Fin (2 ^ ℓ),
            |ah r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
              bh r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin (2 ^ ℓ), (|ah r| + |bh r|) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          calc
            |ah r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
                bh r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x)|
              ≤ |ah r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x)| +
                  |bh r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x)| := abs_add_le _ _
            _ = |ah r| * |Real.cos _| + |bh r| * |Real.sin _| := by rw [abs_mul, abs_mul]
            _ ≤ |ah r| * 1 + |bh r| * 1 := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_sin_le_one _
            _ = |ah r| + |bh r| := by ring
      _ ≤ Yh := by dsimp [Yh]; linarith
  -- Choose `tmax`, `c`, and threshold `κ₀`
  let tmax : ℝ := min (mK / (1 + 2 * Yh / zmin)) (zmin / (4 * Yh))
  have htmax_pos : 0 < tmax := by
    dsimp [tmax]
    exact lt_min (by positivity) (by positivity)
  let c : ℝ := tmax / 2
  have hc_pos : 0 < c := by positivity
  let δe : ℝ := tmax / (8 * (2 : ℝ) ^ ℓ * Yf)
  have hδe_pos : 0 < δe := by positivity
  refine ⟨(δe / 2) ^ 2, by positivity, fun εc εs hε ↦ ?_⟩
  have hε_le : ∀ r : Fin (2 ^ ℓ), |εc r| ≤ δe ∧ |εs r| ≤ δe := by
    intro r
    have hsq : Real.sqrt ((δe / 2) ^ 2) = δe / 2 := Real.sqrt_sq (by positivity)
    have hr := hε r
    rw [hsq] at hr
    constructor <;> linarith
  let S : ℝ := ∑ r : Fin (2 ^ ℓ), (|εc r| + |εs r|)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_le : 2 * Yf * S ≤ tmax / 2 := by
    have hsum : S ≤ (2 : ℝ) ^ ℓ * (2 * δe) := by
      calc
        S = ∑ r : Fin (2 ^ ℓ), (|εc r| + |εs r|) := rfl
        _ ≤ ∑ _r : Fin (2 ^ ℓ), (2 * δe) :=
            Finset.sum_le_sum fun r _ ↦ by linarith [(hε_le r).1, (hε_le r).2]
        _ = (2 : ℝ) ^ ℓ * (2 * δe) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
    calc
      2 * Yf * S ≤ 2 * Yf * ((2 : ℝ) ^ ℓ * (2 * δe)) := by gcongr
      _ = tmax / 2 := by
          dsimp [δe]
          have h1 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
          have h2 : Yf ≠ 0 := by positivity
          field_simp
          ring
  let t : ℝ := 2 * Yf * S + c
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ tmax := by dsimp [t, c]; linarith
  let y0 : ℝ := -t
  let yc : Fin (2 ^ ℓ) → ℝ := fun r ↦ af r + (2 * t / zmin) * ah r
  let ys : Fin (2 ^ ℓ) → ℝ := fun r ↦ bf r + (2 * t / zmin) * bh r
  refine ⟨y0, yc, ys, ?_, ?_⟩
  · -- Farkas dual inequality 1: nonnegativity on `[0, γ]`
    intro x hxIcc
    have hsum_eq : y0 + ∑ r : Fin (2 ^ ℓ),
          (yc r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
            ys r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x)) =
        trigPoly ℓ x - t + (2 * t / zmin) * h x := by
      rw [hfab x, hhab x, Finset.mul_sum]
      have hsplit : ∑ r : Fin (2 ^ ℓ),
            (yc r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
              ys r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x)) =
          (∑ r : Fin (2 ^ ℓ),
            (af r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
              bf r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x))) +
          (∑ r : Fin (2 ^ ℓ),
            (2 * t / zmin) *
              (ah r * Real.cos (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x) +
                bh r * Real.sin (2 * Real.pi * ((r.1 + 1 : ℕ) : ℝ) * x))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by dsimp [yc, ys]; ring
      rw [hsplit]
      dsimp [y0]; ring
    rw [hsum_eq]
    by_cases hxK : x ∈ K
    · have hf_ge : mK ≤ trigPoly ℓ x := hmK_le x hxK
      have hh_ge : -Yh ≤ h x := neg_le_of_abs_le (hh_bound x)
      have hterm_ge : -(2 * t / zmin) * Yh ≤ (2 * t / zmin) * h x := by
        have hcoeff_nn : 0 ≤ 2 * t / zmin := by positivity
        nlinarith
      have ht_bound : t * (1 + 2 * Yh / zmin) ≤ mK := by
        have h1 : t ≤ mK / (1 + 2 * Yh / zmin) := le_trans ht_le (min_le_left _ _)
        exact (le_div_iff₀ (by positivity)).mp h1
      have hEq : t + (2 * t / zmin) * Yh = t * (1 + 2 * Yh / zmin) := by ring
      linarith
    · have hh_gt : zmin / 2 < h x := by
        by_contra hle
        push Not at hle
        exact hxK ⟨hxIcc, hle⟩
      have hf_nn : 0 ≤ trigPoly ℓ x :=
        trigPoly_nonneg hℓ ⟨hxIcc.1, le_trans hxIcc.2 (le_of_lt hγ)⟩
      have hterm_ge : t ≤ (2 * t / zmin) * h x := by
        have hcoeff_nn : 0 ≤ 2 * t / zmin := by positivity
        have h1 : (2 * t / zmin) * (zmin / 2) ≤ (2 * t / zmin) * h x :=
          mul_le_mul_of_nonneg_left (le_of_lt hh_gt) hcoeff_nn
        have h2 : (2 * t / zmin) * (zmin / 2) = t := by field_simp
        linarith
      linarith
  · -- Farkas dual inequality 2: `y^T E < 0`
    have hterm_le : ∑ r : Fin (2 ^ ℓ), (yc r * εc r + ys r * εs r) ≤ 2 * Yf * S := by
      have h1 : ∑ r : Fin (2 ^ ℓ), (af r * εc r + bf r * εs r) ≤ Yf * S := by
        calc
          ∑ r : Fin (2 ^ ℓ), (af r * εc r + bf r * εs r)
            ≤ ∑ r : Fin (2 ^ ℓ), (|af r| * |εc r| + |bf r| * |εs r|) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              linarith [le_abs_self (af r * εc r), le_abs_self (bf r * εs r),
                abs_mul (af r) (εc r), abs_mul (bf r) (εs r)]
          _ ≤ ∑ r : Fin (2 ^ ℓ), (Yf * (|εc r| + |εs r|)) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have haf : |af r| ≤ Yf := by
                have hle : |af r| + |bf r| ≤ ∑ q : Fin (2 ^ ℓ), (|af q| + |bf q|) :=
                  Finset.single_le_sum (f := fun q : Fin (2 ^ ℓ) ↦ |af q| + |bf q|)
                    (fun q _ ↦ by positivity) (Finset.mem_univ r)
                dsimp [Yf]; linarith [abs_nonneg (bf r)]
              have hbf : |bf r| ≤ Yf := by
                have hle : |af r| + |bf r| ≤ ∑ q : Fin (2 ^ ℓ), (|af q| + |bf q|) :=
                  Finset.single_le_sum (f := fun q : Fin (2 ^ ℓ) ↦ |af q| + |bf q|)
                    (fun q _ ↦ by positivity) (Finset.mem_univ r)
                dsimp [Yf]; linarith [abs_nonneg (af r)]
              nlinarith [abs_nonneg (εc r), abs_nonneg (εs r)]
          _ = Yf * S := by rw [← Finset.mul_sum]
      have h2 : ∑ r : Fin (2 ^ ℓ), (ah r * εc r + bh r * εs r) ≤ Yh * S := by
        calc
          ∑ r : Fin (2 ^ ℓ), (ah r * εc r + bh r * εs r)
            ≤ ∑ r : Fin (2 ^ ℓ), (|ah r| * |εc r| + |bh r| * |εs r|) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              linarith [le_abs_self (ah r * εc r), le_abs_self (bh r * εs r),
                abs_mul (ah r) (εc r), abs_mul (bh r) (εs r)]
          _ ≤ ∑ r : Fin (2 ^ ℓ), (Yh * (|εc r| + |εs r|)) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hah : |ah r| ≤ Yh := by
                have hle : |ah r| + |bh r| ≤ ∑ q : Fin (2 ^ ℓ), (|ah q| + |bh q|) :=
                  Finset.single_le_sum (f := fun q : Fin (2 ^ ℓ) ↦ |ah q| + |bh q|)
                    (fun q _ ↦ by positivity) (Finset.mem_univ r)
                dsimp [Yh]; linarith [abs_nonneg (bh r)]
              have hbh : |bh r| ≤ Yh := by
                have hle : |ah r| + |bh r| ≤ ∑ q : Fin (2 ^ ℓ), (|ah q| + |bh q|) :=
                  Finset.single_le_sum (f := fun q : Fin (2 ^ ℓ) ↦ |ah q| + |bh q|)
                    (fun q _ ↦ by positivity) (Finset.mem_univ r)
                dsimp [Yh]; linarith [abs_nonneg (ah r)]
              nlinarith [abs_nonneg (εc r), abs_nonneg (εs r)]
          _ = Yh * S := by rw [← Finset.mul_sum]
      have hcoeff : (2 * t / zmin) * Yh ≤ Yf := by
        have ht2 : t ≤ zmin / (4 * Yh) := le_trans ht_le (min_le_right _ _)
        have hmul : 2 * t * Yh ≤ zmin / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Yh)).mp ht2
          linarith
        have hdiv : (2 * t / zmin) * Yh ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hzmin_pos]
          linarith
        linarith
      have hsplit : ∑ r : Fin (2 ^ ℓ), (yc r * εc r + ys r * εs r) =
          (∑ r : Fin (2 ^ ℓ), (af r * εc r + bf r * εs r)) +
            (2 * t / zmin) * (∑ r : Fin (2 ^ ℓ), (ah r * εc r + bh r * εs r)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by dsimp [yc, ys]; ring
      rw [hsplit]
      have h2' : (2 * t / zmin) * (∑ r : Fin (2 ^ ℓ), (ah r * εc r + bh r * εs r)) ≤ Yf * S := by
        calc
          (2 * t / zmin) * (∑ r : Fin (2 ^ ℓ), (ah r * εc r + bh r * εs r))
            ≤ (2 * t / zmin) * (Yh * S) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ((2 * t / zmin) * Yh) * S := by ring
          _ ≤ Yf * S := mul_le_mul_of_nonneg_right hcoeff hS_nn
      linarith
    dsimp [y0, t]
    linarith

/-- **Section 2.3 (specialized `ℓ = 1` Farkas dual certificate)**: for every `γ < 2 / 3`, there
exists `κ₀ > 0` yielding a feasible 5-dimensional Farkas dual vector `(y0, y1, y2, y3, y4)` for
every error vector with `|ε_j| ≤ 2 √κ₀`. -/
theorem exists_farkas_dual_fourPhase {γ : ℝ} (hγ : γ < 2 / 3) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (ε₁ ε₂ ε₃ ε₄ : ℝ),
      |ε₁| ≤ 2 * Real.sqrt κ₀ → |ε₂| ≤ 2 * Real.sqrt κ₀ →
      |ε₃| ≤ 2 * Real.sqrt κ₀ → |ε₄| ≤ 2 * Real.sqrt κ₀ →
      ∃ y₀ y₁ y₂ y₃ y₄ : ℝ,
        (∀ x ∈ Set.Icc (0 : ℝ) γ,
          0 ≤ y₀ + y₁ * Real.cos (2 * Real.pi * x) + y₂ * Real.sin (2 * Real.pi * x) +
            y₃ * Real.cos (4 * Real.pi * x) + y₄ * Real.sin (4 * Real.pi * x)) ∧
        y₀ + y₁ * ε₁ + y₂ * ε₂ + y₃ * ε₃ + y₄ * ε₄ < 0 := by
  have hγ' : γ < (2 : ℝ) ^ 1 / ((2 : ℝ) ^ 1 + 1) := by norm_num; exact hγ
  obtain ⟨κ₀, hκ₀, hdual⟩ := exists_farkas_dual_general (ℓ := 1) le_rfl hγ'
  refine ⟨κ₀, hκ₀, fun ε₁ ε₂ ε₃ ε₄ h1 h2 h3 h4 ↦ ?_⟩
  let εc : Fin (2 ^ 1) → ℝ := fun r ↦ if r.1 = 0 then ε₁ else ε₃
  let εs : Fin (2 ^ 1) → ℝ := fun r ↦ if r.1 = 0 then ε₂ else ε₄
  have hε : ∀ r : Fin (2 ^ 1), |εc r| ≤ 2 * Real.sqrt κ₀ ∧ |εs r| ≤ 2 * Real.sqrt κ₀ := by
    intro r
    have hr : r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ := by
      have h01 : r.1 = 0 ∨ r.1 = 1 := by omega
      rcases h01 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hr with rfl | rfl
    · simp only [εc, εs, ↓reduceIte]; exact ⟨h1, h2⟩
    · simp only [εc, εs, Nat.one_ne_zero, ↓reduceIte]; exact ⟨h3, h4⟩
  obtain ⟨y0, yc, ys, hnonneg, hneg⟩ := hdual εc εs hε
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  refine ⟨y0, yc ⟨0, by decide⟩, ys ⟨0, by decide⟩,
    yc ⟨1, by decide⟩, ys ⟨1, by decide⟩, ?_, ?_⟩
  · intro x hx
    have h := hnonneg x hx
    rw [huniv, Finset.sum_pair (by decide)] at h
    simp only [zero_add, Nat.cast_one, mul_one, Nat.reduceAdd, Nat.cast_ofNat] at h
    have h4 : 2 * Real.pi * (2 : ℝ) * x = 4 * Real.pi * x := by ring
    rw [h4] at h
    linarith
  · rw [huniv, Finset.sum_pair (by decide)] at hneg
    simp only [εc, εs, ↓reduceIte, Nat.one_ne_zero] at hneg
    linarith

end ShiftedPositivityAndFarkasDual

end Papers.arxiv_2511_05372

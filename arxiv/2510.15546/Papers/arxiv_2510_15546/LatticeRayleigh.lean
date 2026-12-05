module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_15546.PeriodicLattices

/-!
# Direct `ℓ²` Quadratic-Form Bounds and Rayleigh Attainment: Triangular and FCC Lattices

Formalizes the direct `ℓ²` Dirichlet quadratic-form upper bounds and compactly supported Følner
Rayleigh-quotient attainment theorems on the triangular lattice (`9`) and FCC lattice (`16`) from
Section 7 (`app:bloch`, `tab:lattices-combined`) of Ennaceur and Jadlaoui (`arXiv:2510.15546`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `triangle_norm_sub_sq_le`, `summable_shift_norm_sq`, `tsum_shift_norm_sq`,
  `summable_two_shifts_diff_sq`, `exists_lp_rayleigh_gt_of_amenable`: reusable periodic-lattice
  `ℓ²` shift and Følner truncation helpers.
* `triangularLatticeGraph_dirichletEnergy_le`, `triangularLatticeGraph_dirichletEnergy_rayleigh_gt`:
  exact `ℓ²` quadratic-form supremum `9` on `triangularLatticeGraph`.
* `fccLatticeGraph_dirichletEnergy_le`, `fccLatticeGraph_dirichletEnergy_rayleigh_gt`:
  exact `ℓ²` quadratic-form supremum `16` on `fccLatticeGraph`.

## Source correspondence

* Subsection `app:bloch` and Table `tab:lattices-combined` (`0712_v26.tex`, lines 1433–1458,
  1584, 1587): `ℓ²` Dirichlet quadratic-form bounds and exactness on the triangular and FCC
  lattices.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open Finset SimpleGraph
open scoped ENNReal

private lemma lp_two_norm_sq_eq_tsum {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : V, ‖u x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u

private lemma lp_two_summable_norm_sq {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun x : V ↦ ‖u x‖ ^ 2) := by
  simpa using (lp.memℓp u).summable (p := (2 : ℝ≥0∞)) (by norm_num)

private lemma complex_norm_sub_sq_le (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

private lemma exp_I_mul_re (t : ℝ) : (Complex.exp (Complex.I * t)).re = Real.cos t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_im (t : ℝ) : (Complex.exp (Complex.I * t)).im = Real.sin t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

/-! ### 4. Direct `ℓ²` quadratic-form bounds and exact Rayleigh-quotient attainment -/

/-- Triangle `ℓ²` difference bound `∑ |z_i - z_j|² ≤ 3 ∑ |z_i|²`. -/
theorem triangle_norm_sub_sq_le (z₀ z₁ z₂ : ℂ) :
    ‖z₀ - z₁‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖z₂ - z₀‖ ^ 2 ≤
      3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (z₀.re + z₁.re + z₂.re), sq_nonneg (z₀.im + z₁.im + z₂.im)]

private lemma tetrahedron_norm_sub_sq_le (z₀ z₁ z₂ z₃ : ℂ) :
    ‖z₀ - z₁‖ ^ 2 + ‖z₀ - z₂‖ ^ 2 + ‖z₀ - z₃‖ ^ 2 +
      ‖z₁ - z₂‖ ^ 2 + ‖z₁ - z₃‖ ^ 2 + ‖z₂ - z₃‖ ^ 2 ≤
      4 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (z₀.re + z₁.re + z₂.re + z₃.re),
    sq_nonneg (z₀.im + z₁.im + z₂.im + z₃.im)]

/-- Shift summability for `ℓ²(A, ℂ)` vectors. -/
theorem summable_shift_norm_sq {A : Type*} [AddCommGroup A]
    (u : lp (fun _ : A ↦ ℂ) 2) (d : A) :
    Summable (fun x : A ↦ ‖u (x + d)‖ ^ 2) :=
  (Equiv.addRight d).summable_iff.mpr (lp_two_summable_norm_sq u)

/-- Shift invariance of `∑' x, ‖u (x + d)‖²` on `ℓ²(A, ℂ)`. -/
theorem tsum_shift_norm_sq {A : Type*} [AddCommGroup A]
    (u : lp (fun _ : A ↦ ℂ) 2) (d : A) :
    (∑' x : A, ‖u (x + d)‖ ^ 2) = ‖u‖ ^ 2 := by
  calc
    (∑' x : A, ‖u (x + d)‖ ^ 2) = ∑' x : A, ‖u x‖ ^ 2 :=
      (Equiv.addRight d).tsum_eq (fun x : A ↦ ‖u x‖ ^ 2)
    _ = ‖u‖ ^ 2 := (lp_two_norm_sq_eq_tsum u).symm

/-- Summability of `‖u (x + d₁) - u (x + d₂)‖²` on `ℓ²(A, ℂ)`. -/
theorem summable_two_shifts_diff_sq {A : Type*} [AddCommGroup A]
    (u : lp (fun _ : A ↦ ℂ) 2) (d₁ d₂ : A) :
    Summable (fun x : A ↦ ‖u (x + d₁) - u (x + d₂)‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ complex_norm_sub_sq_le _ _)
    (((summable_shift_norm_sq u d₁).mul_left 2).add ((summable_shift_norm_sq u d₂).mul_left 2))

private lemma summable_diff_shift_sq {A : Type*} [AddCommGroup A]
    (u : lp (fun _ : A ↦ ℂ) 2) (d : A) :
    Summable (fun x : A ↦ ‖u x - u (x + d)‖ ^ 2) := by
  simpa using summable_two_shifts_diff_sq u 0 d

private lemma tsum_diff_neg_shift_sq {A : Type*} [AddCommGroup A]
    (u : lp (fun _ : A ↦ ℂ) 2) (d : A) :
    (∑' x : A, ‖u x - u (x + -d)‖ ^ 2) = ∑' x : A, ‖u x - u (x + d)‖ ^ 2 := by
  rw [← (Equiv.addRight d).tsum_eq (fun x ↦ ‖u x - u (x + -d)‖ ^ 2)]
  exact tsum_congr fun x ↦ by simp [norm_sub_rev]

private lemma tsum_diff_two_shifts_sq {A : Type*} [AddCommGroup A]
    (u : lp (fun _ : A ↦ ℂ) 2) (d₁ d₂ : A) :
    (∑' x : A, ‖u (x + d₁) - u (x + d₂)‖ ^ 2) = ∑' x : A, ‖u x - u (x + (d₂ - d₁))‖ ^ 2 := by
  rw [← (Equiv.subRight d₁).tsum_eq (fun x ↦ ‖u (x + d₁) - u (x + d₂)‖ ^ 2)]
  refine tsum_congr fun x ↦ ?_
  have h1 : x - d₁ + d₁ = x := sub_add_cancel x d₁
  have h2 : x - d₁ + d₂ = x + (d₂ - d₁) := by abel
  simp [h1, h2]

/-- Følner truncation Rayleigh lower bound for periodic plane waves on amenable `d`-regular
graphs. -/
theorem exists_lp_rayleigh_gt_of_amenable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hreg : IsRegularOfDeg G d) (hamen : IsGraphAmenable G) {C : ℝ} (hC : 0 < C)
    (f : V → ℂ) (hf_norm : ∀ x : V, ‖f x‖ = 1)
    (hf_loc : ∀ x : V, (∑' y : G.neighborSet x, ‖f x - f y‖ ^ 2) / 2 = C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : lp (fun _ : V ↦ ℂ) 2, u ≠ 0 ∧ (Function.support ⇑u).Finite ∧
      (C - ε) * ‖u‖ ^ 2 < graphDirichletEnergy G u := by
  classical
  rcases hamen.exists_finset_lt (div_pos hε hC) with ⟨Ω, hΩ_ne, hbdry⟩
  let u₀ : V → ℂ := fun x ↦ if x ∈ Ω then f x else 0
  have hu₀_supp : (Function.support u₀).Finite :=
    Ω.finite_toSet.subset fun x hx ↦ by
      by_contra hxΩ
      exact hx (ite_eq_right_iff.mpr fun h ↦ (hxΩ h).elim)
  let u : lp (fun _ : V ↦ ℂ) 2 := ⟨u₀, (memℓp_zero hu₀_supp).of_exponent_ge zero_le_two⟩
  have hu_ne : u ≠ 0 := by
    rcases hΩ_ne with ⟨x₀, hx₀⟩; intro h0
    have hx : u x₀ = 0 := by rw [h0]; rfl
    have hnorm : ‖u x₀‖ = 1 := by change ‖u₀ x₀‖ = 1; simp [u₀, hx₀, hf_norm x₀]
    rw [hx, norm_zero] at hnorm; norm_num at hnorm
  have hu_norm : ‖u‖ ^ 2 = (Ω.card : ℝ) := by
    rw [lp_two_norm_sq_eq_tsum, tsum_eq_sum (s := Ω)]
    · have hones : ∀ x ∈ Ω, ‖u x‖ ^ 2 = (1 : ℝ) := fun x hx ↦ by
        change ‖u₀ x‖ ^ 2 = 1; simp [u₀, hx, hf_norm x]
      rw [sum_congr rfl hones, sum_const, nsmul_eq_mul, mul_one]
    · intro x hx
      change ‖u₀ x‖ ^ 2 = 0; simp [u₀, hx]
  let I : Finset V := Ω \ innerVertexBoundaryFinset G Ω
  have hsub : innerVertexBoundaryFinset G Ω ⊆ Ω := fun _ hx ↦
    (mem_innerVertexBoundaryFinset.mp hx).1
  have hcard_I : (I.card : ℝ) = (Ω.card : ℝ) - ((innerVertexBoundaryFinset G Ω).card : ℝ) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hI_val : ∀ x ∈ I, (∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2 = C := by
    intro x hx
    rw [mem_sdiff, mem_innerVertexBoundaryFinset, not_and] at hx
    rcases hx with ⟨hxΩ, hno_out⟩; push Not at hno_out
    have hcongr : (fun y : G.neighborSet x ↦ ‖u x - u y‖ ^ 2) =
        fun y : G.neighborSet x ↦ ‖f x - f y‖ ^ 2 := by
      ext ⟨y, hxy⟩
      have hyΩ : y ∈ Ω := by by_contra hy_out; exact hno_out hxΩ y hy_out hxy
      change ‖u₀ x - u₀ y‖ ^ 2 = _; simp [u₀, hxΩ, hyΩ]
    rw [hcongr, hf_loc x]
  have hlow : C * (I.card : ℝ) ≤ graphDirichletEnergy G u := by
    calc
      C * (I.card : ℝ) = ∑ _x ∈ I, C := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ x ∈ I, (∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2 := (sum_congr rfl hI_val).symm
      _ ≤ graphDirichletEnergy G u := (hreg.summable_dirichletEnergy u).sum_le_tsum I
            fun _ _ ↦ div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two
  have hmul : C * ((innerVertexBoundaryFinset G Ω).card : ℝ) < ε * (Ω.card : ℝ) :=
    (mul_lt_mul_of_pos_left hbdry hC).trans_eq (by field_simp [hC.ne'])
  refine ⟨u, hu_ne, hu₀_supp, ?_⟩
  rw [hu_norm]; rw [hcard_I] at hlow; linarith

/-- Direct `ℓ²` upper bound on `triangularLatticeGraph`: the unweighted vertex Dirichlet energy
is at most `9 * ‖u‖²` for every `u ∈ ℓ²(ℤ × ℤ, ℂ)`. -/
theorem triangularLatticeGraph_dirichletEnergy_le (u : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    graphDirichletEnergy triangularLatticeGraph u ≤ 9 * ‖u‖ ^ 2 := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
  have hpt : ∀ p : ℤ × ℤ,
      (∑' q : triangularLatticeGraph.neighborSet p, ‖u p - u q‖ ^ 2) / 2 =
        (∑ d ∈ S, ‖u p - u (p + d)‖ ^ 2) / 2 := by
    intro p
    have hnb : ∀ q, q ∈ S.map ⟨fun d ↦ p + d, add_right_injective p⟩ ↔
        triangularLatticeGraph.Adj p q := by
      intro q; simp only [mem_map, Function.Embedding.coeFn_mk, triangularLatticeGraph_adj]
      exact ⟨fun ⟨d, hd, hq⟩ ↦ hq ▸ by simpa [S] using hd,
        fun hq ↦ ⟨(q.1 - p.1, q.2 - p.2), hq, Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)⟩⟩
    have hsum := tsum_neighborSet_eq_sum hnb fun q ↦ ‖u p - u q‖ ^ 2
    rw [hsum, sum_map]; rfl
  rw [graphDirichletEnergy_def, tsum_congr hpt, tsum_div_const,
    Summable.tsum_finsetSum fun d _ ↦ summable_diff_shift_sq u d]
  have hS_expand : (∑ d ∈ S, ∑' p, ‖u p - u (p + d)‖ ^ 2) =
      (∑' p, ‖u p - u (p + (1, 0))‖ ^ 2) + (∑' p, ‖u p - u (p + -(1, 0))‖ ^ 2) +
      (∑' p, ‖u p - u (p + (0, 1))‖ ^ 2) + (∑' p, ‖u p - u (p + -(0, 1))‖ ^ 2) +
      (∑' p, ‖u p - u (p + (1, 1))‖ ^ 2) + (∑' p, ‖u p - u (p + -(1, 1))‖ ^ 2) := by
    have h1 : (1, 0) ∉ ({(-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h2 : (-1, 0) ∉ ({(0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h3 : (0, 1) ∉ ({(0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h4 : (0, -1) ∉ ({(1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h5 : ((1, 1) : ℤ × ℤ) ≠ (-1, -1) := by decide
    simp only [S, sum_insert h1, sum_insert h2, sum_insert h3, sum_insert h4, sum_pair h5]
    have hm1 : ((-1, 0) : ℤ × ℤ) = -(1, 0) := rfl
    have hm2 : ((0, -1) : ℤ × ℤ) = -(0, 1) := rfl
    have hm3 : ((-1, -1) : ℤ × ℤ) = -(1, 1) := rfl
    rw [hm1, hm2, hm3]; ring
  rw [hS_expand, tsum_diff_neg_shift_sq u (1, 0), tsum_diff_neg_shift_sq u (0, 1),
    tsum_diff_neg_shift_sq u (1, 1),
    show (∑' p, ‖u p - u (p + (0, 1))‖ ^ 2) = ∑' p, ‖u (p + (1, 0)) - u (p + (1, 1))‖ ^ 2 from
      (tsum_diff_two_shifts_sq u (1, 0) (1, 1)).symm]
  have hs_10 := summable_diff_shift_sq u (1, 0)
  have hs_mid := summable_two_shifts_diff_sq u (1, 0) (1, 1)
  have hs_rev : Summable (fun p : ℤ × ℤ ↦ ‖u (p + (1, 1)) - u p‖ ^ 2) := by
    simpa only [norm_sub_rev] using summable_diff_shift_sq u (1, 1)
  have hrev : (∑' p, ‖u p - u (p + (1, 1))‖ ^ 2) = ∑' p, ‖u (p + (1, 1)) - u p‖ ^ 2 :=
    tsum_congr fun _ ↦ by rw [norm_sub_rev]
  have hcomb : ((∑' p, ‖u p - u (p + (1, 0))‖ ^ 2 + ∑' p, ‖u p - u (p + (1, 0))‖ ^ 2 +
      ∑' p, ‖u (p + (1, 0)) - u (p + (1, 1))‖ ^ 2 +
      ∑' p, ‖u (p + (1, 0)) - u (p + (1, 1))‖ ^ 2 +
      ∑' p, ‖u p - u (p + (1, 1))‖ ^ 2 + ∑' p, ‖u p - u (p + (1, 1))‖ ^ 2) / 2) =
      ∑' p, (‖u p - u (p + (1, 0))‖ ^ 2 + ‖u (p + (1, 0)) - u (p + (1, 1))‖ ^ 2 +
        ‖u (p + (1, 1)) - u p‖ ^ 2) := by
    rw [hrev, Summable.tsum_add (hs_10.add hs_mid) hs_rev, Summable.tsum_add hs_10 hs_mid]; ring
  rw [hcomb]
  have hs_rhs := (((lp_two_summable_norm_sq u).add (summable_shift_norm_sq u (1, 0))).add
    (summable_shift_norm_sq u (1, 1))).mul_left 3
  calc
    (∑' p, (‖u p - u (p + (1, 0))‖ ^ 2 + ‖u (p + (1, 0)) - u (p + (1, 1))‖ ^ 2 +
        ‖u (p + (1, 1)) - u p‖ ^ 2))
        ≤ ∑' p, 3 * (‖u p‖ ^ 2 + ‖u (p + (1, 0))‖ ^ 2 + ‖u (p + (1, 1))‖ ^ 2) :=
          ((hs_10.add hs_mid).add hs_rev).tsum_le_tsum
            (fun _ ↦ triangle_norm_sub_sq_le _ _ _) hs_rhs
    _ = 3 * (∑' p, ‖u p‖ ^ 2 + ∑' p, ‖u (p + (1, 0))‖ ^ 2 + ∑' p, ‖u (p + (1, 1))‖ ^ 2) := by
          rw [tsum_mul_left,
            Summable.tsum_add ((lp_two_summable_norm_sq u).add (summable_shift_norm_sq u (1, 0)))
              (summable_shift_norm_sq u (1, 1)),
            Summable.tsum_add (lp_two_summable_norm_sq u) (summable_shift_norm_sq u (1, 0))]
    _ = 9 * ‖u‖ ^ 2 := by
          rw [← lp_two_norm_sq_eq_tsum, tsum_shift_norm_sq, tsum_shift_norm_sq]; ring

private lemma norm_one_sub_exp_I_mul_sq (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, exp_I_mul_re,
    Complex.sub_im, Complex.one_im, exp_I_mul_im]
  linarith [Real.cos_sq_add_sin_sq t]

/-- Rayleigh-quotient attainment on `triangularLatticeGraph`: for every `ε > 0`, there is a
nonzero finitely supported `u ∈ ℓ²(ℤ × ℤ, ℂ)` with Dirichlet energy `> (9 - ε) * ‖u‖²`. -/
theorem triangularLatticeGraph_dirichletEnergy_rayleigh_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ u : lp (fun _ : ℤ × ℤ ↦ ℂ) 2, u ≠ 0 ∧ (Function.support ⇑u).Finite ∧
      (9 - ε) * ‖u‖ ^ 2 < graphDirichletEnergy triangularLatticeGraph u := by
  let α : ℝ := 2 * Real.pi / 3
  let f : ℤ × ℤ → ℂ := fun p ↦ Complex.exp (Complex.I * ((α * ((p.1 + p.2 : ℤ) : ℝ)) : ℝ))
  have hf_norm : ∀ p : ℤ × ℤ, ‖f p‖ = 1 := fun p ↦ by
    dsimp [f]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hcos1 : Real.cos α = -1 / 2 := by
    rw [show α = Real.pi - Real.pi / 3 by dsimp [α]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hcos2 : Real.cos (2 * α) = -1 / 2 := by
    rw [show 2 * α = Real.pi / 3 + Real.pi by dsimp [α]; ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hdiff : ∀ (p d : ℤ × ℤ),
      ‖f p - f (p + d)‖ ^ 2 = 2 - 2 * Real.cos (α * ((d.1 + d.2 : ℤ) : ℝ)) := by
    intro p d
    have hexp : f (p + d) = f p * Complex.exp (Complex.I * ((α * ((d.1 + d.2 : ℤ) : ℝ)) : ℝ)) := by
      dsimp [f]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show f p - f (p + d) =
      f p * ((1 : ℂ) - Complex.exp (Complex.I * ((α * ((d.1 + d.2 : ℤ) : ℝ)) : ℝ))) by
        rw [hexp]; ring,
      norm_mul, hf_norm p, one_mul, norm_one_sub_exp_I_mul_sq]
  have hf_loc : ∀ p : ℤ × ℤ,
      (∑' q : triangularLatticeGraph.neighborSet p, ‖f p - f q‖ ^ 2) / 2 = 9 := by
    intro p
    let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
    have hnb : ∀ q, q ∈ S.map ⟨fun d ↦ p + d, add_right_injective p⟩ ↔
        triangularLatticeGraph.Adj p q := by
      intro q; simp only [mem_map, Function.Embedding.coeFn_mk, triangularLatticeGraph_adj]
      exact ⟨fun ⟨d, hd, hq⟩ ↦ hq ▸ by simpa [S] using hd,
        fun hq ↦ ⟨(q.1 - p.1, q.2 - p.2), hq, Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)⟩⟩
    have hsum := tsum_neighborSet_eq_sum hnb fun q ↦ ‖f p - f q‖ ^ 2
    rw [hsum, sum_map]
    have h1 : (1, 0) ∉ ({(-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h2 : (-1, 0) ∉ ({(0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h3 : (0, 1) ∉ ({(0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h4 : (0, -1) ∉ ({(1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by decide
    have h5 : ((1, 1) : ℤ × ℤ) ≠ (-1, -1) := by decide
    simp only [S, Function.Embedding.coeFn_mk, sum_insert h1, sum_insert h2, sum_insert h3,
      sum_insert h4, sum_pair h5, hdiff]
    norm_num
    have hc_neg1 : Real.cos (-α) = -1 / 2 := by rw [Real.cos_neg, hcos1]
    have hc_neg2 : Real.cos (α * -2) = -1 / 2 := by
      rw [show α * -2 = -(2 * α) by ring, Real.cos_neg, hcos2]
    have hc_pos2 : Real.cos (α * 2) = -1 / 2 := by rw [show α * 2 = 2 * α by ring, hcos2]
    linarith
  exact exists_lp_rayleigh_gt_of_amenable isRegularOfDeg_triangularLatticeGraph
    isGraphAmenable_triangularLatticeGraph (by norm_num) f hf_norm hf_loc hε

private lemma sum_fccSub_eq {M : Type*} [AddCommMonoid M] (g : (Fin 3 → ℤ) → M) :
    (∑ p : { q : Fin 3 × Fin 3 // q.1 ≠ q.2 }, g (fccStep (Sum.inr p))) =
      ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then g (Pi.single i 1 - Pi.single j 1) else 0 := by
  have heq : (univ : Finset { q : Fin 3 × Fin 3 // q.1 ≠ q.2 }).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      (univ : Finset (Fin 3 × Fin 3)).filter fun q ↦ q.1 ≠ q.2 := by
    ext ⟨i, j⟩
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_filter]
    exact ⟨fun ⟨⟨⟨a, b⟩, hab⟩, hp⟩ ↦ by cases hp; exact hab, fun h ↦ ⟨⟨(i, j), h⟩, rfl⟩⟩
  calc
    (∑ p : { q : Fin 3 × Fin 3 // q.1 ≠ q.2 }, g (fccStep (Sum.inr p)))
        = ∑ q ∈ (univ : Finset { q : Fin 3 × Fin 3 // q.1 ≠ q.2 }).map
            ⟨Subtype.val, Subtype.val_injective⟩, g (Pi.single q.1 1 - Pi.single q.2 1) := by
          rw [sum_map]; rfl
    _ = ∑ q ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun q ↦ q.1 ≠ q.2),
          g (Pi.single q.1 1 - Pi.single q.2 1) := by rw [heq]
    _ = ∑ q : Fin 3 × Fin 3, if q.1 ≠ q.2 then g (Pi.single q.1 1 - Pi.single q.2 1) else 0 :=
          sum_filter _ _
    _ = ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then g (Pi.single i 1 - Pi.single j 1) else 0 :=
          Fintype.sum_prod_type _

/-- Direct `ℓ²` upper bound on `fccLatticeGraph`: the unweighted vertex Dirichlet energy is at most
`16 * ‖u‖²` for every `u ∈ ℓ²(Fin 3 → ℤ, ℂ)`. -/
theorem fccLatticeGraph_dirichletEnergy_le (u : lp (fun _ : Fin 3 → ℤ ↦ ℂ) 2) :
    graphDirichletEnergy fccLatticeGraph u ≤ 16 * ‖u‖ ^ 2 := by
  let e₀ : Fin 3 → ℤ := Pi.single 0 1
  let e₁ : Fin 3 → ℤ := Pi.single 1 1
  let e₂ : Fin 3 → ℤ := Pi.single 2 1
  have hpt : ∀ x : Fin 3 → ℤ,
      (∑' y : fccLatticeGraph.neighborSet x, ‖u x - u y‖ ^ 2) / 2 =
        (∑ idx : FccIdx, ‖u x - u (x + fccStep idx)‖ ^ 2) / 2 := by
    intro x
    have hsum := tsum_neighborSet_eq_sum (mem_fccNeighbors x) fun y ↦ ‖u x - u y‖ ^ 2
    rw [hsum, sum_fccNeighbors]
  rw [graphDirichletEnergy_def, tsum_congr hpt, tsum_div_const,
    Summable.tsum_finsetSum fun idx _ ↦ summable_diff_shift_sq u (fccStep idx)]
  have hFcc_expand : (∑ idx : FccIdx, ∑' x, ‖u x - u (x + fccStep idx)‖ ^ 2) =
      (∑' x, ‖u x - u (x + e₀)‖ ^ 2) + (∑' x, ‖u x - u (x + -e₀)‖ ^ 2) +
      (∑' x, ‖u x - u (x + e₁)‖ ^ 2) + (∑' x, ‖u x - u (x + -e₁)‖ ^ 2) +
      (∑' x, ‖u x - u (x + e₂)‖ ^ 2) + (∑' x, ‖u x - u (x + -e₂)‖ ^ 2) +
      (∑' x, ‖u x - u (x + (e₁ - e₀))‖ ^ 2) + (∑' x, ‖u x - u (x + -(e₁ - e₀))‖ ^ 2) +
      (∑' x, ‖u x - u (x + (e₂ - e₀))‖ ^ 2) + (∑' x, ‖u x - u (x + -(e₂ - e₀))‖ ^ 2) +
      (∑' x, ‖u x - u (x + (e₂ - e₁))‖ ^ 2) + (∑' x, ‖u x - u (x + -(e₂ - e₁))‖ ^ 2) := by
    let G : (Fin 3 → ℤ) → ℝ := fun d ↦ ∑' x, ‖u x - u (x + d)‖ ^ 2
    change (∑ idx : FccIdx, G (fccStep idx)) =
      G e₀ + G (-e₀) + G e₁ + G (-e₁) + G e₂ + G (-e₂) +
      G (e₁ - e₀) + G (-(e₁ - e₀)) + G (e₂ - e₀) + G (-(e₂ - e₀)) +
      G (e₂ - e₁) + G (-(e₂ - e₁))
    rw [Fintype.sum_sum_type, sum_fccSub_eq G]
    have hn0 : fccStep (Sum.inl (0, false)) = -e₀ := by
      ext k; by_cases hk : k = 0 <;> simp [e₀, hk]
    have hn1 : fccStep (Sum.inl (1, false)) = -e₁ := by
      ext k; by_cases hk : k = 1 <;> simp [e₁, hk]
    have hn2 : fccStep (Sum.inl (2, false)) = -e₂ := by
      ext k; by_cases hk : k = 2 <;> simp [e₂, hk]
    have hp0 : fccStep (Sum.inl (0, true)) = e₀ := rfl
    have hp1 : fccStep (Sum.inl (1, true)) = e₁ := rfl
    have hp2 : fccStep (Sum.inl (2, true)) = e₂ := rfl
    have h01 : Pi.single (0 : Fin 3) (1 : ℤ) - Pi.single 1 1 = -(e₁ - e₀) := (neg_sub e₁ e₀).symm
    have h02 : Pi.single (0 : Fin 3) (1 : ℤ) - Pi.single 2 1 = -(e₂ - e₀) := (neg_sub e₂ e₀).symm
    have h12 : Pi.single (1 : Fin 3) (1 : ℤ) - Pi.single 2 1 = -(e₂ - e₁) := (neg_sub e₂ e₁).symm
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, ne_eq, Fin.reduceEq,
      not_true_eq_false, ↓reduceIte, not_false_eq_true, hp0, hp1, hp2, hn0, hn1, hn2, h01, h02, h12]
    change G e₀ + G (-e₀) + (G e₁ + G (-e₁)) + (G e₂ + G (-e₂)) +
      (0 + G (-(e₁ - e₀)) + G (-(e₂ - e₀)) + (G (e₁ - e₀) + 0 + G (-(e₂ - e₁))) +
        (G (e₂ - e₀) + G (e₂ - e₁) + 0)) = _
    ring
  rw [hFcc_expand, tsum_diff_neg_shift_sq u e₀, tsum_diff_neg_shift_sq u e₁,
    tsum_diff_neg_shift_sq u e₂, tsum_diff_neg_shift_sq u (e₁ - e₀),
    tsum_diff_neg_shift_sq u (e₂ - e₀), tsum_diff_neg_shift_sq u (e₂ - e₁),
    ← tsum_diff_two_shifts_sq u e₀ e₁, ← tsum_diff_two_shifts_sq u e₀ e₂,
    ← tsum_diff_two_shifts_sq u e₁ e₂]
  have hs0 := summable_diff_shift_sq u e₀
  have hs1 := summable_diff_shift_sq u e₁
  have hs2 := summable_diff_shift_sq u e₂
  have hs01 := summable_two_shifts_diff_sq u e₀ e₁
  have hs02 := summable_two_shifts_diff_sq u e₀ e₂
  have hs12 := summable_two_shifts_diff_sq u e₁ e₂
  let tetLhs : (Fin 3 → ℤ) → ℝ := fun x ↦
    ‖u x - u (x + e₀)‖ ^ 2 + ‖u x - u (x + e₁)‖ ^ 2 + ‖u x - u (x + e₂)‖ ^ 2 +
      ‖u (x + e₀) - u (x + e₁)‖ ^ 2 + ‖u (x + e₀) - u (x + e₂)‖ ^ 2 +
      ‖u (x + e₁) - u (x + e₂)‖ ^ 2
  have hs_lhs : Summable tetLhs := (((((hs0.add hs1).add hs2).add hs01).add hs02).add hs12)
  have hcomb : (((∑' x, ‖u x - u (x + e₀)‖ ^ 2) + (∑' x, ‖u x - u (x + e₀)‖ ^ 2) +
      (∑' x, ‖u x - u (x + e₁)‖ ^ 2) + (∑' x, ‖u x - u (x + e₁)‖ ^ 2) +
      (∑' x, ‖u x - u (x + e₂)‖ ^ 2) + (∑' x, ‖u x - u (x + e₂)‖ ^ 2) +
      (∑' x, ‖u (x + e₀) - u (x + e₁)‖ ^ 2) + (∑' x, ‖u (x + e₀) - u (x + e₁)‖ ^ 2) +
      (∑' x, ‖u (x + e₀) - u (x + e₂)‖ ^ 2) + (∑' x, ‖u (x + e₀) - u (x + e₂)‖ ^ 2) +
      (∑' x, ‖u (x + e₁) - u (x + e₂)‖ ^ 2) + (∑' x, ‖u (x + e₁) - u (x + e₂)‖ ^ 2)) / 2) =
      ∑' x, tetLhs x := by
    dsimp [tetLhs]
    rw [Summable.tsum_add ((((hs0.add hs1).add hs2).add hs01).add hs02) hs12,
      Summable.tsum_add (((hs0.add hs1).add hs2).add hs01) hs02,
      Summable.tsum_add ((hs0.add hs1).add hs2) hs01,
      Summable.tsum_add (hs0.add hs1) hs2, Summable.tsum_add hs0 hs1]
    ring
  rw [hcomb]
  have hs_rhs := ((((lp_two_summable_norm_sq u).add (summable_shift_norm_sq u e₀)).add
    (summable_shift_norm_sq u e₁)).add (summable_shift_norm_sq u e₂)).mul_left 4
  calc
    (∑' x, tetLhs x)
        ≤ ∑' x, 4 * (‖u x‖ ^ 2 + ‖u (x + e₀)‖ ^ 2 + ‖u (x + e₁)‖ ^ 2 + ‖u (x + e₂)‖ ^ 2) :=
          hs_lhs.tsum_le_tsum (fun _ ↦ tetrahedron_norm_sub_sq_le _ _ _ _) hs_rhs
    _ = 4 * (∑' x, ‖u x‖ ^ 2 + ∑' x, ‖u (x + e₀)‖ ^ 2 +
          ∑' x, ‖u (x + e₁)‖ ^ 2 + ∑' x, ‖u (x + e₂)‖ ^ 2) := by
          rw [tsum_mul_left,
            Summable.tsum_add (((lp_two_summable_norm_sq u).add (summable_shift_norm_sq u e₀)).add
              (summable_shift_norm_sq u e₁)) (summable_shift_norm_sq u e₂),
            Summable.tsum_add ((lp_two_summable_norm_sq u).add (summable_shift_norm_sq u e₀))
              (summable_shift_norm_sq u e₁),
            Summable.tsum_add (lp_two_summable_norm_sq u) (summable_shift_norm_sq u e₀)]
    _ = 16 * ‖u‖ ^ 2 := by
          rw [← lp_two_norm_sq_eq_tsum, tsum_shift_norm_sq, tsum_shift_norm_sq, tsum_shift_norm_sq]
          ring

/-- Rayleigh-quotient attainment on `fccLatticeGraph`: for every `ε > 0`, there is a nonzero
finitely supported `u ∈ ℓ²(Fin 3 → ℤ, ℂ)` with Dirichlet energy `> (16 - ε) * ‖u‖²`. -/
theorem fccLatticeGraph_dirichletEnergy_rayleigh_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ u : lp (fun _ : Fin 3 → ℤ ↦ ℂ) 2, u ≠ 0 ∧ (Function.support ⇑u).Finite ∧
      (16 - ε) * ‖u‖ ^ 2 < graphDirichletEnergy fccLatticeGraph u := by
  let par : (Fin 3 → ℤ) → ℂ := fun x ↦ if (x 0 + x 1) % 2 = 0 then 1 else -1
  have hpar_norm : ∀ x, ‖par x‖ = 1 := fun x ↦ by dsimp [par]; split_ifs <;> simp
  have hpar_mul : ∀ x d : Fin 3 → ℤ,
      ‖par x - par (x + d)‖ ^ 2 = if (d 0 + d 1) % 2 = 0 then 0 else 4 := by
    intro x d; dsimp [par]
    by_cases hx : (x 0 + x 1) % 2 = 0 <;> by_cases hd : (d 0 + d 1) % 2 = 0
    · have hxd : (x 0 + d 0 + (x 1 + d 1)) % 2 = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_left_iff.mpr fun h ↦ (h hxd).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
      simp
    · have hxd : (x 0 + d 0 + (x 1 + d 1)) % 2 ≠ 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_right_iff.mpr fun h ↦ (hxd h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      norm_num
    · have hxd : (x 0 + d 0 + (x 1 + d 1)) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, ite_eq_right_iff.mpr fun h ↦ (hxd h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
      simp
    · have hxd : (x 0 + d 0 + (x 1 + d 1)) % 2 = 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, ite_eq_left_iff.mpr fun h ↦ (h hxd).elim,
        ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      norm_num
  have hf_loc : ∀ x : Fin 3 → ℤ,
      (∑' y : fccLatticeGraph.neighborSet x, ‖par x - par y‖ ^ 2) / 2 = 16 := by
    intro x
    have hsum := tsum_neighborSet_eq_sum (mem_fccNeighbors x) fun y ↦ ‖par x - par y‖ ^ 2
    rw [hsum, sum_fccNeighbors]
    have hstep_sum : (∑ idx : FccIdx, ‖par x - par (x + fccStep idx)‖ ^ 2) =
        ∑ idx : FccIdx, if (fccStep idx 0 + fccStep idx 1) % 2 = 0 then (0 : ℝ) else 4 :=
      sum_congr rfl fun idx _ ↦ hpar_mul x (fccStep idx)
    change (∑ idx : FccIdx, ‖par x - par (x + fccStep idx)‖ ^ 2) / 2 = 16
    rw [hstep_sum, Fintype.sum_sum_type,
      sum_fccSub_eq (fun d ↦ if (d 0 + d 1) % 2 = 0 then (0 : ℝ) else 4)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, fccStep_inl]
    norm_num
  exact exists_lp_rayleigh_gt_of_amenable isRegularOfDeg_fccLatticeGraph
    isGraphAmenable_fccLatticeGraph (by norm_num) par hpar_norm hf_loc hε


end Papers.arxiv_2510_15546

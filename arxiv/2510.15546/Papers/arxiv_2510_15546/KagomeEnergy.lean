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

public import Papers.arxiv_2510_15546.LatticeRayleigh

/-!
# Direct `ℓ²` Quadratic-Form Bound and Hexagon Eigenfunction on the Kagome Lattice

Formalizes the direct `ℓ²` Dirichlet quadratic-form upper bound `≤ 6 * ‖u‖²` and the compactly
supported alternating hexagon eigenfunction `kagomeHexagonEigenfn` attaining equality `= 6 * ‖u‖²`
on `kagomeLatticeGraph` (Section 7, `app:bloch`, `tab:lattices-combined`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `kagomeLatticeGraph_dirichletEnergy_le`: `graphDirichletEnergy kagomeLatticeGraph u ≤ 6 * ‖u‖²`.
* `kagomeHexagonSupport`, `kagomeHexagonRaw`, `kagomeHexagonEigenfn`,
  `kagomeHexagonEigenfn_ne_zero_and_finite_support`, `kagomeLatticeGraph_dirichletEnergy_hexagon`:
  compactly supported hexagon eigenfunction attaining exact Rayleigh quotient `6`.

## Source correspondence

* Subsection `app:bloch` and Table `tab:lattices-combined` (`0712_v26.tex`, lines 1459, 1588):
  exact Kagome spectral bound `6` via upward/downward triangle decomposition and flat-band
  hexagon eigenfunction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open Finset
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

/-- Direct `ℓ²` upper bound on `kagomeLatticeGraph`: the unweighted vertex Dirichlet energy is at
most `6 * ‖u‖²` for every `u ∈ ℓ²((ℤ × ℤ) × Fin 3, ℂ)`. -/
theorem kagomeLatticeGraph_dirichletEnergy_le (u : lp (fun _ : (ℤ × ℤ) × Fin 3 ↦ ℂ) 2) :
    graphDirichletEnergy kagomeLatticeGraph u ≤ 6 * ‖u‖ ^ 2 := by
  have hs_cell : ∀ i : Fin 3, Summable (fun p : ℤ × ℤ ↦ ‖u (p, i)‖ ^ 2) := fun i ↦
    (lp_two_summable_norm_sq u).comp_injective fun _ _ h ↦ congrArg Prod.fst h
  have hnorm_split : (∑ i : Fin 3, ∑' p : ℤ × ℤ, ‖u (p, i)‖ ^ 2) = ‖u‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun i _ ↦ hs_cell i, lp_two_norm_sq_eq_tsum,
      (lp_two_summable_norm_sq u).tsum_prod]
    exact tsum_congr fun p ↦ (tsum_fintype (L := SummationFilter.unconditional _)
      fun i ↦ ‖u (p, i)‖ ^ 2).symm
  have hs_shift : ∀ (d : ℤ × ℤ) (i : Fin 3), Summable (fun p : ℤ × ℤ ↦ ‖u (p + d, i)‖ ^ 2) :=
    fun d i ↦ (Equiv.addRight d).summable_iff.mpr (hs_cell i)
  have ht_shift : ∀ (d : ℤ × ℤ) (i : Fin 3),
      (∑' p : ℤ × ℤ, ‖u (p + d, i)‖ ^ 2) = ∑' p : ℤ × ℤ, ‖u (p, i)‖ ^ 2 :=
    fun d i ↦ (Equiv.addRight d).tsum_eq fun p ↦ ‖u (p, i)‖ ^ 2
  let triUp : ℤ × ℤ → ℝ := fun p ↦
    ‖u (p, 0) - u (p, 1)‖ ^ 2 + ‖u (p, 1) - u (p, 2)‖ ^ 2 + ‖u (p, 2) - u (p, 0)‖ ^ 2
  let triDn : ℤ × ℤ → ℝ := fun p ↦
    ‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2 +
      ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2 +
      ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2
  have hs_pair : ∀ (d₁ d₂ : ℤ × ℤ) (i₁ i₂ : Fin 3),
      Summable (fun p : ℤ × ℤ ↦ ‖u (p + d₁, i₁) - u (p + d₂, i₂)‖ ^ 2) := fun d₁ d₂ i₁ i₂ ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ complex_norm_sub_sq_le _ _)
      (((hs_shift d₁ i₁).mul_left 2).add ((hs_shift d₂ i₂).mul_left 2))
  have hs_0_m10_01 : Summable (fun p : ℤ × ℤ ↦ ‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2) := by
    simpa using hs_pair 0 (-1, 0) 0 1
  have hs_0_0m1_02 : Summable (fun p : ℤ × ℤ ↦ ‖u (p, 0) - u (p + (0, -1), 2)‖ ^ 2) := by
    simpa using hs_pair 0 (0, -1) 0 2
  have hs_0_10_10 : Summable (fun p : ℤ × ℤ ↦ ‖u (p, 1) - u (p + (1, 0), 0)‖ ^ 2) := by
    simpa using hs_pair 0 (1, 0) 1 0
  have hs_0_1m1_12 : Summable (fun p : ℤ × ℤ ↦ ‖u (p, 1) - u (p + (1, -1), 2)‖ ^ 2) := by
    simpa using hs_pair 0 (1, -1) 1 2
  have hs_0_01_20 : Summable (fun p : ℤ × ℤ ↦ ‖u (p, 2) - u (p + (0, 1), 0)‖ ^ 2) := by
    simpa using hs_pair 0 (0, 1) 2 0
  have hs_0_m11_21 : Summable (fun p : ℤ × ℤ ↦ ‖u (p, 2) - u (p + (-1, 1), 1)‖ ^ 2) := by
    simpa using hs_pair 0 (-1, 1) 2 1
  have hs_m10_0m1_12 : Summable (fun p : ℤ × ℤ ↦
      ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2) := hs_pair (-1, 0) (0, -1) 1 2
  have hs_0m1_0_20 : Summable (fun p : ℤ × ℤ ↦ ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2) := by
    simpa using hs_pair (0, -1) 0 2 0
  have hs_up : Summable triUp := by
    simpa [triUp] using ((hs_pair 0 0 0 1).add (hs_pair 0 0 1 2)).add (hs_pair 0 0 2 0)
  have hs_dn : Summable triDn := (hs_0_m10_01.add hs_m10_0m1_12).add hs_0m1_0_20
  have hloc : ∀ (p : ℤ × ℤ) (i : Fin 3),
      (∑' w : kagomeLatticeGraph.neighborSet (p, i), ‖u (p, i) - u w‖ ^ 2) / 2 =
        (∑ w ∈ kagomeNeighbors (p, i), ‖u (p, i) - u w‖ ^ 2) / 2 :=
    fun p i ↦ congrArg (· / 2)
      (tsum_neighborSet_eq_sum (fun _ ↦ Iff.rfl) fun w ↦ ‖u (p, i) - u w‖ ^ 2)
  have hf_sum := isRegularOfDeg_kagomeLatticeGraph.summable_dirichletEnergy u
  rw [graphDirichletEnergy_def, hf_sum.tsum_prod]
  have hcell_sum : ∀ p : ℤ × ℤ,
      (∑' i : Fin 3, (∑' w : kagomeLatticeGraph.neighborSet (p, i), ‖u (p, i) - u w‖ ^ 2) / 2) =
        (∑ i : Fin 3, ∑ w ∈ kagomeNeighbors (p, i), ‖u (p, i) - u w‖ ^ 2) / 2 := by
    intro p; rw [tsum_fintype, sum_div]; exact sum_congr rfl fun i _ ↦ hloc p i
  rw [tsum_congr hcell_sum, tsum_div_const]
  have hexpand_cell : ∀ p : ℤ × ℤ,
      (∑ i : Fin 3, ∑ w ∈ kagomeNeighbors (p, i), ‖u (p, i) - u w‖ ^ 2) =
        2 * triUp p +
        (‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2 + ‖u (p, 0) - u (p + (0, -1), 2)‖ ^ 2) +
        (‖u (p, 1) - u (p + (1, 0), 0)‖ ^ 2 + ‖u (p, 1) - u (p + (1, -1), 2)‖ ^ 2) +
        (‖u (p, 2) - u (p + (0, 1), 0)‖ ^ 2 + ‖u (p, 2) - u (p + (-1, 1), 1)‖ ^ 2) := by
    rintro ⟨a, b⟩
    rw [Fin.sum_univ_three, kagomeNeighbors_zero, kagomeNeighbors_one, kagomeNeighbors_two]
    dsimp only [triUp]
    have h0_1 : (((a, b), (1 : Fin 3)) : (ℤ × ℤ) × Fin 3) ∉
        ({((a, b), 2), ((a - 1, b), 1), ((a, b - 1), 2)} : Finset _) := by simp; omega
    have h0_2 : (((a, b), (2 : Fin 3)) : (ℤ × ℤ) × Fin 3) ∉
        ({((a - 1, b), 1), ((a, b - 1), 2)} : Finset _) := by simp; omega
    have h0_3 : (((a - 1, b), (1 : Fin 3)) : (ℤ × ℤ) × Fin 3) ≠ ((a, b - 1), 2) := by simp
    have h1_1 : (((a, b), (0 : Fin 3)) : (ℤ × ℤ) × Fin 3) ∉
        ({((a, b), 2), ((a + 1, b), 0), ((a + 1, b - 1), 2)} : Finset _) := by simp
    have h1_2 : (((a, b), (2 : Fin 3)) : (ℤ × ℤ) × Fin 3) ∉
        ({((a + 1, b), 0), ((a + 1, b - 1), 2)} : Finset _) := by simp
    have h1_3 : (((a + 1, b), (0 : Fin 3)) : (ℤ × ℤ) × Fin 3) ≠ ((a + 1, b - 1), 2) := by simp
    have h2_1 : (((a, b), (0 : Fin 3)) : (ℤ × ℤ) × Fin 3) ∉
        ({((a, b), 1), ((a, b + 1), 0), ((a - 1, b + 1), 1)} : Finset _) := by simp
    have h2_2 : (((a, b), (1 : Fin 3)) : (ℤ × ℤ) × Fin 3) ∉
        ({((a, b + 1), 0), ((a - 1, b + 1), 1)} : Finset _) := by simp
    have h2_3 : (((a, b + 1), (0 : Fin 3)) : (ℤ × ℤ) × Fin 3) ≠ ((a - 1, b + 1), 1) := by simp
    rw [sum_insert h0_1, sum_insert h0_2, sum_pair h0_3,
      sum_insert h1_1, sum_insert h1_2, sum_pair h1_3,
      sum_insert h2_1, sum_insert h2_2, sum_pair h2_3]
    have ha1 : ((a - 1, b) : ℤ × ℤ) = (a, b) + (-1, 0) := Prod.ext rfl (add_zero b).symm
    have hb1 : ((a, b - 1) : ℤ × ℤ) = (a, b) + (0, -1) := Prod.ext (add_zero a).symm rfl
    have ha2 : ((a + 1, b) : ℤ × ℤ) = (a, b) + (1, 0) := Prod.ext rfl (add_zero b).symm
    have hab1 : ((a + 1, b - 1) : ℤ × ℤ) = (a, b) + (1, -1) := rfl
    have hb2 : ((a, b + 1) : ℤ × ℤ) = (a, b) + (0, 1) := Prod.ext (add_zero a).symm rfl
    have hab2 : ((a - 1, b + 1) : ℤ × ℤ) = (a, b) + (-1, 1) := rfl
    rw [ha1, hb1, ha2, hab1, hb2, hab2,
      norm_sub_rev (u ((a, b), 1)) (u ((a, b), 0)),
      norm_sub_rev (u ((a, b), 2)) (u ((a, b), 1)),
      norm_sub_rev (u ((a, b), 0)) (u ((a, b), 2))]
    ring
  rw [tsum_congr hexpand_cell]
  have hsA : Summable (fun p : ℤ × ℤ ↦ 2 * triUp p) := hs_up.mul_left 2
  have hsB := hs_0_m10_01.add hs_0_0m1_02
  have hsC := hs_0_10_10.add hs_0_1m1_12
  have hsD := hs_0_01_20.add hs_0_m11_21
  rw [Summable.tsum_add ((hsA.add hsB).add hsC) hsD, Summable.tsum_add (hsA.add hsB) hsC,
    Summable.tsum_add hsA hsB, tsum_mul_left,
    Summable.tsum_add hs_0_m10_01 hs_0_0m1_02,
    Summable.tsum_add hs_0_10_10 hs_0_1m1_12,
    Summable.tsum_add hs_0_01_20 hs_0_m11_21]
  have ht1 : (∑' p : ℤ × ℤ, ‖u (p, 1) - u (p + (1, 0), 0)‖ ^ 2) =
      ∑' p : ℤ × ℤ, ‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2 := by
    rw [← (Equiv.addRight (-1, 0)).tsum_eq (fun p ↦ ‖u (p, 1) - u (p + (1, 0), 0)‖ ^ 2)]
    refine tsum_congr fun p ↦ ?_
    have hadd : p + (-1, 0) + (1, 0) = p := Prod.ext (by simp) (by simp)
    simp only [Equiv.coe_addRight, hadd, norm_sub_rev]
  have ht2 : (∑' p : ℤ × ℤ, ‖u (p, 1) - u (p + (1, -1), 2)‖ ^ 2) =
      ∑' p : ℤ × ℤ, ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2 := by
    rw [← (Equiv.addRight (-1, 0)).tsum_eq (fun p ↦ ‖u (p, 1) - u (p + (1, -1), 2)‖ ^ 2)]
    refine tsum_congr fun p ↦ ?_
    have hadd : p + (-1, 0) + (1, -1) = p + (0, -1) := Prod.ext (by simp) (by simp)
    simp only [Equiv.coe_addRight, hadd]
  have ht3 : (∑' p : ℤ × ℤ, ‖u (p, 2) - u (p + (0, 1), 0)‖ ^ 2) =
      ∑' p : ℤ × ℤ, ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2 := by
    rw [← (Equiv.addRight (0, -1)).tsum_eq (fun p ↦ ‖u (p, 2) - u (p + (0, 1), 0)‖ ^ 2)]
    refine tsum_congr fun p ↦ ?_
    have hadd : p + (0, -1) + (0, 1) = p := Prod.ext (by simp) (by simp)
    simp only [Equiv.coe_addRight, hadd]
  have ht4 : (∑' p : ℤ × ℤ, ‖u (p, 2) - u (p + (-1, 1), 1)‖ ^ 2) =
      ∑' p : ℤ × ℤ, ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2 := by
    rw [← (Equiv.addRight (0, -1)).tsum_eq (fun p ↦ ‖u (p, 2) - u (p + (-1, 1), 1)‖ ^ 2)]
    refine tsum_congr fun p ↦ ?_
    have hadd : p + (0, -1) + (-1, 1) = p + (-1, 0) := Prod.ext (by simp) (by simp)
    simp only [Equiv.coe_addRight, hadd, norm_sub_rev]
  have ht5 : (∑' p : ℤ × ℤ, ‖u (p, 0) - u (p + (0, -1), 2)‖ ^ 2) =
      ∑' p : ℤ × ℤ, ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2 :=
    tsum_congr fun _ ↦ by rw [norm_sub_rev]
  have hdn_split : (∑' p, triDn p) =
      (∑' p, ‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2) +
      (∑' p, ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2) +
      (∑' p, ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2) := by
    dsimp [triDn]
    rw [Summable.tsum_add (hs_0_m10_01.add hs_m10_0m1_12) hs_0m1_0_20,
      Summable.tsum_add hs_0_m10_01 hs_m10_0m1_12]
  rw [ht1, ht2, ht3, ht4, ht5]
  have hhalf : ((2 * ∑' p, triUp p +
      (∑' p, ‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2 + ∑' p, ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2) +
      (∑' p, ‖u (p, 0) - u (p + (-1, 0), 1)‖ ^ 2 +
        ∑' p, ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2) +
      (∑' p, ‖u (p + (0, -1), 2) - u (p, 0)‖ ^ 2 +
        ∑' p, ‖u (p + (-1, 0), 1) - u (p + (0, -1), 2)‖ ^ 2)) / 2) =
      (∑' p, triUp p) + (∑' p, triDn p) := by rw [hdn_split]; ring
  rw [hhalf]
  have hup_le : (∑' p, triUp p) ≤ 3 * ‖u‖ ^ 2 := by
    calc
      (∑' p, triUp p) ≤ ∑' p, 3 * (‖u (p, 0)‖ ^ 2 + ‖u (p, 1)‖ ^ 2 + ‖u (p, 2)‖ ^ 2) :=
        hs_up.tsum_le_tsum (fun _ ↦ triangle_norm_sub_sq_le _ _ _)
          ((((hs_cell 0).add (hs_cell 1)).add (hs_cell 2)).mul_left 3)
      _ = 3 * ∑ i : Fin 3, ∑' p, ‖u (p, i)‖ ^ 2 := by
        rw [tsum_mul_left, Fin.sum_univ_three,
          Summable.tsum_add ((hs_cell 0).add (hs_cell 1)) (hs_cell 2),
          Summable.tsum_add (hs_cell 0) (hs_cell 1)]
      _ = 3 * ‖u‖ ^ 2 := by rw [hnorm_split]
  have hdn_le : (∑' p, triDn p) ≤ 3 * ‖u‖ ^ 2 := by
    calc
      (∑' p, triDn p) ≤ ∑' p, 3 * (‖u (p, 0)‖ ^ 2 + ‖u (p + (-1, 0), 1)‖ ^ 2 +
          ‖u (p + (0, -1), 2)‖ ^ 2) :=
        hs_dn.tsum_le_tsum (fun _ ↦ triangle_norm_sub_sq_le _ _ _)
          ((((hs_cell 0).add (hs_shift (-1, 0) 1)).add (hs_shift (0, -1) 2)).mul_left 3)
      _ = 3 * (∑' p, ‖u (p, 0)‖ ^ 2 + ∑' p, ‖u (p + (-1, 0), 1)‖ ^ 2 +
          ∑' p, ‖u (p + (0, -1), 2)‖ ^ 2) := by
        rw [tsum_mul_left,
          Summable.tsum_add ((hs_cell 0).add (hs_shift (-1, 0) 1)) (hs_shift (0, -1) 2),
          Summable.tsum_add (hs_cell 0) (hs_shift (-1, 0) 1)]
      _ = 3 * ∑ i : Fin 3, ∑' p, ‖u (p, i)‖ ^ 2 := by
        rw [ht_shift (-1, 0) 1, ht_shift (0, -1) 2, Fin.sum_univ_three]
      _ = 3 * ‖u‖ ^ 2 := by rw [hnorm_split]
  linarith

/-- The `6`-vertex support of `kagomeHexagonEigenfn` around a single hexagon of the Kagome
lattice. -/
def kagomeHexagonSupport : Finset ((ℤ × ℤ) × Fin 3) :=
  {((0, 0), 1), ((1, 0), 0), ((1, 0), 2), ((0, 1), 1), ((0, 1), 0), ((0, 0), 2)}

/-- Underlying function of `kagomeHexagonEigenfn`, taking `+1, -1` alternately around
`kagomeHexagonSupport`. -/
def kagomeHexagonRaw (v : (ℤ × ℤ) × Fin 3) : ℂ :=
  if v = ((0, 0), 1) ∨ v = ((1, 0), 2) ∨ v = ((0, 1), 0) then 1
  else if v = ((1, 0), 0) ∨ v = ((0, 1), 1) ∨ v = ((0, 0), 2) then -1
  else 0

lemma kagomeHexagonRaw_support_subset :
    Function.support kagomeHexagonRaw ⊆ (kagomeHexagonSupport : Set ((ℤ × ℤ) × Fin 3)) := by
  intro v hv
  simp only [Function.mem_support, kagomeHexagonRaw] at hv
  by_cases h1 : v = ((0, 0), 1) ∨ v = ((1, 0), 2) ∨ v = ((0, 1), 0)
  · rcases h1 with rfl | rfl | rfl <;> simp [kagomeHexagonSupport]
  · by_cases h2 : v = ((1, 0), 0) ∨ v = ((0, 1), 1) ∨ v = ((0, 0), 2)
    · rcases h2 with rfl | rfl | rfl <;> simp [kagomeHexagonSupport]
    · simp [h1, h2] at hv

/-- Compactly supported alternating hexagon eigenfunction in `ℓ²((ℤ × ℤ) × Fin 3, ℂ)` taking values
`+1, -1, +1, -1, +1, -1` around a single hexagon of `kagomeLatticeGraph`. -/
noncomputable def kagomeHexagonEigenfn : lp (fun _ : (ℤ × ℤ) × Fin 3 ↦ ℂ) 2 :=
  ⟨kagomeHexagonRaw,
    (memℓp_zero
      (kagomeHexagonSupport.finite_toSet.subset kagomeHexagonRaw_support_subset)).of_exponent_ge
      zero_le_two⟩

@[simp]
lemma kagomeHexagonEigenfn_apply (v : (ℤ × ℤ) × Fin 3) :
    kagomeHexagonEigenfn v = kagomeHexagonRaw v := rfl

/-- `kagomeHexagonEigenfn` is nonzero and finitely supported. -/
theorem kagomeHexagonEigenfn_ne_zero_and_finite_support :
    kagomeHexagonEigenfn ≠ 0 ∧ (Function.support ⇑kagomeHexagonEigenfn).Finite := by
  refine ⟨fun h0 ↦ ?_, kagomeHexagonSupport.finite_toSet.subset kagomeHexagonRaw_support_subset⟩
  have hv : kagomeHexagonEigenfn ((0, 0), 1) = 0 := by rw [h0]; rfl
  simp [kagomeHexagonEigenfn_apply, kagomeHexagonRaw] at hv

/-- `kagomeHexagonEigenfn` attains the exact Kagome Dirichlet energy bound `6 * ‖u‖²`. -/
theorem kagomeLatticeGraph_dirichletEnergy_hexagon :
    graphDirichletEnergy kagomeLatticeGraph kagomeHexagonEigenfn =
      6 * ‖kagomeHexagonEigenfn‖ ^ 2 := by
  let rawNormSq : ((ℤ × ℤ) × Fin 3) → ℤ := fun v ↦
    if v ∈ kagomeHexagonSupport then 1 else 0
  have hnorm_int : ∀ v, ‖kagomeHexagonEigenfn v‖ ^ 2 = (rawNormSq v : ℝ) := by
    intro v
    rw [kagomeHexagonEigenfn_apply]
    by_cases hv : v ∈ kagomeHexagonSupport
    · rw [show rawNormSq v = 1 from ite_eq_left_iff.mpr fun h ↦ (h hv).elim]
      simp only [kagomeHexagonSupport, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kagomeHexagonRaw]
    · rw [show rawNormSq v = 0 from ite_eq_right_iff.mpr fun h ↦ (hv h).elim]
      have h0 : kagomeHexagonRaw v = 0 := by
        by_contra hne; exact hv (kagomeHexagonRaw_support_subset hne)
      simp [h0]
  have hnorm : ‖kagomeHexagonEigenfn‖ ^ 2 = 6 := by
    rw [lp_two_norm_sq_eq_tsum, tsum_congr hnorm_int,
      tsum_eq_sum (s := kagomeHexagonSupport) (fun v hv ↦ by simp [rawNormSq, hv]),
      ← Int.cast_sum]
    have hz : ∑ v ∈ kagomeHexagonSupport, rawNormSq v = 6 := by decide
    rw [hz]; norm_num
  let rawVal : ((ℤ × ℤ) × Fin 3) → ℤ := fun v ↦
    if v = ((0, 0), 1) ∨ v = ((1, 0), 2) ∨ v = ((0, 1), 0) then 1
    else if v = ((1, 0), 0) ∨ v = ((0, 1), 1) ∨ v = ((0, 0), 2) then -1
    else 0
  have hdiff_int : ∀ v w, ‖kagomeHexagonEigenfn v - kagomeHexagonEigenfn w‖ ^ 2 =
      (((rawVal v - rawVal w) ^ 2 : ℤ) : ℝ) := by
    intro v w
    rw [kagomeHexagonEigenfn_apply, kagomeHexagonEigenfn_apply]
    dsimp [kagomeHexagonRaw, rawVal]
    split_ifs <;> norm_num
  let B : Finset ((ℤ × ℤ) × Fin 3) :=
    {((0, 0), 1), ((1, 0), 0), ((1, 0), 2), ((0, 1), 1), ((0, 1), 0), ((0, 0), 2),
      ((0, 0), 0), ((2, 0), 0), ((1, -1), 2), ((1, 1), 0), ((1, 0), 1),
      ((0, 2), 0), ((-1, 2), 1), ((-1, 1), 1), ((-1, 1), 2), ((0, 1), 2),
      ((-1, 0), 1), ((0, -1), 2)}
  have hloc_int : ∀ v,
      (∑' w : kagomeLatticeGraph.neighborSet v,
          ‖kagomeHexagonEigenfn v - kagomeHexagonEigenfn w‖ ^ 2) / 2 =
        ((∑ w ∈ kagomeNeighbors v, (rawVal v - rawVal w) ^ 2 : ℤ) : ℝ) / 2 := by
    intro v
    have htsum := tsum_neighborSet_eq_sum (G := kagomeLatticeGraph) (x := v)
      (fun _ ↦ Iff.rfl) fun w ↦ ‖kagomeHexagonEigenfn v - kagomeHexagonEigenfn w‖ ^ 2
    rw [htsum, sum_congr rfl fun w _ ↦ hdiff_int v w, Int.cast_sum]
  rw [hnorm, graphDirichletEnergy_def, tsum_congr hloc_int, tsum_eq_sum (s := B)]
  · rw [← sum_div, ← Int.cast_sum]
    have hz : (∑ v ∈ B, ∑ w ∈ kagomeNeighbors v, (rawVal v - rawVal w) ^ 2) = 72 := by
      decide
    rw [hz]; norm_num
  · intro v hvB
    have hv_not : v ∉ kagomeHexagonSupport := by
      intro hvS
      have hsub : kagomeHexagonSupport ⊆ B := by decide
      exact hvB (hsub hvS)
    have hw_not : ∀ w ∈ kagomeNeighbors v, w ∉ kagomeHexagonSupport := by
      intro w hw hwS
      have hvw : v ∈ kagomeNeighbors w := kagomeLatticeGraph.symm.symm v w hw
      have hnb_sub : ∀ u ∈ kagomeHexagonSupport, kagomeNeighbors u ⊆ B := by decide
      exact hvB (hnb_sub w hwS hvw)
    have hv0 : rawVal v = 0 := by
      by_contra hne
      apply hv_not
      dsimp [rawVal] at hne
      by_cases h1 : v = ((0, 0), 1) ∨ v = ((1, 0), 2) ∨ v = ((0, 1), 0)
      · rcases h1 with rfl | rfl | rfl <;> decide
      · by_cases h2 : v = ((1, 0), 0) ∨ v = ((0, 1), 1) ∨ v = ((0, 0), 2)
        · rcases h2 with rfl | rfl | rfl <;> decide
        · simp [h1, h2] at hne
    have hw0 : ∀ w ∈ kagomeNeighbors v, rawVal w = 0 := by
      intro w hw
      by_contra hne
      apply hw_not w hw
      dsimp [rawVal] at hne
      by_cases h1 : w = ((0, 0), 1) ∨ w = ((1, 0), 2) ∨ w = ((0, 1), 0)
      · rcases h1 with rfl | rfl | rfl <;> decide
      · by_cases h2 : w = ((1, 0), 0) ∨ w = ((0, 1), 1) ∨ w = ((0, 0), 2)
        · rcases h2 with rfl | rfl | rfl <;> decide
        · simp [h1, h2] at hne
    have hz : ∑ w ∈ kagomeNeighbors v, (rawVal v - rawVal w) ^ 2 = 0 :=
      sum_eq_zero fun w hw ↦ by simp [hv0, hw0 w hw]
    simp [hz]


end Papers.arxiv_2510_15546

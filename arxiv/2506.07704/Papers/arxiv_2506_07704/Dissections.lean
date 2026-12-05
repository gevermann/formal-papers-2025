module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia, "On the
   arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct",
   arXiv:2506.07704, https://arxiv.org/abs/2506.07704. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07704.ThreeDissections

/-!
# Lemma 2.6 and Section 1 Congruences: Generating Function Dissections of $\mathrm{RD}^{(4,9)}(n)$

Formalizes Lemma 2.6 (`\label{lemmanadjiahmia}`, equations `\eqref{dd1}`, `\eqref{d1}`,
`\eqref{d2}`, and `\eqref{d3}`, lines 205–212) and the seven preliminary congruences in Section 1
(lines 120–128) of Nadji and Ahmia, *On the arithmetic properties of partitions into parts
simultaneously $4$-regular and $9$-distinct* (`arXiv:2506.07704`):
* `Papers.arxiv_2506_07704.rd_four_nine_even_gf` (`\eqref{dd1}`),
  `Papers.arxiv_2506_07704.rd_four_nine_six_add_two_gf` (`\eqref{d1}`),
  `Papers.arxiv_2506_07704.rd_four_nine_six_add_four_gf` (`\eqref{d2}`), and
  `Papers.arxiv_2506_07704.rd_four_nine_six_add_five_gf` (`\eqref{d3}`): generating functions for
  $\mathrm{RD}^{(4,9)}(2n)$, $\mathrm{RD}^{(4,9)}(6n+2)$,
  $\mathrm{RD}^{(4,9)}(6n+4)$, and $\mathrm{RD}^{(4,9)}(6n+5)$.
* Section 1 Lemma congruences for $\mathrm{RD}^{(4,9)}(4n+3)$,
  $\mathrm{RD}^{(4,9)}(6n+2)$, $\mathrm{RD}^{(4,9)}(6n+3)$,
  $\mathrm{RD}^{(4,9)}(6n+4)$, $\mathrm{RD}^{(4,9)}(6n+5)$,
  $\mathrm{RD}^{(4,9)}(6n+7)$, and $\mathrm{RD}^{(4,9)}(8n+5)$.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries

/-! ### Lemma 2.6: Dissections of the Generating Function of $\mathrm{RD}^{(4,9)}(n)$ -/

section Lemma2_6

private lemma rd_four_nine_even_and_odd_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n) : R)) =
      eulerProd R 2 (NeZero.ne 2) * eulerProd R 6 (NeZero.ne 6) ^ 3 *
          eulerProd R 9 (NeZero.ne 9) *
          Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 2 * eulerProd R 3 (NeZero.ne 3) *
            eulerProd R 18 (NeZero.ne 18) ^ 2) ∧
    PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n + 1) : R)) =
      eulerProd R 2 (NeZero.ne 2) * eulerProd R 9 (NeZero.ne 9) ^ 2 *
          Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 2 * eulerProd R 18 (NeZero.ne 18)) +
        X * (eulerProd R 2 (NeZero.ne 2) * eulerProd R 3 (NeZero.ne 3) *
          eulerProd R 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 2 * eulerProd R 6 (NeZero.ne 6) *
            eulerProd R 9 (NeZero.ne 9))) := by
  suffices hint : PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n) : ℤ)) =
      eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 6 (NeZero.ne 6) ^ 3 *
          eulerProd ℤ 9 (NeZero.ne 9) *
          Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 2 * eulerProd ℤ 3 (NeZero.ne 3) *
            eulerProd ℤ 18 (NeZero.ne 18) ^ 2) ∧
    PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n + 1) : ℤ)) =
      eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 9 (NeZero.ne 9) ^ 2 *
          Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 2 * eulerProd ℤ 18 (NeZero.ne 18)) +
        X * (eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 3 (NeZero.ne 3) *
          eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 2 * eulerProd ℤ 6 (NeZero.ne 6) *
            eulerProd ℤ 9 (NeZero.ne 9))) by
    refine ⟨?_, ?_⟩
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) hint.1
      have hmk : PowerSeries.map (Int.castRingHom R)
          (PowerSeries.mk fun n ↦ (rd 4 9 (2 * n) : ℤ)) =
          PowerSeries.mk fun n ↦ (rd 4 9 (2 * n) : R) := by
        ext n; simp
      rw [hmk] at h
      simp only [map_mul, map_pow, map_eulerProd,
        map_ringInverse_of_isUnit _ (((isUnit_eulerProd_pow 1 _ 2).mul
          (isUnit_eulerProd ℤ 3 _)).mul (isUnit_eulerProd_pow 18 _ 2))] at h
      exact h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) hint.2
      have hmk : PowerSeries.map (Int.castRingHom R)
          (PowerSeries.mk fun n ↦ (rd 4 9 (2 * n + 1) : ℤ)) =
          PowerSeries.mk fun n ↦ (rd 4 9 (2 * n + 1) : R) := by
        ext n; simp
      rw [hmk] at h
      simp only [map_add, map_mul, map_pow, map_X, map_eulerProd,
        map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 1 _ 2).mul (isUnit_eulerProd ℤ 18 _)),
        map_ringInverse_of_isUnit _ ((((isUnit_eulerProd_pow 1 _ 2).mul
          (isUnit_eulerProd ℤ 6 _)).mul (isUnit_eulerProd ℤ 9 _)))] at h
      exact h
  have hgf := powerSeriesMk_rd_eq ℤ (by decide : 0 < 4) (by decide : 0 < 9)
  have hpsi : eulerProd ℤ 1 (NeZero.ne 1) * ramanujanPsi ℤ = eulerProd ℤ 2 (NeZero.ne 2) ^ 2 := by
    simpa [eulerProd_def] using pentagonalSeries_mul_ramanujanPsi (R := ℤ)
  have h12_exp : eulerProd ℤ 9 (NeZero.ne 9) ^ 3 * Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3)) =
      eulerProd ℤ 12 (NeZero.ne 12) ^ 3 * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd ℤ 6 (NeZero.ne 6) ^ 2 * eulerProd ℤ 36 (NeZero.ne 36)) +
        (X : ℤ⟦X⟧) ^ 3 * (eulerProd ℤ 36 (NeZero.ne 36) ^ 3 *
          Ring.inverse (eulerProd ℤ 12 (NeZero.ne 12))) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (eulerProd_three_cube_mul_inv_two_dissection ℤ)
    simp only [map_add, map_mul, map_pow, expand_X,
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 12) (NeZero.ne 36) (by decide),
      expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd ℤ 1 _),
      expand_ringInverse_of_isUnit (NeZero.ne 3)
        ((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd ℤ 12 _)),
      expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd ℤ 4 _)] at h
    exact h
  set f1 := eulerProd ℤ 1 (NeZero.ne 1)
  set f2 := eulerProd ℤ 2 (NeZero.ne 2)
  set f3 := eulerProd ℤ 3 (NeZero.ne 3)
  set f4 := eulerProd ℤ 4 (NeZero.ne 4)
  set f6 := eulerProd ℤ 6 (NeZero.ne 6)
  set f9 := eulerProd ℤ 9 (NeZero.ne 9)
  set f12 := eulerProd ℤ 12 (NeZero.ne 12)
  set f18 := eulerProd ℤ 18 (NeZero.ne 18)
  set f36 := eulerProd ℤ 36 (NeZero.ne 36)
  set E := f2 * f6 ^ 3 * f9 * Ring.inverse (f1 ^ 2 * f3 * f18 ^ 2)
  set O := f2 * f9 ^ 2 * Ring.inverse (f1 ^ 2 * f18) +
    X * (f2 * f3 * f18 ^ 2 * Ring.inverse (f1 ^ 2 * f6 * f9))
  have hsplit : PowerSeries.mk (fun n ↦ (rd 4 9 n : ℤ)) =
      expand 2 (NeZero.ne 2) E + X * expand 2 (NeZero.ne 2) O := by
    have hE_exp : expand 2 (NeZero.ne 2) E =
        f4 * f12 ^ 3 * f18 * Ring.inverse (f2 ^ 2 * f6 * f36 ^ 2) := by
      dsimp only [E, f1, f2, f3, f4, f6, f9, f12, f18, f36]
      simp only [map_mul, map_pow,
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 9) (NeZero.ne 18) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 18) (NeZero.ne 36) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 2)
          (((isUnit_eulerProd_pow 1 _ 2).mul (isUnit_eulerProd ℤ 3 _)).mul
            (isUnit_eulerProd_pow 18 _ 2))]
    have hO_exp : expand 2 (NeZero.ne 2) O =
        f4 * f18 ^ 2 * Ring.inverse (f2 ^ 2 * f36) +
          X ^ 2 * (f4 * f6 * f36 ^ 2 * Ring.inverse (f2 ^ 2 * f12 * f18)) := by
      dsimp only [O, f1, f2, f3, f4, f6, f9, f12, f18, f36]
      simp only [map_add, map_mul, map_pow, expand_X,
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 9) (NeZero.ne 18) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 18) (NeZero.ne 36) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 2)
          ((isUnit_eulerProd_pow 1 _ 2).mul (isUnit_eulerProd ℤ 18 _)),
        expand_ringInverse_of_isUnit (NeZero.ne 2)
          ((((isUnit_eulerProd_pow 1 _ 2).mul (isUnit_eulerProd ℤ 6 _)).mul
            (isUnit_eulerProd ℤ 9 _)))]
    rw [hE_exp, hO_exp, hgf]
    have hpsi' : f1 * ramanujanPsi ℤ = f2 ^ 2 := hpsi
    have hpsi3' : ramanujanPsi ℤ =
        f6 * f9 ^ 2 * Ring.inverse (f3 * f18) + X * (f18 ^ 2 * Ring.inverse f9) :=
      ramanujanPsi_three_dissection_int
    have h12_exp' : f9 ^ 3 * Ring.inverse f3 =
        f12 ^ 3 * f18 ^ 2 * Ring.inverse (f6 ^ 2 * f36) + X ^ 3 * (f36 ^ 3 * Ring.inverse f12) :=
      h12_exp
    have hu1 : IsUnit f1 := isUnit_eulerProd ℤ 1 _
    have hu2 : IsUnit f2 := isUnit_eulerProd ℤ 2 _
    have hu3 : IsUnit f3 := isUnit_eulerProd ℤ 3 _
    have hu6 : IsUnit f6 := isUnit_eulerProd ℤ 6 _
    have hu9 : IsUnit f9 := isUnit_eulerProd ℤ 9 _
    have hu12 : IsUnit f12 := isUnit_eulerProd ℤ 12 _
    have hu18 : IsUnit f18 := isUnit_eulerProd ℤ 18 _
    have hu36 : IsUnit f36 := isUnit_eulerProd ℤ 36 _
    have hu_all : IsUnit (f1 * f36 * (f2 ^ 2 * f3 * f6 ^ 2 * f9 * f12 * f18 * f36 ^ 2)) :=
      (hu1.mul hu36).mul (((((((hu2.pow 2).mul hu3).mul (hu6.pow 2)).mul hu9).mul hu12).mul
        hu18).mul (hu36.pow 2))
    clear_value f1 f2 f3 f4 f6 f9 f12 f18 f36
    refine hu_all.mul_right_cancel ?_
    have hL_step : f9 * f4 * Ring.inverse (f1 * f36) *
        (f1 * f36 * (f2 ^ 2 * f3 * f6 ^ 2 * f9 * f12 * f18 * f36 ^ 2)) =
        f4 * f6 ^ 2 * f9 ^ 2 * f12 * f18 * f36 ^ 2 * (f2 ^ 2 * f3) *
          ((f1 * f36) * Ring.inverse (f1 * f36)) := by ring
    have hR_step : (f4 * f12 ^ 3 * f18 * Ring.inverse (f2 ^ 2 * f6 * f36 ^ 2) +
          X * (f4 * f18 ^ 2 * Ring.inverse (f2 ^ 2 * f36) +
            X ^ 2 * (f4 * f6 * f36 ^ 2 * Ring.inverse (f2 ^ 2 * f12 * f18)))) *
        (f1 * f36 * (f2 ^ 2 * f3 * f6 ^ 2 * f9 * f12 * f18 * f36 ^ 2)) =
        f1 * (f4 * f6 * f9 * f12 ^ 4 * f18 ^ 2 * f3 * f36 *
            ((f2 ^ 2 * f6 * f36 ^ 2) * Ring.inverse (f2 ^ 2 * f6 * f36 ^ 2)) +
          X * (f4 * f6 ^ 2 * f9 * f12 * f18 ^ 3 * f36 ^ 2 * f3 *
            ((f2 ^ 2 * f36) * Ring.inverse (f2 ^ 2 * f36))) +
          X ^ 3 * (f4 * f6 ^ 3 * f9 * f36 ^ 5 * f3 *
            ((f2 ^ 2 * f12 * f18) * Ring.inverse (f2 ^ 2 * f12 * f18)))) := by ring
    rw [hL_step, Ring.mul_inverse_cancel _ (hu1.mul hu36), mul_one, hR_step,
      Ring.mul_inverse_cancel _ (((hu2.pow 2).mul hu6).mul (hu36.pow 2)),
      Ring.mul_inverse_cancel _ ((hu2.pow 2).mul hu36),
      Ring.mul_inverse_cancel _ (((hu2.pow 2).mul hu12).mul hu18),
      ← hpsi', hpsi3']
    have h12_exp_f3 : f9 ^ 3 = f3 * (f12 ^ 3 * f18 ^ 2 * Ring.inverse (f6 ^ 2 * f36) +
        X ^ 3 * (f36 ^ 3 * Ring.inverse f12)) := by
      calc f9 ^ 3 = (f9 ^ 3 * Ring.inverse f3) * f3 := by
            rw [mul_assoc, Ring.inverse_mul_cancel _ hu3, mul_one]
        _ = _ := by rw [h12_exp', mul_comm]
    have hL_psi : f4 * f6 ^ 2 * f9 ^ 2 * f12 * f18 * f36 ^ 2 *
        (f1 * (f6 * f9 ^ 2 * Ring.inverse (f3 * f18) + X * (f18 ^ 2 * Ring.inverse f9)) * f3) =
        f1 * (f4 * f6 ^ 3 * f9 * f12 * f36 ^ 2 * f9 ^ 3 *
          ((f3 * f18) * Ring.inverse (f3 * f18)) +
          X * (f4 * f6 ^ 2 * f9 * f12 * f18 ^ 3 * f36 ^ 2 * f3 * (f9 * Ring.inverse f9))) := by ring
    rw [hL_psi, Ring.mul_inverse_cancel _ (hu3.mul hu18),
      Ring.mul_inverse_cancel _ hu9, mul_one, mul_one, h12_exp_f3]
    have hL_final : f1 * (f4 * f6 ^ 3 * f9 * f12 * f36 ^ 2 *
        (f3 * (f12 ^ 3 * f18 ^ 2 * Ring.inverse (f6 ^ 2 * f36) +
          X ^ 3 * (f36 ^ 3 * Ring.inverse f12))) +
        X * (f4 * f6 ^ 2 * f9 * f12 * f18 ^ 3 * f36 ^ 2 * f3)) =
      f1 * (f4 * f6 * f9 * f12 ^ 4 * f18 ^ 2 * f3 * f36 *
          ((f6 ^ 2 * f36) * Ring.inverse (f6 ^ 2 * f36)) +
        X * (f4 * f6 ^ 2 * f9 * f12 * f18 ^ 3 * f36 ^ 2 * f3) +
        X ^ 3 * (f4 * f6 ^ 3 * f9 * f36 ^ 5 * f3 * (f12 * Ring.inverse f12))) := by ring
    rw [hL_final, Ring.mul_inverse_cancel _ ((hu6.pow 2).mul hu36),
      Ring.mul_inverse_cancel _ hu12, mul_one, mul_one]
  have h20 : PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n) : ℤ)) =
      dissect 2 0 (PowerSeries.mk fun n ↦ (rd 4 9 n : ℤ)) := by
    ext n; simp
  have h21 : PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n + 1) : ℤ)) =
      dissect 2 1 (PowerSeries.mk fun n ↦ (rd 4 9 n : ℤ)) := by
    ext n; simp
  exact ⟨h20.trans (dissect_two_zero_of_eq hsplit), h21.trans (dissect_two_one_of_eq hsplit)⟩

/-- **Lemma 2.6, Equation (1)** (`\label{lemmanadjiahmia}`, `\eqref{dd1}`, line 207):
$\sum_{n \ge 0} \mathrm{RD}^{(4,9)}(2n) q^n = \frac{f_6^7 f_9^7}{f_3^9 f_{18}^5} +
2 q \frac{f_6^6 f_9^4}{f_3^8 f_{18}^2} + 4 q^2 \frac{f_6^5 f_9 f_{18}}{f_3^7}$. -/
theorem rd_four_nine_even_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n) : R)) =
      eulerProd R 6 (NeZero.ne 6) ^ 7 * eulerProd R 9 (NeZero.ne 9) ^ 7 *
          Ring.inverse (eulerProd R 3 (NeZero.ne 3) ^ 9 * eulerProd R 18 (NeZero.ne 18) ^ 5) +
        (2 : ℕ) • (X * (eulerProd R 6 (NeZero.ne 6) ^ 6 * eulerProd R 9 (NeZero.ne 9) ^ 4 *
          Ring.inverse (eulerProd R 3 (NeZero.ne 3) ^ 8 * eulerProd R 18 (NeZero.ne 18) ^ 2))) +
        (4 : ℕ) • (X ^ 2 * (eulerProd R 6 (NeZero.ne 6) ^ 5 * eulerProd R 9 (NeZero.ne 9) *
          eulerProd R 18 (NeZero.ne 18) * Ring.inverse (eulerProd R 3 (NeZero.ne 3) ^ 7))) := by
  rw [(rd_four_nine_even_and_odd_gf R).1]
  set f1 := eulerProd R 1 (NeZero.ne 1)
  set f2 := eulerProd R 2 (NeZero.ne 2)
  set f3 := eulerProd R 3 (NeZero.ne 3)
  set f6 := eulerProd R 6 (NeZero.ne 6)
  set f9 := eulerProd R 9 (NeZero.ne 9)
  set f18 := eulerProd R 18 (NeZero.ne 18)
  have h21 : f2 * Ring.inverse (f1 ^ 2) =
      f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) +
        (2 : ℕ) • (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) +
        (4 : ℕ) • (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6))) :=
    eulerProd_two_mul_inv_one_sq_three_dissection R
  have hu1 : IsUnit f1 := isUnit_eulerProd R 1 _
  have hu3 : IsUnit f3 := isUnit_eulerProd R 3 _
  have hu18 : IsUnit f18 := isUnit_eulerProd R 18 _
  have hu_all : IsUnit ((f1 ^ 2 * f3 * f18 ^ 2) * (f3 ^ 9 * f18 ^ 5) *
      (f3 ^ 8 * f18 ^ 2) * (f3 ^ 7)) :=
    (((((hu1.pow 2).mul hu3).mul (hu18.pow 2)).mul ((hu3.pow 9).mul (hu18.pow 5))).mul
      ((hu3.pow 8).mul (hu18.pow 2))).mul (hu3.pow 7)
  clear_value f1 f2 f3 f6 f9 f18
  refine hu_all.mul_right_cancel ?_
  have hL : f2 * f6 ^ 3 * f9 * Ring.inverse (f1 ^ 2 * f3 * f18 ^ 2) *
      ((f1 ^ 2 * f3 * f18 ^ 2) * (f3 ^ 9 * f18 ^ 5) * (f3 ^ 8 * f18 ^ 2) * f3 ^ 7) =
      (f2 * Ring.inverse (f1 ^ 2)) * (f1 ^ 2 * f6 ^ 3 * f9 * f3 ^ 24 * f18 ^ 7) *
        ((f1 ^ 2 * f3 * f18 ^ 2) * Ring.inverse (f1 ^ 2 * f3 * f18 ^ 2)) := by
    have : f2 * f6 ^ 3 * f9 * Ring.inverse (f1 ^ 2 * f3 * f18 ^ 2) *
        ((f1 ^ 2 * f3 * f18 ^ 2) * (f3 ^ 9 * f18 ^ 5) * (f3 ^ 8 * f18 ^ 2) * f3 ^ 7) =
        (f2 * Ring.inverse (f1 ^ 2)) * (f1 ^ 2 * f6 ^ 3 * f9 * f3 ^ 24 * f18 ^ 7) *
          ((f1 ^ 2 * f3 * f18 ^ 2) * Ring.inverse (f1 ^ 2 * f3 * f18 ^ 2)) +
        f2 * f6 ^ 3 * f9 * f3 ^ 24 * f18 ^ 7 *
          ((f1 ^ 2 * f3 * f18 ^ 2) * Ring.inverse (f1 ^ 2 * f3 * f18 ^ 2)) *
          (1 - f1 ^ 2 * Ring.inverse (f1 ^ 2)) := by ring
    rw [this, Ring.mul_inverse_cancel _ (hu1.pow 2), sub_self, mul_zero, add_zero]
  rw [hL, Ring.mul_inverse_cancel _ (((hu1.pow 2).mul hu3).mul (hu18.pow 2)), h21]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have hL2 : (f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) +
        2 * (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) +
        4 * (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6)))) *
      (f1 ^ 2 * f6 ^ 3 * f9 * f3 ^ 24 * f18 ^ 7) * 1 =
      f1 ^ 2 * f6 ^ 7 * f9 ^ 7 * f3 ^ 16 * f18 ^ 4 *
        ((f3 ^ 8 * f18 ^ 3) * Ring.inverse (f3 ^ 8 * f18 ^ 3)) +
      2 * (X * (f1 ^ 2 * f6 ^ 6 * f9 ^ 4 * f3 ^ 17 * f18 ^ 7)) *
        (f3 ^ 7 * Ring.inverse (f3 ^ 7)) +
      4 * (X ^ 2 * (f1 ^ 2 * f6 ^ 5 * f9 * f3 ^ 18 * f18 ^ 10)) *
        (f3 ^ 6 * Ring.inverse (f3 ^ 6)) := by ring
  have hR2 : (f6 ^ 7 * f9 ^ 7 * Ring.inverse (f3 ^ 9 * f18 ^ 5) +
        2 * (X * (f6 ^ 6 * f9 ^ 4 * Ring.inverse (f3 ^ 8 * f18 ^ 2))) +
        4 * (X ^ 2 * (f6 ^ 5 * f9 * f18 * Ring.inverse (f3 ^ 7)))) *
      ((f1 ^ 2 * f3 * f18 ^ 2) * (f3 ^ 9 * f18 ^ 5) * (f3 ^ 8 * f18 ^ 2) * f3 ^ 7) =
      f1 ^ 2 * f6 ^ 7 * f9 ^ 7 * f3 ^ 16 * f18 ^ 4 *
        ((f3 ^ 9 * f18 ^ 5) * Ring.inverse (f3 ^ 9 * f18 ^ 5)) +
      2 * (X * (f1 ^ 2 * f6 ^ 6 * f9 ^ 4 * f3 ^ 17 * f18 ^ 7)) *
        ((f3 ^ 8 * f18 ^ 2) * Ring.inverse (f3 ^ 8 * f18 ^ 2)) +
      4 * (X ^ 2 * (f1 ^ 2 * f6 ^ 5 * f9 * f3 ^ 18 * f18 ^ 10)) *
        (f3 ^ 7 * Ring.inverse (f3 ^ 7)) := by ring
  rw [hL2, hR2,
    Ring.mul_inverse_cancel _ ((hu3.pow 8).mul (hu18.pow 3)),
    Ring.mul_inverse_cancel _ (hu3.pow 7),
    Ring.mul_inverse_cancel _ (hu3.pow 6),
    Ring.mul_inverse_cancel _ ((hu3.pow 9).mul (hu18.pow 5)),
    Ring.mul_inverse_cancel _ ((hu3.pow 8).mul (hu18.pow 2))]

private lemma rd_four_nine_even_three_dissected (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n) : R)) =
      expand 3 (NeZero.ne 3) (eulerProd R 2 (NeZero.ne 2) ^ 7 * eulerProd R 3 (NeZero.ne 3) ^ 7 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 9 * eulerProd R 6 (NeZero.ne 6) ^ 5)) +
      X * expand 3 (NeZero.ne 3) ((2 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 6 *
        eulerProd R 3 (NeZero.ne 3) ^ 4 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 8 * eulerProd R 6 (NeZero.ne 6) ^ 2))) +
      X ^ 2 * expand 3 (NeZero.ne 3) ((4 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 5 *
        eulerProd R 3 (NeZero.ne 3) * eulerProd R 6 (NeZero.ne 6) *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 7))) := by
  rw [rd_four_nine_even_gf R]
  simp only [map_mul, map_pow, map_nsmul,
    expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide),
    expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) (by decide),
    expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
    expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) (by decide),
    expand_ringInverse_of_isUnit (NeZero.ne 3)
      ((isUnit_eulerProd_pow 1 _ 9).mul (isUnit_eulerProd_pow 6 _ 5)),
    expand_ringInverse_of_isUnit (NeZero.ne 3)
      ((isUnit_eulerProd_pow 1 _ 8).mul (isUnit_eulerProd_pow 6 _ 2)),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd_pow 1 _ 7)]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Lemma 2.6, Equation (2)** (`\label{lemmanadjiahmia}`, `\eqref{d1}`, line 208):
$\sum_{n \ge 0} \mathrm{RD}^{(4,9)}(6n+2) q^n = 2 \frac{f_2^6 f_3^4}{f_1^8 f_6^2}$. -/
theorem rd_four_nine_six_add_two_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 2) : R)) =
      (2 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 6 * eulerProd R 3 (NeZero.ne 3) ^ 4 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 8 * eulerProd R 6 (NeZero.ne 6) ^ 2)) := by
  have h31 := dissect_three_one_three_part
    (eulerProd R 2 (NeZero.ne 2) ^ 7 * eulerProd R 3 (NeZero.ne 3) ^ 7 *
      Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 9 * eulerProd R 6 (NeZero.ne 6) ^ 5))
    ((2 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 6 * eulerProd R 3 (NeZero.ne 3) ^ 4 *
      Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 8 * eulerProd R 6 (NeZero.ne 6) ^ 2)))
    ((4 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 5 * eulerProd R 3 (NeZero.ne 3) *
      eulerProd R 6 (NeZero.ne 6) * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 7)))
  rw [← rd_four_nine_even_three_dissected R] at h31
  have hmk : PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 2) : R)) =
      dissect 3 1 (PowerSeries.mk fun n ↦ (rd 4 9 (2 * n) : R)) := by
    ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
  exact hmk.trans h31

/-- **Lemma 2.6, Equation (3)** (`\label{lemmanadjiahmia}`, `\eqref{d2}`, line 209):
$\sum_{n \ge 0} \mathrm{RD}^{(4,9)}(6n+4) q^n = 4 \frac{f_2^5 f_3 f_6}{f_1^7}$. -/
theorem rd_four_nine_six_add_four_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 4) : R)) =
      (4 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 5 * eulerProd R 3 (NeZero.ne 3) *
        eulerProd R 6 (NeZero.ne 6) * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 7)) := by
  have h32 := dissect_three_two_three_part
    (eulerProd R 2 (NeZero.ne 2) ^ 7 * eulerProd R 3 (NeZero.ne 3) ^ 7 *
      Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 9 * eulerProd R 6 (NeZero.ne 6) ^ 5))
    ((2 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 6 * eulerProd R 3 (NeZero.ne 3) ^ 4 *
      Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 8 * eulerProd R 6 (NeZero.ne 6) ^ 2)))
    ((4 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 5 * eulerProd R 3 (NeZero.ne 3) *
      eulerProd R 6 (NeZero.ne 6) * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 7)))
  rw [← rd_four_nine_even_three_dissected R] at h32
  have hmk : PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 4) : R)) =
      dissect 3 2 (PowerSeries.mk fun n ↦ (rd 4 9 (2 * n) : R)) := by
    ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
  exact hmk.trans h32

/-- Generating function for $\mathrm{RD}^{(4,9)}(2n+1)$ after $3$-dissecting $f_2/f_1^2$:
used for both $\mathrm{RD}^{(4,9)}(6n+3)$ and $\mathrm{RD}^{(4,9)}(6n+5)$ (`\eqref{d3}`). -/
private lemma rd_four_nine_odd_three_dissected (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (2 * n + 1) : R)) =
      expand 3 (NeZero.ne 3) (eulerProd R 2 (NeZero.ne 2) ^ 4 * eulerProd R 3 (NeZero.ne 3) ^ 8 *
          Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 8 * eulerProd R 6 (NeZero.ne 6) ^ 4) +
        (4 : ℕ) • (X * (eulerProd R 2 (NeZero.ne 2) * eulerProd R 6 (NeZero.ne 6) ^ 5 *
          Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 5 * eulerProd R 3 (NeZero.ne 3))))) +
      X * expand 3 (NeZero.ne 3) ((3 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 3 *
        eulerProd R 3 (NeZero.ne 3) ^ 5 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 7 * eulerProd R 6 (NeZero.ne 6)))) +
      X ^ 2 * expand 3 (NeZero.ne 3) ((6 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 2 *
        eulerProd R 3 (NeZero.ne 3) ^ 2 * eulerProd R 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 6))) := by
  rw [(rd_four_nine_even_and_odd_gf R).2]
  set f1 := eulerProd R 1 (NeZero.ne 1)
  set f2 := eulerProd R 2 (NeZero.ne 2)
  set f3 := eulerProd R 3 (NeZero.ne 3)
  set f6 := eulerProd R 6 (NeZero.ne 6)
  set f9 := eulerProd R 9 (NeZero.ne 9)
  set f18 := eulerProd R 18 (NeZero.ne 18)
  have h21 : f2 * Ring.inverse (f1 ^ 2) =
      f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) +
        (2 : ℕ) • (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) +
        (4 : ℕ) • (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6))) :=
    eulerProd_two_mul_inv_one_sq_three_dissection R
  have hu1 : IsUnit f1 := isUnit_eulerProd R 1 _
  have hu3 : IsUnit f3 := isUnit_eulerProd R 3 _
  have hu6 : IsUnit f6 := isUnit_eulerProd R 6 _
  have hu9 : IsUnit f9 := isUnit_eulerProd R 9 _
  have hu18 : IsUnit f18 := isUnit_eulerProd R 18 _
  have hsplit : f2 * f9 ^ 2 * Ring.inverse (f1 ^ 2 * f18) +
      X * (f2 * f3 * f18 ^ 2 * Ring.inverse (f1 ^ 2 * f6 * f9)) =
      (f2 * Ring.inverse (f1 ^ 2)) * (f9 ^ 2 * Ring.inverse f18 +
        X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9))) := by
    have hu_all : IsUnit ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * (f1 ^ 2) * f18 * (f6 * f9)) :=
      (((((hu1.pow 2).mul hu18).mul (((hu1.pow 2).mul hu6).mul hu9)).mul (hu1.pow 2)).mul
        hu18).mul (hu6.mul hu9)
    refine hu_all.mul_right_cancel ?_
    have hL : (f2 * f9 ^ 2 * Ring.inverse (f1 ^ 2 * f18) +
          X * (f2 * f3 * f18 ^ 2 * Ring.inverse (f1 ^ 2 * f6 * f9))) *
        ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f1 ^ 2 * f18 * (f6 * f9)) =
        f1 ^ 4 * f2 * f6 ^ 2 * f9 ^ 4 * f18 *
          ((f1 ^ 2 * f18) * Ring.inverse (f1 ^ 2 * f18)) +
        X * (f1 ^ 4 * f2 * f3 * f6 * f9 * f18 ^ 4) *
          ((f1 ^ 2 * f6 * f9) * Ring.inverse (f1 ^ 2 * f6 * f9)) := by ring
    have hR : (f2 * Ring.inverse (f1 ^ 2)) * (f9 ^ 2 * Ring.inverse f18 +
          X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9))) *
        ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f1 ^ 2 * f18 * (f6 * f9)) =
        f1 ^ 4 * f2 * f6 ^ 2 * f9 ^ 4 * f18 *
          (f1 ^ 2 * Ring.inverse (f1 ^ 2)) * (f18 * Ring.inverse f18) +
        X * (f1 ^ 4 * f2 * f3 * f6 * f9 * f18 ^ 4) *
          (f1 ^ 2 * Ring.inverse (f1 ^ 2)) * ((f6 * f9) * Ring.inverse (f6 * f9)) := by ring
    rw [hL, hR,
      Ring.mul_inverse_cancel _ ((hu1.pow 2).mul hu18),
      Ring.mul_inverse_cancel _ (((hu1.pow 2).mul hu6).mul hu9),
      Ring.mul_inverse_cancel _ (hu1.pow 2),
      Ring.mul_inverse_cancel _ hu18,
      Ring.mul_inverse_cancel _ (hu6.mul hu9),
      mul_one, mul_one, mul_one, mul_one]
  rw [hsplit, h21]
  have hexp_rhs : expand 3 (NeZero.ne 3) (f2 ^ 4 * f3 ^ 8 * Ring.inverse (f1 ^ 8 * f6 ^ 4) +
        (4 : ℕ) • (X * (f2 * f6 ^ 5 * Ring.inverse (f1 ^ 5 * f3)))) +
      X * expand 3 (NeZero.ne 3) ((3 : ℕ) • (f2 ^ 3 * f3 ^ 5 * Ring.inverse (f1 ^ 7 * f6))) +
      X ^ 2 * expand 3 (NeZero.ne 3) ((6 : ℕ) • (f2 ^ 2 * f3 ^ 2 * f6 ^ 2 *
        Ring.inverse (f1 ^ 6))) =
      (f6 ^ 4 * f9 ^ 8 * Ring.inverse (f3 ^ 8 * f18 ^ 4) +
        (4 : ℕ) • (X ^ 3 * (f6 * f18 ^ 5 * Ring.inverse (f3 ^ 5 * f9)))) +
      X * ((3 : ℕ) • (f6 ^ 3 * f9 ^ 5 * Ring.inverse (f3 ^ 7 * f18))) +
      X ^ 2 * ((6 : ℕ) • (f6 ^ 2 * f9 ^ 2 * f18 ^ 2 * Ring.inverse (f3 ^ 6))) := by
    dsimp only [f1, f2, f3, f6, f9, f18]
    simp only [map_add, map_mul, map_pow, map_nsmul, expand_X,
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
      expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) (by decide),
      expand_ringInverse_of_isUnit (NeZero.ne 3)
        ((isUnit_eulerProd_pow 1 _ 8).mul (isUnit_eulerProd_pow 6 _ 4)),
      expand_ringInverse_of_isUnit (NeZero.ne 3)
        ((isUnit_eulerProd_pow 1 _ 5).mul (isUnit_eulerProd R 3 _)),
      expand_ringInverse_of_isUnit (NeZero.ne 3)
        ((isUnit_eulerProd_pow 1 _ 7).mul (isUnit_eulerProd R 6 _)),
      expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd_pow 1 _ 6)]
  rw [hexp_rhs]
  have hu_all : IsUnit ((f3 ^ 8 * f18 ^ 3) * (f3 ^ 7) * (f3 ^ 6) * f18 * (f6 * f9) *
      (f3 ^ 8 * f18 ^ 4) * (f3 ^ 5 * f9) * (f3 ^ 7 * f18) * (f3 ^ 6)) :=
    (((((((((hu3.pow 8).mul (hu18.pow 3)).mul (hu3.pow 7)).mul (hu3.pow 6)).mul hu18).mul
      (hu6.mul hu9)).mul ((hu3.pow 8).mul (hu18.pow 4))).mul ((hu3.pow 5).mul hu9)).mul
      ((hu3.pow 7).mul hu18)).mul (hu3.pow 6)
  clear_value f1 f2 f3 f6 f9 f18
  refine hu_all.mul_right_cancel ?_
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have hL : (f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) +
        2 * (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) +
        4 * (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6)))) *
      (f9 ^ 2 * Ring.inverse f18 + X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9))) *
      ((f3 ^ 8 * f18 ^ 3) * f3 ^ 7 * f3 ^ 6 * f18 * (f6 * f9) *
        (f3 ^ 8 * f18 ^ 4) * (f3 ^ 5 * f9) * (f3 ^ 7 * f18) * f3 ^ 6) =
      f6 ^ 5 * f9 ^ 10 * f3 ^ 39 * f18 ^ 5 *
        ((f3 ^ 8 * f18 ^ 3) * Ring.inverse (f3 ^ 8 * f18 ^ 3)) * (f18 * Ring.inverse f18) +
      X * (2 * (f6 ^ 4 * f9 ^ 7 * f3 ^ 40 * f18 ^ 8) *
          (f3 ^ 7 * Ring.inverse (f3 ^ 7)) * (f18 * Ring.inverse f18) +
        (f6 ^ 4 * f9 ^ 7 * f3 ^ 40 * f18 ^ 8) *
          ((f3 ^ 8 * f18 ^ 3) * Ring.inverse (f3 ^ 8 * f18 ^ 3)) *
          ((f6 * f9) * Ring.inverse (f6 * f9))) +
      X ^ 2 * (4 * (f6 ^ 3 * f9 ^ 4 * f3 ^ 41 * f18 ^ 11) *
          (f3 ^ 6 * Ring.inverse (f3 ^ 6)) * (f18 * Ring.inverse f18) +
        2 * (f6 ^ 3 * f9 ^ 4 * f3 ^ 41 * f18 ^ 11) *
          (f3 ^ 7 * Ring.inverse (f3 ^ 7)) * ((f6 * f9) * Ring.inverse (f6 * f9))) +
      X ^ 3 * (4 * (f6 ^ 2 * f9 * f3 ^ 42 * f18 ^ 14) *
        (f3 ^ 6 * Ring.inverse (f3 ^ 6)) * ((f6 * f9) * Ring.inverse (f6 * f9))) := by ring
  have hR : ((f6 ^ 4 * f9 ^ 8 * Ring.inverse (f3 ^ 8 * f18 ^ 4) +
        4 * (X ^ 3 * (f6 * f18 ^ 5 * Ring.inverse (f3 ^ 5 * f9)))) +
      X * (3 * (f6 ^ 3 * f9 ^ 5 * Ring.inverse (f3 ^ 7 * f18))) +
      X ^ 2 * (6 * (f6 ^ 2 * f9 ^ 2 * f18 ^ 2 * Ring.inverse (f3 ^ 6)))) *
      ((f3 ^ 8 * f18 ^ 3) * f3 ^ 7 * f3 ^ 6 * f18 * (f6 * f9) *
        (f3 ^ 8 * f18 ^ 4) * (f3 ^ 5 * f9) * (f3 ^ 7 * f18) * f3 ^ 6) =
      f6 ^ 5 * f9 ^ 10 * f3 ^ 39 * f18 ^ 5 *
        ((f3 ^ 8 * f18 ^ 4) * Ring.inverse (f3 ^ 8 * f18 ^ 4)) +
      X * (3 * (f6 ^ 4 * f9 ^ 7 * f3 ^ 40 * f18 ^ 8)) *
        ((f3 ^ 7 * f18) * Ring.inverse (f3 ^ 7 * f18)) +
      X ^ 2 * (6 * (f6 ^ 3 * f9 ^ 4 * f3 ^ 41 * f18 ^ 11)) *
        (f3 ^ 6 * Ring.inverse (f3 ^ 6)) +
      X ^ 3 * (4 * (f6 ^ 2 * f9 * f3 ^ 42 * f18 ^ 14)) *
        ((f3 ^ 5 * f9) * Ring.inverse (f3 ^ 5 * f9)) := by ring
  rw [hL, hR,
    Ring.mul_inverse_cancel _ ((hu3.pow 8).mul (hu18.pow 3)),
    Ring.mul_inverse_cancel _ hu18,
    Ring.mul_inverse_cancel _ (hu3.pow 7),
    Ring.mul_inverse_cancel _ (hu6.mul hu9),
    Ring.mul_inverse_cancel _ (hu3.pow 6),
    Ring.mul_inverse_cancel _ ((hu3.pow 8).mul (hu18.pow 4)),
    Ring.mul_inverse_cancel _ ((hu3.pow 7).mul hu18),
    Ring.mul_inverse_cancel _ ((hu3.pow 5).mul hu9)]
  ring

/-- **Lemma 2.6, Equation (4)** (`\label{lemmanadjiahmia}`, `\eqref{d3}`, line 210):
$\sum_{n \ge 0} \mathrm{RD}^{(4,9)}(6n+5) q^n = 6 \frac{f_2^2 f_3^2 f_6^2}{f_1^6}$. -/
theorem rd_four_nine_six_add_five_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 5) : R)) =
      (6 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 2 * eulerProd R 3 (NeZero.ne 3) ^ 2 *
        eulerProd R 6 (NeZero.ne 6) ^ 2 * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 6)) := by
  have h32 := dissect_three_two_three_part
    (eulerProd R 2 (NeZero.ne 2) ^ 4 * eulerProd R 3 (NeZero.ne 3) ^ 8 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 8 * eulerProd R 6 (NeZero.ne 6) ^ 4) +
      (4 : ℕ) • (X * (eulerProd R 2 (NeZero.ne 2) * eulerProd R 6 (NeZero.ne 6) ^ 5 *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 5 * eulerProd R 3 (NeZero.ne 3)))))
    ((3 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 3 * eulerProd R 3 (NeZero.ne 3) ^ 5 *
      Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 7 * eulerProd R 6 (NeZero.ne 6))))
    ((6 : ℕ) • (eulerProd R 2 (NeZero.ne 2) ^ 2 * eulerProd R 3 (NeZero.ne 3) ^ 2 *
      eulerProd R 6 (NeZero.ne 6) ^ 2 * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 6)))
  rw [← rd_four_nine_odd_three_dissected R] at h32
  have hmk : PowerSeries.mk (fun n ↦ (rd 4 9 (6 * n + 5) : R)) =
      dissect 3 2 (PowerSeries.mk fun n ↦ (rd 4 9 (2 * n + 1) : R)) := by
    ext n; simp only [coeff_dissect, coeff_mk]; congr 2; omega
  exact hmk.trans h32

end Lemma2_6

/-! ### Section 1 Lemma: Seven Preliminary Congruences for $\mathrm{RD}^{(4,9)}(n)$ -/

section Section1Lemma

/-- **Section 1 Lemma (1)** (Nadji and Ahmia 2024, line 121):
$\mathrm{RD}^{(4,9)}(4n+3) \equiv 0 \pmod{3}$ for all $n \ge 0$. -/
theorem rd_four_nine_four_add_three_mod_three (n : ℕ) :
    rd 4 9 (4 * n + 3) ≡ 0 [MOD 3] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hgf := powerSeriesMk_rd_eq (ZMod 3) (by decide : 0 < 4) (by decide : 0 < 9)
  have hf9 : eulerProd (ZMod 3) 9 (NeZero.ne 9) = eulerProd (ZMod 3) 3 (NeZero.ne 3) ^ 3 := by
    simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
      eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
  have hf36 : eulerProd (ZMod 3) 36 (NeZero.ne 36) = eulerProd (ZMod 3) 12 (NeZero.ne 12) ^ 3 := by
    simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
      eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 12)
  rw [hf9, hf36] at hgf
  set f1 := eulerProd (ZMod 3) 1 (NeZero.ne 1)
  set f2 := eulerProd (ZMod 3) 2 (NeZero.ne 2)
  set f3 := eulerProd (ZMod 3) 3 (NeZero.ne 3)
  set f4 := eulerProd (ZMod 3) 4 (NeZero.ne 4)
  set f6 := eulerProd (ZMod 3) 6 (NeZero.ne 6)
  set f12 := eulerProd (ZMod 3) 12 (NeZero.ne 12)
  have h12 : f3 ^ 3 * Ring.inverse f1 =
      f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4) :=
    eulerProd_three_cube_mul_inv_two_dissection (ZMod 3)
  have hgf_simp : PowerSeries.mk (fun k ↦ (rd 4 9 k : ZMod 3)) =
      expand 2 (NeZero.ne 2) (f2 ^ 4 * f3 ^ 2 * Ring.inverse (f1 ^ 2 * f6 ^ 4)) + X := by
    have hexp : expand 2 (NeZero.ne 2) (f2 ^ 4 * f3 ^ 2 * Ring.inverse (f1 ^ 2 * f6 ^ 4)) =
        f4 ^ 4 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12 ^ 4) := by
      dsimp only [f1, f2, f3, f4, f6, f12]
      simp only [map_mul, map_pow,
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
        expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 2)
          ((isUnit_eulerProd_pow 1 _ 2).mul (isUnit_eulerProd_pow 6 _ 4))]
    rw [hexp, hgf]
    have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 3) 1 _
    have hu2 : IsUnit f2 := isUnit_eulerProd (ZMod 3) 2 _
    have hu4 : IsUnit f4 := isUnit_eulerProd (ZMod 3) 4 _
    have hu12 : IsUnit f12 := isUnit_eulerProd (ZMod 3) 12 _
    clear_value f1 f2 f3 f4 f6 f12
    have hu_all : IsUnit (f1 * f12 ^ 3 * (f2 ^ 2 * f12 ^ 4) * f4) :=
      ((hu1.mul (hu12.pow 3)).mul ((hu2.pow 2).mul (hu12.pow 4))).mul hu4
    refine hu_all.mul_right_cancel ?_
    have hL : f3 ^ 3 * f4 * Ring.inverse (f1 * f12 ^ 3) *
        (f1 * f12 ^ 3 * (f2 ^ 2 * f12 ^ 4) * f4) =
        f4 ^ 2 * f2 ^ 2 * f12 ^ 4 * (f3 ^ 3 * Ring.inverse f1) * f1 *
          ((f1 * f12 ^ 3) * Ring.inverse (f1 * f12 ^ 3)) +
        f3 ^ 3 * f4 ^ 2 * f2 ^ 2 * f12 ^ 4 *
          ((f1 * f12 ^ 3) * Ring.inverse (f1 * f12 ^ 3)) *
          (1 - f1 * Ring.inverse f1) := by ring
    rw [hL, Ring.mul_inverse_cancel _ hu1, sub_self, mul_zero, add_zero,
      Ring.mul_inverse_cancel _ (hu1.mul (hu12.pow 3)), mul_one, h12]
    have hL2 : f4 ^ 2 * f2 ^ 2 * f12 ^ 4 *
        (f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4)) * f1 =
        f1 * (f4 ^ 5 * f6 ^ 2 * f12 ^ 3 * ((f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12)) +
          X * (f4 * f2 ^ 2 * f12 ^ 7 * (f4 * Ring.inverse f4))) := by ring
    have hR2 : (f4 ^ 4 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12 ^ 4) + X) *
        (f1 * f12 ^ 3 * (f2 ^ 2 * f12 ^ 4) * f4) =
        f1 * (f4 ^ 5 * f6 ^ 2 * f12 ^ 3 *
            ((f2 ^ 2 * f12 ^ 4) * Ring.inverse (f2 ^ 2 * f12 ^ 4)) +
          X * (f4 * f2 ^ 2 * f12 ^ 7)) := by ring
    rw [hL2, hR2,
      Ring.mul_inverse_cancel _ ((hu2.pow 2).mul hu12),
      Ring.mul_inverse_cancel _ hu4,
      Ring.mul_inverse_cancel _ ((hu2.pow 2).mul (hu12.pow 4)),
      mul_one, mul_one]
  have hc := congrArg (coeff (4 * n + 3)) hgf_simp
  simp only [coeff_mk, map_add, coeff_expand, coeff_X] at hc
  have hndvd2 : ¬ 2 ∣ 4 * n + 3 := by omega
  have hne1 : 4 * n + 3 ≠ 1 := by omega
  simpa [hndvd2, hne1] using hc

/-- **Section 1 Lemma (2)** (Nadji and Ahmia 2024, line 122):
$\mathrm{RD}^{(4,9)}(6n+2) \equiv 0 \pmod{2}$ for all $n \ge 0$. -/
theorem rd_four_nine_six_add_two_mod_two (n : ℕ) :
    rd 4 9 (6 * n + 2) ≡ 0 [MOD 2] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast]
  have hc := congrArg (coeff n) (rd_four_nine_six_add_two_gf ℤ)
  simp only [coeff_mk, nsmul_eq_mul, coeff_natCast_mul] at hc
  exact ⟨_, hc⟩

/-- **Section 1 Lemma (3)** (Nadji and Ahmia 2024, line 123):
$\mathrm{RD}^{(4,9)}(6n+3) \equiv 0 \pmod{3}$ for all $n \ge 0$. -/
theorem rd_four_nine_six_add_three_mod_three (n : ℕ) :
    rd 4 9 (6 * n + 3) ≡ 0 [MOD 3] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast]
  have h31 := dissect_three_one_three_part
    (eulerProd ℤ 2 (NeZero.ne 2) ^ 4 * eulerProd ℤ 3 (NeZero.ne 3) ^ 8 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 8 * eulerProd ℤ 6 (NeZero.ne 6) ^ 4) +
      (4 : ℕ) • (X * (eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 6 (NeZero.ne 6) ^ 5 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 5 * eulerProd ℤ 3 (NeZero.ne 3)))))
    ((3 : ℕ) • (eulerProd ℤ 2 (NeZero.ne 2) ^ 3 * eulerProd ℤ 3 (NeZero.ne 3) ^ 5 *
      Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 7 * eulerProd ℤ 6 (NeZero.ne 6))))
    ((6 : ℕ) • (eulerProd ℤ 2 (NeZero.ne 2) ^ 2 * eulerProd ℤ 3 (NeZero.ne 3) ^ 2 *
      eulerProd ℤ 6 (NeZero.ne 6) ^ 2 * Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 6)))
  rw [← rd_four_nine_odd_three_dissected ℤ] at h31
  have hc := congrArg (coeff n) h31
  simp only [coeff_dissect, coeff_mk, nsmul_eq_mul, coeff_natCast_mul] at hc
  have hidx : 2 * (3 * n + 1) + 1 = 6 * n + 3 := by omega
  rw [hidx] at hc
  exact ⟨_, hc⟩

/-- **Section 1 Lemma (4)** (Nadji and Ahmia 2024, line 124):
$\mathrm{RD}^{(4,9)}(6n+4) \equiv 0 \pmod{4}$ for all $n \ge 0$. -/
theorem rd_four_nine_six_add_four_mod_four (n : ℕ) :
    rd 4 9 (6 * n + 4) ≡ 0 [MOD 4] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast]
  have hc := congrArg (coeff n) (rd_four_nine_six_add_four_gf ℤ)
  simp only [coeff_mk, nsmul_eq_mul, coeff_natCast_mul] at hc
  exact ⟨_, hc⟩

/-- **Section 1 Lemma (5)** (Nadji and Ahmia 2024, line 125):
$\mathrm{RD}^{(4,9)}(6n+5) \equiv 0 \pmod{6}$ for all $n \ge 0$. -/
theorem rd_four_nine_six_add_five_mod_six (n : ℕ) :
    rd 4 9 (6 * n + 5) ≡ 0 [MOD 6] := by
  rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast]
  have hc := congrArg (coeff n) (rd_four_nine_six_add_five_gf ℤ)
  simp only [coeff_mk, nsmul_eq_mul, coeff_natCast_mul] at hc
  exact ⟨_, hc⟩

/-- **Section 1 Lemma (6)** (Nadji and Ahmia 2024, line 126):
$\mathrm{RD}^{(4,9)}(6n+7) \equiv 0 \pmod{12}$ for all $n \ge 0$. -/
theorem rd_four_nine_six_add_seven_mod_twelve (n : ℕ) :
    rd 4 9 (6 * n + 7) ≡ 0 [MOD 12] := by
  have h30 := dissect_three_zero_three_part
    (eulerProd ℤ 2 (NeZero.ne 2) ^ 4 * eulerProd ℤ 3 (NeZero.ne 3) ^ 8 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 8 * eulerProd ℤ 6 (NeZero.ne 6) ^ 4) +
      (4 : ℕ) • (X * (eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 6 (NeZero.ne 6) ^ 5 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 5 * eulerProd ℤ 3 (NeZero.ne 3)))))
    ((3 : ℕ) • (eulerProd ℤ 2 (NeZero.ne 2) ^ 3 * eulerProd ℤ 3 (NeZero.ne 3) ^ 5 *
      Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 7 * eulerProd ℤ 6 (NeZero.ne 6))))
    ((6 : ℕ) • (eulerProd ℤ 2 (NeZero.ne 2) ^ 2 * eulerProd ℤ 3 (NeZero.ne 3) ^ 2 *
      eulerProd ℤ 6 (NeZero.ne 6) ^ 2 * Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 6)))
  rw [← rd_four_nine_odd_three_dissected ℤ] at h30
  have hgf_61 : PowerSeries.mk (fun k ↦ (rd 4 9 (6 * k + 1) : ℤ)) =
      eulerProd ℤ 2 (NeZero.ne 2) ^ 4 * eulerProd ℤ 3 (NeZero.ne 3) ^ 8 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 8 * eulerProd ℤ 6 (NeZero.ne 6) ^ 4) +
      (4 : ℕ) • (X * (eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 6 (NeZero.ne 6) ^ 5 *
        Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 5 * eulerProd ℤ 3 (NeZero.ne 3)))) := by
    have hmk : PowerSeries.mk (fun k ↦ (rd 4 9 (6 * k + 1) : ℤ)) =
        dissect 3 0 (PowerSeries.mk fun k ↦ (rd 4 9 (2 * k + 1) : ℤ)) := by
      ext k; simp only [coeff_dissect, coeff_mk]; congr 2; omega
    exact hmk.trans h30
  have hmod4 : rd 4 9 (6 * n + 7) ≡ 0 [MOD 4] := by
    rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) hgf_61
    have hmk4 : PowerSeries.map (Int.castRingHom (ZMod 4))
        (PowerSeries.mk fun k ↦ (rd 4 9 (6 * k + 1) : ℤ)) =
        PowerSeries.mk fun k ↦ (rd 4 9 (6 * k + 1) : ZMod 4) := by ext k; simp
    rw [hmk4] at h4
    simp only [map_add, map_mul, map_pow, map_nsmul, map_X, map_eulerProd,
      map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 1 _ 8).mul (isUnit_eulerProd_pow 6 _ 4)),
      map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 1 _ 5).mul (isUnit_eulerProd ℤ 3 _))] at h4
    have hf2_4 : eulerProd (ZMod 4) 2 (NeZero.ne 2) ^ 4 =
        eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 8 := by
      have h := eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
      have hsq := congrArg (· ^ 2) h
      simpa only [← pow_mul, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using hsq
    have hf6_4 : eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 4 =
        eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 := by
      have h := eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
      have hsq := congrArg (· ^ 2) h
      simpa only [← pow_mul, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using hsq
    rw [hf2_4, hf6_4] at h4
    have h4_zero : ((4 : ℕ) : (ZMod 4)⟦X⟧) = 0 := by
      change PowerSeries.C (4 : ZMod 4) = 0; rw [show (4 : ZMod 4) = 0 from rfl, map_zero]
    have hsimp4 : eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 8 *
        eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8 *
        Ring.inverse (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 8 *
          eulerProd (ZMod 4) 3 (NeZero.ne 3) ^ 8) +
        (4 : ℕ) • (X * (eulerProd (ZMod 4) 2 (NeZero.ne 2) *
          eulerProd (ZMod 4) 6 (NeZero.ne 6) ^ 5 *
          Ring.inverse (eulerProd (ZMod 4) 1 (NeZero.ne 1) ^ 5 *
            eulerProd (ZMod 4) 3 (NeZero.ne 3)))) = 1 := by
      rw [Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 1 _ 8).mul
        (isUnit_eulerProd_pow 3 _ 8)), nsmul_eq_mul, h4_zero, zero_mul, add_zero]
    rw [hsimp4] at h4
    have hc := congrArg (coeff (n + 1)) h4
    simp only [coeff_mk, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    have hidx : 6 * (n + 1) + 1 = 6 * n + 7 := by omega
    rwa [hidx] at hc
  have hmod3 : rd 4 9 (6 * n + 7) ≡ 0 [MOD 3] := by
    rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 3))) hgf_61
    have hmk3 : PowerSeries.map (Int.castRingHom (ZMod 3))
        (PowerSeries.mk fun k ↦ (rd 4 9 (6 * k + 1) : ℤ)) =
        PowerSeries.mk fun k ↦ (rd 4 9 (6 * k + 1) : ZMod 3) := by ext k; simp
    rw [hmk3] at h3
    simp only [map_add, map_mul, map_pow, map_nsmul, map_X, map_eulerProd,
      map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 1 _ 8).mul (isUnit_eulerProd_pow 6 _ 4)),
      map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 1 _ 5).mul (isUnit_eulerProd ℤ 3 _))] at h3
    set f1 := eulerProd (ZMod 3) 1 (NeZero.ne 1)
    set f2 := eulerProd (ZMod 3) 2 (NeZero.ne 2)
    set f3 := eulerProd (ZMod 3) 3 (NeZero.ne 3)
    set f6 := eulerProd (ZMod 3) 6 (NeZero.ne 6)
    set f9 := eulerProd (ZMod 3) 9 (NeZero.ne 9)
    set f18 := eulerProd (ZMod 3) 18 (NeZero.ne 18)
    have hf3 : f3 = f1 ^ 3 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
    have hf6 : f6 = f2 ^ 3 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    have hf9 : f9 = f3 ^ 3 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
    have hf18 : f18 = f6 ^ 3 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 6)
    have h21 : f2 * Ring.inverse (f1 ^ 2) =
        f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) +
          (2 : ℕ) • (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) +
          (4 : ℕ) • (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6))) :=
      eulerProd_two_mul_inv_one_sq_three_dissection (ZMod 3)
    have hexpF : expand 3 (NeZero.ne 3) (f1 ^ 16 * Ring.inverse (f2 ^ 8) +
          X * (f2 ^ 16 * Ring.inverse (f1 ^ 8))) =
        f3 ^ 16 * Ring.inverse (f6 ^ 8) + X ^ 3 * (f6 ^ 16 * Ring.inverse (f3 ^ 8)) := by
      dsimp only [f1, f2, f3, f6]
      simp only [map_add, map_mul, map_pow, expand_X,
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd_pow 2 _ 8),
        expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd_pow 1 _ 8)]
    have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 3) 1 _
    have hu2 : IsUnit f2 := isUnit_eulerProd (ZMod 3) 2 _
    have hu3 : IsUnit f3 := isUnit_eulerProd (ZMod 3) 3 _
    have hu6 : IsUnit f6 := isUnit_eulerProd (ZMod 3) 6 _
    have hu18 : IsUnit f18 := isUnit_eulerProd (ZMod 3) 18 _
    clear_value f1 f2 f3 f6 f9 f18
    set F : (ZMod 3)⟦X⟧ := f1 ^ 16 * Ring.inverse (f2 ^ 8) + X * (f2 ^ 16 * Ring.inverse (f1 ^ 8))
    have h4_eq : (4 : (ZMod 3)⟦X⟧) = 1 := by
      change PowerSeries.C (4 : ZMod 3) = 1; rw [show (4 : ZMod 3) = 1 from rfl, map_one]
    have hgf_eq_F : PowerSeries.mk (fun k ↦ (rd 4 9 (6 * k + 1) : ZMod 3)) = F := by
      rw [h3]
      have hu_all : IsUnit ((f1 ^ 8 * f6 ^ 4) * (f1 ^ 5 * f3) * (f2 ^ 8) * (f1 ^ 8)) :=
        ((((hu1.pow 8).mul (hu6.pow 4)).mul ((hu1.pow 5).mul hu3)).mul (hu2.pow 8)).mul
          (hu1.pow 8)
      refine hu_all.mul_right_cancel ?_
      simp only [nsmul_eq_mul, Nat.cast_ofNat, F]
      rw [h4_eq, one_mul]
      have hL : (f2 ^ 4 * f3 ^ 8 * Ring.inverse (f1 ^ 8 * f6 ^ 4) +
            X * (f2 * f6 ^ 5 * Ring.inverse (f1 ^ 5 * f3))) *
          ((f1 ^ 8 * f6 ^ 4) * (f1 ^ 5 * f3) * f2 ^ 8 * f1 ^ 8) =
          f1 ^ 13 * f2 ^ 12 * f3 ^ 9 *
            ((f1 ^ 8 * f6 ^ 4) * Ring.inverse (f1 ^ 8 * f6 ^ 4)) +
          X * (f1 ^ 16 * f2 ^ 9 * f6 ^ 9) *
            ((f1 ^ 5 * f3) * Ring.inverse (f1 ^ 5 * f3)) := by ring
      have hR : (f1 ^ 16 * Ring.inverse (f2 ^ 8) + X * (f2 ^ 16 * Ring.inverse (f1 ^ 8))) *
          ((f1 ^ 8 * f6 ^ 4) * (f1 ^ 5 * f3) * f2 ^ 8 * f1 ^ 8) =
          f1 ^ 37 * f3 * f6 ^ 4 * (f2 ^ 8 * Ring.inverse (f2 ^ 8)) +
          X * (f1 ^ 13 * f2 ^ 24 * f3 * f6 ^ 4) * (f1 ^ 8 * Ring.inverse (f1 ^ 8)) := by ring
      rw [hL, hR,
        Ring.mul_inverse_cancel _ ((hu1.pow 8).mul (hu6.pow 4)),
        Ring.mul_inverse_cancel _ ((hu1.pow 5).mul hu3),
        Ring.mul_inverse_cancel _ (hu2.pow 8),
        Ring.mul_inverse_cancel _ (hu1.pow 8),
        mul_one, mul_one, mul_one, mul_one]
      calc f1 ^ 13 * f2 ^ 12 * f3 ^ 9 + X * (f1 ^ 16 * f2 ^ 9 * f6 ^ 9)
          = f1 ^ 13 * (f2 ^ 3) ^ 4 * f3 ^ 9 + X * (f1 ^ 16 * (f2 ^ 3) ^ 3 * f6 ^ 9) := by ring
        _ = f1 ^ 13 * f6 ^ 4 * (f1 ^ 3) ^ 9 + X * (f1 ^ 16 * f6 ^ 3 * f6 ^ 9) := by
            rw [hf6, hf3]
        _ = f1 ^ 37 * (f1 ^ 3) * f6 ^ 4 + X * (f1 ^ 13 * (f1 ^ 3) * f6 ^ 4 * f6 ^ 8) := by ring
        _ = f1 ^ 37 * f3 * f6 ^ 4 + X * (f1 ^ 13 * f2 ^ 24 * f3 * f6 ^ 4) := by
            rw [← hf3, show f6 ^ 8 = (f2 ^ 3) ^ 8 by rw [hf6], show (f2 ^ 3) ^ 8 = f2 ^ 24 by ring]
            ring
    have hF_self : F = expand 3 (NeZero.ne 3) F := by
      have hexpF' : expand 3 (NeZero.ne 3) F =
          f3 ^ 16 * Ring.inverse (f6 ^ 8) + X ^ 3 * (f6 ^ 16 * Ring.inverse (f3 ^ 8)) := hexpF
      rw [hexpF']
      have hu_all : IsUnit (f1 ^ 10 * f2 ^ 9 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3) :=
        ((((hu1.pow 10).mul (hu2.pow 9)).mul (hu3.pow 8)).mul (hu6.pow 8)).mul (hu18.pow 3)
      refine hu_all.mul_right_cancel ?_
      have hL : F * (f1 ^ 10 * f2 ^ 9 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3) =
          (f2 * Ring.inverse (f1 ^ 2)) *
            (f1 ^ 28 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 * (f2 ^ 8 * Ring.inverse (f2 ^ 8)) +
              X * (f1 ^ 4 * f2 ^ 24 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 *
                (f1 ^ 8 * Ring.inverse (f1 ^ 8)))) := by
        dsimp only [F]
        have : (f1 ^ 16 * Ring.inverse (f2 ^ 8) + X * (f2 ^ 16 * Ring.inverse (f1 ^ 8))) *
            (f1 ^ 10 * f2 ^ 9 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3) =
            (f2 * Ring.inverse (f1 ^ 2)) *
              (f1 ^ 28 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 * (f2 ^ 8 * Ring.inverse (f2 ^ 8)) +
                X * (f1 ^ 4 * f2 ^ 24 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 *
                  (f1 ^ 8 * Ring.inverse (f1 ^ 8)))) +
            (f1 ^ 26 * f2 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 * (f2 ^ 8 * Ring.inverse (f2 ^ 8)) +
              X * (f1 ^ 2 * f2 ^ 25 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 *
                (f1 ^ 8 * Ring.inverse (f1 ^ 8)))) *
              (1 - f1 ^ 2 * Ring.inverse (f1 ^ 2)) := by ring
        rw [this, Ring.mul_inverse_cancel _ (hu1.pow 2), sub_self, mul_zero, add_zero]
      rw [hL, Ring.mul_inverse_cancel _ (hu2.pow 8),
        Ring.mul_inverse_cancel _ (hu1.pow 8), mul_one, mul_one, h21]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      have hL2 : (f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) +
            2 * (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) +
            4 * (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6)))) *
          (f1 ^ 28 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3 +
            X * (f1 ^ 4 * f2 ^ 24 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3)) =
          f1 ^ 28 * f6 ^ 12 * f9 ^ 6 * ((f3 ^ 8 * f18 ^ 3) * Ring.inverse (f3 ^ 8 * f18 ^ 3)) +
          X * (2 * f1 ^ 28 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 * (f3 ^ 7 * Ring.inverse (f3 ^ 7)) +
            f1 ^ 4 * f2 ^ 24 * f6 ^ 12 * f9 ^ 6 *
              ((f3 ^ 8 * f18 ^ 3) * Ring.inverse (f3 ^ 8 * f18 ^ 3))) +
          X ^ 2 * (4 * f1 ^ 28 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6 * (f3 ^ 6 * Ring.inverse (f3 ^ 6)) +
            2 * f1 ^ 4 * f2 ^ 24 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 *
              (f3 ^ 7 * Ring.inverse (f3 ^ 7))) +
          X ^ 3 * (4 * f1 ^ 4 * f2 ^ 24 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6 *
            (f3 ^ 6 * Ring.inverse (f3 ^ 6))) := by ring
      have hR2 : (f3 ^ 16 * Ring.inverse (f6 ^ 8) + X ^ 3 * (f6 ^ 16 * Ring.inverse (f3 ^ 8))) *
          (f1 ^ 10 * f2 ^ 9 * f3 ^ 8 * f6 ^ 8 * f18 ^ 3) =
          f1 ^ 10 * f2 ^ 9 * f3 ^ 24 * f18 ^ 3 * (f6 ^ 8 * Ring.inverse (f6 ^ 8)) +
          X ^ 3 * (f1 ^ 10 * f2 ^ 9 * f6 ^ 24 * f18 ^ 3 * (f3 ^ 8 * Ring.inverse (f3 ^ 8))) := by
        ring
      rw [hL2, hR2,
        Ring.mul_inverse_cancel _ ((hu3.pow 8).mul (hu18.pow 3)),
        Ring.mul_inverse_cancel _ (hu3.pow 7),
        Ring.mul_inverse_cancel _ (hu3.pow 6),
        Ring.mul_inverse_cancel _ (hu6.pow 8),
        Ring.mul_inverse_cancel _ (hu3.pow 8),
        mul_one, mul_one, mul_one, mul_one, mul_one, mul_one]
      have h3_zero : (3 : (ZMod 3)⟦X⟧) = 0 := by
        change PowerSeries.C (3 : ZMod 3) = 0; rw [show (3 : ZMod 3) = 0 from rfl, map_zero]
      have h6_zero : (6 : (ZMod 3)⟦X⟧) = 0 := by
        change PowerSeries.C (6 : ZMod 3) = 0; rw [show (6 : ZMod 3) = 0 from rfl, map_zero]
      have hX1 : 2 * f1 ^ 28 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 +
          f1 ^ 4 * f2 ^ 24 * f6 ^ 12 * f9 ^ 6 = 0 := by
        have hd : f1 ^ 28 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 =
            f1 ^ 4 * f2 ^ 24 * f6 ^ 12 * f9 ^ 6 := by
          rw [hf18, hf9, hf3, hf6]; ring
        calc 2 * f1 ^ 28 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 +
              f1 ^ 4 * f2 ^ 24 * f6 ^ 12 * f9 ^ 6
            = 2 * (f1 ^ 28 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3) +
                f1 ^ 4 * f2 ^ 24 * f6 ^ 12 * f9 ^ 6 := by ring
          _ = (3 : (ZMod 3)⟦X⟧) * (f1 ^ 4 * f2 ^ 24 * f6 ^ 12 * f9 ^ 6) := by rw [hd]; ring
          _ = 0 := by rw [h3_zero, zero_mul]
      have hX2 : 4 * f1 ^ 28 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6 +
          2 * f1 ^ 4 * f2 ^ 24 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 = 0 := by
        have hd : f1 ^ 28 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6 =
            f1 ^ 4 * f2 ^ 24 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 := by
          rw [hf18, hf9, hf3, hf6]; ring
        calc 4 * f1 ^ 28 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6 +
              2 * f1 ^ 4 * f2 ^ 24 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3
            = 4 * (f1 ^ 28 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6) +
                2 * f1 ^ 4 * f2 ^ 24 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3 := by ring
          _ = (6 : (ZMod 3)⟦X⟧) * (f1 ^ 4 * f2 ^ 24 * f3 * f6 ^ 11 * f9 ^ 3 * f18 ^ 3) := by
                rw [hd]; ring
          _ = 0 := by rw [h6_zero, zero_mul]
      have hX3 : 4 * f1 ^ 4 * f2 ^ 24 * f3 ^ 2 * f6 ^ 10 * f18 ^ 6 =
          f1 ^ 10 * f2 ^ 9 * f6 ^ 24 * f18 ^ 3 := by
        rw [h4_eq, one_mul, hf18, hf3, hf6]; ring
      have hC0 : f1 ^ 28 * f6 ^ 12 * f9 ^ 6 = f1 ^ 10 * f2 ^ 9 * f3 ^ 24 * f18 ^ 3 := by
        rw [hf18, hf9, hf3, hf6]; ring
      rw [hC0, hX1, hX2, hX3]; ring
    have hF_zero : ∀ m : ℕ, 1 ≤ m → coeff m F = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm1
        have hcF := congrArg (coeff m) hF_self
        rw [coeff_expand] at hcF
        split_ifs at hcF with hd3
        · obtain ⟨q, rfl⟩ := hd3
          rw [Nat.mul_div_cancel_left q (by decide)] at hcF
          exact hcF.trans (ih q (by omega) (by omega))
        · exact hcF
    have hc := congrArg (coeff (n + 1)) hgf_eq_F
    rw [coeff_mk] at hc
    have hidx : 6 * (n + 1) + 1 = 6 * n + 7 := by omega
    rw [hidx] at hc
    exact hc.trans (hF_zero (n + 1) (by omega))
  rw [Nat.modEq_zero_iff_dvd]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (Nat.modEq_zero_iff_dvd.mp hmod4)
    (Nat.modEq_zero_iff_dvd.mp hmod3)

/-- **Section 1 Lemma (7)** (Nadji and Ahmia 2024, line 127):
$\mathrm{RD}^{(4,9)}(8n+5) \equiv 0 \pmod{6}$ for all $n \ge 0$. -/
theorem rd_four_nine_eight_add_five_mod_six (n : ℕ) :
    rd 4 9 (8 * n + 5) ≡ 0 [MOD 6] := by
  have hmod3 : rd 4 9 (8 * n + 5) ≡ 0 [MOD 3] := by
    rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hgf := powerSeriesMk_rd_eq (ZMod 3) (by decide : 0 < 4) (by decide : 0 < 9)
    have hf9 : eulerProd (ZMod 3) 9 (NeZero.ne 9) = eulerProd (ZMod 3) 3 (NeZero.ne 3) ^ 3 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
    have hf36 : eulerProd (ZMod 3) 36 (NeZero.ne 36) =
        eulerProd (ZMod 3) 12 (NeZero.ne 12) ^ 3 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_three (by decide : 1 ≤ 1) (by decide : 1 ≤ 12)
    rw [hf9, hf36] at hgf
    set f1 := eulerProd (ZMod 3) 1 (NeZero.ne 1)
    set f2 := eulerProd (ZMod 3) 2 (NeZero.ne 2)
    set f3 := eulerProd (ZMod 3) 3 (NeZero.ne 3)
    set f4 := eulerProd (ZMod 3) 4 (NeZero.ne 4)
    set f6 := eulerProd (ZMod 3) 6 (NeZero.ne 6)
    set f12 := eulerProd (ZMod 3) 12 (NeZero.ne 12)
    have h12 : f3 ^ 3 * Ring.inverse f1 =
        f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4) :=
      eulerProd_three_cube_mul_inv_two_dissection (ZMod 3)
    have hgf_simp : PowerSeries.mk (fun k ↦ (rd 4 9 k : ZMod 3)) =
        expand 2 (NeZero.ne 2) (f2 ^ 4 * f3 ^ 2 * Ring.inverse (f1 ^ 2 * f6 ^ 4)) + X := by
      have hexp : expand 2 (NeZero.ne 2) (f2 ^ 4 * f3 ^ 2 * Ring.inverse (f1 ^ 2 * f6 ^ 4)) =
          f4 ^ 4 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12 ^ 4) := by
        dsimp only [f1, f2, f3, f4, f6, f12]
        simp only [map_mul, map_pow,
          expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide),
          expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
          expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (by decide),
          expand_eulerProd_eq (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) (by decide),
          expand_ringInverse_of_isUnit (NeZero.ne 2)
            ((isUnit_eulerProd_pow 1 _ 2).mul (isUnit_eulerProd_pow 6 _ 4))]
      rw [hexp, hgf]
      have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 3) 1 _
      have hu2 : IsUnit f2 := isUnit_eulerProd (ZMod 3) 2 _
      have hu4 : IsUnit f4 := isUnit_eulerProd (ZMod 3) 4 _
      have hu12 : IsUnit f12 := isUnit_eulerProd (ZMod 3) 12 _
      clear_value f1 f2 f3 f4 f6 f12
      have hu_all : IsUnit (f1 * f12 ^ 3 * (f2 ^ 2 * f12 ^ 4) * f4) :=
        ((hu1.mul (hu12.pow 3)).mul ((hu2.pow 2).mul (hu12.pow 4))).mul hu4
      refine hu_all.mul_right_cancel ?_
      have hL : f3 ^ 3 * f4 * Ring.inverse (f1 * f12 ^ 3) *
          (f1 * f12 ^ 3 * (f2 ^ 2 * f12 ^ 4) * f4) =
          f4 ^ 2 * f2 ^ 2 * f12 ^ 4 * (f3 ^ 3 * Ring.inverse f1) * f1 *
            ((f1 * f12 ^ 3) * Ring.inverse (f1 * f12 ^ 3)) +
          f3 ^ 3 * f4 ^ 2 * f2 ^ 2 * f12 ^ 4 *
            ((f1 * f12 ^ 3) * Ring.inverse (f1 * f12 ^ 3)) *
            (1 - f1 * Ring.inverse f1) := by ring
      rw [hL, Ring.mul_inverse_cancel _ hu1, sub_self, mul_zero, add_zero,
        Ring.mul_inverse_cancel _ (hu1.mul (hu12.pow 3)), mul_one, h12]
      have hL2 : f4 ^ 2 * f2 ^ 2 * f12 ^ 4 *
          (f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4)) * f1 =
          f1 * (f4 ^ 5 * f6 ^ 2 * f12 ^ 3 * ((f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12)) +
            X * (f4 * f2 ^ 2 * f12 ^ 7 * (f4 * Ring.inverse f4))) := by ring
      have hR2 : (f4 ^ 4 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12 ^ 4) + X) *
          (f1 * f12 ^ 3 * (f2 ^ 2 * f12 ^ 4) * f4) =
          f1 * (f4 ^ 5 * f6 ^ 2 * f12 ^ 3 *
              ((f2 ^ 2 * f12 ^ 4) * Ring.inverse (f2 ^ 2 * f12 ^ 4)) +
            X * (f4 * f2 ^ 2 * f12 ^ 7)) := by ring
      rw [hL2, hR2,
        Ring.mul_inverse_cancel _ ((hu2.pow 2).mul hu12),
        Ring.mul_inverse_cancel _ hu4,
        Ring.mul_inverse_cancel _ ((hu2.pow 2).mul (hu12.pow 4)),
        mul_one, mul_one]
    have hc := congrArg (coeff (8 * n + 5)) hgf_simp
    simp only [coeff_mk, map_add, coeff_expand, coeff_X] at hc
    have hndvd2 : ¬ 2 ∣ 8 * n + 5 := by omega
    have hne1 : 8 * n + 5 ≠ 1 := by omega
    simpa [hndvd2, hne1] using hc
  have hmod2 : rd 4 9 (8 * n + 5) ≡ 0 [MOD 2] := by
    rw [Nat.modEq_zero_iff_dvd, ← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hodd := (rd_four_nine_even_and_odd_gf (ZMod 2)).2
    set f1 := eulerProd (ZMod 2) 1 (NeZero.ne 1)
    set f2 := eulerProd (ZMod 2) 2 (NeZero.ne 2)
    set f3 := eulerProd (ZMod 2) 3 (NeZero.ne 3)
    set f6 := eulerProd (ZMod 2) 6 (NeZero.ne 6)
    set f9 := eulerProd (ZMod 2) 9 (NeZero.ne 9)
    set f12 := eulerProd (ZMod 2) 12 (NeZero.ne 12)
    set f18 := eulerProd (ZMod 2) 18 (NeZero.ne 18)
    set f36 := eulerProd (ZMod 2) 36 (NeZero.ne 36)
    have hf2 : f2 = f1 ^ 2 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
    have hf6 : f6 = f3 ^ 2 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
    have hf18 : f18 = f9 ^ 2 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 9)
    have hf12 : f12 = f6 ^ 2 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 6)
    have hf36 : f36 = f18 ^ 2 := by
      simpa only [pow_one, Nat.reducePow, Nat.reduceSub, Nat.mul_one] using
        eulerProd_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 1) (by decide : 1 ≤ 18)
    have h12_exp : f9 ^ 3 * Ring.inverse f3 =
        f12 ^ 3 * f18 ^ 2 * Ring.inverse (f6 ^ 2 * f36) + X ^ 3 * (f36 ^ 3 * Ring.inverse f12) := by
      have h := congrArg (expand 3 (NeZero.ne 3))
        (eulerProd_three_cube_mul_inv_two_dissection (ZMod 2))
      simp only [map_add, map_mul, map_pow, expand_X,
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 1) (NeZero.ne 3) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide),
        expand_eulerProd_eq (NeZero.ne 3) (NeZero.ne 12) (NeZero.ne 36) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd (ZMod 2) 1 _),
        expand_ringInverse_of_isUnit (NeZero.ne 3)
          ((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd (ZMod 2) 12 _)),
        expand_ringInverse_of_isUnit (NeZero.ne 3) (isUnit_eulerProd (ZMod 2) 4 _)] at h
      exact h
    have hexp6 : expand 6 (NeZero.ne 6) (f1 ^ 4) = f6 ^ 4 := by
      dsimp only [f1, f6]
      simp only [map_pow, expand_eulerProd_eq (NeZero.ne 6) (NeZero.ne 1) (NeZero.ne 6) (by decide)]
    have hexp12 : expand 12 (NeZero.ne 12) (f3 ^ 3 * Ring.inverse f1) =
        f36 ^ 3 * Ring.inverse f12 := by
      dsimp only [f1, f3, f12, f36]
      simp only [map_mul, map_pow,
        expand_eulerProd_eq (NeZero.ne 12) (NeZero.ne 3) (NeZero.ne 36) (by decide),
        expand_ringInverse_of_isUnit (NeZero.ne 12) (isUnit_eulerProd (ZMod 2) 1 _),
        expand_eulerProd_eq (NeZero.ne 12) (NeZero.ne 1) (NeZero.ne 12) (by decide)]
    have hsimp2 : PowerSeries.mk (fun k ↦ (rd 4 9 (2 * k + 1) : ZMod 2)) =
        1 + X * expand 6 (NeZero.ne 6) (f1 ^ 4) +
          X ^ 4 * expand 12 (NeZero.ne 12) (f3 ^ 3 * Ring.inverse f1) := by
      rw [hodd, hexp6, hexp12]
      have hu1 : IsUnit f1 := isUnit_eulerProd (ZMod 2) 1 _
      have hu3 : IsUnit f3 := isUnit_eulerProd (ZMod 2) 3 _
      have hu6 : IsUnit f6 := isUnit_eulerProd (ZMod 2) 6 _
      have hu9 : IsUnit f9 := isUnit_eulerProd (ZMod 2) 9 _
      have hu12 : IsUnit f12 := isUnit_eulerProd (ZMod 2) 12 _
      have hu18 : IsUnit f18 := isUnit_eulerProd (ZMod 2) 18 _
      have hu36 : IsUnit f36 := isUnit_eulerProd (ZMod 2) 36 _
      have hu_all : IsUnit ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) :=
        (((((hu1.pow 2).mul hu18).mul (((hu1.pow 2).mul hu6).mul hu9)).mul hu3).mul
          ((hu6.pow 2).mul hu36)).mul hu12
      clear_value f1 f2 f3 f6 f9 f12 f18 f36
      refine hu_all.mul_right_cancel ?_
      have hL : (f2 * f9 ^ 2 * Ring.inverse (f1 ^ 2 * f18) +
            X * (f2 * f3 * f18 ^ 2 * Ring.inverse (f1 ^ 2 * f6 * f9))) *
          ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) =
          f2 * f9 ^ 2 * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 *
            ((f1 ^ 2 * f18) * Ring.inverse (f1 ^ 2 * f18)) +
          X * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 *
            (f9 ^ 3 * Ring.inverse f3)) *
            ((f1 ^ 2 * f6 * f9) * Ring.inverse (f1 ^ 2 * f6 * f9)) := by
        have h1 : (f2 * f9 ^ 2 * Ring.inverse (f1 ^ 2 * f18) +
              X * (f2 * f3 * f18 ^ 2 * Ring.inverse (f1 ^ 2 * f6 * f9))) *
            ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) =
            f2 * f9 ^ 2 * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 *
              ((f1 ^ 2 * f18) * Ring.inverse (f1 ^ 2 * f18)) +
            X * (f2 * f3 ^ 2 * f18 ^ 2 * (f1 ^ 2 * f18) * (f6 ^ 2 * f36) * f12) *
              ((f1 ^ 2 * f6 * f9) * Ring.inverse (f1 ^ 2 * f6 * f9)) := by ring
        have h2 : f2 * f3 ^ 2 * f18 ^ 2 * (f1 ^ 2 * f18) * (f6 ^ 2 * f36) * f12 =
            (f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 *
              (f9 ^ 3 * Ring.inverse f3) := by
          have h3inv : (f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 *
              (f9 ^ 3 * Ring.inverse f3) =
              (f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * (f6 ^ 2 * f36) * f12 * f9 ^ 3 *
                (f3 * Ring.inverse f3) := by ring
          rw [h3inv, Ring.mul_inverse_cancel _ hu3, mul_one, hf2, hf6, hf18]; ring
        rw [h1, h2]
      rw [hL,
        Ring.mul_inverse_cancel _ ((hu1.pow 2).mul hu18),
        Ring.mul_inverse_cancel _ (((hu1.pow 2).mul hu6).mul hu9),
        h12_exp]
      have hL2 : f2 * f9 ^ 2 * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 * 1 +
          X * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 *
            (f12 ^ 3 * f18 ^ 2 * Ring.inverse (f6 ^ 2 * f36) +
              X ^ 3 * (f36 ^ 3 * Ring.inverse f12))) * 1 =
          f2 * f9 ^ 2 * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 +
          X * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * f12 ^ 4 * f18 ^ 2 *
            ((f6 ^ 2 * f36) * Ring.inverse (f6 ^ 2 * f36))) +
          X ^ 4 * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f36 ^ 3 *
            (f12 * Ring.inverse f12)) := by
        ring
      have hR2 : (1 + X * f6 ^ 4 + X ^ 4 * (f36 ^ 3 * Ring.inverse f12)) *
          ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) =
          1 * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) +
          X * (f6 ^ 4 * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12)) +
          X ^ 4 * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f36 ^ 3 *
            (f12 * Ring.inverse f12)) := by ring
      rw [hL2, hR2,
        Ring.mul_inverse_cancel _ ((hu6.pow 2).mul hu36),
        Ring.mul_inverse_cancel _ hu12, mul_one, mul_one]
      have hC : f2 * f9 ^ 2 * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12 =
          1 * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) := by
        rw [hf2, hf18]; ring
      have hX1 : (f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * f12 ^ 4 * f18 ^ 2 =
          f6 ^ 4 * ((f1 ^ 2 * f18) * (f1 ^ 2 * f6 * f9) * f3 * (f6 ^ 2 * f36) * f12) := by
        rw [hf36, hf12]; ring
      rw [hC, hX1]
    have hc := congrArg (coeff (4 * n + 2)) hsimp2
    simp only [coeff_mk, map_add, coeff_one] at hc
    have hidx : 2 * (4 * n + 2) + 1 = 8 * n + 5 := by omega
    rw [hidx] at hc
    have h0 : (if 4 * n + 2 = 0 then (1 : ZMod 2) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ by omega
    have h1 : coeff (4 * n + 2) (X * expand 6 (NeZero.ne 6) (f1 ^ 4)) = 0 := by
      rw [coeff_mul, Finset.sum_eq_zero]
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 1
      · have hndvd6 : ¬ 6 ∣ p.2 := by omega
        rw [coeff_expand, ite_eq_right (fun h ↦ False.elim (hndvd6 h)), mul_zero]
      · simp [coeff_X, hp1]
    have h4 : coeff (4 * n + 2) (X ^ 4 * expand 12 (NeZero.ne 12) (f3 ^ 3 * Ring.inverse f1)) =
        0 := by
      rw [coeff_mul, Finset.sum_eq_zero]
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 4
      · have hndvd12 : ¬ 12 ∣ p.2 := by omega
        rw [coeff_expand, ite_eq_right (fun h ↦ False.elim (hndvd12 h)), mul_zero]
      · simp [coeff_X_pow, hp1]
    rw [h0, h1, h4, add_zero, add_zero] at hc
    exact hc
  rw [Nat.modEq_zero_iff_dvd]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (Nat.modEq_zero_iff_dvd.mp hmod2)
    (Nat.modEq_zero_iff_dvd.mp hmod3)

end Section1Lemma

end Papers.arxiv_2506_07704

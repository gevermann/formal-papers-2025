module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Fractional Monogamy of Entanglement (Lemma 2)

This module proves Lemma 2 (`lem:fractional_monogamy`: `λ_max(H_G) ≤ W_G + FM_G` for both QMC
and EPR Hamiltonians on every weighted graph) from `arXiv:2504.15276`, via unweighted and
weighted star monogamy together with LP strong duality (`Farkas`).

## Main results

* `star_monogamy_qmc`, `star_monogamy_epr`: unweighted star monogamy `H_{K_{1,k}} ≤ (k + 1) I`.
* `exists_fractional_vertex_cover`: LP strong duality `min ∑ y_v = FM_G`.
* `fractional_monogamy_qmc`, `fractional_monogamy_epr`: **Lemma 2 (`lem:fractional_monogamy`)**.
-/

public section

open Matrix Finset Complex
open scoped Kronecker ComplexOrder

namespace Papers.arxiv_2504_15276

/-! ### Section 1: Spectral Square-Bound Helper and Star Monogamy -/

section StarMonogamy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `A` is Hermitian, `0 ≤ c`, and `c^2 • 1 - A * A` is PSD, then `c • 1 + A` is PSD. -/
private theorem posSemidef_add_of_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hsq : ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A * A |>.PosSemidef) :
    (((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + A).PosSemidef := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hdiag : ((c : ℂ) • (1 : Matrix ι ι ℂ) + A) =
      U * diagonal (fun i => ((c + hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [← hU, hspec]
    rw [← smul_mul_assoc, ← add_mul]
    congr 1
    rw [show (c : ℂ) • U + U * diagonal (fun i => (hA.eigenvalues i : ℂ)) =
        U * ((c : ℂ) • (1 : Matrix ι ι ℂ) + diagonal (fun i => (hA.eigenvalues i : ℂ))) by
      rw [mul_add, mul_smul_comm, Matrix.mul_one]]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  refine (Matrix.PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
  let v : ι → ℂ := ⇑(hA.eigenvectorBasis i)
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have h2 : ∑ j, star (v j) * v j = ((‖hA.eigenvectorBasis i‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    simpa [dotProduct, h1] using h2
  have hAv : A *ᵥ v = (hA.eigenvalues i : ℂ) • v := by
    simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
  have hAAv : (A * A) *ᵥ v = ((hA.eigenvalues i : ℂ) ^ 2) • v := by
    rw [← mulVec_mulVec, hAv, mulVec_smul, hAv, smul_smul, sq]
  have hnonneg := hsq.re_dotProduct_nonneg v
  have hval : star v ⬝ᵥ ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A * A) *ᵥ v) =
      ((c ^ 2 - hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hAAv, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, hv_norm]
    simp [sq]
  rw [hval] at hnonneg
  have hle : hA.eigenvalues i ^ 2 ≤ c ^ 2 := by
    have hre : 0 ≤ c ^ 2 - hA.eigenvalues i ^ 2 := by
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hnonneg
    linarith
  have hge : 0 ≤ c + hA.eigenvalues i := by nlinarith
  exact Complex.le_def.mpr ⟨by simpa using hge, by simp⟩

/-- Commutator identity for star Pauli sums: `[S_x, S_y] = 2i S_z`, etc. -/
private theorem sum_embed1_commutator (S : Finset V)
    {A B C : Matrix (Fin 2) (Fin 2) ℂ} (hAB : A * B - B * A = (2 * I) • C) :
    (∑ u ∈ S, embed1 u A) * (∑ u ∈ S, embed1 u B) -
      (∑ u ∈ S, embed1 u B) * (∑ u ∈ S, embed1 u A) =
    (2 * I) • ∑ u ∈ S, embed1 u C := by
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun u w => embed1 u B * embed1 w A)]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
  · rw [← embed1_mul, ← embed1_mul, ← embed1_sub, hAB, embed1_smul]
  · intro w _ hwu
    have hc : embed1 u A * embed1 w B = embed1 w B * embed1 u A :=
      commute_embed1 hwu.symm A B
    rw [hc, sub_self]
  · intro h; exact absurd hu h

/-- **Unweighted star monogamy bound for QMC**: on a star centered at `v` with leaves `S` (`v ∉ S`),
`H_{star}^{QMC} ≤ (|S| + 1) I` in the Loewner order. -/
theorem star_monogamy_qmc (v : V) (S : Finset V) (hv : v ∉ S) :
    ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hQMC).PosSemidef := by
  set Xv := embed1 v pauliX
  set Yv := embed1 v pauliY
  set Zv := embed1 v pauliZ
  set Sx := ∑ u ∈ S, embed1 u pauliX
  set Sy := ∑ u ∈ S, embed1 u pauliY
  set Sz := ∑ u ∈ S, embed1 u pauliZ
  have hcommX : ∀ B, Commute Xv (∑ u ∈ S, embed1 u B) := fun B =>
    Commute.sum_right _ _ _ fun u hu => commute_embed1 (ne_of_mem_of_not_mem hu hv).symm pauliX B
  have hcommY : ∀ B, Commute Yv (∑ u ∈ S, embed1 u B) := fun B =>
    Commute.sum_right _ _ _ fun u hu => commute_embed1 (ne_of_mem_of_not_mem hu hv).symm pauliY B
  have hcommZ : ∀ B, Commute Zv (∑ u ∈ S, embed1 u B) := fun B =>
    Commute.sum_right _ _ _ fun u hu => commute_embed1 (ne_of_mem_of_not_mem hu hv).symm pauliZ B
  have hXv2 : Xv * Xv = 1 := by rw [← embed1_mul, pauliX_mul_self, embed1_one]
  have hYv2 : Yv * Yv = 1 := by rw [← embed1_mul, pauliY_mul_self, embed1_one]
  have hZv2 : Zv * Zv = 1 := by rw [← embed1_mul, pauliZ_mul_self, embed1_one]
  have hXY : Xv * Yv = I • Zv := by rw [← embed1_mul, pauliX_mul_pauliY, embed1_smul]
  have hYX : Yv * Xv = (-I) • Zv := by rw [← embed1_mul, pauliY_mul_pauliX, embed1_smul]
  have hYZ : Yv * Zv = I • Xv := by rw [← embed1_mul, pauliY_mul_pauliZ, embed1_smul]
  have hZY : Zv * Yv = (-I) • Xv := by rw [← embed1_mul, pauliZ_mul_pauliY, embed1_smul]
  have hZX : Zv * Xv = I • Yv := by rw [← embed1_mul, pauliZ_mul_pauliX, embed1_smul]
  have hXZ : Xv * Zv = (-I) • Yv := by rw [← embed1_mul, pauliX_mul_pauliZ, embed1_smul]
  have hcXY : Sx * Sy - Sy * Sx = (2 * I) • Sz :=
    sum_embed1_commutator S (by
      rw [pauliX_mul_pauliY, pauliY_mul_pauliX]; ext a b; simp; ring)
  have hcYZ : Sy * Sz - Sz * Sy = (2 * I) • Sx :=
    sum_embed1_commutator S (by
      rw [pauliY_mul_pauliZ, pauliZ_mul_pauliY]; ext a b; simp; ring)
  have hcZX : Sz * Sx - Sx * Sz = (2 * I) • Sy :=
    sum_embed1_commutator S (by
      rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ]; ext a b; simp; ring)
  set D := Xv * Sx + Yv * Sy + Zv * Sz
  set A := D + 1
  -- Step 1: `A` is Hermitian
  have hD_herm : D.IsHermitian := by
    have h1 : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ), P.IsHermitian →
        (embed1 v P * ∑ u ∈ S, embed1 u P).IsHermitian := fun P hP => by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_sum, embed1_conjTranspose, hP.eq]
      have hS_eq : ∑ u ∈ S, (embed1 u P)ᴴ = ∑ u ∈ S, embed1 u P :=
        Finset.sum_congr rfl fun u _ => by rw [embed1_conjTranspose, hP.eq]
      rw [hS_eq]
      exact (Commute.sum_right _ _ _ fun u hu =>
        commute_embed1 (ne_of_mem_of_not_mem hu hv).symm P P).symm
    exact ((h1 pauliX isHermitian_pauliX).add (h1 pauliY isHermitian_pauliY)).add
      (h1 pauliZ isHermitian_pauliZ)
  have hA_herm : A.IsHermitian := hD_herm.add Matrix.isHermitian_one
  -- Step 2: Algebraic identity `A * A = Sx^2 + Sy^2 + Sz^2 + 1`
  have hD_sq : D * D = Sx * Sx + Sy * Sy + Sz * Sz - (2 : ℂ) • D := by
    have hmul : ∀ (P Q : Matrix (V → Fin 2) (V → Fin 2) ℂ)
        (R T : Matrix (V → Fin 2) (V → Fin 2) ℂ),
        Commute Q R → (P * R) * (Q * T) = (P * Q) * (R * T) := fun P Q R T hc => by
      calc (P * R) * (Q * T) = P * (R * Q) * T := by simp [Matrix.mul_assoc]
        _ = P * (Q * R) * T := by rw [hc.symm]
        _ = (P * Q) * (R * T) := by simp [Matrix.mul_assoc]
    have hXX := hmul Xv Xv Sx Sx (hcommX pauliX)
    have hYY := hmul Yv Yv Sy Sy (hcommY pauliY)
    have hZZ := hmul Zv Zv Sz Sz (hcommZ pauliZ)
    have hXY' := hmul Xv Yv Sx Sy (hcommY pauliX)
    have hYX' := hmul Yv Xv Sy Sx (hcommX pauliY)
    have hYZ' := hmul Yv Zv Sy Sz (hcommZ pauliY)
    have hZY' := hmul Zv Yv Sz Sy (hcommY pauliZ)
    have hZX' := hmul Zv Xv Sz Sx (hcommX pauliZ)
    have hXZ' := hmul Xv Zv Sx Sz (hcommZ pauliX)
    have hI2 : I * (2 * I) = (-2 : ℂ) := by
      calc I * (2 * I) = 2 * (I * I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    have ht1 : I • Zv * (Sx * Sy) + (-I) • Zv * (Sy * Sx) = (-2 : ℂ) • (Zv * Sz) := by
      calc I • Zv * (Sx * Sy) + (-I) • Zv * (Sy * Sx)
          = I • (Zv * (Sx * Sy - Sy * Sx)) := by
            rw [smul_mul_assoc, smul_mul_assoc, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← mul_sub]
        _ = I • (Zv * ((2 * I) • Sz)) := by rw [hcXY]
        _ = (I * (2 * I)) • (Zv * Sz) := by rw [mul_smul_comm, smul_smul]
        _ = (-2 : ℂ) • (Zv * Sz) := by rw [hI2]
    have ht2 : I • Xv * (Sy * Sz) + (-I) • Xv * (Sz * Sy) = (-2 : ℂ) • (Xv * Sx) := by
      calc I • Xv * (Sy * Sz) + (-I) • Xv * (Sz * Sy)
          = I • (Xv * (Sy * Sz - Sz * Sy)) := by
            rw [smul_mul_assoc, smul_mul_assoc, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← mul_sub]
        _ = I • (Xv * ((2 * I) • Sx)) := by rw [hcYZ]
        _ = (I * (2 * I)) • (Xv * Sx) := by rw [mul_smul_comm, smul_smul]
        _ = (-2 : ℂ) • (Xv * Sx) := by rw [hI2]
    have ht3 : I • Yv * (Sz * Sx) + (-I) • Yv * (Sx * Sz) = (-2 : ℂ) • (Yv * Sy) := by
      calc I • Yv * (Sz * Sx) + (-I) • Yv * (Sx * Sz)
          = I • (Yv * (Sz * Sx - Sx * Sz)) := by
            rw [smul_mul_assoc, smul_mul_assoc, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← mul_sub]
        _ = I • (Yv * ((2 * I) • Sy)) := by rw [hcZX]
        _ = (I * (2 * I)) • (Yv * Sy) := by rw [mul_smul_comm, smul_smul]
        _ = (-2 : ℂ) • (Yv * Sy) := by rw [hI2]
    calc D * D
        = (Xv * Sx) * (Xv * Sx) + (Xv * Sx) * (Yv * Sy) + (Xv * Sx) * (Zv * Sz) +
          ((Yv * Sy) * (Xv * Sx) + (Yv * Sy) * (Yv * Sy) + (Yv * Sy) * (Zv * Sz)) +
          ((Zv * Sz) * (Xv * Sx) + (Zv * Sz) * (Yv * Sy) + (Zv * Sz) * (Zv * Sz)) := by
            simp only [D, add_mul, mul_add]; abel
      _ = (1 * (Sx * Sx) + (I • Zv) * (Sx * Sy) + ((-I) • Yv) * (Sx * Sz)) +
          (((-I) • Zv) * (Sy * Sx) + 1 * (Sy * Sy) + (I • Xv) * (Sy * Sz)) +
          ((I • Yv) * (Sz * Sx) + ((-I) • Xv) * (Sz * Sy) + 1 * (Sz * Sz)) := by
            rw [hXX, hXv2, hYY, hYv2, hZZ, hZv2, hXY', hXY, hYX', hYX, hYZ', hYZ, hZY', hZY,
              hZX', hZX, hXZ', hXZ]
      _ = (Sx * Sx + Sy * Sy + Sz * Sz) +
          (I • Zv * (Sx * Sy) + (-I) • Zv * (Sy * Sx)) +
          (I • Xv * (Sy * Sz) + (-I) • Xv * (Sz * Sy)) +
          (I • Yv * (Sz * Sx) + (-I) • Yv * (Sx * Sz)) := by
            simp only [one_mul]; abel
      _ = (Sx * Sx + Sy * Sy + Sz * Sz) +
          ((-2 : ℂ) • (Zv * Sz) + (-2 : ℂ) • (Xv * Sx) + (-2 : ℂ) • (Yv * Sy)) := by
            rw [ht1, ht2, ht3]; abel
      _ = Sx * Sx + Sy * Sy + Sz * Sz - (2 : ℂ) • D := by
            simp only [D, smul_add, neg_smul]; abel
  have hA_sq : A * A = Sx * Sx + Sy * Sy + Sz * Sz + 1 := by
    calc A * A = D * D + D + D + 1 := by simp only [A, add_mul, mul_add, mul_one, one_mul]; abel
      _ = Sx * Sx + Sy * Sy + Sz * Sz - (2 : ℂ) • D + D + D + 1 := by rw [hD_sq]
      _ = Sx * Sx + Sy * Sy + Sz * Sz + 1 := by
        rw [two_smul]; abel
  -- Step 3: `((|S| + 1)^2) • 1 - A * A = 2 • ∑_{u ≠ w ∈ S} h^{QMC}_{uw} ≥ 0`
  have hS_sq : Sx * Sx + Sy * Sy + Sz * Sz + 1 =
      ((((S.card + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      (2 : ℂ) • ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach,
        embed2 (Finset.ne_of_mem_erase w.2).symm hQMC := by
    have hsplit : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P * P = 1 →
        (∑ u ∈ S, embed1 u P) * (∑ u ∈ S, embed1 u P) =
        (S.card : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
        ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 P * embed1 w.1 P := fun P hP => by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∑ u ∈ S, ∑ w ∈ S, embed1 u P * embed1 w P =
          ∑ u ∈ S.attach, ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
            ∑ w ∈ (S.erase u.1).attach, embed1 u.1 P * embed1 w.1 P) := by
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.add_sum_erase S _ u.2, ← embed1_mul, hP, embed1_one,
          ← Finset.sum_attach (S.erase u.1)]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
        ← Nat.cast_smul_eq_nsmul ℂ]
    have hX := hsplit pauliX pauliX_mul_self
    have hY := hsplit pauliY pauliY_mul_self
    have hZ := hsplit pauliZ pauliZ_mul_self
    have hoff : ∀ (u : {x // x ∈ S}) (w : {x // x ∈ S.erase u.1}),
        embed1 u.1 pauliX * embed1 w.1 pauliX +
        embed1 u.1 pauliY * embed1 w.1 pauliY +
        embed1 u.1 pauliZ * embed1 w.1 pauliZ =
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
          (2 : ℂ) • embed2 (Finset.ne_of_mem_erase w.2).symm hQMC := fun u w => by
      rw [embed2_hQMC_eq (Finset.ne_of_mem_erase w.2).symm, smul_smul]
      norm_num
      abel
    have hsum_off :
        (∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliX * embed1 w.1 pauliX) +
        (∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliY * embed1 w.1 pauliY) +
        (∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliZ * embed1 w.1 pauliZ) =
        ((S.card * (S.card - 1) : ℕ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
        (2 : ℂ) • ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach,
          embed2 (Finset.ne_of_mem_erase w.2).symm hQMC := by
      simp_rw [← Finset.sum_add_distrib, hoff, Finset.sum_sub_distrib, ← Finset.smul_sum]
      congr 1
      have hcard : ∑ u ∈ S.attach, ∑ _w ∈ (S.erase u.1).attach,
          (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) =
          ((S.card * (S.card - 1) : ℕ) : ℂ) • 1 := by
        simp only [Finset.sum_const, Finset.card_attach]
        have hinner : ∀ u ∈ S.attach,
            (S.erase u.1).card • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) =
              (S.card - 1) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) := fun u _ => by
          rw [Finset.card_erase_of_mem u.2]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_attach, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℂ]
      rw [hcard]
    have hnat : (3 * (S.card : ℂ) + ((S.card * (S.card - 1) : ℕ) : ℂ) + 1) =
        ((((S.card + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos]
        push_cast
        ring
    rw [hX, hY, hZ]
    calc ((S.card : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
            ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliX * embed1 w.1 pauliX) +
          ((S.card : ℂ) • 1 +
            ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliY * embed1 w.1 pauliY) +
          ((S.card : ℂ) • 1 +
            ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliZ * embed1 w.1 pauliZ) + 1
        = ((3 * (S.card : ℂ) + 1) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) +
          ((∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliX * embed1 w.1 pauliX) +
           (∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach, embed1 u.1 pauliY * embed1 w.1 pauliY) +
           (∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach,
              embed1 u.1 pauliZ * embed1 w.1 pauliZ)) := by
            ext σ τ; simp; ring
      _ = ((3 * (S.card : ℂ) + ((S.card * (S.card - 1) : ℕ) : ℂ) + 1) •
            (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) -
          (2 : ℂ) • ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach,
            embed2 (Finset.ne_of_mem_erase w.2).symm hQMC := by
            rw [hsum_off]
            ext σ τ; simp; ring
      _ = _ := by
            rw [hnat]
  have hsq_psd : ((((S.card + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) •
      (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - A * A |>.PosSemidef := by
    rw [hA_sq, hS_sq, sub_sub_cancel]
    have h2 : (2 : ℂ) • ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach,
        embed2 (Finset.ne_of_mem_erase w.2).symm hQMC =
        (2 : ℝ) • ∑ u ∈ S.attach, ∑ w ∈ (S.erase u.1).attach,
        embed2 (Finset.ne_of_mem_erase w.2).symm hQMC := by
      ext σ τ; simp [Complex.real_smul]
    rw [h2]
    refine (Matrix.posSemidef_sum _ fun u _ =>
      Matrix.posSemidef_sum _ fun w _ => embed2_posSemidef _ hQMC_posSemidef).smul
      (by norm_num : (0 : ℝ) ≤ 2)
  -- Step 4: Conclude `((|S| + 1) • 1 + A)` is PSD, hence `(|S| + 1) • 1 - H_{star}^{QMC}` is PSD
  have hA_psd := posSemidef_add_of_sq_le hA_herm (Nat.cast_nonneg (S.card + 1)) hsq_psd
  have hstar_eq : ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hQMC) =
      (1 / 2 : ℝ) •
        ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) + A) := by
    have hsum_qmc : ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hQMC =
        ((2 : ℂ)⁻¹) • ((S.card : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - D) := by
      have h1 : ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hQMC =
          ∑ u ∈ S.attach, ((2 : ℂ)⁻¹) • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
            Xv * embed1 u.1 pauliX - Yv * embed1 u.1 pauliY - Zv * embed1 u.1 pauliZ) :=
        Finset.sum_congr rfl fun u _ => embed2_hQMC_eq (ne_of_mem_of_not_mem u.2 hv).symm
      rw [h1, ← Finset.smul_sum]
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach,
        ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.mul_sum]
      rw [Finset.sum_attach S (fun u => embed1 u pauliX),
        Finset.sum_attach S (fun u => embed1 u pauliY),
        Finset.sum_attach S (fun u => embed1 u pauliZ)]
      simp only [D, Xv, Yv, Zv, Sx, Sy, Sz]
      abel
    rw [hsum_qmc]
    ext σ τ
    simp only [A, Complex.real_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    push_cast
    ring
  rw [hstar_eq]
  exact hA_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Conjugation by `Y` flips `X` and `Z` and fixes `Y`. -/
private theorem pauliY_conj_X : pauliY * pauliX * pauliY = -pauliX := by
  rw [pauliY_mul_pauliX, smul_mul_assoc, pauliZ_mul_pauliY, smul_smul]
  have : (-I) * (-I) = (-1 : ℂ) := by
    calc (-I) * (-I) = I * I := by ring
      _ = -1 := Complex.I_mul_I
  rw [this, neg_one_smul]

private theorem pauliY_conj_Y : pauliY * pauliY * pauliY = pauliY := by
  rw [pauliY_mul_self, one_mul]

private theorem pauliY_conj_Z : pauliY * pauliZ * pauliY = -pauliZ := by
  rw [pauliY_mul_pauliZ, smul_mul_assoc, pauliX_mul_pauliY, smul_smul, Complex.I_mul_I,
    neg_one_smul]

/-- Product `∏_{u ∈ T} Y_u` of commuting single-qubit Pauli-`Y` operators on `T`. -/
private noncomputable def pauliYProd (T : Finset V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  T.noncommProd (fun u => embed1 u pauliY) fun _ _ _ _ hab => commute_embed1 hab pauliY pauliY

private theorem pauliYProd_empty : (pauliYProd (∅ : Finset V)) = 1 :=
  Finset.noncommProd_empty _ _

private theorem pauliYProd_insert {a : V} {T : Finset V} (ha : a ∉ T) :
    pauliYProd (insert a T) = embed1 a pauliY * pauliYProd T := by
  unfold pauliYProd
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private theorem pauliYProd_comm_notMem {T : Finset V} {w : V} (hw : w ∉ T)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Commute (pauliYProd T) (embed1 w A) := by
  unfold pauliYProd
  exact (Finset.noncommProd_commute _ _ _ _ fun u hu =>
    commute_embed1 (ne_of_mem_of_not_mem hu hw).symm A pauliY).symm

private theorem pauliYProd_herm (T : Finset V) : (pauliYProd T)ᴴ = pauliYProd T := by
  induction T using Finset.induction_on with
  | empty => rw [pauliYProd_empty, conjTranspose_one]
  | @insert a T ha ih =>
    rw [pauliYProd_insert ha, conjTranspose_mul, ih, embed1_conjTranspose, isHermitian_pauliY.eq,
      (pauliYProd_comm_notMem ha pauliY).eq]

private theorem pauliYProd_sq (T : Finset V) : pauliYProd T * pauliYProd T = 1 := by
  induction T using Finset.induction_on with
  | empty => rw [pauliYProd_empty, one_mul]
  | @insert a T ha ih =>
    rw [pauliYProd_insert ha]
    have hc := (pauliYProd_comm_notMem ha pauliY).symm
    calc (embed1 a pauliY * pauliYProd T) * (embed1 a pauliY * pauliYProd T)
        = (embed1 a pauliY * embed1 a pauliY) * (pauliYProd T * pauliYProd T) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliYProd T), hc.symm,
            Matrix.mul_assoc, ← Matrix.mul_assoc (embed1 a pauliY)]
      _ = 1 := by rw [← embed1_mul, pauliY_mul_self, embed1_one, ih, mul_one]

/-- **Unweighted star monogamy bound for EPR**: on a star centered at `v` with leaves `S` (`v ∉ S`),
`H_{star}^{EPR} ≤ (|S| + 1) I` in the Loewner order, by local `Y`-conjugation on the leaves. -/
theorem star_monogamy_epr (v : V) (S : Finset V) (hv : v ∉ S) :
    ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hEPR).PosSemidef := by
  set U := pauliYProd S
  have hU_herm : Uᴴ = U := pauliYProd_herm S
  have hU_sq : U * U = 1 := pauliYProd_sq S
  have hU_comm_notMem : ∀ w, w ∉ S → ∀ A, Commute U (embed1 w A) :=
    fun _ hw A => pauliYProd_comm_notMem hw A
  have hU_conj_mem : ∀ u ∈ S, ∀ A,
      U * embed1 u A * U = embed1 u (pauliY * A * pauliY) := fun u hu A => by
    let T := S.erase u
    have hnot : u ∉ T := Finset.notMem_erase u S
    have hU_eq : U = embed1 u pauliY * pauliYProd T := by
      have hS : S = insert u T := (Finset.insert_erase hu).symm
      rw [show U = pauliYProd (insert u T) by rw [← hS], pauliYProd_insert hnot]
    set UT := pauliYProd T
    have hUT_commA : Commute UT (embed1 u A) := pauliYProd_comm_notMem hnot A
    have hUT_commY : Commute UT (embed1 u pauliY) := pauliYProd_comm_notMem hnot pauliY
    have hUT_sq : UT * UT = 1 := pauliYProd_sq T
    rw [hU_eq]
    calc (embed1 u pauliY * UT) * embed1 u A * (embed1 u pauliY * UT)
        = embed1 u pauliY * (UT * embed1 u A) * (embed1 u pauliY * UT) := by
          simp only [Matrix.mul_assoc]
      _ = embed1 u pauliY * (embed1 u A * UT) * (embed1 u pauliY * UT) := by rw [hUT_commA]
      _ = embed1 u pauliY * embed1 u A * (UT * embed1 u pauliY) * UT := by
          simp only [Matrix.mul_assoc]
      _ = embed1 u pauliY * embed1 u A * (embed1 u pauliY * UT) * UT := by rw [hUT_commY]
      _ = embed1 u pauliY * embed1 u A * embed1 u pauliY * (UT * UT) := by
          simp only [Matrix.mul_assoc]
      _ = embed1 u (pauliY * A * pauliY) := by
          rw [hUT_sq, mul_one, ← embed1_mul, ← embed1_mul]
  have hconj_edge : ∀ u (hu : u ∈ S),
      U * embed2 (ne_of_mem_of_not_mem hu hv).symm hQMC * U =
      embed2 (ne_of_mem_of_not_mem hu hv).symm hEPR := fun u hu => by
    have hvu := (ne_of_mem_of_not_mem hu hv).symm
    rw [embed2_hQMC_eq hvu, embed2_hEPR_eq hvu, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_sub, sub_mul, mul_one, hU_sq]
    have hterm : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
        U * (embed1 v P * embed1 u Q) * U =
        embed1 v P * embed1 u (pauliY * Q * pauliY) := fun P Q => by
      calc U * (embed1 v P * embed1 u Q) * U
          = (U * embed1 v P) * embed1 u Q * U := by simp only [Matrix.mul_assoc]
        _ = (embed1 v P * U) * embed1 u Q * U := by rw [hU_comm_notMem v hv P]
        _ = embed1 v P * (U * embed1 u Q * U) := by simp only [Matrix.mul_assoc]
        _ = embed1 v P * embed1 u (pauliY * Q * pauliY) := by rw [hU_conj_mem u hu Q]
    rw [hterm pauliX pauliX, hterm pauliY pauliY, hterm pauliZ pauliZ,
      pauliY_conj_X, pauliY_conj_Y, pauliY_conj_Z]
    have hneg : ∀ P, embed1 u (-P) = -embed1 u P := fun P => by
      rw [← neg_one_smul ℂ P, embed1_smul, neg_one_smul]
    rw [hneg pauliX, hneg pauliZ, mul_neg, mul_neg, sub_neg_eq_add, sub_neg_eq_add]
  have htot : ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hEPR) =
      U * ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm hQMC) * Uᴴ := by
    rw [hU_herm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU_sq,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact (Finset.sum_congr rfl fun u _ => hconj_edge u.1 u.2).symm
  rw [htot]
  exact (star_monogamy_qmc v S hv).mul_mul_conjTranspose_same U

omit [Fintype V] [DecidableEq V] in
/-- **Weighted star monogamy bound** (layer-cake induction): if every unweighted subset `T ⊆ S`
satisfies `∑_{u ∈ T} h u ≤ (|T| + 1) I`, then for any `0 ≤ a u ≤ M` (`0 ≤ M`),
`∑_{u ∈ S} a u • h u ≤ (∑_{u ∈ S} a u + M) I`. -/
private theorem weighted_star_monogamy {ι : Type*} [DecidableEq ι]
    (S : Finset V) (h : V → Matrix ι ι ℂ)
    (hstar : ∀ T ⊆ S, ((((T.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ u ∈ T, h u).PosSemidef)
    (a : V → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha0 : ∀ u ∈ S, 0 ≤ a u) (haM : ∀ u ∈ S, a u ≤ M) :
    (((∑ u ∈ S, a u + M : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ∑ u ∈ S, (a u : ℂ) • h u).PosSemidef := by
  classical
  induction hn : S.card generalizing S a M with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.mp hn
    subst hSe
    simp only [Finset.sum_empty, zero_add, sub_zero]
    have h1 : (M : ℂ) • (1 : Matrix ι ι ℂ) = M • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [h1]
    exact Matrix.PosSemidef.one.smul hM
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image S a hne
    set m := a u₀
    have hm0 : 0 ≤ m := ha0 u₀ hu₀
    have hmM : m ≤ M := haM u₀ hu₀
    set S' := S.erase u₀
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hu₀, hn]; omega
    have hsub : S' ⊆ S := Finset.erase_subset u₀ S
    have hih := ih S' (fun T hT => hstar T (hT.trans hsub)) (fun u => a u - m) (M - m)
      (sub_nonneg.mpr hmM)
      (fun u hu => sub_nonneg.mpr (hmin u (hsub hu)))
      (fun u hu => sub_le_sub_right (haM u (hsub hu)) m) hcard'
    have hbase : (m • ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        ∑ u ∈ S, h u)).PosSemidef := (hstar S Subset.rfl).smul hm0
    have hcomb : (((∑ u ∈ S, a u + M : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        ∑ u ∈ S, (a u : ℂ) • h u) =
        m • ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ u ∈ S, h u) +
        (((∑ u ∈ S', (a u - m) + (M - m) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
          ∑ u ∈ S', ((a u - m : ℝ) : ℂ) • h u) := by
      have hsum_a : ∑ u ∈ S, a u = m + ∑ u ∈ S', a u := (Finset.add_sum_erase S a hu₀).symm
      have hsum_diff : ∑ u ∈ S', (a u - m) = ∑ u ∈ S', a u - (S'.card : ℝ) * m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsum_h : ∑ u ∈ S, (a u : ℂ) • h u =
          (m : ℂ) • ∑ u ∈ S, h u + ∑ u ∈ S', ((a u - m : ℝ) : ℂ) • h u := by
        rw [← Finset.add_sum_erase S (fun u => (a u : ℂ) • h u) hu₀,
          ← Finset.add_sum_erase S h hu₀, smul_add, Finset.smul_sum, add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        push_cast
        rw [sub_smul, add_sub_cancel]
      rw [hsum_h]
      have hcoeff : ((∑ u ∈ S, a u + M : ℝ) : ℂ) =
          (m : ℂ) * (((S.card + 1 : ℕ) : ℝ) : ℂ) + ((∑ u ∈ S', (a u - m) + (M - m) : ℝ) : ℂ) := by
        rw [hsum_a, hsum_diff, hcard', hn]
        push_cast
        ring
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      rw [hcoeff]
      ring
    rw [hcomb]
    exact hbase.add hih

end StarMonogamy

/-! ### Section 2: LP Strong Duality and Lemma 2 (`lem:fractional_monogamy`) -/

section FractionalMonogamy

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **LP Strong Duality for Fractional Matching**: there exists a fractional vertex cover
`y : V → ℝ≥0` with `y u + y v ≥ w s(u, v)` on every edge `G.Adj u v` and `∑ v, y v ≤ FM_G`. -/
theorem exists_fractional_vertex_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧
      (∀ u v, G.Adj u v → w s(u, v) ≤ y u + y v) ∧
      ∑ v, y v ≤ maxFractionalMatching G w := by
  classical
  let A : Matrix (V ⊕ {e // e ∈ G.edgeFinset} ⊕ Unit) V ℝ := fun r v =>
    match r with
    | Sum.inl v' => if v' = v then -1 else 0
    | Sum.inr (Sum.inl e) => if v ∈ e.1 then -1 else 0
    | Sum.inr (Sum.inr ()) => 1
  let b : (V ⊕ {e // e ∈ G.edgeFinset} ⊕ Unit) → ℝ := fun r =>
    match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl e) => -w e.1
    | Sum.inr (Sum.inr ()) => maxFractionalMatching G w
  have hsol : ∃ y, A *ᵥ y ≤ b := by
    rw [Matrix.exists_mulVec_le_iff]
    intro z hz hzm
    let p : V → ℝ := fun v => z (Sum.inl v)
    let q : {e // e ∈ G.edgeFinset} → ℝ := fun e => z (Sum.inr (Sum.inl e))
    let r : ℝ := z (Sum.inr (Sum.inr ()))
    have hp : ∀ v, 0 ≤ p v := fun v => hz (Sum.inl v)
    have hq : ∀ e, 0 ≤ q e := fun e => hz (Sum.inr (Sum.inl e))
    have hr : 0 ≤ r := hz (Sum.inr (Sum.inr ()))
    have hzm_v : ∀ v : V,
        p v + ∑ e : {e // e ∈ G.edgeFinset}, (if v ∈ e.1 then q e else 0) = r := by
      intro v
      have hv := congrFun hzm v
      simp only [vecMul, dotProduct, Pi.zero_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, A] at hv
      have h1 : ∑ x : V, z (Sum.inl x) * (if x = v then (-1 : ℝ) else 0) = -p v := by
        rw [Finset.sum_eq_single v]
        · simp [p]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (mem_univ v) h
      have h2 : ∑ e : {e // e ∈ G.edgeFinset}, z (Sum.inr (Sum.inl e)) *
          (if v ∈ e.1 then (-1 : ℝ) else 0) =
          -∑ e : {e // e ∈ G.edgeFinset}, if v ∈ e.1 then q e else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp [q]
      rw [h1, h2] at hv
      simp only [mul_one] at hv
      linarith
    have hdot : z ⬝ᵥ b = r * maxFractionalMatching G w -
        ∑ e : {e // e ∈ G.edgeFinset}, q e * w e.1 := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b, mul_zero,
        Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hdot]
    let m0 : Sym2 V → ℝ := fun e => if he : e ∈ G.edgeFinset then q ⟨e, he⟩ else 0
    have hdeg : ∀ v : V, ∑ u ∈ G.neighborFinset v, m0 s(v, u) =
        ∑ e : {e // e ∈ G.edgeFinset}, if v ∈ e.1 then q e else 0 := by
      intro v
      have hrhs : ∑ e : {e // e ∈ G.edgeFinset}, (if v ∈ e.1 then q e else 0) =
          ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), m0 e := by
        rw [Finset.sum_filter, ← Finset.sum_coe_sort G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [m0, dite_eq_left e.2]
      rw [hrhs]
      refine Finset.sum_nbij (fun u => s(v, u)) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr
          ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu), Sym2.mem_mk_left v u⟩
      · intro u₁ hu₁ u₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h.symm (G.ne_of_adj ((G.mem_neighborFinset v u₁).mp hu₁))
      · intro e he
        obtain ⟨heE, hv⟩ := Finset.mem_filter.mp he
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
        exact ⟨u, (G.mem_neighborFinset v u).mpr (G.mem_edgeFinset.mp heE), rfl⟩
      · intro _ _; rfl
    rcases eq_or_lt_of_le hr with hr0 | hrpos
    · have hq0 : ∀ e : {e // e ∈ G.edgeFinset}, q e = 0 := fun e => by
        have hv_mem : ∃ v, v ∈ e.1 := by
          induction e.1 using Sym2.ind with
          | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        obtain ⟨v, hv⟩ := hv_mem
        have hsum := hzm_v v
        rw [← hr0] at hsum
        have hle : q e ≤ ∑ e' : {e // e ∈ G.edgeFinset}, if v ∈ e'.1 then q e' else 0 := by
          calc q e = (if v ∈ e.1 then q e else 0) := by rw [ite_eq_left hv]
            _ ≤ _ := Finset.single_le_sum
                (f := fun e' : {e // e ∈ G.edgeFinset} => if v ∈ e'.1 then q e' else 0)
                (fun e' _ => by by_cases hv' : v ∈ e'.1 <;> simp [hv', hq e']) (mem_univ e)
        linarith [hp v, hq e]
      simp [← hr0, hq0]
    · let m : Sym2 V → ℝ := fun e => m0 e / r
      have hm_fm : IsFractionalMatching G m := by
        refine ⟨fun e he => ⟨div_nonneg ?_ hrpos.le, ?_⟩,
          fun e he => by simp only [m, m0, dite_eq_right he, zero_div], fun v => ?_⟩
        · simp only [m0, dite_eq_left he]; exact hq ⟨e, he⟩
        · have hv_mem : ∃ v, v ∈ e := by
            induction e using Sym2.ind with
            | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
          obtain ⟨v, hv⟩ := hv_mem
          have hsum := hzm_v v
          have hle : q ⟨e, he⟩ ≤ r := by
            have h1 : q ⟨e, he⟩ ≤ ∑ e' : {e // e ∈ G.edgeFinset}, if v ∈ e'.1 then q e' else 0 := by
              calc q ⟨e, he⟩ = (if v ∈ e then q ⟨e, he⟩ else 0) := by rw [ite_eq_left hv]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun e' : {e // e ∈ G.edgeFinset} => if v ∈ e'.1 then q e' else 0)
                    (fun e' _ => by by_cases hv' : v ∈ e'.1 <;> simp [hv', hq e'])
                    (mem_univ ⟨e, he⟩)
            linarith [hp v]
          simp only [m, m0, dite_eq_left he]
          exact (div_le_one hrpos).mpr hle
        · simp only [m, ← Finset.sum_div]
          rw [hdeg v, div_le_one hrpos]
          linarith [hp v, hzm_v v]
      have hwt := matchingWeight_le_maxFractionalMatching w hm_fm
      have hwt_eq : matchingWeight G w m =
          (∑ e : {e // e ∈ G.edgeFinset}, q e * w e.1) / r := by
        rw [matchingWeight_eq_sum, Finset.sum_div, ← Finset.sum_coe_sort G.edgeFinset]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [m, m0, dite_eq_left e.2]
        ring
      rw [hwt_eq, div_le_iff₀ hrpos] at hwt
      linarith
  obtain ⟨y, hy⟩ := hsol
  refine ⟨y, fun v => ?_, fun u v huv => ?_, ?_⟩
  · have h := hy (Sum.inl v)
    simp only [mulVec, dotProduct, A, b] at h
    rw [Finset.sum_eq_single v] at h
    · simp only [↓reduceIte, neg_mul, one_mul] at h; linarith
    · intro x _ hx; simp [hx.symm]
    · intro hmem; exact absurd (mem_univ v) hmem
  · have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    have h := hy (Sum.inr (Sum.inl ⟨s(u, v), he⟩))
    simp only [mulVec, dotProduct, A, b] at h
    have hsum : ∑ x : V, (if x ∈ s(u, v) then (-1 : ℝ) else 0) * y x = -(y u + y v) := by
      have hsub : ({u, v} : Finset V) ⊆ Finset.univ := subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair huv.ne]
        simp
        ring
      · intro x _ hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        have hnx : x ∉ s(u, v) := by
          rw [Sym2.mem_iff]; exact not_or.mpr hx
        simp [hnx]
    rw [hsum] at h
    linarith
  · have h := hy (Sum.inr (Sum.inr ()))
    simpa [mulVec, dotProduct, A, b] using h

omit [DecidableEq V] in
/-- Double counting over directed edges: if `f u v + f v u = g s(u, v)` on every edge `G.Adj u v`,
then `∑ u, ∑ v ∈ G.neighborFinset u, f u v = ∑ e ∈ G.edgeFinset, g e`. -/
private theorem sum_neighborFinset_eq_sum_edgeFinset {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → M) (g : Sym2 V → M)
    (hfg : ∀ u v, G.Adj u v → f u v + f v u = g s(u, v)) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v = ∑ e ∈ G.edgeFinset, g e := by
  classical
  have h1 : ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ e ∈ G.edgeFinset, if s(u, v) = e then f u v else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ((G.mem_neighborFinset u v).mp hv)
    rw [Finset.sum_ite_eq G.edgeFinset s(u, v) (fun _ => f u v), ite_eq_left he]
  rw [h1]
  simp_rw [Finset.sum_comm (s := G.neighborFinset _) (t := G.edgeFinset)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hne : a ≠ b := hab.ne
    have hsub : ({a, b} : Finset V) ⊆ Finset.univ := subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      have ha : ∑ v ∈ G.neighborFinset a, (if s(a, v) = s(a, b) then f a v else 0) = f a b := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro v hv hvb
          refine ite_eq_right fun heq => ?_
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact hvb h
          · exact absurd h.symm (G.ne_of_adj ((G.mem_neighborFinset a v).mp hv))
        · intro h; exact absurd ((G.mem_neighborFinset a b).mpr hab) h
      have hb : ∑ v ∈ G.neighborFinset b, (if s(b, v) = s(a, b) then f b v else 0) = f b a := by
        rw [Finset.sum_eq_single a]
        · simp [Sym2.eq_swap]
        · intro v hv hva
          refine ite_eq_right fun heq => ?_
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hne h.symm
          · exact hva h
        · intro h; exact absurd ((G.mem_neighborFinset b a).mpr hab.symm) h
      rw [ha, hb, hfg a b hab]
    · intro u _ hu
      simp only [mem_insert, mem_singleton, not_or] at hu
      refine Finset.sum_eq_zero fun v _ => ite_eq_right fun heq => ?_
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hu.1 h
      · exact hu.2 h

/-- Common reduction of Lemma 2 from weighted star monogamy + fractional vertex cover. -/
private theorem fractional_monogamy_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hswap : ∀ a b c d, B (b, a) (d, c) = B (a, b) (c, d))
    (hstar : ∀ (v : V) (S : Finset V) (hv : v ∉ S),
      ((((S.card + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
        ∑ u ∈ S.attach, embed2 (ne_of_mem_of_not_mem u.2 hv).symm B).PosSemidef) :
    (((totalWeight G w + maxFractionalMatching G w : ℝ) : ℂ) •
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ e ∈ G.edgeFinset.attach,
        (w e.1 : ℂ) • embedSym2 B hswap e.1 (G.not_isDiag_of_mem_edgeFinset e.2)).PosSemidef := by
  classical
  obtain ⟨y, hy0, hy_cov, hy_sum⟩ := exists_fractional_vertex_cover G w
  -- Split each edge weight `w(u, v)` into `a u v + a v u` with `0 ≤ a u v ≤ y u`
  let a : V → V → ℝ := fun u v =>
    if G.Adj u v then
      if y u + y v = 0 then 0 else w s(u, v) * (y u / (y u + y v))
    else 0
  have ha0 : ∀ u v, 0 ≤ a u v := fun u v => by
    unfold a
    split_ifs with hadj hz
    · exact le_rfl
    · exact mul_nonneg (hw _ (G.mem_edgeFinset.mpr hadj))
        (div_nonneg (hy0 u) (add_nonneg (hy0 u) (hy0 v)))
    · exact le_rfl
  have ha_le : ∀ u v, a u v ≤ y u := fun u v => by
    unfold a
    split_ifs with hadj hz
    · exact hy0 u
    · have hpos : 0 < y u + y v := lt_of_le_of_ne (add_nonneg (hy0 u) (hy0 v)) (Ne.symm hz)
      have hcov := hy_cov u v hadj
      calc w s(u, v) * (y u / (y u + y v))
          ≤ (y u + y v) * (y u / (y u + y v)) :=
            mul_le_mul_of_nonneg_right hcov (div_nonneg (hy0 u) hpos.le)
        _ = y u := by field_simp [hpos.ne']
    · exact hy0 u
  have ha_sum : ∀ u v, G.Adj u v → a u v + a v u = w s(u, v) := fun u v hadj => by
    have hadj' : G.Adj v u := hadj.symm
    simp only [a, hadj, hadj', ↓reduceIte, Sym2.eq_swap]
    have hcomm : y v + y u = y u + y v := add_comm _ _
    rw [hcomm]
    by_cases hz : y u + y v = 0
    · simp only [hz, ↓reduceIte, add_zero]
      have hcov := hy_cov u v hadj
      have hw0 := hw s(u, v) (G.mem_edgeFinset.mpr hadj)
      linarith
    · simp only [hz, ↓reduceIte]
      field_simp [hz]
  -- Sum weighted star bounds over all vertices `u : V`
  have hstar_u : ∀ u : V,
      (((∑ v ∈ G.neighborFinset u, a u v + y u : ℝ) : ℂ) •
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
        ∑ v ∈ (G.neighborFinset u).attach,
          (a u v.1 : ℂ) •
            embed2 (G.ne_of_adj ((G.mem_neighborFinset u v.1).mp v.2)) B).PosSemidef := by
    intro u
    let h_edge : V → Matrix (V → Fin 2) (V → Fin 2) ℂ := fun v =>
      if hne : u ≠ v then embed2 hne B else 0
    have hws := weighted_star_monogamy (G.neighborFinset u) h_edge
      (fun T hT => by
        have hnot : u ∉ T := fun hu =>
          G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hT hu))
        have heq : ∑ v ∈ T, h_edge v =
            ∑ v ∈ T.attach, embed2 (ne_of_mem_of_not_mem v.2 hnot).symm B := by
          rw [← Finset.sum_attach T]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [h_edge, dite_eq_left (ne_of_mem_of_not_mem v.2 hnot).symm]
        rw [heq]
        exact hstar u T hnot)
      (a u) (y u) (hy0 u) (fun v _ => ha0 u v) (fun v _ => ha_le u v)
    convert hws using 2
    rw [← Finset.sum_attach (G.neighborFinset u)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hne : u ≠ v.1 := G.ne_of_adj ((G.mem_neighborFinset u v.1).mp v.2)
    simp only [h_edge, dite_eq_left hne]
  -- Double-counting sum of `a u v` equals `totalWeight G w`
  have htot_a : ∑ u : V, ∑ v ∈ G.neighborFinset u, a u v = totalWeight G w :=
    sum_neighborFinset_eq_sum_edgeFinset G a w ha_sum
  -- Double-counting sum of star Hamiltonians equals `H_G`
  have htot_H : ∑ u : V, ∑ v ∈ (G.neighborFinset u).attach,
        (a u v.1 : ℂ) • embed2 (G.ne_of_adj ((G.mem_neighborFinset u v.1).mp v.2)) B =
      ∑ e ∈ G.edgeFinset.attach,
        (w e.1 : ℂ) • embedSym2 B hswap e.1 (G.not_isDiag_of_mem_edgeFinset e.2) := by
    let fH : V → V → Matrix (V → Fin 2) (V → Fin 2) ℂ := fun u v =>
      if huv : u ≠ v then (a u v : ℂ) • embed2 huv B else 0
    let gH : Sym2 V → Matrix (V → Fin 2) (V → Fin 2) ℂ := fun e =>
      if he : ¬e.IsDiag then (w e : ℂ) • embedSym2 B hswap e he else 0
    have hlhs : ∑ u : V, ∑ v ∈ (G.neighborFinset u).attach,
          (a u v.1 : ℂ) • embed2 (G.ne_of_adj ((G.mem_neighborFinset u v.1).mp v.2)) B =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, fH u v := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_attach (G.neighborFinset u)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [fH, dite_eq_left (G.ne_of_adj ((G.mem_neighborFinset u v.1).mp v.2))]
    have hrhs : ∑ e ∈ G.edgeFinset.attach,
          (w e.1 : ℂ) • embedSym2 B hswap e.1 (G.not_isDiag_of_mem_edgeFinset e.2) =
        ∑ e ∈ G.edgeFinset, gH e := by
      rw [← Finset.sum_attach G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [gH, dite_eq_left (G.not_isDiag_of_mem_edgeFinset e.2)]
    rw [hlhs, hrhs]
    refine sum_neighborFinset_eq_sum_edgeFinset G fH gH fun u v huv => ?_
    have hne : u ≠ v := huv.ne
    have hnd : ¬(s(u, v)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hne
    simp only [fH, gH, dite_eq_left hne, dite_eq_left hne.symm, dite_eq_left hnd,
      embedSym2_mk B hswap hne]
    rw [← embed2_swap hne hswap, ← add_smul, ← Complex.ofReal_add, ha_sum u v huv]
  have hsum_psd : (∑ u : V,
      ((((∑ v ∈ G.neighborFinset u, a u v + y u : ℝ) : ℂ) •
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) -
        ∑ v ∈ (G.neighborFinset u).attach,
          (a u v.1 : ℂ) •
            embed2 (G.ne_of_adj ((G.mem_neighborFinset u v.1).mp v.2)) B)).PosSemidef :=
    Matrix.posSemidef_sum _ fun u _ => hstar_u u
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, htot_H] at hsum_psd
  have hsum_coeff : ∑ u : V, ((∑ v ∈ G.neighborFinset u, a u v + y u : ℝ) : ℂ) =
      ((totalWeight G w + ∑ u : V, y u : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Finset.sum_add_distrib, ← Complex.ofReal_sum, htot_a]
  rw [hsum_coeff] at hsum_psd
  have hgap : (((maxFractionalMatching G w - ∑ u : V, y u : ℝ) : ℂ) •
      (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)).PosSemidef := by
    have : (((maxFractionalMatching G w - ∑ u : V, y u : ℝ) : ℂ) •
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
        (maxFractionalMatching G w - ∑ u : V, y u) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
      ext σ τ; simp [Complex.real_smul]
    rw [this]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hy_sum)
  have hfinal : (((totalWeight G w + maxFractionalMatching G w : ℝ) : ℂ) •
      (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ e ∈ G.edgeFinset.attach,
        (w e.1 : ℂ) • embedSym2 B hswap e.1 (G.not_isDiag_of_mem_edgeFinset e.2)) =
      (((maxFractionalMatching G w - ∑ u : V, y u : ℝ) : ℂ) •
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) +
      (((totalWeight G w + ∑ u : V, y u : ℝ) : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      ∑ e ∈ G.edgeFinset.attach,
        (w e.1 : ℂ) • embedSym2 B hswap e.1 (G.not_isDiag_of_mem_edgeFinset e.2)) := by
    ext σ τ; simp; ring
  rw [hfinal]
  exact hgap.add hsum_psd

/-- **Lemma 2 (`lem:fractional_monogamy`, QMC)**: for all weighted graphs `G(V, E, w)` with
nonnegative edge weights, `λ_max(H_G^{QMC}) ≤ W_G + FM_G`. -/
theorem fractional_monogamy_qmc (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
      totalWeight G w + maxFractionalMatching G w := by
  rw [maxEigenvalue_le_iff_posSemidef_sub]
  exact fractional_monogamy_aux G w hw hQMC hQMC_swap star_monogamy_qmc

/-- **Lemma 2 (`lem:fractional_monogamy`, EPR)**: for all weighted graphs `G(V, E, w)` with
nonnegative edge weights, `λ_max(H_G^{EPR}) ≤ W_G + FM_G`. -/
theorem fractional_monogamy_epr (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    maxEigenvalue (eprHamiltonian G w) (eprHamiltonian_isHermitian G w) ≤
      totalWeight G w + maxFractionalMatching G w := by
  rw [maxEigenvalue_le_iff_posSemidef_sub]
  exact fractional_monogamy_aux G w hw hEPR hEPR_swap star_monogamy_epr

end FractionalMonogamy

end Papers.arxiv_2504_15276

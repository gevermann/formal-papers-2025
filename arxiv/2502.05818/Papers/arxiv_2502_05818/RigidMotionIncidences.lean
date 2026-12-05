module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham,
   and Nguyen D. Phuong, "On a theorem of Mattila in the p-adic setting", arXiv:2502.05818
   (2025-02-09), https://arxiv.org/abs/2502.05818. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05818/README.md.
-/

public import Papers.arxiv_2502_05818.RestrictionDuality

/-!
# Point-to-Rigid-Motion Incidences Modulo Prime Powers (`arXiv:2502.05818`)

This module formalizes Section 3 of B. Xue, T. Pham, L. Q. Hung, L. Q. Ham, and N. D. Phuong,
*On a theorem of Mattila in the p-adic setting* (`arXiv:2502.05818`), defining the incidence
finset and count $\mathcal{I}(P, R)$ between point pairs $P \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2
\times (\mathbb{Z}/p^r\mathbb{Z})^2$ and rigid motions $R \subseteq \mathcal{R}_r =
\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z}) \times (\mathbb{Z}/p^r\mathbb{Z})^2$, and proving both
the universal Plancherel incidence bound and the improved restriction-duality incidence bounds.

## Main declarations

- `ZMod.rigidMotionIncidenceFinset`, `ZMod.rigidMotionIncidenceFinset_def`,
  `ZMod.mem_rigidMotionIncidenceFinset_iff`, `ZMod.rigidMotionIncidenceCount`,
  `ZMod.rigidMotionIncidenceCount_def`, `ZMod.rigidMotionIncidenceCount_eq_sum`,
  `ZMod.rigidMotionIncidenceCount_eq_zero_of_disjoint`:
  incidence relation $g \mathbf{y} + \mathbf{z} = \mathbf{x}$ and cardinality $\mathcal{I}(P, R)$.
- `ZMod.so2_inv_coe`: inverse equals transpose in $\mathrm{SO}_2(R)$ over any commutative ring.
- `ZMod.abs_rigidMotionIncidenceCount_sub_le_master`:
  master Fourier-orbit incidence discrepancy estimate reducing
  $|\mathcal{I}(A \times B, R) - |A||B||R|/p^{2r}|$ to the weighted orbit Fourier sum.
- `ZMod.abs_rigidMotionIncidenceCount_sub_le`:
  universal Plancherel incidence bound (`thm:9.5`) with explicit constant $1$ for all $r \ge 0$.
- `ZMod.abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_three`:
  improved incidence bound for $p \equiv 3 \pmod 4$ (`thm:9.4` (1)) with explicit constant
  $3^{1/4}$.
- `ZMod.abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_one`:
  improved incidence bound for $p \equiv 1 \pmod 4$ (`thm:9.4` (2)) with explicit constant
  $2^{1/4}$.
- `ZMod.incidence_range_comparison_mod_four_eq_three`,
  `ZMod.incidence_range_comparison_mod_four_eq_one`:
  exact range equivalences $|B| < p^{2r}$ and $|B| < p^{2r-1}$ comparing the bounds.

## Source correspondence

- `arXiv:2502.05818`, Section 3:
  - Rigid motions and incidences (lines 594–603): `ZMod.rigidMotionIncidenceFinset`,
    `ZMod.rigidMotionIncidenceCount`, and their API lemmas.
  - `\label{thm:9.5}` (lines 607–610): `ZMod.abs_rigidMotionIncidenceCount_sub_le`.
  - `\label{thm:9.4}` (lines 651–657):
    `ZMod.abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_three`,
    `ZMod.abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_one`.
  - Range comparison remark (lines 702–704):
    `ZMod.incidence_range_comparison_mod_four_eq_three`,
    `ZMod.incidence_range_comparison_mod_four_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace ZMod

open PaperLib.ZMod

section IncidenceDefinitions

/-- The finset of point-to-rigid-motion incidences
$\{((g, \mathbf{z}), (\mathbf{x}, \mathbf{y})) \in R \times P : g\mathbf{y} + \mathbf{z} =
\mathbf{x}\}$ over $(\mathbb{Z}/p^r\mathbb{Z})^2$. -/
def rigidMotionIncidenceFinset {p r : ℕ}
    (P : Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    Finset ((Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
        (Fin 2 → ZMod (p ^ r))) ×
      ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r)))) :=
  (R ×ˢ P).filter fun q ↦ q.1.1.1 *ᵥ q.2.2 + q.1.2 = q.2.1

/-- Definitional expansion of `ZMod.rigidMotionIncidenceFinset`. -/
lemma rigidMotionIncidenceFinset_def {p r : ℕ}
    (P : Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    rigidMotionIncidenceFinset P R =
      (R ×ˢ P).filter fun q ↦ q.1.1.1 *ᵥ q.2.2 + q.1.2 = q.2.1 := rfl

/-- Membership characterization for `ZMod.rigidMotionIncidenceFinset`. -/
@[simp, grind =]
theorem mem_rigidMotionIncidenceFinset_iff {p r : ℕ}
    {P : Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r)))}
    {R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))}
    {g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))}
    {z x y : Fin 2 → ZMod (p ^ r)} :
    ((g, z), (x, y)) ∈ rigidMotionIncidenceFinset P R ↔
      (g, z) ∈ R ∧ (x, y) ∈ P ∧ g.1 *ᵥ y + z = x := by
  rw [rigidMotionIncidenceFinset_def, Finset.mem_filter, Finset.mem_product]
  tauto

/-- The incidence count $\mathcal{I}(P, R) = \#\{((g, \mathbf{z}), (\mathbf{x}, \mathbf{y}))
\in R \times P : g\mathbf{y} + \mathbf{z} = \mathbf{x}\}$. -/
def rigidMotionIncidenceCount {p r : ℕ}
    (P : Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) : ℕ :=
  (rigidMotionIncidenceFinset P R).card

/-- Definitional expansion of `ZMod.rigidMotionIncidenceCount`. -/
lemma rigidMotionIncidenceCount_def {p r : ℕ}
    (P : Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    rigidMotionIncidenceCount P R = (rigidMotionIncidenceFinset P R).card := rfl

/-- Complex indicator-sum expression for `ZMod.rigidMotionIncidenceCount`. -/
theorem rigidMotionIncidenceCount_eq_sum {p r : ℕ}
    (P : Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    (rigidMotionIncidenceCount P R : ℂ) =
      ∑ r₀ ∈ R, ∑ xy ∈ P, if r₀.1.1 *ᵥ xy.2 + r₀.2 = xy.1 then (1 : ℂ) else 0 := by
  rw [rigidMotionIncidenceCount_def, rigidMotionIncidenceFinset_def, Finset.card_filter,
    Nat.cast_sum, Finset.sum_product]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Vanishing of `ZMod.rigidMotionIncidenceCount (B ×ˢ A) R` when every rigid motion
$(g, \mathbf{z}) \in R$ translates $g A$ disjointly from $B$. -/
theorem rigidMotionIncidenceCount_eq_zero_of_disjoint {p r : ℕ}
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r))))
    (hdisj : ∀ r₀ ∈ R, ∀ y ∈ A, r₀.1.1 *ᵥ y + r₀.2 ∉ B) :
    rigidMotionIncidenceCount (B ×ˢ A) R = 0 := by
  rw [rigidMotionIncidenceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨⟨g, z⟩, ⟨x, y⟩⟩ hmem
  rw [mem_rigidMotionIncidenceFinset_iff, Finset.mem_product] at hmem
  exact hdisj (g, z) hmem.1 y hmem.2.1.2 (hmem.2.2.symm ▸ hmem.2.1.1)

end IncidenceDefinitions

section FourierIncidenceBound

/-- In `Matrix.specialOrthogonalGroup (Fin 2) R` over any commutative ring `R`, the matrix of
the group inverse `g⁻¹` equals the transpose `g.1ᵀ`. -/
theorem so2_inv_coe {R : Type*} [CommRing R] (g : Matrix.specialOrthogonalGroup (Fin 2) R) :
    (g⁻¹).1 = g.1ᵀ := by
  obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
  rw [h01, neg_sq] at hsq
  have hmul : g.1 * g.1ᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [← h00, h01]
    · linear_combination hsq
    · ring
    · ring
    · linear_combination hsq
  calc (g⁻¹).1 = (g⁻¹).1 * (g.1 * g.1ᵀ) := by rw [hmul, Matrix.mul_one]
    _ = (g⁻¹ * g).1 * g.1ᵀ := by rw [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = g.1ᵀ := by rw [inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]

private lemma piAddChar_incidence_factor {p r : ℕ} [NeZero p]
    (g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))
    (z x y m : Fin 2 → ZMod (p ^ r)) :
    piAddChar (p ^ r) m (x - (g.1 *ᵥ y + z)) =
      piAddChar (p ^ r) x m *
        star (piAddChar (p ^ r) y ((g⁻¹).1 *ᵥ m)) *
        star (piAddChar (p ^ r) m z) := by
  have hdot : m ⬝ᵥ (g.1 *ᵥ y) = ((g⁻¹).1 *ᵥ m) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← so2_inv_coe g]
  rw [piAddChar_symm (p ^ r) x m, piAddChar_symm (p ^ r) y ((g⁻¹).1 *ᵥ m),
    star_piAddChar, star_piAddChar, piAddChar_apply, piAddChar_apply, piAddChar_apply,
    piAddChar_apply, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    dotProduct_sub, dotProduct_add, neg_dotProduct, neg_dotProduct, ← hdot]
  congr 1
  ring

private lemma fourier_incidences_expansion {p r : ℕ} [NeZero p]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    ((rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
        ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ) : ℂ) =
      ((p ^ (2 * r) : ℕ) : ℂ) *
        ∑ r₀ ∈ R, ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          (star (dftNorm p r (setIndicatorC A) m) *
            dftNorm p r (setIndicatorC B) ((r₀.1⁻¹).1 *ᵥ m)) *
            star (piAddChar (p ^ r) m r₀.2) := by
  have hp2r_ne : ((p ^ (2 * r) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne p))
  have hid : (rigidMotionIncidenceCount (A ×ˢ B) R : ℂ) =
      ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
        ∑ m : Fin 2 → ZMod (p ^ r),
          ∑ r₀ ∈ R, ∑ x ∈ A, ∑ y ∈ B,
            piAddChar (p ^ r) m (x - (r₀.1.1 *ᵥ y + r₀.2)) := by
    rw [rigidMotionIncidenceCount_eq_sum]
    have hpt : ∀ (r₀ : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
        (Fin 2 → ZMod (p ^ r))) (x y : Fin 2 → ZMod (p ^ r)),
        (if r₀.1.1 *ᵥ y + r₀.2 = x then (1 : ℂ) else 0) =
          ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
            ∑ m : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) m (x - (r₀.1.1 *ᵥ y + r₀.2)) := by
      intro r₀ x y
      have horth := sum_piAddChar_eq_ite_finTwo p r (x - (r₀.1.1 *ᵥ y + r₀.2))
      have hsymm : ∑ m : Fin 2 → ZMod (p ^ r),
            piAddChar (p ^ r) m (x - (r₀.1.1 *ᵥ y + r₀.2)) =
          ∑ m : Fin 2 → ZMod (p ^ r),
            piAddChar (p ^ r) (x - (r₀.1.1 *ᵥ y + r₀.2)) m :=
        Finset.sum_congr rfl fun m _ ↦ piAddChar_symm (p ^ r) m _
      rw [hsymm, horth]
      by_cases h : r₀.1.1 *ᵥ y + r₀.2 = x
      · rw [h, sub_self]
        simp only [↓reduceIte, inv_mul_cancel₀ hp2r_ne]
      · have hsub : x - (r₀.1.1 *ᵥ y + r₀.2) ≠ 0 := fun hs ↦ h (sub_eq_zero.mp hs).symm
        simp only [h, ↓reduceIte, hsub, mul_zero]
    have hprod : ∀ r₀ ∈ R,
        (∑ xy ∈ A ×ˢ B, if r₀.1.1 *ᵥ xy.2 + r₀.2 = xy.1 then (1 : ℂ) else 0) =
          ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
            ∑ x ∈ A, ∑ y ∈ B, ∑ m : Fin 2 → ZMod (p ^ r),
              piAddChar (p ^ r) m (x - (r₀.1.1 *ᵥ y + r₀.2)) := fun r₀ _ ↦ by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ hpt r₀ x y
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_comm (s := B), Finset.sum_comm (s := A), Finset.sum_comm (s := R)]
  have hzero : ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
      (∑ r₀ ∈ R, ∑ x ∈ A, ∑ y ∈ B,
        piAddChar (p ^ r) (0 : Fin 2 → ZMod (p ^ r)) (x - (r₀.1.1 *ᵥ y + r₀.2))) =
      (((A ×ˢ B).card : ℂ) * (R.card : ℂ) / ((p ^ (2 * r) : ℕ) : ℂ)) := by
    simp only [piAddChar_zero_left, AddChar.zero_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_product]
    push_cast
    ring
  simp only [Complex.ofReal_natCast]
  rw [hid, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
    mul_add, hzero, add_sub_cancel_left]
  conv_lhs => rw [Finset.mul_sum, ← Finset.mul_sum]; arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfactor : ∑ x ∈ A, ∑ y ∈ B,
      piAddChar (p ^ r) m (x - (r₀.1.1 *ᵥ y + r₀.2)) =
      (∑ x ∈ A, piAddChar (p ^ r) x m) *
        (∑ y ∈ B, star (piAddChar (p ^ r) y ((r₀.1⁻¹).1 *ᵥ m))) *
        star (piAddChar (p ^ r) m r₀.2) := by
    simp_rw [piAddChar_incidence_factor, ← Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hA : ∑ x ∈ A, piAddChar (p ^ r) x m =
      ((p ^ (2 * r) : ℕ) : ℂ) * star (dftNorm p r (setIndicatorC A) m) := by
    rw [star_dftNorm_setIndicatorC p r A m, mul_inv_cancel_left₀ hp2r_ne]
  have hB : ∑ y ∈ B, star (piAddChar (p ^ r) y ((r₀.1⁻¹).1 *ᵥ m)) =
      ((p ^ (2 * r) : ℕ) : ℂ) * dftNorm p r (setIndicatorC B) ((r₀.1⁻¹).1 *ᵥ m) := by
    have hstar := congrArg star (star_dftNorm_setIndicatorC p r B ((r₀.1⁻¹).1 *ᵥ m))
    rw [star_star, star_mul, star_inv₀, star_natCast, star_sum] at hstar
    rw [hstar, mul_left_comm, mul_inv_cancel₀ hp2r_ne, mul_one]
  rw [hfactor, hA, hB]
  calc ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
        (((p ^ (2 * r) : ℕ) : ℂ) * star (dftNorm p r (setIndicatorC A) m) *
          (((p ^ (2 * r) : ℕ) : ℂ) * dftNorm p r (setIndicatorC B) ((r₀.1⁻¹).1 *ᵥ m)) *
          star (piAddChar (p ^ r) m r₀.2))
      = (((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * ((p ^ (2 * r) : ℕ) : ℂ)) *
          (((p ^ (2 * r) : ℕ) : ℂ) *
            ((star (dftNorm p r (setIndicatorC A) m) *
              dftNorm p r (setIndicatorC B) ((r₀.1⁻¹).1 *ᵥ m)) *
              star (piAddChar (p ^ r) m r₀.2))) := by ring
    _ = ((p ^ (2 * r) : ℕ) : ℂ) *
          ((star (dftNorm p r (setIndicatorC A) m) *
            dftNorm p r (setIndicatorC B) ((r₀.1⁻¹).1 *ᵥ m)) *
            star (piAddChar (p ^ r) m r₀.2)) := by
          rw [inv_mul_cancel₀ hp2r_ne, one_mul]

private lemma sum_z_norm_fourier_slice_sq {p r : ℕ} [NeZero p]
    (E₀ : Finset (Fin 2 → ZMod (p ^ r))) (c : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ z : Fin 2 → ZMod (p ^ r), ‖∑ m ∈ E₀, c m * star (piAddChar (p ^ r) m z)‖ ^ 2 =
      ((p ^ (2 * r) : ℕ) : ℝ) * ∑ m ∈ E₀, ‖c m‖ ^ 2 := by
  have hC : ((∑ z : Fin 2 → ZMod (p ^ r),
        ‖∑ m ∈ E₀, c m * star (piAddChar (p ^ r) m z)‖ ^ 2 : ℝ) : ℂ) =
      (((p ^ (2 * r) : ℕ) : ℝ) * ∑ m ∈ E₀, ‖c m‖ ^ 2 : ℝ) := by
    have hnorm : ∀ z : Fin 2 → ZMod (p ^ r),
        ((‖∑ m ∈ E₀, c m * star (piAddChar (p ^ r) m z)‖ ^ 2 : ℝ) : ℂ) =
          (∑ m₁ ∈ E₀, c m₁ * star (piAddChar (p ^ r) m₁ z)) *
            star (∑ m₂ ∈ E₀, c m₂ * star (piAddChar (p ^ r) m₂ z)) := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    simp only [Complex.ofReal_sum, hnorm, star_sum]
    have hprod : ∑ z : Fin 2 → ZMod (p ^ r),
          (∑ m₁ ∈ E₀, c m₁ * star (piAddChar (p ^ r) m₁ z)) *
            (∑ m₂ ∈ E₀, star (c m₂ * star (piAddChar (p ^ r) m₂ z))) =
        ∑ m₁ ∈ E₀, ∑ m₂ ∈ E₀, c m₁ * star (c m₂) *
          ∑ z : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) (m₂ - m₁) z := by
      calc ∑ z : Fin 2 → ZMod (p ^ r),
            (∑ m₁ ∈ E₀, c m₁ * star (piAddChar (p ^ r) m₁ z)) *
              (∑ m₂ ∈ E₀, star (c m₂ * star (piAddChar (p ^ r) m₂ z)))
          = ∑ z : Fin 2 → ZMod (p ^ r), ∑ m₁ ∈ E₀, ∑ m₂ ∈ E₀,
              c m₁ * star (c m₂) * piAddChar (p ^ r) (m₂ - m₁) z := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            have hchar : star (piAddChar (p ^ r) m₁ z) *
                star (star (piAddChar (p ^ r) m₂ z)) =
                piAddChar (p ^ r) (m₂ - m₁) z := by
              rw [star_star, star_piAddChar, piAddChar_apply, piAddChar_apply,
                piAddChar_apply, ← AddChar.map_add_eq_mul, neg_dotProduct,
                sub_dotProduct, add_comm, ← sub_eq_add_neg]
            rw [star_mul, ← hchar]
            ring
        _ = ∑ m₁ ∈ E₀, ∑ z : Fin 2 → ZMod (p ^ r), ∑ m₂ ∈ E₀,
              c m₁ * star (c m₂) * piAddChar (p ^ r) (m₂ - m₁) z := Finset.sum_comm
        _ = ∑ m₁ ∈ E₀, ∑ m₂ ∈ E₀, ∑ z : Fin 2 → ZMod (p ^ r),
              c m₁ * star (c m₂) * piAddChar (p ^ r) (m₂ - m₁) z :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum _ _ _).symm
    rw [hprod]
    simp_rw [sum_piAddChar_eq_ite_finTwo, sub_eq_zero]
    have hdiag : ∀ m₁ ∈ E₀,
        ∑ m₂ ∈ E₀, c m₁ * star (c m₂) *
          (if m₂ = m₁ then ((p ^ (2 * r) : ℕ) : ℂ) else 0) =
        ((p ^ (2 * r) : ℕ) : ℂ) * ((‖c m₁‖ ^ 2 : ℝ) : ℂ) := fun m₁ hm₁ ↦ by
      rw [Finset.sum_eq_single m₁]
      · simp only [↓reduceIte, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
        ring
      · intro m₂ _ hne
        simp [hne]
      · intro hnot
        exact False.elim (hnot hm₁)
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    push_cast
    rfl
  exact Complex.ofReal_injective hC

/-- **Master Fourier-orbit incidence discrepancy estimate**: for an odd prime $p$, $r \ge 0$,
sets $A, B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$, and rigid motions
$R \subseteq \mathcal{R}_r$,
$\left|\mathcal{I}(A \times B, R) - \frac{|A||B||R|}{p^{2r}}\right| \le
p^{3r} |R|^{1/2} \left(\sum_{\mathbf{m} \ne \mathbf{0}} \sum_{\mathbf{m}' \in V_{\mathbf{m}}}
p^{v_{\mathbf{m}}} |\widehat{A}(\mathbf{m})|^2 |\widehat{B}(\mathbf{m}')|^2\right)^{1/2}$. -/
theorem abs_rigidMotionIncidenceCount_sub_le_master {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    |((rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
        ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ))| ≤
      (p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
        Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) := by
  classical
  let E₀ : Finset (Fin 2 → ZMod (p ^ r)) := Finset.univ.erase 0
  let c : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) →
      (Fin 2 → ZMod (p ^ r)) → ℂ :=
    fun g m ↦ star (dftNorm p r (setIndicatorC A) m) *
      dftNorm p r (setIndicatorC B) ((g⁻¹).1 *ᵥ m)
  let Δ : ℝ := (rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
    ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ)
  have hexp := fourier_incidences_expansion A B R
  have hΔ_coe : ((Δ : ℝ) : ℂ) =
      ((rigidMotionIncidenceCount (A ×ˢ B) R : ℂ) -
        ((A ×ˢ B).card : ℂ) * (R.card : ℂ) / ((p ^ (2 * r) : ℕ) : ℂ)) := by
    dsimp only [Δ]
    push_cast
    rfl
  have hnorm_Δ : |Δ| = ((p ^ (2 * r) : ℕ) : ℝ) *
      ‖∑ r₀ ∈ R, ∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ := by
    have h := congrArg (‖·‖) (hΔ_coe.trans hexp)
    rwa [Complex.norm_real, norm_mul, Complex.norm_natCast] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ))
    (fun r₀ ↦ ‖∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖)
  simp only [one_pow, one_mul, mul_one, Finset.sum_const, nsmul_eq_mul] at hcs
  have htri : ‖∑ r₀ ∈ R, ∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2 ≤
      (R.card : ℝ) *
        ∑ r₀ ∈ R, ‖∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le R _) 2).trans hcs
  have huniv : ∑ r₀ ∈ R, ‖∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2 ≤
      ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        ∑ z : Fin 2 → ZMod (p ^ r),
          ‖∑ m ∈ E₀, c g m * star (piAddChar (p ^ r) m z)‖ ^ 2 := by
    calc ∑ r₀ ∈ R, ‖∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2
        ≤ ∑ r₀ : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
            (Fin 2 → ZMod (p ^ r)),
            ‖∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
            ∑ z : Fin 2 → ZMod (p ^ r),
              ‖∑ m ∈ E₀, c g m * star (piAddChar (p ^ r) m z)‖ ^ 2 :=
          Fintype.sum_prod_type _
  have hparseval : ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
        ∑ z : Fin 2 → ZMod (p ^ r),
          ‖∑ m ∈ E₀, c g m * star (piAddChar (p ^ r) m z)‖ ^ 2 =
      ((p ^ (2 * r) : ℕ) : ℝ) *
        ∑ m ∈ E₀, ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 := by
    simp_rw [sum_z_norm_fourier_slice_sq E₀, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hc_norm : ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)), ‖c g m‖ ^ 2 =
        ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
            ‖dftNorm p r (setIndicatorC B) ((g⁻¹).1 *ᵥ m)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [c, norm_mul, norm_star, mul_pow]
    have hinv : ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
          ‖dftNorm p r (setIndicatorC B) ((g⁻¹).1 *ᵥ m)‖ ^ 2 =
        ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
          ‖dftNorm p r (setIndicatorC B) (g.1 *ᵥ m)‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.inv _) _ _ fun g ↦ by simp
    rw [hc_norm, hinv, sum_so2_mulVec_eq_card_so2Stabilizer_mul_sum_so2Orbit m
        (fun x ↦ ‖dftNorm p r (setIndicatorC B) x‖ ^ 2),
      card_so2Stabilizer_eq hp2 hm0]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    push_cast
    ring
  have hΔ_sq : Δ ^ 2 ≤
      ((p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
        Real.sqrt (∑ m ∈ E₀, ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2)) ^ 2 := by
    have hsq_Δ : Δ ^ 2 = ((p ^ (2 * r) : ℕ) : ℝ) ^ 2 *
        ‖∑ r₀ ∈ R, ∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2 := by
      rw [← sq_abs Δ, hnorm_Δ, mul_pow]
    have hsum_nonneg : 0 ≤ ∑ m ∈ E₀, ∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hrhs_sq : ((p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
        Real.sqrt (∑ m ∈ E₀, ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2)) ^ 2 =
        ((p ^ (2 * r) : ℕ) : ℝ) ^ 2 * (R.card : ℝ) *
          (((p ^ (2 * r) : ℕ) : ℝ) *
            ∑ m ∈ E₀, ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hsum_nonneg]
      have hp6 : ((p ^ (2 * r) : ℕ) : ℝ) ^ 2 * ((p ^ (2 * r) : ℕ) : ℝ) =
          ((p : ℝ) ^ (3 * r)) ^ 2 := by
        push_cast
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [← hp6]
      ring
    rw [hsq_Δ, hrhs_sq, mul_assoc (((p ^ (2 * r) : ℕ) : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ‖∑ r₀ ∈ R, ∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2
        ≤ (R.card : ℝ) *
            ∑ r₀ ∈ R, ‖∑ m ∈ E₀, c r₀.1 m * star (piAddChar (p ^ r) m r₀.2)‖ ^ 2 := htri
      _ ≤ (R.card : ℝ) *
            ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)),
              ∑ z : Fin 2 → ZMod (p ^ r),
                ‖∑ m ∈ E₀, c g m * star (piAddChar (p ^ r) m z)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left huniv (Nat.cast_nonneg _)
      _ = (R.card : ℝ) * (((p ^ (2 * r) : ℕ) : ℝ) *
            ∑ m ∈ E₀, ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) := by rw [hparseval]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hΔ_sq (by positivity))

/-- **Universal discrete Fourier incidence bound** (Section 3 Theorem `thm:9.5`, lines 607–610):
for any odd prime $p$, $r \in \mathbb{N}$, $P = A \times B \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2
\times (\mathbb{Z}/p^r\mathbb{Z})^2$, and $R \subseteq \mathcal{R}_r$,
$|\mathcal{I}(P, R) - |P||R|/p^{2r}| \le p^{(3r - 1)/2} |P|^{1/2} |R|^{1/2}$. -/
theorem abs_rigidMotionIncidenceCount_sub_le {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    |((rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
        ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ))| ≤
      (p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hmaster := abs_rigidMotionIncidenceCount_sub_le_master hp2 A B R
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hsub : Subsingleton (Fin 2 → ZMod (p ^ 0)) := by
      rw [pow_zero]
      infer_instance
    have hE0 : Finset.univ.erase (0 : Fin 2 → ZMod (p ^ 0)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      exact (Finset.mem_erase.mp hm).1 (Subsingleton.elim m 0)
    rw [hE0, Finset.sum_empty, Real.sqrt_zero] at hmaster
    have hzero_rhs : (p : ℝ) ^ (3 * 0) * Real.sqrt (R.card : ℝ) * 0 = 0 := mul_zero _
    rw [hzero_rhs] at hmaster
    exact hmaster.trans (by positivity)
  · have hsum_le : ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 ≤
        (p : ℝ) ^ (-(3 * (r : ℝ) + 1)) * (A.card : ℝ) * (B.card : ℝ) := by
      have hterm : ∀ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          (∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ≤
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ((p : ℝ) ^ (r - 1) * (((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (B.card : ℝ))) := by
        intro m hm
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        have hv : vecPadicVal p r m ≤ r - 1 := by
          have := vecPadicVal_lt_of_ne_zero hm0
          omega
        have hfactor : (∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) =
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ((p : ℝ) ^ vecPadicVal p r m *
                ∑ m' ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          ring
        rw [hfactor]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hpow_le : (p : ℝ) ^ vecPadicVal p r m ≤ (p : ℝ) ^ (r - 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hv
        have horb_le : ∑ m' ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 ≤
            ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (B.card : ℝ) := by
          rw [← plancherel_dftNorm_setIndicatorC p r B]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        exact mul_le_mul hpow_le horb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (pow_nonneg hp_pos.le _)
      have htot : ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 ≤
          ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (A.card : ℝ) := by
        rw [← plancherel_dftNorm_setIndicatorC p r A]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hexp : (p : ℝ) ^ (r - 1) * ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ =
          (p : ℝ) ^ (-(3 * (r : ℝ) + 1)) := by
        push_cast
        rw [← Real.rpow_natCast (p : ℝ) (r - 1), ← Real.rpow_natCast (p : ℝ) (2 * r),
          ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        congr 1
        rw [Nat.cast_sub hr_pos, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        ring
      calc ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2
          ≤ ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ((p : ℝ) ^ (r - 1) * (((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (B.card : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2) *
              ((p : ℝ) ^ (r - 1) * (((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (B.card : ℝ))) := by
            rw [Finset.sum_mul]
        _ ≤ (((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (A.card : ℝ)) *
              ((p : ℝ) ^ (r - 1) * (((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (B.card : ℝ))) :=
            mul_le_mul_of_nonneg_right htot (by positivity)
        _ = ((p : ℝ) ^ (r - 1) * ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * ((p ^ (2 * r) : ℕ) : ℝ)⁻¹) *
              (A.card : ℝ) * (B.card : ℝ) := by ring
        _ = (p : ℝ) ^ (-(3 * (r : ℝ) + 1)) * (A.card : ℝ) * (B.card : ℝ) := by rw [hexp]
    refine hmaster.trans ?_
    have hsqrt_le : Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ≤
        (p : ℝ) ^ (-((3 * (r : ℝ) + 1) / 2)) * ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ^ 2 ≤
          ((p : ℝ) ^ (-((3 * (r : ℝ) + 1) / 2)) *
            ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
        rw [Real.sq_sqrt hsum_nonneg, mul_pow, ← Real.rpow_mul_natCast hp_pos.le,
          ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
        have hp_exp : -((3 * (r : ℝ) + 1) / 2) * (2 : ℕ) = -(3 * (r : ℝ) + 1) := by
          push_cast; ring
        have hab_exp : (1 : ℝ) / 2 * (2 : ℕ) = 1 := by push_cast; norm_num
        rw [hp_exp, hab_exp, Real.rpow_one, Finset.card_product, Nat.cast_mul, ← mul_assoc]
        exact hsum_le
      exact le_of_sq_le_sq hsq (by positivity)
    calc (p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
          Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2)
        ≤ (p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
            ((p : ℝ) ^ (-((3 * (r : ℝ) + 1) / 2)) * ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
            ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (p : ℝ) (3 * r), Real.sqrt_eq_rpow]
          have hadd : (p : ℝ) ^ ((3 * r : ℕ) : ℝ) * (p : ℝ) ^ (-((3 * (r : ℝ) + 1) / 2)) =
              (p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) := by
            rw [← Real.rpow_add hp_pos]
            congr 1
            push_cast
            ring
          calc (p : ℝ) ^ ((3 * r : ℕ) : ℝ) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
                ((p : ℝ) ^ (-((3 * (r : ℝ) + 1) / 2)) * ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2))
              = ((p : ℝ) ^ ((3 * r : ℕ) : ℝ) * (p : ℝ) ^ (-((3 * (r : ℝ) + 1) / 2))) *
                  ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) := by ring
            _ = (p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
                  ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [hadd]

private lemma incidence_bound_of_weighted_sum_le {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r))))
    {c a b : ℝ} (hc : 0 ≤ c) (hb : 3 * (r : ℝ) + a / 2 = b)
    (hsum : ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
        ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 ≤
      Real.sqrt c * (p : ℝ) ^ a * (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) :
    |((rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
        ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ))| ≤
      c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ b *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
        (B.card : ℝ) ^ ((1 : ℝ) / 4) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hraw := abs_rigidMotionIncidenceCount_sub_le_master hp2 A B R
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      ∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsqrt_le : Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
        ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ≤
      c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (a / 2) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) ^ ((1 : ℝ) / 4) := by
    have hsq : Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ^ 2 ≤
        (c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (a / 2) *
          ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [Real.sq_sqrt hsum_nonneg, mul_pow, mul_pow, mul_pow]
      have hc4 : (c ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt c := by
        rw [← Real.rpow_mul_natCast hc, show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      have hpa : ((p : ℝ) ^ (a / 2)) ^ 2 = (p : ℝ) ^ a := by
        rw [← Real.rpow_mul_natCast hp_pos.le, show a / 2 * (2 : ℕ) = a by norm_num]
      have hP : (((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (A.card : ℝ) * (B.card : ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num,
          Real.rpow_one, Finset.card_product, Nat.cast_mul]
      have hB : ((B.card : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (B.card : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
          show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num]
      have hB3 : (B.card : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / 2) = (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one (B.card : ℝ)]
        rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num)]
        congr 1
        norm_num
      rw [hc4, hpa, hP, hB]
      calc ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
                ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2
          ≤ Real.sqrt c * (p : ℝ) ^ a * (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := hsum
        _ = Real.sqrt c * (p : ℝ) ^ a * ((A.card : ℝ) * (B.card : ℝ)) *
              (B.card : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← hB3]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  refine hraw.trans ?_
  calc (p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
        Real.sqrt (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ∑ m' ∈ so2Orbit p r m,
            (p : ℝ) ^ vecPadicVal p r m *
              ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
              ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2)
      ≤ (p : ℝ) ^ (3 * r) * Real.sqrt (R.card : ℝ) *
          (c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (a / 2) *
            ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ b *
          ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
          (B.card : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (p : ℝ) (3 * r), Real.sqrt_eq_rpow]
        have hadd : (p : ℝ) ^ ((3 * r : ℕ) : ℝ) * (p : ℝ) ^ (a / 2) = (p : ℝ) ^ b := by
          rw [← Real.rpow_add hp_pos, ← hb]
          congr 1
          push_cast
          ring
        calc (p : ℝ) ^ ((3 * r : ℕ) : ℝ) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
              (c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ (a / 2) *
                ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) ^ ((1 : ℝ) / 4))
            = c ^ ((1 : ℝ) / 4) * ((p : ℝ) ^ ((3 * r : ℕ) : ℝ) * (p : ℝ) ^ (a / 2)) *
                ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
                (B.card : ℝ) ^ ((1 : ℝ) / 4) := by ring
          _ = c ^ ((1 : ℝ) / 4) * (p : ℝ) ^ b *
                ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
                (B.card : ℝ) ^ ((1 : ℝ) / 4) := by rw [hadd]

/-- **Improved incidence bound for $p \equiv 3 \pmod 4$** (Section 3 Theorem `thm:9.4` (1),
lines 651–654): for any prime $p \equiv 3 \pmod 4$, $r \ge 1$, $P = A \times B$, and
$R \subseteq \mathcal{R}_r$,
$|\mathcal{I}(P, R) - |P||R|/p^{2r}| \le 3^{1/4}\, p^{r - 1/2} |P|^{1/2} |R|^{1/2} |B|^{1/4}$. -/
theorem abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    |((rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
        ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ))| ≤
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((r : ℝ) - 1 / 2) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
        (B.card : ℝ) ^ ((1 : ℝ) / 4) :=
  incidence_bound_of_weighted_sum_le (by omega) A B R (by norm_num) (by ring)
    (sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_three hp4 hr A B)

/-- **Improved incidence bound for $p \equiv 1 \pmod 4$** (Section 3 Theorem `thm:9.4` (2),
lines 651–656): for any prime $p \equiv 1 \pmod 4$, $r \ge 1$, $P = A \times B$, and
$R \subseteq \mathcal{R}_r$,
$|\mathcal{I}(P, R) - |P||R|/p^{2r}| \le 2^{1/4}\, p^{r - 1/4} |P|^{1/2} |R|^{1/2} |B|^{1/4}$. -/
theorem abs_rigidMotionIncidenceCount_sub_le_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r)))) :
    |((rigidMotionIncidenceCount (A ×ˢ B) R : ℝ) -
        ((A ×ˢ B).card : ℝ) * (R.card : ℝ) / ((p ^ (2 * r) : ℕ) : ℝ))| ≤
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((r : ℝ) - 1 / 4) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
        (B.card : ℝ) ^ ((1 : ℝ) / 4) :=
  incidence_bound_of_weighted_sum_le (by omega) A B R (by norm_num) (by ring)
    (sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_one hp4 hr A B)

end FourierIncidenceBound

section RangeComparison

private lemma rpow_quarter_lt_iff {p : ℕ} (hp_gt : 1 < p) {Bcard : ℕ} (hB : 0 < Bcard)
    {e₁ e₂ : ℝ} (m : ℕ) (hm : (m : ℝ) = 4 * (e₂ - e₁)) :
    (p : ℝ) ^ e₁ * (Bcard : ℝ) ^ ((1 : ℝ) / 4) < (p : ℝ) ^ e₂ ↔ Bcard < p ^ m := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hB_pos : (0 : ℝ) < Bcard := Nat.cast_pos.mpr hB
  have hdiv : (p : ℝ) ^ e₁ * (Bcard : ℝ) ^ ((1 : ℝ) / 4) < (p : ℝ) ^ e₂ ↔
      (Bcard : ℝ) ^ ((1 : ℝ) / 4) < (p : ℝ) ^ (e₂ - e₁) := by
    rw [sub_eq_add_neg, Real.rpow_add hp_pos]
    constructor
    · intro h
      have h1 := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hp_pos (-e₁))
      have hl : (p : ℝ) ^ (-e₁) * ((p : ℝ) ^ e₁ * (Bcard : ℝ) ^ ((1 : ℝ) / 4)) =
          (Bcard : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← mul_assoc, ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hr : (p : ℝ) ^ (-e₁) * (p : ℝ) ^ e₂ = (p : ℝ) ^ e₂ * (p : ℝ) ^ (-e₁) := mul_comm _ _
      rwa [hl, hr] at h1
    · intro h
      have h1 := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hp_pos e₁)
      have hr : (p : ℝ) ^ e₁ * ((p : ℝ) ^ e₂ * (p : ℝ) ^ (-e₁)) = (p : ℝ) ^ e₂ := by
        rw [mul_left_comm, ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      rwa [hr] at h1
  rw [hdiv]
  have hpow4 : (Bcard : ℝ) ^ ((1 : ℝ) / 4) < (p : ℝ) ^ (e₂ - e₁) ↔
      (Bcard : ℝ) < (p : ℝ) ^ m := by
    have h4 : (((Bcard : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)) = (Bcard : ℝ) := by
      rw [← Real.rpow_mul_natCast hB_pos.le, show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num,
        Real.rpow_one]
    have hp4 : (((p : ℝ) ^ (e₂ - e₁)) ^ (4 : ℕ)) = (p : ℝ) ^ m := by
      rw [← Real.rpow_mul_natCast hp_pos.le, show (e₂ - e₁) * (4 : ℕ) = m by push_cast; linarith,
        Real.rpow_natCast]
    constructor
    · intro h
      calc (Bcard : ℝ) = ((Bcard : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := h4.symm
        _ < ((p : ℝ) ^ (e₂ - e₁)) ^ (4 : ℕ) :=
            pow_lt_pow_left₀ h (Real.rpow_nonneg hB_pos.le _) (by decide)
        _ = (p : ℝ) ^ m := hp4
    · intro h
      by_contra hle
      push Not at hle
      have hcontr : (p : ℝ) ^ m ≤ (Bcard : ℝ) := by
        calc (p : ℝ) ^ m = ((p : ℝ) ^ (e₂ - e₁)) ^ (4 : ℕ) := hp4.symm
          _ ≤ ((Bcard : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
              pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hle 4
          _ = (Bcard : ℝ) := h4
      linarith
  rw [hpow4]
  exact_mod_cast Iff.rfl

private lemma rpow_quarter_product_lt_iff {p r : ℕ} [Fact p.Prime]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r))))
    (hA : A.Nonempty) (hB : B.Nonempty) (hR : R.Nonempty)
    {e₁ e₂ : ℝ} (m : ℕ) (hm : (m : ℝ) = 4 * (e₂ - e₁)) :
    (p : ℝ) ^ e₁ *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
        (B.card : ℝ) ^ ((1 : ℝ) / 4) <
      (p : ℝ) ^ e₂ *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) ↔
      B.card < p ^ m := by
  have hp : p.Prime := Fact.out
  have hP_pos : 0 < ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hA.product hB))) _
  have hR_pos : 0 < (R.card : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR.card_pos) _
  have h1 : (p : ℝ) ^ e₁ * ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) *
        (R.card : ℝ) ^ ((1 : ℝ) / 2) * (B.card : ℝ) ^ ((1 : ℝ) / 4) =
      ((p : ℝ) ^ e₁ * (B.card : ℝ) ^ ((1 : ℝ) / 4)) *
        (((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2)) := by ring
  have h2 : (p : ℝ) ^ e₂ * ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) *
        (R.card : ℝ) ^ ((1 : ℝ) / 2) =
      (p : ℝ) ^ e₂ *
        (((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2)) := by ring
  rw [h1, h2, mul_lt_mul_iff_left₀ (mul_pos hP_pos hR_pos)]
  exact rpow_quarter_lt_iff hp.one_lt hB.card_pos m hm

/-- **Range comparison for $p \equiv 3 \pmod 4$** (Section 3 Remark, lines 702–704):
for $P = A \times B$ and $R$ nonempty, the error exponent of Theorem `thm:9.4` (1) strictly beats
that of Theorem `thm:9.5` if and only if $|B| < p^{2r}$. -/
theorem incidence_range_comparison_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r))))
    (hA : A.Nonempty) (hB : B.Nonempty) (hR : R.Nonempty) :
    (p : ℝ) ^ ((r : ℝ) - 1 / 2) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
        (B.card : ℝ) ^ ((1 : ℝ) / 4) <
      (p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) ↔
      B.card < p ^ (2 * r) :=
  rpow_quarter_product_lt_iff A B R hA hB hR (2 * r) (by push_cast; ring)

/-- **Range comparison for $p \equiv 1 \pmod 4$** (Section 3 Remark, lines 702–704):
for $r \ge 1$ and $P = A \times B$, $R$ nonempty, the error exponent of Theorem `thm:9.4` (2)
strictly beats that of Theorem `thm:9.5` if and only if $|B| < p^{2r - 1}$. -/
theorem incidence_range_comparison_mod_four_eq_one {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (A B : Finset (Fin 2 → ZMod (p ^ r)))
    (R : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ×
      (Fin 2 → ZMod (p ^ r))))
    (hA : A.Nonempty) (hB : B.Nonempty) (hR : R.Nonempty) :
    (p : ℝ) ^ ((r : ℝ) - 1 / 4) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) *
        (B.card : ℝ) ^ ((1 : ℝ) / 4) <
      (p : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
        ((A ×ˢ B).card : ℝ) ^ ((1 : ℝ) / 2) * (R.card : ℝ) ^ ((1 : ℝ) / 2) ↔
      B.card < p ^ (2 * r - 1) := by
  refine rpow_quarter_product_lt_iff A B R hA hB hR (2 * r - 1) ?_
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

end RangeComparison

end ZMod

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2Cosets

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Borel Coset Factorizations of $\mathrm{Mat}_2^*(\mathbb{Z})$ and Singular Matrix Orbits

Lean 4 formalization of Sections 4 and 5 of `HBGL2Qv2.tex`
(`arXiv:2507.09979` v2) covering:

1. **Right- and left-$B(\mathbb{Z})$ factorizations of $\mathrm{Mat}_2^*(\mathbb{Z})$**:
   `existsUnique_borelCosetRep_mul_lowerTri_mul_borel`, `mat2StarBorelRightEquiv`,
   `leftBorelRep`, `existsUnique_borel_mul_leftBorelRep`,
   `existsUnique_borel_mul_lowerTri_mul_leftBorelRep`, `mat2StarBorelLeftEquiv`,
   `mat2StarBorelLeftEquiv_spec`, `mat2StarBorelLeftEquiv_det`,
   `mat2StarBorelLeftEquiv_row`, and `mat2StarBorelLeftEquiv_row_pair`.
2. **Singular integer matrices and Appendix Lemma 5.1**:
   counterexamples (`zero_not_in_literal_lemma51_orbits`,
   `diag_zero_two_not_in_literal_lemma51_orbits`, `neg_one_not_in_stabilizer_betaI`),
   complete orbit decomposition (`SingularOrbitRep`, `singularOrbitMat`,
   `existsUnique_singularOrbitRep`), and stabilizer characterizations (`stabilizer_betaI_iff`,
   `stabilizer_betaII_iff`).

## Source correspondence

- Right- and left-$B(\mathbb{Z})$ factorizations (`HBGL2Qv2.tex:1767-1880`, Proposition 4.1):
  `existsUnique_borelCosetRep_mul_lowerTri_mul_borel`, `mat2StarBorelRightEquiv`,
  `leftBorelRep`, `existsUnique_borel_mul_lowerTri_mul_leftBorelRep`, `mat2StarBorelLeftEquiv`,
  `mat2StarBorelLeftEquiv_row_pair`.
- Appendix Lemma 5.1 (`HBGL2Qv2.tex:2108-2241`, eqs. `(5.5)`–`(5.21)`):
  `zero_not_in_literal_lemma51_orbits`, `diag_zero_two_not_in_literal_lemma51_orbits`,
  `neg_one_not_in_stabilizer_betaI`, `SingularOrbitRep`, `singularOrbitMat`,
  `existsUnique_singularOrbitRep`, `stabilizer_betaI_iff`, `stabilizer_betaII_iff`.
-/

public section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix

/-! ### Right- and Left-`B(ℤ)` Factorizations of `Mat₂*(ℤ)` -/

private lemma gl2Z_mul_apply_00 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_01 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_10 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_mul_apply_11 (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl2Z_det_unit_mul (g : GL (Fin 2) ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) -
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) =
      (g.det : ℤ) := by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

private lemma int_unit_or_neg (x : ℤ) (hx : IsUnit x) : x = 1 ∨ x = -1 := Int.isUnit_iff.mp hx

private def lowerTriRepMat (q p : ℕ+) (r : Fin p) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]]

private lemma lowerTriRepMat_det_ne_zero (q p : ℕ+) (r : Fin p) :
    (lowerTriRepMat q p r).det ≠ 0 := by
  rw [lowerTriRepMat, Matrix.det_fin_two_of, zero_mul, sub_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr q.ne_zero) (Nat.cast_ne_zero.mpr p.ne_zero)

private lemma borelCosetRep_mul_lowerTri_col1 (u : PrimitivePair) (q p : ℕ+) (r : Fin p) :
    ((borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q p r) 0 1 = (p : ℤ) * u.1.1 ∧
    ((borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q p r) 1 1 =
      (p : ℤ) * u.1.2 := by
  rw [gl2Z_mul_apply_01, gl2Z_mul_apply_11, lowerTriRepMat]
  simp only [borelCosetRep_zero_one, borelCosetRep_one_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
  exact ⟨mul_comm _ _, mul_comm _ _⟩

private lemma rightBorel_exists_aux (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    ∃ (u : PrimitivePair) (p q : ℕ+) (r : Fin p) (b : borelGL2Z),
      M = (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] * (b.1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hcol1_ne : M 0 1 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h; push Not at h; apply hM; rw [Matrix.det_fin_two, h.1, h.2]; ring
  set p_nat : ℕ := Int.gcd (M 0 1) (M 1 1)
  have hp_pos : 0 < p_nat := by
    rcases hcol1_ne with h0 | h0
    · exact Int.gcd_pos_of_ne_zero_left (M 1 1) h0
    · exact Int.gcd_pos_of_ne_zero_right (M 0 1) h0
  set p₀ : ℕ+ := ⟨p_nat, hp_pos⟩
  obtain ⟨m', n', hcop, hm'_eq, hn'_eq⟩ := Int.exists_gcd_one hp_pos
  have hm'_g : M 0 1 = m' * (p₀ : ℤ) := hm'_eq; have hn'_g : M 1 1 = n' * (p₀ : ℤ) := hn'_eq
  set u₀ : PrimitivePair := primitivePairOfCoprime m' n' hcop
  set ε₂ : ℤˣ := primitivePairSign m' n'; have hspec := primitivePairOfCoprime_spec m' n' hcop
  have hcol_M : M 0 1 = (ε₂ : ℤ) * (p₀ : ℤ) * u₀.1.1 ∧
      M 1 1 = (ε₂ : ℤ) * (p₀ : ℤ) * u₀.1.2 := by
    refine ⟨?_, ?_⟩ <;> [rw [hm'_g, hspec.1]; rw [hn'_g, hspec.2]] <;> ring
  set N : Matrix (Fin 2) (Fin 2) ℤ :=
    (((borelCosetRep u₀)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * M
  have hN_col1 : N 0 1 = 0 ∧ N 1 1 = (ε₂ : ℤ) * (p₀ : ℤ) := by
    set γ := borelCosetRep u₀
    have hinv : ((γ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    have hmul_col : ∀ i : Fin 2, N i 1 = (ε₂ : ℤ) * (p₀ : ℤ) *
        (((γ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
          (γ : Matrix (Fin 2) (Fin 2) ℤ)) i 1 := fun i ↦ by
      dsimp [N]; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hcol_M.1, hcol_M.2, borelCosetRep_zero_one, borelCosetRep_one_one]; ring
    exact ⟨by rw [hmul_col 0, hinv]; simp, by rw [hmul_col 1, hinv]; simp⟩
  have hN_det : N.det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero ((borelCosetRep u₀)⁻¹).det_ne_zero hM
  have hN00_ne : N 0 0 ≠ 0 := fun h0 ↦ hN_det (by rw [Matrix.det_fin_two, h0, hN_col1.1]; ring)
  obtain ⟨ε₁, q₀, hN00⟩ := HeckeBaxter.int_sign_unit hN00_ne; set tval : ℤ := (ε₁ : ℤ) * N 1 0
  have hp_int_pos : (0 : ℤ) < (p₀ : ℤ) := Nat.cast_pos.mpr p₀.pos
  have hr_nn : 0 ≤ tval % (p₀ : ℤ) := Int.emod_nonneg _ hp_int_pos.ne'
  set r₀ : Fin p₀ := ⟨(tval % (p₀ : ℤ)).toNat, by
    exact_mod_cast (Int.toNat_of_nonneg hr_nn).symm ▸ Int.emod_lt_of_pos tval hp_int_pos⟩
  set c₀ : ℤ := (ε₁ : ℤ) * (tval / (p₀ : ℤ))
  set b₀ : borelGL2Z := HeckeBaxter.mkBorelGL2Z ε₁ ε₂ c₀
  have hN_eq : N = lowerTriRepMat q₀ p₀ r₀ * (b₀.1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [lowerTriRepMat, HeckeBaxter.mkBorelGL2Z_coe]; ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [gl2Z_mul_apply_00]; simp [hN00, mul_comm]
    · rw [gl2Z_mul_apply_01]; simp [hN_col1.1]
    · rw [gl2Z_mul_apply_10]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hmod := Int.emod_def tval (p₀ : ℤ)
      have hr_coe : (r₀.1 : ℤ) = tval % (p₀ : ℤ) := Int.toNat_of_nonneg hr_nn
      have hrem : tval = (p₀ : ℤ) * (tval / (p₀ : ℤ)) + (r₀.1 : ℤ) := by
        rw [hr_coe]; linear_combination -hmod
      have htval : (ε₁ : ℤ) * tval = N 1 0 := by
        dsimp [tval]; rw [← mul_assoc, HeckeBaxter.int_unit_sq, one_mul]
      rw [← htval, hrem]; dsimp [c₀]; ring
    · rw [gl2Z_mul_apply_11]; simp [hN_col1.2, mul_comm]
  refine ⟨u₀, p₀, q₀, r₀, b₀, ?_⟩
  have hM' : (borelCosetRep u₀ : Matrix (Fin 2) (Fin 2) ℤ) * N = M := by
    dsimp [N]; rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  rw [← hM', hN_eq, ← Matrix.mul_assoc]; rfl

private lemma rightBorel_unique_aux
    {u₁ u₂ : PrimitivePair} {p₁ p₂ q₁ q₂ : ℕ+} {r₁ : Fin p₁} {r₂ : Fin p₂} {b₁ b₂ : borelGL2Z}
    (heq : (borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q₁ : ℤ), 0], ![(r₁ : ℤ), (p₁ : ℤ)]] * (b₁.1 : Matrix (Fin 2) (Fin 2) ℤ) =
      (borelCosetRep u₂ : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q₂ : ℤ), 0], ![(r₂ : ℤ), (p₂ : ℤ)]] * (b₂.1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    u₁ = u₂ ∧ p₁ = p₂ ∧ q₁ = q₂ ∧ (r₁ : ℕ) = (r₂ : ℕ) ∧ b₁ = b₂ := by
  have heq' : (borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q₁ p₁ r₁ *
      ((b₁.1 * b₂.1⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (borelCosetRep u₂ : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q₂ p₂ r₂ := by
    have h1 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦
      X * ((b₂.1⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) heq
    rw [Matrix.mul_assoc ((borelCosetRep u₂ : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q₂ : ℤ), 0], ![(r₂ : ℤ), (p₂ : ℤ)]]),
      ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one,
      Matrix.mul_assoc ((borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q₁ : ℤ), 0], ![(r₁ : ℤ), (p₁ : ℤ)]]),
      ← Matrix.GeneralLinearGroup.coe_mul] at h1; exact h1
  set b : borelGL2Z := ⟨b₁.1 * b₂.1⁻¹, borelGL2Z.mul_mem b₁.2 (borelGL2Z.inv_mem b₂.2)⟩
  obtain ⟨ε₁, ε₂, c, hb_mat⟩ := (mem_borelGL2Z_iff_exists b.1).mp b.2
  have hcol1 : (ε₂ : ℤ) * (p₁ : ℤ) * u₁.1.1 = (p₂ : ℤ) * u₂.1.1 ∧
      (ε₂ : ℤ) * (p₁ : ℤ) * u₁.1.2 = (p₂ : ℤ) * u₂.1.2 := by
    have hbc1 := borelCosetRep_mul_lowerTri_col1 u₁ q₁ p₁ r₁
    have hbc2 := borelCosetRep_mul_lowerTri_col1 u₂ q₂ p₂ r₂
    have h01 := HeckeBaxter.mat_entry heq' 0 1; have h11 := HeckeBaxter.mat_entry heq' 1 1
    change (((borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q₁ p₁ r₁) *
      (b.1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = _ at h01
    change (((borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q₁ p₁ r₁) *
      (b.1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _ at h11
    rw [gl2Z_mul_apply_01, hb_mat] at h01
    rw [gl2Z_mul_apply_11, hb_mat] at h11
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, hbc1.1, hbc1.2, hbc2.1, hbc2.2] at h01 h11
    exact ⟨by linear_combination h01, by linear_combination h11⟩
  have hp_gcd : (p₁ : ℕ) = (p₂ : ℕ) := by
    have hg1 : Int.gcd ((ε₂ : ℤ) * (p₁ : ℤ) * u₁.1.1) ((ε₂ : ℤ) * (p₁ : ℤ) * u₁.1.2) =
        (p₁ : ℕ) := by
      have hmul : ∀ z : ℤ, (ε₂ : ℤ) * (p₁ : ℤ) * z = ((ε₂ : ℤ) * (p₁ : ℤ)) * z := fun _ ↦ rfl
      rw [hmul, hmul, Int.gcd_mul_left, u₁.gcd_eq_one, mul_one, Int.natAbs_mul,
        HeckeBaxter.int_unit_natAbs, one_mul, Int.natAbs_natCast]
    have hg2 : Int.gcd ((p₂ : ℤ) * u₂.1.1) ((p₂ : ℤ) * u₂.1.2) = (p₂ : ℕ) := by
      rw [Int.gcd_mul_left, u₂.gcd_eq_one, mul_one, Int.natAbs_natCast]
    rw [← hg1, hcol1.1, hcol1.2, hg2]
  have hp_eq : p₁ = p₂ := PNat.coe_injective hp_gcd; subst hp_eq
  have hp_ne : (p₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr p₁.ne_zero
  obtain ⟨hu_eq, hε₂_eq⟩ := PrimitivePair.eq_of_unit_smul
    (mul_left_cancel₀ hp_ne (by rw [← hcol1.1]; ring))
    (mul_left_cancel₀ hp_ne (by rw [← hcol1.2]; ring))
  have hu_eq' : u₁ = u₂ := hu_eq.symm; subst hu_eq'; subst hε₂_eq
  have heq'' : (borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q₂ p₁ r₂ =
      (borelCosetRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) *
        (lowerTriRepMat q₁ p₁ r₁ * (b.1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [← Matrix.mul_assoc]; exact heq'.symm
  have hlower := (HeckeBaxter.gl2Z_cancel_left heq'').symm
  rw [lowerTriRepMat, lowerTriRepMat, hb_mat, HeckeBaxter.mul_fin_two_entries] at hlower
  have h00 : (q₁ : ℤ) * (ε₁ : ℤ) = (q₂ : ℤ) := by
    simpa using HeckeBaxter.mat_entry hlower 0 0
  obtain ⟨hε₁_eq, hq_eq⟩ := HeckeBaxter.int_sign_unit_unique
    (show (ε₁ : ℤ) * (q₁ : ℤ) = ((1 : ℤˣ) : ℤ) * (q₂ : ℤ) by
      simp only [Units.val_one, one_mul]; linear_combination h00)
  subst hε₁_eq; subst hq_eq
  have h10 : (r₁.1 : ℤ) + (p₁ : ℤ) * c = (r₂.1 : ℤ) := by
    simpa using HeckeBaxter.mat_entry hlower 1 0
  have hc0 : c = 0 := by
    have hr1_lt : (r₁.1 : ℤ) < p₁ := Nat.cast_lt.mpr r₁.2
    have hr2_lt : (r₂.1 : ℤ) < p₁ := Nat.cast_lt.mpr r₂.2; nlinarith
  have hr_eq : (r₁ : ℕ) = (r₂ : ℕ) := by
    rw [hc0, mul_zero, add_zero] at h10; exact_mod_cast h10
  have hb_one : b = 1 := by
    ext1; apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [hb_mat, hc0]; fin_cases i <;> fin_cases j <;> simp
  exact ⟨rfl, rfl, rfl, hr_eq, Subtype.ext (mul_inv_eq_one.mp (congrArg Subtype.val hb_one))⟩

/-- Unique right-`B(ℤ)` coset decomposition of $\mathrm{Mat}_2^*(\mathbb{Z})$:
every nonsingular integer matrix `M` factors uniquely as
`borelCosetRep u * !![q, 0; r, p] * b` with `u : PrimitivePair`, `p q : ℕ+`, `r : Fin p`,
and `b ∈ B(ℤ)`. -/
theorem existsUnique_borelCosetRep_mul_lowerTri_mul_borel
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    ∃! (u : PrimitivePair), ∃! (p : ℕ+), ∃! (q : ℕ+), ∃! (r : Fin p), ∃! (b : borelGL2Z),
      M = (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] * (b.1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨u₀, p₀, q₀, r₀, b₀, hM₀⟩ := rightBorel_exists_aux M hM
  refine ⟨u₀, ⟨p₀, ⟨q₀, ⟨r₀, ⟨b₀, hM₀, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro b hb; exact (rightBorel_unique_aux (hM₀.symm.trans hb)).2.2.2.2.symm
  · rintro r ⟨b, hb, _⟩; exact Fin.ext (rightBorel_unique_aux (hM₀.symm.trans hb)).2.2.2.1.symm
  · rintro q ⟨r, ⟨b, hb, _⟩, _⟩; exact (rightBorel_unique_aux (hM₀.symm.trans hb)).2.2.1.symm
  · rintro p ⟨q, ⟨r, ⟨b, hb, _⟩, _⟩, _⟩; exact (rightBorel_unique_aux (hM₀.symm.trans hb)).2.1.symm
  · rintro u ⟨p, ⟨q, ⟨r, ⟨b, hb, _⟩, _⟩, _⟩, _⟩
    exact (rightBorel_unique_aux (hM₀.symm.trans hb)).1.symm

private noncomputable def rightBorelTuple (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    (Σ p : ℕ+, ℕ+ × Fin p) × PrimitivePair × borelGL2Z :=
  let h := rightBorel_exists_aux M hM
  (⟨h.choose_spec.choose,
    (h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose)⟩,
    h.choose, h.choose_spec.choose_spec.choose_spec.choose_spec.choose)

private lemma rightBorelTuple_spec (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    let f := rightBorelTuple M hM
    M = (borelCosetRep f.2.1 : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.of ![![(f.1.2.1 : ℤ), 0], ![(f.1.2.2 : ℤ), (f.1.1 : ℤ)]] *
      (f.2.2.1 : Matrix (Fin 2) (Fin 2) ℤ) :=
  (rightBorel_exists_aux M hM).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma rightBorelTuple_eq_of {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0)
    {u : PrimitivePair} {p q : ℕ+} {r : Fin p} {b : borelGL2Z}
    (heq : M = (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] * (b.1 : Matrix (Fin 2) (Fin 2) ℤ)) :
    (⟨p, (q, r)⟩ : Σ p : ℕ+, ℕ+ × Fin p) = (rightBorelTuple M hM).1 ∧
      u = (rightBorelTuple M hM).2.1 ∧ b = (rightBorelTuple M hM).2.2 := by
  obtain ⟨hu, hp, hq, hr, hb⟩ := rightBorel_unique_aux (heq.symm.trans (rightBorelTuple_spec M hM))
  refine ⟨?_, hu, hb⟩; subst hp; subst hq; rw [Fin.ext hr]

private lemma adjugate_adjugate_fin_two (X : Matrix (Fin 2) (Fin 2) ℤ) :
    X.adjugate.adjugate = X := by
  rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma adjugate_gl2Z_eq (g : GL (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) g.det * g⁻¹ : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) := by
  have hmul : (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      (g.det : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_adjugate, Matrix.GeneralLinearGroup.val_det_apply]
  have h1 := HeckeBaxter.gl2Z_cancel_left hmul.symm
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_eq_diagonal_mul, ← Matrix.scalar_apply,
    ← Matrix.GeneralLinearGroup.coe_scalar, ← Matrix.GeneralLinearGroup.coe_mul] at h1
  simpa [Matrix.GeneralLinearGroup.scalar_commute] using h1.symm

private lemma adjugate_det_fin_two (X : Matrix (Fin 2) (Fin 2) ℤ) : X.adjugate.det = X.det := by
  rw [Matrix.adjugate_fin_two, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring

private lemma gl2Z_mul_mat2Star_det_ne_zero (t : Mat2StarRepIndex) (u : PrimitivePair) :
    ((mat2StarRepMat t).adjugate * (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0 := by
  rw [Matrix.det_mul, adjugate_det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
  exact mul_ne_zero (mat2StarRepMat_det_ne_zero t) (borelCosetRep u).det.ne_zero

private noncomputable def gl2ZMulMat2StarTuple (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    Mat2StarRepIndex × GL (Fin 2) ℤ :=
  let h := existsUnique_gl2Z_mul_mat2StarRep M hM; (h.choose, h.choose_spec.1.choose)

private lemma gl2ZMulMat2StarTuple_spec (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    let f := gl2ZMulMat2StarTuple M hM
    M = (f.2 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat f.1 :=
  (existsUnique_gl2Z_mul_mat2StarRep M hM).choose_spec.1.choose_spec.1

private lemma gl2ZMulMat2StarTuple_eq_of {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0)
    {t : Mat2StarRepIndex} {γ : GL (Fin 2) ℤ}
    (heq : M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t) :
    t = (gl2ZMulMat2StarTuple M hM).1 ∧ γ = (gl2ZMulMat2StarTuple M hM).2 := by
  have hspec := gl2ZMulMat2StarTuple_spec M hM
  have ht := (existsUnique_gl2Z_mul_mat2StarRep M hM).choose_spec.2 t ⟨γ, heq, fun γ' heq' ↦ by
    have hδ := HeckeBaxter.gl2Z_cancel_left (heq.symm.trans heq')
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul] at hδ
    exact inv_mul_eq_one.mp (HeckeBaxter.upperTriRep_unique_aux t.2.1 t.2.2.1 t.2.2.2
      t.2.1 t.2.2.1 t.2.2.2 hδ).2.2.2⟩
  refine ⟨ht, ?_⟩; set t₀ := (gl2ZMulMat2StarTuple M hM).1; rw [ht] at heq
  have hδ := HeckeBaxter.gl2Z_cancel_left (hspec.symm.trans heq)
  rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul] at hδ
  exact inv_mul_eq_one.mp (HeckeBaxter.upperTriRep_unique_aux t₀.2.1 t₀.2.2.1 t₀.2.2.2
    t₀.2.1 t₀.2.2.1 t₀.2.2.2 hδ).2.2.2

/-- Explicit right-`B(ℤ)` coset bijection between `Mat2StarRepIndex × PrimitivePair` and
`(Σ p : ℕ+, ℕ+ × Fin p) × PrimitivePair`, matching
`(mat2StarRepMat t).adjugate * borelCosetRep u ∈ borelCosetRep u' * !![q, 0; r, p] * B(ℤ)`. -/
noncomputable def mat2StarBorelRightEquiv :
    Mat2StarRepIndex × PrimitivePair ≃ (Σ p : ℕ+, ℕ+ × Fin p) × PrimitivePair where
  toFun x :=
    let f := rightBorelTuple
      ((mat2StarRepMat x.1).adjugate * (borelCosetRep x.2 : Matrix (Fin 2) (Fin 2) ℤ))
      (gl2Z_mul_mat2Star_det_ne_zero x.1 x.2)
    (f.1, f.2.1)
  invFun y :=
    let N : Matrix (Fin 2) (Fin 2) ℤ :=
      (borelCosetRep y.2 : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat y.1.2.1 y.1.1 y.1.2.2
    have hN : N.adjugate.det ≠ 0 := by
      rw [adjugate_det_fin_two, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact mul_ne_zero (borelCosetRep y.2).det.ne_zero
        (lowerTriRepMat_det_ne_zero y.1.2.1 y.1.1 y.1.2.2)
    let f := gl2ZMulMat2StarTuple N.adjugate hN; (f.1, colPrimitivePair f.2⁻¹)
  left_inv x := by
    rcases x with ⟨t, u⟩
    set M := (mat2StarRepMat t).adjugate * (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ)
    have hM := gl2Z_mul_mat2Star_det_ne_zero t u; set f := rightBorelTuple M hM
    let N : Matrix (Fin 2) (Fin 2) ℤ :=
      (borelCosetRep f.2.1 : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat f.1.2.1 f.1.1 f.1.2.2
    have hN : N.adjugate.det ≠ 0 := by
      rw [adjugate_det_fin_two, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact mul_ne_zero (borelCosetRep f.2.1).det.ne_zero
        (lowerTriRepMat_det_ne_zero f.1.2.1 f.1.1 f.1.2.2)
    have hadj1 : M.adjugate = (N * (f.2.2.1 : Matrix (Fin 2) (Fin 2) ℤ)).adjugate :=
      congrArg Matrix.adjugate (rightBorelTuple_spec M hM)
    have hadjM : M.adjugate =
        (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ).adjugate * mat2StarRepMat t := by
      dsimp [M]; rw [Matrix.adjugate_mul_distrib, adjugate_adjugate_fin_two]
    rw [hadjM, Matrix.adjugate_mul_distrib, adjugate_gl2Z_eq, adjugate_gl2Z_eq] at hadj1
    set g_b := Matrix.GeneralLinearGroup.scalar (Fin 2) f.2.2.1.det * f.2.2.1⁻¹
    have hadj2 := HeckeBaxter.gl2Z_cancel_left (g := g_b) hadj1
    set g₁ := g_b⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) (borelCosetRep u).det *
      (borelCosetRep u)⁻¹
    have hadj : N.adjugate = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t := by
      rw [← hadj2]; simp [g₁, Matrix.mul_assoc]
    obtain ⟨ht_eq, hγ_eq⟩ := gl2ZMulMat2StarTuple_eq_of hN hadj
    have hu_eq : colPrimitivePair (gl2ZMulMat2StarTuple N.adjugate hN).2⁻¹ = u := by
      rw [← hγ_eq]
      have hinv : g₁⁻¹ = borelCosetRep u *
          ((Matrix.GeneralLinearGroup.scalar (Fin 2) (borelCosetRep u).det)⁻¹ * g_b) := by
        simp [g₁, mul_assoc]
      have hg_b_mem : g_b ∈ borelGL2Z :=
        borelGL2Z.mul_mem (HeckeBaxter.scalar_mem_borelGL2Z _) (borelGL2Z.inv_mem f.2.2.2)
      rw [hinv, colPrimitivePair_mul_of_mem_borelGL2Z
          (borelGL2Z.mul_mem (borelGL2Z.inv_mem (HeckeBaxter.scalar_mem_borelGL2Z _)) hg_b_mem),
        colPrimitivePair_borelCosetRep]
    exact Prod.ext ht_eq.symm hu_eq
  right_inv y := by
    rcases y with ⟨⟨p, q, r⟩, u'⟩
    set N : Matrix (Fin 2) (Fin 2) ℤ :=
      (borelCosetRep u' : Matrix (Fin 2) (Fin 2) ℤ) * lowerTriRepMat q p r
    have hN : N.adjugate.det ≠ 0 := by
      rw [adjugate_det_fin_two, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact mul_ne_zero (borelCosetRep u').det.ne_zero (lowerTriRepMat_det_ne_zero q p r)
    set f := gl2ZMulMat2StarTuple N.adjugate hN; set u : PrimitivePair := colPrimitivePair f.2⁻¹
    set b₀ : borelGL2Z :=
      ⟨(borelCosetRep u)⁻¹ * f.2⁻¹, HeckeBaxter.borelCosetRep_inv_mul_mem_borel f.2⁻¹⟩
    have hf2 : f.2 = b₀.1⁻¹ * (borelCosetRep u)⁻¹ := by
      have h1 : f.2⁻¹ = borelCosetRep u * b₀.1 := by simp [b₀]
      rw [← inv_inv f.2, h1, _root_.mul_inv_rev]
    have h1 := congrArg Matrix.adjugate (by
      rw [← hf2]; exact gl2ZMulMat2StarTuple_spec N.adjugate hN :
      N.adjugate = ((b₀.1⁻¹ * (borelCosetRep u)⁻¹ : GL (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat f.1)
    rw [adjugate_adjugate_fin_two, Matrix.adjugate_mul_distrib,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.adjugate_mul_distrib,
      adjugate_gl2Z_eq, adjugate_gl2Z_eq, inv_inv, inv_inv] at h1
    set g_u := Matrix.GeneralLinearGroup.scalar (Fin 2) (borelCosetRep u)⁻¹.det
    set g_b := Matrix.GeneralLinearGroup.scalar (Fin 2) b₀.1⁻¹.det
    set δ : GL (Fin 2) ℤ := g_u * (g_b * b₀.1)
    have hN_eq : N = (mat2StarRepMat f.1).adjugate * (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) *
        (δ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [h1]
      have hcomm : (g_u * borelCosetRep u) * (g_b * b₀.1) = borelCosetRep u * δ := by
        dsimp [δ]; rw [Matrix.GeneralLinearGroup.scalar_commute, _root_.mul_assoc]
      have hcommM := congrArg (fun X : GL (Fin 2) ℤ ↦ (X : Matrix (Fin 2) (Fin 2) ℤ)) hcomm
      rw [Matrix.GeneralLinearGroup.coe_mul (g_u * borelCosetRep u) (g_b * b₀.1),
        Matrix.GeneralLinearGroup.coe_mul (borelCosetRep u) δ] at hcommM
      rw [hcommM, Matrix.mul_assoc]
    have hδ_mem : δ ∈ borelGL2Z :=
      borelGL2Z.mul_mem (HeckeBaxter.scalar_mem_borelGL2Z _)
        (borelGL2Z.mul_mem (HeckeBaxter.scalar_mem_borelGL2Z _) b₀.2)
    set b' : borelGL2Z := ⟨δ⁻¹, borelGL2Z.inv_mem hδ_mem⟩
    have hM_eq : (mat2StarRepMat f.1).adjugate * (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) =
        (borelCosetRep u' : Matrix (Fin 2) (Fin 2) ℤ) *
          Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] * (b'.1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      have h2 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦
        X * (b'.1 : Matrix (Fin 2) (Fin 2) ℤ)) hN_eq
      have hδb : (δ : Matrix (Fin 2) (Fin 2) ℤ) * (b'.1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
      rw [Matrix.mul_assoc ((mat2StarRepMat f.1).adjugate *
        (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ)), hδb, Matrix.mul_one] at h2
      simpa [N, lowerTriRepMat] using h2.symm
    obtain ⟨h1', h2', _⟩ := rightBorelTuple_eq_of (gl2Z_mul_mat2Star_det_ne_zero f.1 u) hM_eq
    exact Prod.ext h1'.symm h2'.symm

/-- Explicit characterization of `mat2StarBorelRightEquiv`:
`(mat2StarRepMat t).adjugate * borelCosetRep u` lies in the coset
`borelCosetRep u' * !![q, 0; r, p] * borelGL2Z`, with `p * q = t.1.1 * t.1.2.2`. -/
theorem mat2StarBorelRightEquiv_spec (t : Mat2StarRepIndex) (u : PrimitivePair) :
    let y := mat2StarBorelRightEquiv (t, u)
    (∃ b : borelGL2Z,
      (mat2StarRepMat t).adjugate * (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ) =
        (borelCosetRep y.2 : Matrix (Fin 2) (Fin 2) ℤ) *
          Matrix.of ![![(y.1.2.1 : ℤ), 0], ![(y.1.2.2 : ℤ), (y.1.1 : ℤ)]] *
          (b.1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (y.1.1 : ℕ) * (y.1.2.1 : ℕ) = t.1.1 * t.1.2.2 := by
  dsimp only [mat2StarBorelRightEquiv]
  set M := (mat2StarRepMat t).adjugate * (borelCosetRep u : Matrix (Fin 2) (Fin 2) ℤ)
  have hM := gl2Z_mul_mat2Star_det_ne_zero t u; have hf := rightBorelTuple_spec M hM
  refine ⟨⟨(rightBorelTuple M hM).2.2, hf⟩, ?_⟩
  have hdet := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X.det.natAbs) hf
  simp only [Matrix.det_mul, Int.natAbs_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
    HeckeBaxter.int_unit_natAbs, one_mul, mul_one, Matrix.det_fin_two_of, zero_mul, sub_zero,
    Int.natAbs_natCast] at hdet
  have hdetL : M.det.natAbs = t.1.1 * t.1.2.2 := by
    dsimp [M]; rw [Matrix.det_mul, Int.natAbs_mul, adjugate_det_fin_two, mat2StarRepMat_det,
      ← Matrix.GeneralLinearGroup.val_det_apply, HeckeBaxter.int_unit_natAbs, mul_one,
      Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [hdetL] at hdet; exact (mul_comm _ _).trans hdet.symm

/-! #### Left-`B(ℤ)` Coset Representatives and `mat2StarBorelLeftEquiv` -/

/-- Swap-transpose matrix involution `M ↦ J * Mᵀ * J`. -/
@[expose] def swapTransposeMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![M 1 1, M 0 1], ![M 1 0, M 0 0]]

private lemma swapTransposeMat_involutive (M : Matrix (Fin 2) (Fin 2) ℤ) :
    swapTransposeMat (swapTransposeMat M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma swapTransposeMat_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    swapTransposeMat (A * B) = swapTransposeMat B * swapTransposeMat A := by
  rw [HeckeBaxter.matrix_fin_two_eq_of A, HeckeBaxter.matrix_fin_two_eq_of B,
    HeckeBaxter.mul_fin_two_entries, swapTransposeMat, swapTransposeMat, swapTransposeMat,
    HeckeBaxter.mul_fin_two_entries]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma swapTransposeMat_det (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (swapTransposeMat M).det = M.det := by
  rw [swapTransposeMat, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring

private lemma swapTransposeMat_one : swapTransposeMat (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapTransposeMat]

private lemma swapTransposeMat_lowerTri (a b c : ℤ) :
    swapTransposeMat (Matrix.of ![![a, 0], ![c, b]]) = Matrix.of ![![b, 0], ![c, a]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Swap-transpose anti-automorphism `g ↦ J * gᵀ * J` on `GL (Fin 2) ℤ`. -/
@[expose] def swapTransposeGL (g : GL (Fin 2) ℤ) : GL (Fin 2) ℤ where
  val := swapTransposeMat (g : Matrix (Fin 2) (Fin 2) ℤ)
  inv := swapTransposeMat ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  val_inv := by
    rw [← swapTransposeMat_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, swapTransposeMat_one]
  inv_val := by
    rw [← swapTransposeMat_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, swapTransposeMat_one]

private lemma swapTransposeGL_coe (g : GL (Fin 2) ℤ) :
    (swapTransposeGL g : Matrix (Fin 2) (Fin 2) ℤ) =
      swapTransposeMat (g : Matrix (Fin 2) (Fin 2) ℤ) := rfl

private lemma swapTransposeGL_involutive (g : GL (Fin 2) ℤ) :
    swapTransposeGL (swapTransposeGL g) = g := Units.ext (swapTransposeMat_involutive _)

private lemma swapTransposeGL_mul (g h : GL (Fin 2) ℤ) :
    swapTransposeGL (g * h) = swapTransposeGL h * swapTransposeGL g :=
  Units.ext (swapTransposeMat_mul _ _)

private lemma swapTransposeGL_mem_borel_iff (g : GL (Fin 2) ℤ) :
    swapTransposeGL g ∈ borelGL2Z ↔ g ∈ borelGL2Z := by
  rw [mem_borelGL2Z_iff, mem_borelGL2Z_iff, swapTransposeGL_coe, swapTransposeMat]; rfl

/-- Canonical `GL₂(ℤ)` representatives for left-`B(ℤ)` cosets `B(ℤ) \ GL₂(ℤ)`, whose first row
equals `(u.1.2, u.1.1)`. -/
@[expose] def leftBorelRep (u : PrimitivePair) : GL (Fin 2) ℤ :=
  swapTransposeGL (borelCosetRep u)

/-- Defining equation for `leftBorelRep`. -/
theorem leftBorelRep_def (u : PrimitivePair) :
    leftBorelRep u = swapTransposeGL (borelCosetRep u) := rfl

@[simp] theorem leftBorelRep_zero_zero (u : PrimitivePair) :
    (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = u.1.2 := by
  rw [leftBorelRep_def, swapTransposeGL_coe, swapTransposeMat]; exact borelCosetRep_one_one u

@[simp] theorem leftBorelRep_zero_one (u : PrimitivePair) :
    (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = u.1.1 := by
  rw [leftBorelRep_def, swapTransposeGL_coe, swapTransposeMat]; exact borelCosetRep_zero_one u

/-- Dual of Lemma 3.2: every `g ∈ GL₂(ℤ)` factors uniquely as `b * leftBorelRep u` with
`u : PrimitivePair` and `b ∈ B(ℤ)`. -/
theorem existsUnique_borel_mul_leftBorelRep (g : GL (Fin 2) ℤ) :
    ∃! (u : PrimitivePair), ∃! (b : borelGL2Z), g = b.1 * leftBorelRep u := by
  obtain ⟨u₀, ⟨b₀, hb₀, _⟩, huniq_u⟩ := existsUnique_borelCosetRep (swapTransposeGL g)
  set b' : borelGL2Z := ⟨swapTransposeGL b₀.1, (swapTransposeGL_mem_borel_iff b₀.1).mpr b₀.2⟩
  have h1 : g = b'.1 * leftBorelRep u₀ := by
    calc g = swapTransposeGL (swapTransposeGL g) := (swapTransposeGL_involutive g).symm
      _ = swapTransposeGL (borelCosetRep u₀ * b₀.1) := by rw [hb₀]
      _ = b'.1 * leftBorelRep u₀ := by rw [swapTransposeGL_mul, leftBorelRep_def]
  refine ⟨u₀, ⟨b', h1, ?_⟩, ?_⟩
  · rintro b hb; ext1
    simpa [mul_assoc] using congrArg (fun x ↦ x * (leftBorelRep u₀)⁻¹) (hb.symm.trans h1)
  · rintro u ⟨b, hb, _⟩
    have h2 : swapTransposeGL g = borelCosetRep u * swapTransposeGL b.1 := by
      rw [hb, swapTransposeGL_mul, leftBorelRep_def, swapTransposeGL_involutive]
    refine huniq_u u ⟨⟨swapTransposeGL b.1, (swapTransposeGL_mem_borel_iff b.1).mpr b.2⟩, h2, ?_⟩
    rintro ⟨c, hc⟩ h2'; ext1
    simpa [← mul_assoc] using congrArg (fun x ↦ (borelCosetRep u)⁻¹ * x) (h2.symm.trans h2').symm

/-- Unique left-`B(ℤ)` coset decomposition of $\mathrm{Mat}_2^*(\mathbb{Z})$:
every nonsingular integer matrix `M` factors uniquely as
`b * !![q, 0; r, p] * leftBorelRep u` with `b ∈ B(ℤ)`, `q p : ℕ+`, `r : Fin q`, and
`u : PrimitivePair`. -/
theorem existsUnique_borel_mul_lowerTri_mul_leftBorelRep
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    ∃! (b : borelGL2Z), ∃! (q : ℕ+), ∃! (p : ℕ+), ∃! (r : Fin q), ∃! (u : PrimitivePair),
      M = (b.1 : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] *
        (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hMt : (swapTransposeMat M).det ≠ 0 := by rwa [swapTransposeMat_det]
  obtain ⟨u₀, q₀, p₀, r₀, b₀, hMt_eq⟩ := rightBorel_exists_aux (swapTransposeMat M) hMt
  set b₀' : borelGL2Z := ⟨swapTransposeGL b₀.1, (swapTransposeGL_mem_borel_iff b₀.1).mpr b₀.2⟩
  have hM_eq : M = (b₀'.1 : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.of ![![(q₀ : ℤ), 0], ![(r₀ : ℤ), (p₀ : ℤ)]] *
      (leftBorelRep u₀ : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 := congrArg swapTransposeMat hMt_eq
    rw [swapTransposeMat_involutive, swapTransposeMat_mul, swapTransposeMat_mul,
      ← Matrix.mul_assoc, swapTransposeMat_lowerTri] at h1; exact h1
  have huniq : ∀ (b : borelGL2Z) (q p : ℕ+) (r : Fin q) (u : PrimitivePair),
      M = (b.1 : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] *
        (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) →
      b = b₀' ∧ q = q₀ ∧ p = p₀ ∧ (r : ℕ) = (r₀ : ℕ) ∧ u = u₀ := by
    intro b q p r u hM_u; have h2 := congrArg swapTransposeMat hM_u
    rw [swapTransposeMat_mul, swapTransposeMat_mul, ← Matrix.mul_assoc,
      swapTransposeMat_lowerTri, leftBorelRep_def, swapTransposeGL_coe,
      swapTransposeMat_involutive] at h2
    obtain ⟨hu, hq, hp, hr, hb⟩ := rightBorel_unique_aux
      (b₂ := ⟨swapTransposeGL b.1, (swapTransposeGL_mem_borel_iff b.1).mpr b.2⟩)
      (hMt_eq.symm.trans h2)
    have hb_eq : b = b₀' := by
      ext1; simpa [b₀', swapTransposeGL_involutive] using
        (congrArg (fun x : borelGL2Z ↦ swapTransposeGL x.1) hb).symm
    exact ⟨hb_eq, hq.symm, hp.symm, hr.symm, hu.symm⟩
  refine ⟨b₀', ⟨q₀, ⟨p₀, ⟨r₀, ⟨u₀, hM_eq, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro u hu; exact (huniq b₀' q₀ p₀ r₀ u hu).2.2.2.2
  · rintro r ⟨u, hu, _⟩; exact Fin.ext (huniq b₀' q₀ p₀ r u hu).2.2.2.1
  · rintro p ⟨r, ⟨u, hu, _⟩, _⟩; exact (huniq b₀' q₀ p r u hu).2.2.1
  · rintro q ⟨p, ⟨r, ⟨u, hu, _⟩, _⟩, _⟩; exact (huniq b₀' q p r u hu).2.1
  · rintro b ⟨q, ⟨p, ⟨r, ⟨u, hu, _⟩, _⟩, _⟩, _⟩; exact (huniq b q p r u hu).1

private noncomputable def leftBorelTuple (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    borelGL2Z × (Σ q : ℕ+, ℕ+ × Fin q) × PrimitivePair :=
  let hMt : (swapTransposeMat M).det ≠ 0 := by rwa [swapTransposeMat_det]
  let f := rightBorelTuple (swapTransposeMat M) hMt
  (⟨swapTransposeGL f.2.2.1, (swapTransposeGL_mem_borel_iff f.2.2.1).mpr f.2.2.2⟩,
    ⟨f.1.1, (f.1.2.1, f.1.2.2)⟩, f.2.1)

private lemma leftBorelTuple_spec (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    let f := leftBorelTuple M hM
    M = (f.1.1 : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.of ![![(f.2.1.1 : ℤ), 0], ![(f.2.1.2.2 : ℤ), (f.2.1.2.1 : ℤ)]] *
      (leftBorelRep f.2.2 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have h1 := congrArg swapTransposeMat (rightBorelTuple_spec (swapTransposeMat M)
    (by rwa [swapTransposeMat_det]))
  rw [swapTransposeMat_involutive, swapTransposeMat_mul, swapTransposeMat_mul,
    ← Matrix.mul_assoc, swapTransposeMat_lowerTri] at h1; exact h1

private lemma leftBorelTuple_eq_of {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0)
    {b : borelGL2Z} {q p : ℕ+} {r : Fin q} {u : PrimitivePair}
    (heq : M = (b.1 : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] *
      (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ)) :
    b = (leftBorelTuple M hM).1 ∧
      (⟨q, (p, r)⟩ : Σ q : ℕ+, ℕ+ × Fin q) = (leftBorelTuple M hM).2.1 ∧
      u = (leftBorelTuple M hM).2.2 := by
  have h2 := congrArg swapTransposeMat heq
  rw [swapTransposeMat_mul, swapTransposeMat_mul, ← Matrix.mul_assoc,
    swapTransposeMat_lowerTri, leftBorelRep_def, swapTransposeGL_coe,
    swapTransposeMat_involutive] at h2
  have hMt : (swapTransposeMat M).det ≠ 0 := by rwa [swapTransposeMat_det]
  obtain ⟨hqrp, hu, hb⟩ := rightBorelTuple_eq_of hMt
    (b := ⟨swapTransposeGL b.1, (swapTransposeGL_mem_borel_iff b.1).mpr b.2⟩) h2
  have hb_eq : b = (leftBorelTuple M hM).1 := by
    ext1; simpa [leftBorelTuple, swapTransposeGL_involutive] using
      congrArg (fun x : borelGL2Z ↦ swapTransposeGL x.1) hb
  refine ⟨hb_eq, ?_, hu⟩; dsimp [leftBorelTuple]; cases hqrp; rfl

private lemma leftBorel_via_gl2Z_unique_aux
    {b₁ b₂ : borelGL2Z} {u₁ u₂ : PrimitivePair} {t₁ t₂ : Mat2StarRepIndex}
    (heq : (b₁.1 : Matrix (Fin 2) (Fin 2) ℤ) *
        (leftBorelRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t₁ =
      (b₂.1 : Matrix (Fin 2) (Fin 2) ℤ) *
        (leftBorelRep u₂ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t₂) :
    b₁ = b₂ ∧ u₁ = u₂ ∧ t₁ = t₂ := by
  set M := (b₁.1 : Matrix (Fin 2) (Fin 2) ℤ) *
    (leftBorelRep u₁ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t₁
  have hM : M.det ≠ 0 := by
    dsimp [M]; rw [Matrix.det_mul, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
      ← Matrix.GeneralLinearGroup.val_det_apply]
    exact mul_ne_zero (mul_ne_zero b₁.1.det.ne_zero (leftBorelRep u₁).det.ne_zero)
      (mat2StarRepMat_det_ne_zero t₁)
  obtain ⟨ht1, hγ1⟩ := gl2ZMulMat2StarTuple_eq_of hM (by rw [Matrix.GeneralLinearGroup.coe_mul] :
    M = ((b₁.1 * leftBorelRep u₁ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t₁)
  obtain ⟨ht2, hγ2⟩ := gl2ZMulMat2StarTuple_eq_of hM
    (by rw [Matrix.GeneralLinearGroup.coe_mul]; exact heq :
      M = ((b₂.1 * leftBorelRep u₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t₂)
  have hγ_eq : b₁.1 * leftBorelRep u₁ = b₂.1 * leftBorelRep u₂ := hγ1.trans hγ2.symm
  obtain ⟨u₀, _, huniq_u⟩ := existsUnique_borel_mul_leftBorelRep (b₁.1 * leftBorelRep u₁)
  have hu1 : u₁ = u₀ := huniq_u u₁ ⟨b₁, rfl, fun b hb ↦ by
    ext1; simpa [mul_assoc] using congrArg (fun x ↦ x * (leftBorelRep u₁)⁻¹) hb.symm⟩
  have hu2 : u₂ = u₀ := huniq_u u₂ ⟨b₂, hγ_eq, fun b hb ↦ by
    ext1; simpa [mul_assoc] using
      congrArg (fun x ↦ x * (leftBorelRep u₂)⁻¹) (hγ_eq.symm.trans hb).symm⟩
  have hu_eq : u₁ = u₂ := hu1.trans hu2.symm; subst hu_eq
  have hb_eq : b₁ = b₂ := by
    ext1; simpa [mul_assoc] using congrArg (fun x ↦ x * (leftBorelRep u₁)⁻¹) hγ_eq
  exact ⟨hb_eq, rfl, ht1.trans ht2.symm⟩

private noncomputable def leftBorelViaGL2ZTuple (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    borelGL2Z × PrimitivePair × Mat2StarRepIndex :=
  let f := gl2ZMulMat2StarTuple M hM
  let hb := existsUnique_borel_mul_leftBorelRep f.2; (hb.choose_spec.1.choose, hb.choose, f.1)

private lemma leftBorelViaGL2ZTuple_spec (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    let f := leftBorelViaGL2ZTuple M hM
    M = (f.1.1 : Matrix (Fin 2) (Fin 2) ℤ) *
      (leftBorelRep f.2.1 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat f.2.2 := by
  dsimp [leftBorelViaGL2ZTuple]
  have h := (existsUnique_borel_mul_leftBorelRep
    (gl2ZMulMat2StarTuple M hM).2).choose_spec.1.choose_spec.1
  rw [← Matrix.GeneralLinearGroup.coe_mul, ← h]; exact gl2ZMulMat2StarTuple_spec M hM

private lemma leftBorelViaGL2ZTuple_eq_of {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0)
    {b : borelGL2Z} {u : PrimitivePair} {t : Mat2StarRepIndex}
    (heq : M = (b.1 : Matrix (Fin 2) (Fin 2) ℤ) *
      (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t) :
    b = (leftBorelViaGL2ZTuple M hM).1 ∧
      u = (leftBorelViaGL2ZTuple M hM).2.1 ∧ t = (leftBorelViaGL2ZTuple M hM).2.2 :=
  leftBorel_via_gl2Z_unique_aux (heq.symm.trans (leftBorelViaGL2ZTuple_spec M hM))

private lemma leftBorel_mul_mat2Star_det_ne_zero (t : Mat2StarRepIndex) (u : PrimitivePair) :
    ((leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t).det ≠ 0 := by
  rw [Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply]
  exact mul_ne_zero (leftBorelRep u).det.ne_zero (mat2StarRepMat_det_ne_zero t)

private lemma lowerTri_mul_leftBorel_det_ne_zero (q p : ℕ+) (r : Fin q) (u : PrimitivePair) :
    (Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] *
      (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_fin_two_of, zero_mul, sub_zero,
    ← Matrix.GeneralLinearGroup.val_det_apply]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr q.ne_zero)
    (Nat.cast_ne_zero.mpr p.ne_zero)) (leftBorelRep u).det.ne_zero

/-- Explicit left-`B(ℤ)` coset bijection between `Mat2StarRepIndex × PrimitivePair` and
`(Σ q : ℕ+, ℕ+ × Fin q) × PrimitivePair`, matching
`leftBorelRep u * mat2StarRepMat t ∈ B(ℤ) * !![q, 0; r, p] * leftBorelRep u₀`. -/
noncomputable def mat2StarBorelLeftEquiv :
    Mat2StarRepIndex × PrimitivePair ≃ (Σ q : ℕ+, ℕ+ × Fin q) × PrimitivePair where
  toFun x :=
    let f := leftBorelTuple ((leftBorelRep x.2 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat x.1)
      (leftBorel_mul_mat2Star_det_ne_zero x.1 x.2)
    (f.2.1, f.2.2)
  invFun y :=
    let f := leftBorelViaGL2ZTuple
      (Matrix.of ![![(y.1.1 : ℤ), 0], ![(y.1.2.2 : ℤ), (y.1.2.1 : ℤ)]] *
        (leftBorelRep y.2 : Matrix (Fin 2) (Fin 2) ℤ))
      (lowerTri_mul_leftBorel_det_ne_zero y.1.1 y.1.2.1 y.1.2.2 y.2)
    (f.2.2, f.2.1)
  left_inv x := by
    rcases x with ⟨t, u⟩
    set M := (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t
    have hM := leftBorel_mul_mat2Star_det_ne_zero t u; set f := leftBorelTuple M hM
    set M' := Matrix.of ![![(f.2.1.1 : ℤ), 0], ![(f.2.1.2.2 : ℤ), (f.2.1.2.1 : ℤ)]] *
      (leftBorelRep f.2.2 : Matrix (Fin 2) (Fin 2) ℤ)
    have hM' := lowerTri_mul_leftBorel_det_ne_zero f.2.1.1 f.2.1.2.1 f.2.1.2.2 f.2.2
    have h1 := HeckeBaxter.gl2Z_cancel_left (by
      rw [← Matrix.mul_assoc]; exact leftBorelTuple_spec M hM :
      M = (f.1.1 : Matrix (Fin 2) (Fin 2) ℤ) * M')
    have hM'_eq : M' = ((f.1.1⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t := by
      rw [← h1]; dsimp [M]; rw [Matrix.mul_assoc]
    obtain ⟨_, hu, ht⟩ := leftBorelViaGL2ZTuple_eq_of hM'
      (b := ⟨f.1.1⁻¹, borelGL2Z.inv_mem f.1.2⟩) hM'_eq
    exact Prod.ext ht.symm hu.symm
  right_inv y := by
    rcases y with ⟨⟨q, p, r⟩, u₀⟩
    set M' := Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] *
      (leftBorelRep u₀ : Matrix (Fin 2) (Fin 2) ℤ)
    have hM' := lowerTri_mul_leftBorel_det_ne_zero q p r u₀
    set f := leftBorelViaGL2ZTuple M' hM'
    set M := (leftBorelRep f.2.1 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat f.2.2
    have hM := leftBorel_mul_mat2Star_det_ne_zero f.2.2 f.2.1
    have h1 := HeckeBaxter.gl2Z_cancel_left (by
      rw [← Matrix.mul_assoc]; exact leftBorelViaGL2ZTuple_spec M' hM' :
      M' = (f.1.1 : Matrix (Fin 2) (Fin 2) ℤ) * M)
    have hM_eq : M = ((f.1.1⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]] *
        (leftBorelRep u₀ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← h1]; dsimp [M']; rw [Matrix.mul_assoc]
    obtain ⟨_, hqrp, hu⟩ := leftBorelTuple_eq_of hM
      (b := ⟨f.1.1⁻¹, borelGL2Z.inv_mem f.1.2⟩) hM_eq
    exact Prod.ext hqrp.symm hu.symm

/-- Factorization identity for `mat2StarBorelLeftEquiv`. -/
theorem mat2StarBorelLeftEquiv_spec (t : Mat2StarRepIndex) (u : PrimitivePair) :
    let y := mat2StarBorelLeftEquiv (t, u)
    ∃ b : borelGL2Z,
      (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t =
        (b.1 : Matrix (Fin 2) (Fin 2) ℤ) *
          Matrix.of ![![(y.1.1 : ℤ), 0], ![(y.1.2.2 : ℤ), (y.1.2.1 : ℤ)]] *
          (leftBorelRep y.2 : Matrix (Fin 2) (Fin 2) ℤ) := by
  dsimp only [mat2StarBorelLeftEquiv]
  set M := (leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t
  exact ⟨(leftBorelTuple M (leftBorel_mul_mat2Star_det_ne_zero t u)).1,
    leftBorelTuple_spec M (leftBorel_mul_mat2Star_det_ne_zero t u)⟩

/-- Determinant preservation for `mat2StarBorelLeftEquiv`: `q * p = a * d`. -/
theorem mat2StarBorelLeftEquiv_det (t : Mat2StarRepIndex) (u : PrimitivePair) :
    ((mat2StarBorelLeftEquiv (t, u)).1.1 : ℕ) *
      ((mat2StarBorelLeftEquiv (t, u)).1.2.1 : ℕ) = t.1.1 * t.1.2.2 := by
  obtain ⟨b, hb⟩ := mat2StarBorelLeftEquiv_spec t u
  have hdet := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X.det.natAbs) hb
  simp only [Matrix.det_mul, Int.natAbs_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
    HeckeBaxter.int_unit_natAbs, one_mul, mul_one, mat2StarRepMat_det, Matrix.det_fin_two_of,
    zero_mul, sub_zero, Int.natAbs_natCast] at hdet
  exact hdet.symm

/-- First-row transformation under `mat2StarBorelLeftEquiv`. -/
theorem mat2StarBorelLeftEquiv_row (t : Mat2StarRepIndex) (u : PrimitivePair) :
    let y := mat2StarBorelLeftEquiv (t, u)
    ∃ ε : ℤˣ,
      (fun j ↦ ((leftBorelRep u : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat t) 0 j) =
        fun j ↦ (ε : ℤ) * (y.1.1 : ℤ) *
          (leftBorelRep y.2 : Matrix (Fin 2) (Fin 2) ℤ) 0 j := by
  obtain ⟨b, hb⟩ := mat2StarBorelLeftEquiv_spec t u
  obtain ⟨ε₁, ε₂, c, hbm⟩ := (mem_borelGL2Z_iff_exists b.1).mp b.2
  refine ⟨ε₁, funext fun j ↦ ?_⟩
  rw [HeckeBaxter.mat_entry hb 0 j, Matrix.mul_assoc, hbm,
    HeckeBaxter.matrix_fin_two_eq_of (leftBorelRep (mat2StarBorelLeftEquiv (t, u)).2 :
      Matrix (Fin 2) (Fin 2) ℤ), HeckeBaxter.mul_fin_two_entries,
    HeckeBaxter.mul_fin_two_entries]
  fin_cases j <;> simp <;> ring

/-- Coordinate-pair form of the first-row transformation under `mat2StarBorelLeftEquiv`:
`(n, m) * mat2StarRepMat t = ε * q * (n₀, m₀)` where `u = (m, n)` and `u₀ = (m₀, n₀)`. -/
theorem mat2StarBorelLeftEquiv_row_pair (t : Mat2StarRepIndex) (u : PrimitivePair) :
    let y := mat2StarBorelLeftEquiv (t, u)
    ∃ ε : ℤˣ,
      u.1.2 * (t.1.1 : ℤ) = (ε : ℤ) * (y.1.1 : ℤ) * y.2.1.2 ∧
      u.1.2 * (t.1.2.1 : ℤ) + u.1.1 * (t.1.2.2 : ℤ) = (ε : ℤ) * (y.1.1 : ℤ) * y.2.1.1 := by
  obtain ⟨ε, hrow⟩ := mat2StarBorelLeftEquiv_row t u
  refine ⟨ε, ?_, ?_⟩
  · have h0 := congrFun hrow 0
    rw [gl2Z_mul_apply_00, leftBorelRep_zero_zero, leftBorelRep_zero_one,
      mat2StarRepMat_def, leftBorelRep_zero_zero] at h0; simpa using h0
  · have h1 := congrFun hrow 1
    rw [gl2Z_mul_apply_01, leftBorelRep_zero_zero, leftBorelRep_zero_one,
      mat2StarRepMat_def, leftBorelRep_zero_one] at h1; simpa using h1

/-! ### Appendix Lemma 5.1: Counterexamples and Repaired Decomposition -/

/-- Counterexample 1 to the literal Lemma 5.1 orbit claim (`HBGL2Qv2.tex:2108-2122`):
the zero matrix has determinant `0` yet belongs to neither `GL₂(ℤ) · !![a, b; 0, 0]` (`a > 0`)
nor `GL₂(ℤ) · !![0, 0; 0, 1]`. -/
theorem zero_not_in_literal_lemma51_orbits :
    (0 : Matrix (Fin 2) (Fin 2) ℤ).det = 0 ∧
      (¬ ∃ (γ : GL (Fin 2) ℤ) (a : ℕ+) (b : ℤ),
        (0 : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(a : ℤ), b], ![0, 0]]) ∧
      (¬ ∃ (γ : GL (Fin 2) ℤ),
        (0 : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(0 : ℤ), 0], ![0, 1]]) := by
  refine ⟨by simp, ?_, ?_⟩
  · rintro ⟨γ, a, b, h⟩; have h1 := HeckeBaxter.gl2Z_cancel_left h; rw [Matrix.mul_zero] at h1
    have h00 := HeckeBaxter.mat_entry h1 0 0
    simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero] at h00
    exact (Nat.cast_pos.mpr a.pos).ne h00
  · rintro ⟨γ, h⟩; have h1 := HeckeBaxter.gl2Z_cancel_left h; rw [Matrix.mul_zero] at h1
    have h11 := HeckeBaxter.mat_entry h1 1 1
    simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_one] at h11; norm_num at h11

/-- Counterexample 2 to the literal Lemma 5.1 orbit claim (`HBGL2Qv2.tex:2108-2122`):
`!![0, 0; 0, 2]` has determinant `0` yet belongs to neither `GL₂(ℤ) · !![a, b; 0, 0]` (`a > 0`)
nor `GL₂(ℤ) · !![0, 0; 0, 1]`. -/
theorem diag_zero_two_not_in_literal_lemma51_orbits :
    (Matrix.of ![![(0 : ℤ), 0], ![0, 2]]).det = 0 ∧
      (¬ ∃ (γ : GL (Fin 2) ℤ) (a : ℕ+) (b : ℤ),
        Matrix.of ![![(0 : ℤ), 0], ![0, 2]] =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(a : ℤ), b], ![0, 0]]) ∧
      (¬ ∃ (γ : GL (Fin 2) ℤ),
        Matrix.of ![![(0 : ℤ), 0], ![0, 2]] =
          (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(0 : ℤ), 0], ![0, 1]]) := by
  refine ⟨by rw [Matrix.det_fin_two_of]; norm_num, ?_, ?_⟩
  · rintro ⟨γ, a, b, h⟩; have ha0 : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
    have h00 := HeckeBaxter.mat_entry h 0 0; have h10 := HeckeBaxter.mat_entry h 1 0
    rw [gl2Z_mul_apply_00] at h00; rw [gl2Z_mul_apply_10] at h10
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero] at h00 h10
    exact HeckeBaxter.gl2Z_col0_zero_absurd γ ((mul_eq_zero.mp h00.symm).resolve_right ha0)
      ((mul_eq_zero.mp h10.symm).resolve_right ha0)
  · rintro ⟨γ, h⟩; have h01 := HeckeBaxter.mat_entry h 0 1; have h11 := HeckeBaxter.mat_entry h 1 1
    rw [gl2Z_mul_apply_01] at h01; rw [gl2Z_mul_apply_11] at h11
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      zero_add, mul_one] at h01 h11
    have hdet := gl2Z_det_unit_mul γ; rw [← h01, ← h11] at hdet
    have heven : (2 : ℤ) ∣ (γ.det : ℤ) := ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, by linarith⟩
    rcases Int.units_eq_one_or γ.det with h1 | h1 <;> rw [h1] at heven <;> simp at heven

/-- Counterexample to the literal stabilizer display for `β_I` (`HBGL2Qv2.tex:2126`):
`!![-1, 0; 0, 1]` does not stabilize `!![1, 0; 0, 0]`. -/
theorem neg_one_not_in_stabilizer_betaI :
    Matrix.of ![![(-1 : ℤ), 0], ![0, 1]] * Matrix.of ![![(1 : ℤ), 0], ![0, 0]] ≠
      Matrix.of ![![(1 : ℤ), 0], ![0, 0]] := by
  intro h; have h00 := HeckeBaxter.mat_entry h 0 0
  rw [gl2Z_mul_apply_00] at h00; norm_num at h00

/-- Complete orbit index type for singular integer matrices `Mat₂^{(0)}(ℤ)`:
the zero matrix (`.inl ()`), type-I representatives `(a, b) : ℕ+ × ℤ`, and type-II
representatives `d : ℕ+`. -/
abbrev SingularOrbitRep : Type := Unit ⊕ (ℕ+ × ℤ) ⊕ ℕ+

/-- Representative matrix in `Mat₂^{(0)}(ℤ)` attached to `r : SingularOrbitRep`. -/
@[expose] def singularOrbitMat : SingularOrbitRep → Matrix (Fin 2) (Fin 2) ℤ
  | .inl () => 0
  | .inr (.inl (a, b)) => Matrix.of ![![(a : ℤ), b], ![0, 0]]
  | .inr (.inr d) => Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]]

/-- Defining equation for `singularOrbitMat`. -/
theorem singularOrbitMat_def (r : SingularOrbitRep) :
    singularOrbitMat r = match r with
      | .inl () => 0
      | .inr (.inl (a, b)) => Matrix.of ![![(a : ℤ), b], ![0, 0]]
      | .inr (.inr d) => Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]] := by
  rcases r with ⟨⟩ | ⟨a, b⟩ | d <;> rfl

@[simp] theorem singularOrbitMat_inl : singularOrbitMat (.inl ()) = 0 := rfl

@[simp] theorem singularOrbitMat_inr_inl (a : ℕ+) (b : ℤ) :
    singularOrbitMat (.inr (.inl (a, b))) = Matrix.of ![![(a : ℤ), b], ![0, 0]] := rfl

@[simp] theorem singularOrbitMat_inr_inr (d : ℕ+) :
    singularOrbitMat (.inr (.inr d)) = Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]] := rfl

@[simp] theorem singularOrbitMat_det (r : SingularOrbitRep) : (singularOrbitMat r).det = 0 := by
  rcases r with ⟨⟩ | ⟨a, b⟩ | d
  · rw [singularOrbitMat_inl, Matrix.det_zero]
  · rw [singularOrbitMat_inr_inl, Matrix.det_fin_two_of]; ring
  · rw [singularOrbitMat_inr_inr, Matrix.det_fin_two_of]; ring

private lemma singularOrbit_exists_aux (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 0) :
    ∃ (r : SingularOrbitRep) (γ : GL (Fin 2) ℤ),
      M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * singularOrbitMat r := by
  by_cases hM0 : M = 0
  · exact ⟨.inl (), 1, by simp [hM0]⟩
  · by_cases hcol0 : M 0 0 = 0 ∧ M 1 0 = 0
    · have hcol1_ne : M 0 1 ≠ 0 ∨ M 1 1 ≠ 0 := by
        by_contra h1; push Not at h1; apply hM0
        ext i j; fin_cases i <;> fin_cases j <;> simp [hcol0.1, hcol0.2, h1.1, h1.2]
      obtain ⟨u, v, y', w', d, hbez, hy_g, hw_g⟩ :=
        HeckeBaxter.exists_sl2Z_col_gcd (M 0 1) (M 1 1) hcol1_ne
      set Λ : GL (Fin 2) ℤ := HeckeBaxter.mkSL2Z w' (-y') u v (by linear_combination hbez)
      have hΛM : (Λ : Matrix (Fin 2) (Fin 2) ℤ) * M = singularOrbitMat (.inr (.inr d)) := by
        rw [HeckeBaxter.mkSL2Z_coe, singularOrbitMat_inr_inr]
        ext i j; fin_cases i <;> fin_cases j <;> dsimp
        · rw [gl2Z_mul_apply_00]; simp [hcol0.1, hcol0.2]
        · rw [gl2Z_mul_apply_01]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hy_g, hw_g]; ring
        · rw [gl2Z_mul_apply_10]; simp [hcol0.1, hcol0.2]
        · rw [gl2Z_mul_apply_11]
          simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hy_g, hw_g]; linear_combination (d : ℤ) * hbez
      exact ⟨.inr (.inr d), Λ⁻¹, (HeckeBaxter.gl2Z_cancel_left hΛM.symm).symm⟩
    · have hcol0_ne : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by by_contra h0; push Not at h0; exact hcol0 h0
      obtain ⟨u, v, x', z', a, hbez, hx_g, hz_g⟩ :=
        HeckeBaxter.exists_sl2Z_col_gcd (M 0 0) (M 1 0) hcol0_ne
      set Λ : GL (Fin 2) ℤ := HeckeBaxter.mkSL2Z u v (-z') x' (by linear_combination hbez)
      set b : ℤ := u * M 0 1 + v * M 1 1
      have h11 : -z' * M 0 1 + x' * M 1 1 = 0 := by
        have hdet := hM; rw [Matrix.det_fin_two, hx_g, hz_g] at hdet
        exact (mul_eq_zero.mp (by linear_combination hdet :
          (a : ℤ) * (-z' * M 0 1 + x' * M 1 1) = 0)).resolve_left (Nat.cast_ne_zero.mpr a.ne_zero)
      have hΛM : (Λ : Matrix (Fin 2) (Fin 2) ℤ) * M = singularOrbitMat (.inr (.inl (a, b))) := by
        rw [HeckeBaxter.mkSL2Z_coe, singularOrbitMat_inr_inl]
        ext i j; fin_cases i <;> fin_cases j <;> dsimp
        · rw [gl2Z_mul_apply_00]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hx_g, hz_g]; linear_combination (a : ℤ) * hbez
        · rw [gl2Z_mul_apply_01]; rfl
        · rw [gl2Z_mul_apply_10]
          simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hx_g, hz_g]; ring
        · rw [gl2Z_mul_apply_11]; exact h11
      exact ⟨.inr (.inl (a, b)), Λ⁻¹, (HeckeBaxter.gl2Z_cancel_left hΛM.symm).symm⟩

private lemma singularOrbit_unique_aux {r₁ r₂ : SingularOrbitRep} {δ : GL (Fin 2) ℤ}
    (h : (δ : Matrix (Fin 2) (Fin 2) ℤ) * singularOrbitMat r₁ = singularOrbitMat r₂) :
    r₁ = r₂ := by
  have h_inv := (HeckeBaxter.gl2Z_cancel_left h.symm).symm
  rcases r₁ with ⟨⟩ | ⟨a₁, b₁⟩ | d₁ <;> rcases r₂ with ⟨⟩ | ⟨a₂, b₂⟩ | d₂
  · rfl
  · rw [singularOrbitMat_inl, Matrix.mul_zero, singularOrbitMat_inr_inl] at h
    exact False.elim (((Nat.cast_ne_zero (R := ℤ)).mpr a₂.ne_zero)
      (by simpa using (HeckeBaxter.mat_entry h 0 0).symm))
  · rw [singularOrbitMat_inl, Matrix.mul_zero, singularOrbitMat_inr_inr] at h
    exact False.elim (((Nat.cast_ne_zero (R := ℤ)).mpr d₂.ne_zero)
      (by simpa using (HeckeBaxter.mat_entry h 1 1).symm))
  · rw [singularOrbitMat_inr_inl, singularOrbitMat_inl, Matrix.mul_zero] at h_inv
    exact False.elim (((Nat.cast_ne_zero (R := ℤ)).mpr a₁.ne_zero)
      (by simpa using HeckeBaxter.mat_entry h_inv 0 0))
  · rw [singularOrbitMat_inr_inl, singularOrbitMat_inr_inl] at h
    have h10 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) * (a₁ : ℤ) = 0 := by
      simpa [gl2Z_mul_apply_10] using HeckeBaxter.mat_entry h 1 0
    have hδ10 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 :=
      (mul_eq_zero.mp h10).resolve_right (Nat.cast_ne_zero.mpr a₁.ne_zero)
    have hdet : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) =
        (δ.det : ℤ) := by simpa [hδ10] using gl2Z_det_unit_mul δ
    have h00 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * (a₁ : ℤ) = (a₂ : ℤ) := by
      simpa [gl2Z_mul_apply_00] using HeckeBaxter.mat_entry h 0 0
    have hδ00 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
      have ha1 : (0 : ℤ) < a₁ := Nat.cast_pos.mpr a₁.pos
      have ha2 : (0 : ℤ) < a₂ := Nat.cast_pos.mpr a₂.pos
      rcases int_unit_or_neg _ (isUnit_of_mul_isUnit_left (hdet ▸ δ.det.isUnit)) with
        h1 | h1
      · exact h1
      · rw [h1, neg_mul, one_mul] at h00; linarith
    have ha : a₁ = a₂ := PNat.coe_injective (by exact_mod_cast (by simpa [hδ00] using h00))
    have h01 : b₁ = b₂ := by
      simpa [gl2Z_mul_apply_01, hδ00] using HeckeBaxter.mat_entry h 0 1
    rw [ha, h01]
  · rw [singularOrbitMat_inr_inl, singularOrbitMat_inr_inr] at h
    have h00 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * (a₁ : ℤ) = 0 := by
      simpa [gl2Z_mul_apply_00] using HeckeBaxter.mat_entry h 0 0
    have h10 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) * (a₁ : ℤ) = 0 := by
      simpa [gl2Z_mul_apply_10] using HeckeBaxter.mat_entry h 1 0
    have ha1 : (a₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr a₁.ne_zero
    exact False.elim (HeckeBaxter.gl2Z_col0_zero_absurd δ ((mul_eq_zero.mp h00).resolve_right ha1)
      ((mul_eq_zero.mp h10).resolve_right ha1))
  · rw [singularOrbitMat_inr_inr, singularOrbitMat_inl, Matrix.mul_zero] at h_inv
    exact False.elim (((Nat.cast_ne_zero (R := ℤ)).mpr d₁.ne_zero)
      (by simpa using HeckeBaxter.mat_entry h_inv 1 1))
  · rw [singularOrbitMat_inr_inr, singularOrbitMat_inr_inl] at h_inv
    have h00 : (0 : ℤ) = ((δ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (a₂ : ℤ) := by
      simpa [gl2Z_mul_apply_00] using HeckeBaxter.mat_entry h_inv 0 0
    have h10 : (0 : ℤ) = ((δ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (a₂ : ℤ) := by
      simpa [gl2Z_mul_apply_10] using HeckeBaxter.mat_entry h_inv 1 0
    have ha2 : (a₂ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr a₂.ne_zero
    exact False.elim (HeckeBaxter.gl2Z_col0_zero_absurd δ⁻¹
      ((mul_eq_zero.mp h00.symm).resolve_right ha2)
      ((mul_eq_zero.mp h10.symm).resolve_right ha2))
  · rw [singularOrbitMat_inr_inr, singularOrbitMat_inr_inr] at h
    have h01 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) * (d₁ : ℤ) = 0 := by
      simpa [gl2Z_mul_apply_01] using HeckeBaxter.mat_entry h 0 1
    have hδ01 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 :=
      (mul_eq_zero.mp h01).resolve_right (Nat.cast_ne_zero.mpr d₁.ne_zero)
    have hdet : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) =
        (δ.det : ℤ) := by simpa [hδ01] using gl2Z_det_unit_mul δ
    have h11 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) * (d₁ : ℤ) = (d₂ : ℤ) := by
      simpa [gl2Z_mul_apply_11] using HeckeBaxter.mat_entry h 1 1
    have hδ11 : (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      have hd1 : (0 : ℤ) < d₁ := Nat.cast_pos.mpr d₁.pos
      have hd2 : (0 : ℤ) < d₂ := Nat.cast_pos.mpr d₂.pos
      rcases int_unit_or_neg _ (isUnit_of_mul_isUnit_right (hdet ▸ δ.det.isUnit)) with
        h1 | h1
      · exact h1
      · rw [h1, neg_mul, one_mul] at h11; linarith
    rw [PNat.coe_injective (by exact_mod_cast (by simpa [hδ11] using h11) : (d₁ : ℕ) = d₂)]

/-- **Repaired Appendix Lemma 5.1**: complete $\mathrm{GL}_2(\mathbb{Z})$ orbit decomposition of
singular integer matrices $\mathrm{Mat}_2^{(0)}(\mathbb{Z})$. Every integer matrix `M` with
`M.det = 0` lies in the left $\mathrm{GL}_2(\mathbb{Z})$-orbit of a unique representative
`singularOrbitMat r` (`r : SingularOrbitRep`). -/
theorem existsUnique_singularOrbitRep (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 0) :
    ∃! (r : SingularOrbitRep), ∃ (γ : GL (Fin 2) ℤ),
      M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * singularOrbitMat r := by
  obtain ⟨r₀, γ₀, hM₀⟩ := singularOrbit_exists_aux M hM
  refine ⟨r₀, ⟨γ₀, hM₀⟩, fun r₁ ⟨γ₁, hM₁⟩ ↦ ?_⟩
  have hδ := HeckeBaxter.gl2Z_cancel_left (hM₁.symm.trans hM₀)
  rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul] at hδ
  exact singularOrbit_unique_aux hδ

/-- **Repaired Appendix Lemma 5.1** (type-I stabilizer): `γ ∈ GL₂(ℤ)` stabilizes
`!![a, b; 0, 0]` (`a : ℕ+`, `b : ℤ`) iff `γ 0 0 = 1` and `γ 1 0 = 0`
(so `γ = !![1, m; 0, ±1]`, correcting eq. `(5.9)`). -/
theorem stabilizer_betaI_iff (γ : GL (Fin 2) ℤ) (a : ℕ+) (b : ℤ) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(a : ℤ), b], ![0, 0]] =
      Matrix.of ![![(a : ℤ), b], ![0, 0]] ↔
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  constructor
  · intro h; have ha0 : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
    have h00 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (a : ℤ) = (a : ℤ) := by
      simpa [gl2Z_mul_apply_00] using HeckeBaxter.mat_entry h 0 0
    have h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (a : ℤ) = 0 := by
      simpa [gl2Z_mul_apply_10] using HeckeBaxter.mat_entry h 1 0
    exact ⟨mul_right_cancel₀ ha0 (by simpa using h00), (mul_eq_zero.mp h10).resolve_right ha0⟩
  · rintro ⟨h00, h10⟩
    rw [HeckeBaxter.matrix_fin_two_eq_of (γ : Matrix (Fin 2) (Fin 2) ℤ), h00, h10,
      HeckeBaxter.mul_fin_two_entries]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit parameterization of the type-I stabilizer `{!![1, m; 0, ±1] | m ∈ ℤ}`. -/
theorem stabilizer_betaI_iff_exists (γ : GL (Fin 2) ℤ) (a : ℕ+) (b : ℤ) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(a : ℤ), b], ![0, 0]] =
      Matrix.of ![![(a : ℤ), b], ![0, 0]] ↔
      ∃ (ε : ℤˣ) (m : ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, m], ![0, (ε : ℤ)]] := by
  rw [stabilizer_betaI_iff]; constructor
  · rintro ⟨h00, h10⟩
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ.det : ℤ) := by
      have h := gl2Z_det_unit_mul γ; rw [h00, h10, one_mul, mul_zero, sub_zero] at h
      exact h
    refine ⟨γ.det, (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, hdet]
  · rintro ⟨ε, m, hγ⟩; rw [hγ]; simp

/-- **Appendix Lemma 5.1** (type-II stabilizer): `γ ∈ GL₂(ℤ)` stabilizes
`!![0, 0; 0, d]` (`d : ℕ+`) iff `γ 0 1 = 0` and `γ 1 1 = 1` (i.e., `γ = !![±1, 0; m, 1]`). -/
theorem stabilizer_betaII_iff (γ : GL (Fin 2) ℤ) (d : ℕ+) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]] =
      Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]] ↔
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
  constructor
  · intro h; have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
    have h01 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (d : ℤ) = 0 := by
      simpa [gl2Z_mul_apply_01] using HeckeBaxter.mat_entry h 0 1
    have h11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (d : ℤ) = (d : ℤ) := by
      simpa [gl2Z_mul_apply_11] using HeckeBaxter.mat_entry h 1 1
    exact ⟨(mul_eq_zero.mp h01).resolve_right hd0, mul_right_cancel₀ hd0 (by simpa using h11)⟩
  · rintro ⟨h01, h11⟩
    rw [HeckeBaxter.matrix_fin_two_eq_of (γ : Matrix (Fin 2) (Fin 2) ℤ), h01, h11,
      HeckeBaxter.mul_fin_two_entries]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit parameterization of the type-II stabilizer `{!![±1, 0; m, 1] | m ∈ ℤ}`. -/
theorem stabilizer_betaII_iff_exists (γ : GL (Fin 2) ℤ) (d : ℕ+) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]] =
      Matrix.of ![![(0 : ℤ), 0], ![0, (d : ℤ)]] ↔
      ∃ (ε : ℤˣ) (m : ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![(ε : ℤ), 0], ![m, 1]] := by
  rw [stabilizer_betaII_iff]; constructor
  · rintro ⟨h01, h11⟩
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (γ.det : ℤ) := by
      have h := gl2Z_det_unit_mul γ; rw [h01, h11, mul_one, zero_mul, sub_zero] at h
      exact h
    refine ⟨γ.det, (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11, hdet]
  · rintro ⟨ε, m, hγ⟩; rw [hγ]; simp

end HeckeBaxter
end Papers.arxiv_2507_09979

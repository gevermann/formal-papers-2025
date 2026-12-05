module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23989.FourCycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Zarankiewicz Problem and Graphs of Bounded Smallest Eigenvalue (Sections 6.2 & 7, Thms 1.6 & 2.3)

This module formalizes Lemma 6.3, Theorem 1.6, and Section 7 (Lemmas 7.1–7.2, the Claim in
Theorem 2.3, and Theorem 2.3) of Balla, Hambardzumyan, and Tomon (`arXiv:2506.23989`):

* `not_hmst_dense_c4_avg_degree_one` and `lemma_dense_C4` (**Lemma 6.3**, `lemma:dense_C4`):
  boundary witness showing `2 ≤ d` is necessary in Lemma 6.3, together with universe-polymorphic
  unpacking of the unpublished-preprint hypothesis `HMSTDenseC4Hypothesis` (`[HMST0]`).
* `thm_zarankiewicz` (**Theorem 1.6**, `thm:zarankiewicz`): linear Zarankiewicz bound
  `z(n, t) = O_γ(t n)` for `n × n` Boolean matrices with `gamma2 M ≤ γ`, conditional on
  `HMSTDenseC4Hypothesis`.
* `lemma_forbidden_subgraph` (**Lemma 7.1**, `lemma:forbidden_subgraph`): any graph partitioned into
  `A ∪ B ∪ C` (`|A| = |B| = |C| = k ≥ 1`) with `e(A, B) = 0` and `(A ∪ B, C)` complete has smallest
  eigenvalue at most `-k / 3`.
* `lemma_smallest_eigenvalue` (**Lemma 7.2**, `lemma:smallest_eigenvalue`): if every eigenvalue of
  `G.adjMatrix ℝ` is at least `-λ` (`λ > 0`), then `gamma2 (G.adjMatrix ℝ) ≤ 2 * λ`.
* `claim_no_disjoint_empty_sets` (**Claim in Theorem 2.3**) and `thm_smallest_eigenval`
  (**Theorem 2.3**, `thm:smallest_eigenval`): every finite simple graph of average degree at least
  `d` and smallest eigenvalue at least `-λ` contains a clique of size at least `c(λ) * d`,
  conditional on `HMSTDenseC4Hypothesis`.
-/

public section

open scoped BigOperators Kronecker Matrix
open PaperLib PaperLib.Matrix PaperLib.SimpleGraph

namespace Papers.arxiv_2506_23989

variable {V : Type*}

private theorem gamma2_onesMatrix_le' {m n : Type*} [Fintype m] [Fintype n] :
    gamma2 (onesMatrix m n) ≤ 1 := by
  have heq : onesMatrix m n = Matrix.of fun _ _ ↦ (1 : ℝ) := by ext; simp
  exact heq ▸ gamma2_ones_le_one

/-! ### Composite-modulus counterexamples for Theorem 2.2 (`maxnorm.tex:233-237`) -/

/-- **Explicit composite-modulus `C₄` counterexample (`p = 6, q = 5`, `maxnorm.tex:233-236`)**:
when `p = 6` is composite, `chhsModMatrix 5 6` is NOT four-cycle-free because
`(1 - 4) * (2 - 4) = (-3) * (-2) = 6 ≡ 0 (mod 6)`, yielding a `2 × 2` all-ones submatrix. -/
theorem not_isFourCycleFree_chhsModMatrix_six : ¬ IsFourCycleFree (chhsModMatrix 5 6) := by
  intro hc4
  let r₁ : Fin 5 × ZMod 6 := (⟨0, by omega⟩, 0)
  let r₂ : Fin 5 × ZMod 6 := (⟨3, by omega⟩, 0)
  let c₁ : Fin 5 × ZMod 6 := (⟨1, by omega⟩, 2)
  let c₂ : Fin 5 × ZMod 6 := (⟨3, by omega⟩, 4)
  have e11 : ((r₁.1.1 + 1 : ℕ) : ZMod 6) * ((c₁.1.1 + 1 : ℕ) : ZMod 6) + r₁.2 = c₁.2 := by decide
  have e12 : ((r₁.1.1 + 1 : ℕ) : ZMod 6) * ((c₂.1.1 + 1 : ℕ) : ZMod 6) + r₁.2 = c₂.2 := by decide
  have e21 : ((r₂.1.1 + 1 : ℕ) : ZMod 6) * ((c₁.1.1 + 1 : ℕ) : ZMod 6) + r₂.2 = c₁.2 := by decide
  have e22 : ((r₂.1.1 + 1 : ℕ) : ZMod 6) * ((c₂.1.1 + 1 : ℕ) : ZMod 6) + r₂.2 = c₂.2 := by decide
  have h11 : chhsModMatrix 5 6 r₁ c₁ = 1 := by simp only [chhsModMatrix_apply, e11, ↓reduceIte]
  have h12 : chhsModMatrix 5 6 r₁ c₂ = 1 := by simp only [chhsModMatrix_apply, e12, ↓reduceIte]
  have h21 : chhsModMatrix 5 6 r₂ c₁ = 1 := by simp only [chhsModMatrix_apply, e21, ↓reduceIte]
  have h22 : chhsModMatrix 5 6 r₂ c₂ = 1 := by simp only [chhsModMatrix_apply, e22, ↓reduceIte]
  rcases hc4 r₁ r₂ c₁ c₂ h11 h12 h21 h22 with hr | hc
  · exact (by decide : r₁ ≠ r₂) hr
  · exact (by decide : c₁ ≠ c₂) hc

/-- Full `p² × p²` modular affine-line matrix `(x, x'), (y, y') ↦ 1_{x y + x' = y'}` over `ZMod p`,
permutation-equivalent to `chhsModMatrix p p`. -/
private def fullModMatrix (p : ℕ) : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℝ :=
  Matrix.of fun r c ↦ if r.1 * c.1 + r.2 = c.2 then 1 else 0

private theorem gamma2_chhsModMatrix_le_fullModMatrix {q p : ℕ} [NeZero p] :
    gamma2 (chhsModMatrix q p) ≤ gamma2 (fullModMatrix p) := by
  let f : Fin q × ZMod p → ZMod p × ZMod p := fun z ↦ (((z.1.1 + 1 : ℕ) : ZMod p), z.2)
  have hsub : chhsModMatrix q p = (fullModMatrix p).submatrix f f := by
    ext r c; exact chhsModMatrix_apply q p r c
  rw [hsub]; exact gamma2_submatrix_le _ _ _

/-- CRT Kronecker multiplicativity: for coprime `a, b ≥ 1`,
`gamma2 (fullModMatrix (a * b)) = gamma2 (fullModMatrix a) * gamma2 (fullModMatrix b)`. -/
private theorem gamma2_fullModMatrix_mul {a b : ℕ} [NeZero a] [NeZero b] (hcop : a.Coprime b) :
    gamma2 (fullModMatrix (a * b)) = gamma2 (fullModMatrix a) * gamma2 (fullModMatrix b) := by
  let φ : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  let e : ZMod (a * b) × ZMod (a * b) ≃ (ZMod a × ZMod a) × (ZMod b × ZMod b) :=
    { toFun := fun z ↦ (((φ z.1).1, (φ z.2).1), ((φ z.1).2, (φ z.2).2))
      invFun := fun w ↦ (φ.symm (w.1.1, w.2.1), φ.symm (w.1.2, w.2.2))
      left_inv := fun z ↦ by simp
      right_inv := fun w ↦ by simp }
  have heq : fullModMatrix (a * b) =
      (fullModMatrix a ⊗ₖ fullModMatrix b).submatrix e e := by
    ext r c
    simp only [fullModMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, e,
      Equiv.coe_fn_mk]
    have hiff : r.1 * c.1 + r.2 = c.2 ↔
        ((φ r.1).1 * (φ c.1).1 + (φ r.2).1 = (φ c.2).1 ∧
         (φ r.1).2 * (φ c.1).2 + (φ r.2).2 = (φ c.2).2) := by
      rw [← φ.injective.eq_iff, map_add, map_mul, Prod.ext_iff]; rfl
    by_cases h : r.1 * c.1 + r.2 = c.2
    · obtain ⟨h1, h2⟩ := hiff.mp h; simp [h, h1, h2]
    · simp only [h, ↓reduceIte]
      by_cases h1 : (φ r.1).1 * (φ c.1).1 + (φ r.2).1 = (φ c.2).1
      · have h2 : (φ r.1).2 * (φ c.1).2 + (φ r.2).2 ≠ (φ c.2).2 := fun h2 ↦ h (hiff.mpr ⟨h1, h2⟩)
        simp [h1, h2]
      · simp [h1]
  rw [heq, gamma2_submatrix_eq_of_surjective _ e.surjective e.surjective, gamma2_kronecker]

/-- Discrete Fourier factorization bound on `fullModMatrix p` for every `p ≥ 2`: separating the
zero frequency `(1 / p) J` from the `p - 1` nonzero frequencies yields
`gamma2 (fullModMatrix p) ≤ (p - 1) / √p + 1 / p ≤ √p * exp (-1 / (4 * p))`. -/
private theorem gamma2_fullModMatrix_le {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    gamma2 (fullModMatrix p) ≤ √(p : ℝ) * Real.exp (-(1 / (4 * (p : ℝ)))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hdft : ∀ z : ZMod p,
      (if z = 0 then (1 : ℝ) else 0) =
      (1 / (p : ℝ)) * ∑ k ∈ Finset.range p,
        Real.cos (2 * Real.pi * (k : ℝ) * (z.val : ℝ) / (p : ℝ)) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp
    simp only [hz, ↓reduceIte]
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h ↦ hz ((ZMod.val_eq_zero z).mp h)
    have hz_lt : z.val < p := z.val_lt
    let θ : ℝ := 2 * Real.pi * (z.val : ℝ) / (p : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : θ = (m : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hm; simp [Complex.mul_im] at this; linarith
      have hm_eq : (m : ℝ) = (z.val : ℝ) / p := by
        have h2pi : 2 * Real.pi ≠ 0 := by linarith [Real.pi_pos]
        apply mul_right_cancel₀ h2pi
        calc (m : ℝ) * (2 * Real.pi) = θ := hre.symm
          _ = ((z.val : ℝ) / p) * (2 * Real.pi) := by simp only [θ]; ring
      have hm0 : (0 : ℝ) < m := by rw [hm_eq]; positivity
      have hm1 : (m : ℝ) < 1 := by rw [hm_eq, div_lt_one hp_pos]; exact_mod_cast hz_lt
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast hm0, by exact_mod_cast hm1⟩
      omega
    have hζ_pow : ζ ^ p = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]; rw [Complex.exp_eq_one_iff]
      refine ⟨z.val, ?_⟩
      simp only [θ]; push_cast
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      field_simp [hpc]
    have hgeom : ∑ k ∈ Finset.range p, ζ ^ k = 0 := by
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
    have hre0 : (∑ k ∈ Finset.range p,
        Real.cos (2 * Real.pi * (k : ℝ) * (z.val : ℝ) / (p : ℝ))) = 0 := by
      have := congrArg Complex.re hgeom
      simp only [Complex.re_sum, Complex.zero_re] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) =
          ((2 * Real.pi * (k : ℝ) * (z.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hre0, mul_zero]
  let α : Fin (p - 1) → ZMod p → ZMod p → ZMod p → ℝ := fun k x x' y ↦
    2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * ((x.val * y.val + x'.val : ℕ) : ℝ) / (p : ℝ)
  let β : Fin (p - 1) → ZMod p → ℝ := fun k y' ↦
    2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (y'.val : ℝ) / (p : ℝ)
  let U : Matrix (ZMod p × ZMod p) (Fin (p - 1) × ZMod p × Bool) ℝ := Matrix.of fun r t ↦
    (1 / √(p : ℝ)) *
      if t.2.2 then Real.cos (α t.1 r.1 r.2 t.2.1) else Real.sin (α t.1 r.1 r.2 t.2.1)
  let V : Matrix (Fin (p - 1) × ZMod p × Bool) (ZMod p × ZMod p) ℝ := Matrix.of fun t c ↦
    if t.2.1 = c.1 then
      (1 / √(p : ℝ)) * if t.2.2 then Real.cos (β t.1 c.2) else Real.sin (β t.1 c.2)
    else 0
  have hUV : fullModMatrix p - (1 / (p : ℝ)) • onesMatrix _ _ = U * V := by
    ext ⟨x, x'⟩ ⟨y, y'⟩
    have hz_iff : x * y + x' = y' ↔ x * y + x' - y' = 0 := sub_eq_zero.symm
    have hcos_mod : ∀ k : Fin (p - 1),
        Real.cos (α k x x' y - β k y') =
        Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * ((x * y + x' - y').val : ℝ) / (p : ℝ)) := by
      intro k
      set z := x * y + x' - y'
      have hdvd : (p : ℤ) ∣ ((x.val * y.val + x'.val : ℤ) - y'.val - z.val) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [ZMod.natCast_zmod_val, z]; ring
      obtain ⟨m, hm⟩ := hdvd
      have hdiff : α k x x' y - β k y' =
          2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (z.val : ℝ) / (p : ℝ) +
          (((((k.1 + 1 : ℕ) : ℤ) * m) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hm' : ((x.val * y.val + x'.val : ℕ) : ℝ) - (y'.val : ℝ) =
            (z.val : ℝ) + (p : ℝ) * (m : ℝ) := by
          exact_mod_cast (show (x.val * y.val + x'.val : ℤ) - y'.val = z.val + p * m by linarith)
        simp only [α, β, ← sub_div, ← mul_sub, hm']; push_cast; field_simp [hp_pos.ne']
      rw [hdiff, Real.cos_add_int_mul_two_pi]
    have hmul : (U * V) (x, x') (y, y') =
        (1 / (p : ℝ)) * ∑ k : Fin (p - 1),
          Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) *
            ((x * y + x' - y').val : ℝ) / (p : ℝ)) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, U, V, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single y (fun y₀ _ hne ↦ by simp [hne])
        (fun h ↦ (h (Finset.mem_univ y)).elim)]
      simp only [↓reduceIte, ← hcos_mod k, Real.cos_sub]
      have hsq : (1 / √(p : ℝ)) * (1 / √(p : ℝ)) = 1 / (p : ℝ) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hp_pos.le]
      calc 1 / √(p : ℝ) * Real.cos (α k x x' y) * (1 / √(p : ℝ) * Real.cos (β k y')) +
              1 / √(p : ℝ) * Real.sin (α k x x' y) * (1 / √(p : ℝ) * Real.sin (β k y'))
          = (1 / √(p : ℝ) * (1 / √(p : ℝ))) *
              (Real.cos (α k x x' y) * Real.cos (β k y') +
               Real.sin (α k x x' y) * Real.sin (β k y')) := by ring
        _ = 1 / (p : ℝ) * (Real.cos (α k x x' y) * Real.cos (β k y') +
               Real.sin (α k x x' y) * Real.sin (β k y')) := by rw [hsq]
    have hsplit : ∀ w d : ℝ, ∑ k ∈ Finset.range p, Real.cos (2 * Real.pi * (k : ℝ) * w / d) =
        1 + ∑ k : Fin (p - 1), Real.cos (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * w / d) := fun w d ↦ by
      have hr : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
      rw [hr, Finset.sum_range_succ',
        ← Fin.sum_univ_eq_sum_range fun k ↦ Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * w / d)]
      simp [add_comm]
    rw [hmul, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one,
      fullModMatrix, Matrix.of_apply]
    have hd := hdft (x * y + x' - y')
    rw [hsplit, mul_add, mul_one] at hd
    by_cases h : x * y + x' = y'
    · simp only [h, sub_self, ↓reduceIte] at hd ⊢; linarith
    · have h0 : x * y + x' - y' ≠ 0 := mt hz_iff.mpr h
      simp only [h, h0, ↓reduceIte] at hd ⊢; linarith
  have hU_norm : rowL2Norm U ≤ √((p : ℝ) - 1) :=
    (rowL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun ⟨x, x'⟩ ↦ Real.sqrt_le_sqrt <| le_of_eq <| by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, U, Matrix.of_apply, ↓reduceIte,
        Bool.false_eq_true, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, div_pow, one_pow,
        Real.sq_sqrt hp_pos.le]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card p, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [hp_pos.ne']
  have hV_norm : colL2Norm V ≤ √(((p : ℝ) - 1) / (p : ℝ)) :=
    (colL2Norm_le_iff (Real.sqrt_nonneg _)).mpr fun ⟨y, y'⟩ ↦ Real.sqrt_le_sqrt <| le_of_eq <| by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, V, Matrix.of_apply, ↓reduceIte,
        Bool.false_eq_true]
      have hinner : ∀ k : Fin (p - 1),
          (∑ y₀ : ZMod p, ((if y₀ = y then 1 / √(p : ℝ) * Real.cos (β k y') else 0) ^ 2 +
            (if y₀ = y then 1 / √(p : ℝ) * Real.sin (β k y') else 0) ^ 2)) = 1 / (p : ℝ) := by
        intro k
        rw [Finset.sum_eq_single y (fun y₀ _ hne ↦ by simp [hne])
          (fun h ↦ (h (Finset.mem_univ y)).elim)]
        simp [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, Real.sq_sqrt hp_pos.le]
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
  have hγ_diff : gamma2 (fullModMatrix p - (1 / (p : ℝ)) • onesMatrix _ _) ≤
      ((p : ℝ) - 1) / √(p : ℝ) := by
    rw [hUV]
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp1_nn : 0 ≤ (p : ℝ) - 1 := by linarith
    calc gamma2 (U * V) ≤ rowL2Norm U * colL2Norm V := gamma2_le_of_factorization U V rfl
      _ ≤ √((p : ℝ) - 1) * √(((p : ℝ) - 1) / (p : ℝ)) :=
          mul_le_mul hU_norm hV_norm (colL2Norm_nonneg V) (Real.sqrt_nonneg _)
      _ = ((p : ℝ) - 1) / √(p : ℝ) := by
          rw [Real.sqrt_div hp1_nn, mul_div_assoc', Real.mul_self_sqrt hp1_nn]
  have hγ_tot : gamma2 (fullModMatrix p) ≤ ((p : ℝ) - 1) / √(p : ℝ) + 1 / (p : ℝ) := by
    have heq : fullModMatrix p =
        (fullModMatrix p - (1 / (p : ℝ)) • onesMatrix _ _) + (1 / (p : ℝ)) • onesMatrix _ _ := by
      simp
    rw [heq]
    calc gamma2 _ ≤ gamma2 (fullModMatrix p - (1 / (p : ℝ)) • onesMatrix _ _) +
            gamma2 ((1 / (p : ℝ)) • onesMatrix _ _) := gamma2_add_le _ _
      _ ≤ ((p : ℝ) - 1) / √(p : ℝ) + (1 / (p : ℝ)) * 1 := add_le_add hγ_diff <| by
          rw [gamma2_smul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left gamma2_onesMatrix_le' (by positivity)
      _ = ((p : ℝ) - 1) / √(p : ℝ) + 1 / (p : ℝ) := by ring
  refine hγ_tot.trans ?_
  have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp_ge : (4 : ℝ) / 3 ≤ √(p : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsp_pos : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have h1 : ((p : ℝ) - 1) / √(p : ℝ) + 1 / (p : ℝ) =
      √(p : ℝ) * (1 - (1 - 1 / √(p : ℝ)) / (p : ℝ)) := by
    have hsq : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp_pos.le
    field_simp [hp_pos.ne', hsp_pos.ne']; nlinarith
  have h14 : (1 : ℝ) / 4 ≤ 1 - 1 / √(p : ℝ) := by
    have : 1 / √(p : ℝ) ≤ 3 / 4 := by rw [div_le_div_iff₀ hsp_pos (by norm_num)]; linarith
    linarith
  have h2 : 1 - (1 - 1 / √(p : ℝ)) / (p : ℝ) ≤ Real.exp (-(1 / (4 * (p : ℝ)))) := by
    have : 1 - (1 - 1 / √(p : ℝ)) / (p : ℝ) ≤ 1 - 1 / (4 * (p : ℝ)) := by
      have : 1 / (4 * (p : ℝ)) ≤ (1 - 1 / √(p : ℝ)) / (p : ℝ) := by
        rw [show 1 / (4 * (p : ℝ)) = (1 / 4) / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right h14 hp_pos.le
      linarith
    linarith [Real.add_one_le_exp (-(1 / (4 * (p : ℝ))))]
  rw [h1]; exact mul_le_mul_of_nonneg_left h2 hsp_pos.le

private theorem prod_primes_pos (S : Finset Nat.Primes) : 1 ≤ ∏ ℓ ∈ S, ℓ.1 :=
  Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ℓ.2.ne_zero

/-- Product bound along any finite set `S` of primes: for `P = ∏ ℓ ∈ S, ℓ.1`,
`gamma2 (fullModMatrix P) ≤ √P * exp (-(1 / 4) * ∑ ℓ ∈ S, 1 / ℓ)`. -/
private theorem gamma2_fullModMatrix_prod_primes (S : Finset Nat.Primes) :
    ∀ (P : ℕ) [NeZero P], P = ∏ ℓ ∈ S, ℓ.1 →
      gamma2 (fullModMatrix P) ≤
        √(P : ℝ) * Real.exp (-(∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ)))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro P hPnz hP
    rw [Finset.prod_empty] at hP
    subst hP
    simp only [Finset.sum_empty, Nat.cast_one, Real.sqrt_one, neg_zero, Real.exp_zero, mul_one]
    have heq : fullModMatrix 1 = onesMatrix _ _ := by
      ext r c; simp [fullModMatrix, Subsingleton.elim (r.1 * c.1 + r.2) c.2]
    rw [heq]; exact gamma2_onesMatrix_le'
  | @insert q T hqT ih =>
    intro P hPnz hP
    rw [Finset.prod_insert hqT] at hP
    subst hP
    have hq_nz : NeZero q.1 := ⟨q.2.ne_zero⟩
    have hT1 := prod_primes_pos T
    have hT_nz : NeZero (∏ ℓ ∈ T, ℓ.1) := ⟨by omega⟩
    have hTγ := ih (∏ ℓ ∈ T, ℓ.1) rfl
    have hcop : q.1.Coprime (∏ ℓ ∈ T, ℓ.1) :=
      Nat.Coprime.prod_right fun ℓ hℓ ↦
        (Nat.coprime_primes q.2 ℓ.2).mpr fun h ↦ hqT (Subtype.ext h ▸ hℓ)
    rw [gamma2_fullModMatrix_mul hcop, Finset.sum_insert hqT, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), neg_add, Real.exp_add]
    calc gamma2 (fullModMatrix q.1) * gamma2 (fullModMatrix (∏ ℓ ∈ T, ℓ.1))
        ≤ (√(q.1 : ℝ) * Real.exp (-(1 / (4 * (q.1 : ℝ))))) *
            (√((∏ ℓ ∈ T, ℓ.1 : ℕ) : ℝ) * Real.exp (-(∑ ℓ ∈ T, 1 / (4 * (ℓ.1 : ℝ))))) :=
          mul_le_mul (gamma2_fullModMatrix_le q.2.two_le) hTγ (gamma2_nonneg _) (by positivity)
      _ = _ := by ring

/-- **Disproof of unrestricted composite-modulus Theorem 2.2 (`maxnorm.tex:235-237`)**: across
squarefree primorial moduli `p = ∏_{ℓ ∈ S} ℓ` and `q = p - 1` (`1 ≤ q ≤ p - 1`), the ratio
`gamma2 (chhsModMatrix q p) / √q` decays as `O(exp (-(1/4) ∑_{ℓ ∈ S} 1/ℓ)) → 0` by Euler's
divergence of `∑_{ℓ prime} 1/ℓ`, so there exists NO absolute constant `c > 0` satisfying
`c * √q ≤ gamma2 (chhsModMatrix q p)` for all integers `1 ≤ q ≤ p - 1` without assuming `p` prime!
Proved entirely under standard Lean axioms. -/
theorem not_exists_const_le_gamma2_chhsModMatrix_unrestricted :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [NeZero p] (q : ℕ), 1 ≤ q → q ≤ p - 1 →
        c * √(q : ℝ) ≤ gamma2 (chhsModMatrix q p) := by
  classical
  rintro ⟨c, hc, hall⟩
  let B : ℝ := max 1 (4 * Real.log (2 / c) + 4)
  have hex_S : ∃ S : Finset Nat.Primes, B < ∑ ℓ ∈ S, (1 : ℝ) / (ℓ.1 : ℝ) := by
    by_contra hbdd; push Not at hbdd
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun ℓ ↦ by positivity) hbdd)
  obtain ⟨S₀, hS₀⟩ := hex_S
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let S : Finset Nat.Primes := insert p2 S₀
  have hsum_gt : 4 * Real.log (2 / c) < ∑ ℓ ∈ S, (1 : ℝ) / (ℓ.1 : ℝ) := by
    have hsub : ∑ ℓ ∈ S₀, (1 : ℝ) / (ℓ.1 : ℝ) ≤ ∑ ℓ ∈ S, (1 : ℝ) / (ℓ.1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert p2 S₀) fun _ _ _ ↦ by positivity
    have : 4 * Real.log (2 / c) + 4 ≤ B := le_max_right _ _
    linarith
  let p : ℕ := ∏ ℓ ∈ S, ℓ.1
  have hp2 : 2 ≤ p := by
    have h1 := prod_primes_pos (S.erase p2)
    have hmul := (Finset.mul_prod_erase S (fun ℓ : Nat.Primes ↦ ℓ.1)
      (Finset.mem_insert_self p2 S₀)).symm
    change p = 2 * ∏ ℓ ∈ S.erase p2, ℓ.1 at hmul
    omega
  have : NeZero p := ⟨by omega⟩
  let q : ℕ := p - 1
  have hq1 : 1 ≤ q := by omega
  have hlow : c * √(q : ℝ) ≤ gamma2 (chhsModMatrix q p) := hall p q hq1 le_rfl
  have hprod : gamma2 (fullModMatrix p) ≤
      √(p : ℝ) * Real.exp (-(∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ)))) :=
    gamma2_fullModMatrix_prod_primes S p rfl
  have hsum4 : -(∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ))) < -Real.log (2 / c) := by
    have heq : (∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ))) =
        (1 / 4 : ℝ) * ∑ ℓ ∈ S, (1 : ℝ) / (ℓ.1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hexp_lt : Real.exp (-(∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ)))) < c / 2 := by
    calc Real.exp (-(∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ))))
        < Real.exp (-Real.log (2 / c)) := Real.exp_lt_exp.mpr hsum4
      _ = c / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsp_le : √(p : ℝ) ≤ 2 * √(q : ℝ) := by
    rw [← Real.sqrt_sq two_pos.le, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show p ≤ 4 * q by omega))
  have hsp_pos : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hup : gamma2 (chhsModMatrix q p) < c * √(q : ℝ) := by
    calc gamma2 (chhsModMatrix q p) ≤ gamma2 (fullModMatrix p) :=
          gamma2_chhsModMatrix_le_fullModMatrix
      _ ≤ √(p : ℝ) * Real.exp (-(∑ ℓ ∈ S, (1 : ℝ) / (4 * (ℓ.1 : ℝ)))) := hprod
      _ < √(p : ℝ) * (c / 2) := mul_lt_mul_of_pos_left hexp_lt hsp_pos
      _ ≤ (2 * √(q : ℝ)) * (c / 2) := mul_le_mul_of_nonneg_right hsp_le (by positivity)
      _ = c * √(q : ℝ) := by ring
  linarith

/-! ### Lemma 6.3 (`lemma:dense_C4`) and Theorem 1.6 (`thm:zarankiewicz`) -/

/-- **Boundary witness for Lemma 6.3 (`maxnorm.tex:615-617`)**: on the single-edge bipartite graph
`K_{1, 1}` (`M = onesMatrix (Fin 1) (Fin 1)`), the bipartite average degree is `d = 1`, no induced
subgraph has average degree at least `k = 2`, yet every subgraph on at most `d = 1` vertices has
`0` edges, showing that `2 ≤ d` is required for `c * d ^ 2` edges on `≤ d` vertices. -/
theorem not_hmst_dense_c4_avg_degree_one :
    let M : Matrix (Fin 1) (Fin 1) ℝ := onesMatrix (Fin 1) (Fin 1)
    IsBooleanMatrix M ∧
      matrixAvgDegree M = 1 ∧
      (∀ (A B : Finset (Fin 1)),
        matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) < 2) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∃ (A B : Finset (Fin 1)),
        (A.card + B.card : ℝ) ≤ 1 ∧ c * (1 : ℝ) ^ 2 ≤ rectSum M A B := by
  refine ⟨fun _ _ ↦ Or.inr (onesMatrix_apply _ _), ?_, fun A B ↦ ?_, ?_⟩
  · simp only [matrixAvgDegree_eq_div, oneCount_eq_sum, onesMatrix_apply, Finset.sum_const,
    Finset.card_univ,
      Fintype.card_fin]
    norm_num
  · have hA : A.card ≤ 1 := A.card_le_univ.trans_eq (Fintype.card_fin 1)
    have hB : B.card ≤ 1 := B.card_le_univ.trans_eq (Fintype.card_fin 1)
    simp only [matrixAvgDegree_eq_div, oneCount_submatrix, rectSum_eq_sum, onesMatrix_apply,
      Fintype.card_coe,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases (show A.card = 0 ∨ A.card = 1 by omega) with h1 | h1 <;>
      rcases (show B.card = 0 ∨ B.card = 1 by omega) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  · rintro ⟨c, hc, A, B, hcard, hsum⟩
    have h1 : A.card + B.card ≤ 1 := by exact_mod_cast hcard
    have h0 : A = ∅ ∨ B = ∅ := by
      by_cases hA : A.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp hA)
      · exact Or.inr (Finset.card_eq_zero.mp (by omega))
    rcases h0 with rfl | rfl
    · simp only [rectSum_eq_sum, Finset.sum_empty] at hsum; linarith
    · simp only [rectSum_eq_sum, Finset.sum_empty, Finset.sum_const_zero] at hsum; linarith

/-- **Lemma 6.3 (`lemma:dense_C4`, Hunter–Milojević–Sudakov–Tomon `[HMST0]`)**: universe-polymorphic
unpacking of the explicit unpublished-preprint hypothesis `HMSTDenseC4Hypothesis`. -/
theorem lemma_dense_C4 (hHMST : HMSTDenseC4Hypothesis) (k : ℝ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (d : ℝ),
        IsBooleanMatrix M →
        2 ≤ d →
        d ≤ matrixAvgDegree M →
        (∀ (A : Finset m) (B : Finset n),
          IsFourCycleFree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) →
          matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) < k) →
        ∃ (A : Finset m) (B : Finset n),
          (A.card + B.card : ℝ) ≤ d ∧
          c * d ^ 2 ≤ rectSum M A B := by
  obtain ⟨c, hc, h⟩ := hHMST k hk
  refine ⟨c, hc, fun {m n} _ _ M d hM hd2 havg hnoc4 ↦ ?_⟩
  classical
  let em : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
  let en : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let M' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ := M.submatrix em en
  have havg' : d ≤ matrixAvgDegree M' := by
    refine havg.trans_eq ?_
    simp only [matrixAvgDegree_eq_div, Fintype.card_fin, oneCount_eq_sum, M',
      Matrix.submatrix_apply]
    congr 2
    exact (Fintype.sum_equiv em _ _ fun _ ↦ Fintype.sum_equiv en _ _ fun _ ↦ rfl).symm
  obtain ⟨A₀, B₀, hcard₀, hrect₀⟩ := h M' d (hM.submatrix em en) hd2 havg' fun A₀ B₀ hc4₀ ↦ by
    let A : Finset m := A₀.image em
    let B : Finset n := B₀.image en
    let ea : A ≃ A₀ :=
      { toFun := fun x ↦ ⟨em.symm x.1, by
          obtain ⟨a, ha, hx⟩ := Finset.mem_image.mp x.2; simpa [← hx] using ha⟩
        invFun := fun a ↦ ⟨em a.1, Finset.mem_image_of_mem em a.2⟩
        left_inv := fun x ↦ Subtype.ext (em.apply_symm_apply x.1)
        right_inv := fun a ↦ Subtype.ext (em.symm_apply_apply a.1) }
    let eb : B ≃ B₀ :=
      { toFun := fun y ↦ ⟨en.symm y.1, by
          obtain ⟨b, hb, hy⟩ := Finset.mem_image.mp y.2; simpa [← hy] using hb⟩
        invFun := fun b ↦ ⟨en b.1, Finset.mem_image_of_mem en b.2⟩
        left_inv := fun y ↦ Subtype.ext (en.apply_symm_apply y.1)
        right_inv := fun b ↦ Subtype.ext (en.symm_apply_apply b.1) }
    have hsub_eq : M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1) =
        (M'.submatrix (fun i : A₀ ↦ i.1) (fun j : B₀ ↦ j.1)).submatrix ea eb := by
      ext x y; simp [M', ea, eb]
    have hdeg_eq : matrixAvgDegree (M'.submatrix (fun i : A₀ ↦ i.1) (fun j : B₀ ↦ j.1)) =
        matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) := by
      rw [hsub_eq]
      simp only [matrixAvgDegree_eq_div, Fintype.card_congr ea, Fintype.card_congr eb,
        oneCount_eq_sum,
        Matrix.submatrix_apply]
      congr 2
      exact (Fintype.sum_equiv ea _ _ fun x ↦
        Fintype.sum_equiv eb (fun j ↦ M' (ea x).1 (eb j).1) (fun j ↦ M' (ea x).1 j.1)
          fun _ ↦ rfl).symm
    rw [hdeg_eq]
    exact hnoc4 A B (hsub_eq ▸ hc4₀.submatrix ea.injective eb.injective)
  refine ⟨A₀.image em, B₀.image en, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ em.injective,
      Finset.card_image_of_injective _ en.injective]
  · simpa [rectSum_eq_sum, M', Finset.sum_image fun _ _ _ _ heq ↦ em.injective heq,
      Finset.sum_image fun _ _ _ _ heq ↦ en.injective heq] using hrect₀

/-- **Theorem 1.6 (`thm:zarankiewicz`)**: assuming `HMSTDenseC4Hypothesis` (Lemma 6.3, `[HMST0]`),
for every `γ > 0` there exists `C > 0` such that every `n × n` Boolean matrix `M` with
`gamma2 M ≤ γ` and at least `C * t * n` one-entries contains a `t × t` all-ones submatrix. -/
theorem thm_zarankiewicz (hHMST : HMSTDenseC4Hypothesis) (γ : ℝ) (hγ0 : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] (M : Matrix V V ℝ) (t : ℕ),
        IsBooleanMatrix M →
        gamma2 M ≤ γ →
        C * (t : ℝ) * (Fintype.card V : ℝ) ≤ oneCount M →
        ∃ (A B : Finset V), A.card = t ∧ B.card = t ∧ IsConstantRect M A B 1 := by
  have hc4p : 0 < fourCycleConst := fourCycleConst_pos
  let k : ℝ := (γ / fourCycleConst) ^ 2 + 1
  have hk_pos : 0 < k := by positivity
  obtain ⟨c₀, hc₀, hdense⟩ := lemma_dense_C4 hHMST k hk_pos
  let ε : ℝ := min (1 / 4) (c₀ / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let lamf : ℝ := (2 : ℝ) ^ (-(allZeroConst * (γ + 1) ^ 3)) *
    (1 / 4 : ℝ) ^ (sparsifyingConst * (γ + 1) / ε ^ 2)
  have hlam_pos : 0 < lamf := by positivity
  let C : ℝ := max 2 (2 / lamf)
  refine ⟨C, lt_max_of_lt_left two_pos, fun {V} _ _ M t hM hγ hones ↦ ?_⟩
  classical
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨∅, ∅, rfl, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero ht0
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set d : ℝ := matrixAvgDegree M
  have hd_eq : d = oneCount M / (Fintype.card V : ℝ) := by
    rw [show d = matrixAvgDegree M from rfl, matrixAvgDegree_eq_div, ← two_mul,
      mul_div_mul_left _ _ two_ne_zero]
  have hd_ge_Ct : C * (t : ℝ) ≤ d := by
    rw [hd_eq, le_div_iff₀ hn_pos]; exact hones
  have hd2 : 2 ≤ d := by
    have hC2 : (2 : ℝ) ≤ C := le_max_left _ _
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ C * (t : ℝ) := mul_le_mul hC2 ht1 zero_le_one (by linarith)
      _ ≤ d := hd_ge_Ct
  -- `M` contains no `C₄`-free submatrix of average degree `≥ k`.
  have hnoc4 : ∀ (A B : Finset V),
      IsFourCycleFree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) →
      matrixAvgDegree (M.submatrix (fun i : A ↦ i.1) (fun j : B ↦ j.1)) < k := by
    intro A B hc4
    by_contra hge; push Not at hge
    have h1 := (lemma_c4_free (hM.submatrix _ _) hc4 hge).trans
      ((gamma2_submatrix_le M _ _).trans hγ)
    have hsk : √k ≤ γ / fourCycleConst := (le_div_iff₀ hc4p).mpr (by linarith)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg k) hsk 2
    rw [Real.sq_sqrt hk_pos.le] at hsq
    simp only [k] at hsq; linarith
  obtain ⟨A₀, B₀, hcard₀, hrect₀⟩ := hdense M d hM hd2 le_rfl hnoc4
  -- Zero-pad `M[A₀ × B₀]` to an `m₀ × m₀` matrix `N` where `m₀ = Nat.ceil d` (`d ≤ m₀ ≤ 2 d`).
  let m₀ : ℕ := Nat.ceil d
  have hm₀_ge : d ≤ (m₀ : ℝ) := Nat.le_ceil d
  have hm₀_le : (m₀ : ℝ) ≤ 2 * d := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ d)]
  have hA₀_le : A₀.card ≤ m₀ := by
    have : (A₀.card : ℝ) ≤ m₀ := by linarith [Nat.cast_nonneg (α := ℝ) B₀.card]
    exact_mod_cast this
  have hB₀_le : B₀.card ≤ m₀ := by
    have : (B₀.card : ℝ) ≤ m₀ := by linarith [Nat.cast_nonneg (α := ℝ) A₀.card]
    exact_mod_cast this
  let fA : A₀ ↪ Fin m₀ :=
    (Fintype.equivFin A₀).toEmbedding.trans (Fin.castLEEmb (by simpa using hA₀_le))
  let fB : B₀ ↪ Fin m₀ :=
    (Fintype.equivFin B₀).toEmbedding.trans (Fin.castLEEmb (by simpa using hB₀_le))
  let rMap : Fin m₀ → Option A₀ := fun i ↦
    if h : ∃ a : A₀, fA a = i then some (Classical.choose h) else none
  let cMap : Fin m₀ → Option B₀ := fun j ↦
    if h : ∃ b : B₀, fB b = j then some (Classical.choose h) else none
  let Msub := M.submatrix (fun a : A₀ ↦ a.1) (fun b : B₀ ↦ b.1)
  let N : Matrix (Fin m₀) (Fin m₀) ℝ := Matrix.of fun i j ↦
    match rMap i, cMap j with
    | some a, some b => Msub a b
    | _, _ => 0
  have hrMap_apply : ∀ a : A₀, rMap (fA a) = some a := fun a ↦ by
    have h : ∃ a' : A₀, fA a' = fA a := ⟨a, rfl⟩
    simp only [rMap, h, ↓reduceDIte, Option.some.injEq]
    exact fA.injective (Classical.choose_spec h)
  have hcMap_apply : ∀ b : B₀, cMap (fB b) = some b := fun b ↦ by
    have h : ∃ b' : B₀, fB b' = fB b := ⟨b, rfl⟩
    simp only [cMap, h, ↓reduceDIte, Option.some.injEq]
    exact fB.injective (Classical.choose_spec h)
  have hN_apply : ∀ (a : A₀) (b : B₀), N (fA a) (fB b) = M a.1 b.1 := fun a b ↦ by
    simp [N, Msub, hrMap_apply, hcMap_apply]
  have hN_bool : IsBooleanMatrix N := fun i j ↦ by
    simp only [N, Matrix.of_apply]
    cases rMap i with
    | none => exact Or.inl rfl
    | some a =>
      cases cMap j with
      | none => exact Or.inl rfl
      | some b => exact hM a.1 b.1
  have hN_zero_out : ∀ i j, (¬ ∃ a, fA a = i) ∨ (¬ ∃ b, fB b = j) → N i j = 0 := by
    intro i j hor
    rcases hor with hna | hnb
    · simp only [N, Matrix.of_apply, rMap, hna, ↓reduceDIte]
    · simp only [N, Matrix.of_apply, cMap, hnb, ↓reduceDIte]
      cases rMap i <;> rfl
  have hγN : gamma2 N ≤ γ := by
    have hle : gamma2 N ≤ gamma2 Msub := by
      convert gamma2_zero_pad_le Msub rMap cMap using 2
      ext i j; simp only [N, Matrix.of_apply]
      cases rMap i with
      | none => rfl
      | some _ => cases cMap j <;> rfl
    exact hle.trans ((gamma2_submatrix_le M (fun a : A₀ ↦ a.1) (fun b : B₀ ↦ b.1)).trans hγ)
  have hN_ones : c₀ * d ^ 2 ≤ oneCount N := by
    refine hrect₀.trans (le_of_eq ?_)
    have h1 : rectSum M A₀ B₀ =
        ∑ i ∈ Finset.univ.image fA, ∑ j ∈ Finset.univ.image fB, N i j := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ fA.injective h]
      simp_rw [Finset.sum_image fun _ _ _ _ h ↦ fB.injective h, hN_apply]
      rw [rectSum_eq_sum, ← Finset.sum_coe_sort A₀]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_coe_sort B₀ (fun j ↦ M a.1 j)).symm
    rw [h1, oneCount_eq_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fA))
      fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ hN_zero_out i j (Or.inl fun ⟨a, ha⟩ ↦
        hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩))]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_subset (Finset.subset_univ (Finset.univ.image fB)) fun j _ hj ↦
        hN_zero_out i j (Or.inr fun ⟨b, hb⟩ ↦
          hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩))
  -- Sparsify `N' = J - N` and apply `thm_all_zero_rect`.
  let N' : Matrix (Fin m₀) (Fin m₀) ℝ := onesMatrix _ _ - N
  have hN'_bool : IsBooleanMatrix N' := fun i j ↦ by
    rcases hN_bool i j with h | h <;> simp [N', h]
  have hγN' : gamma2 N' ≤ γ + 1 := by
    linarith [gamma2_sub_le (onesMatrix (Fin m₀) (Fin m₀)) N,
      gamma2_onesMatrix_le' (m := Fin m₀) (n := Fin m₀)]
  have hm₀_pos : (0 : ℝ) < m₀ := by linarith
  have hpN' : matrixDensity N' ≤ 1 - ε := by
    have hone : oneCount N' = (m₀ : ℝ) * m₀ - oneCount N := by
      simp [oneCount_eq_sum, N', Finset.sum_sub_distrib]
    rw [matrixDensity_eq_div, Fintype.card_fin, hone, sub_div,
      div_self (mul_pos hm₀_pos hm₀_pos).ne']
    have : ε ≤ oneCount N / ((m₀ : ℝ) * m₀) := by
      rw [le_div_iff₀ (mul_pos hm₀_pos hm₀_pos)]
      calc ε * ((m₀ : ℝ) * m₀) ≤ (c₀ / 4) * ((2 * d) * (2 * d)) :=
            mul_le_mul (min_le_right _ _)
              (mul_le_mul hm₀_le hm₀_le hm₀_pos.le (by positivity))
              (by positivity) (by positivity)
        _ = c₀ * d ^ 2 := by ring
        _ ≤ oneCount N := hN_ones
    linarith
  obtain ⟨S₁, T₁, hS₁c, hT₁c, hrow₁, _⟩ :=
    lemma_sparsifying hN'_bool (by linarith : 0 < γ + 1) hε0 hε1
      (δ := 1 / 4) (by norm_num) (by norm_num) hγN' hpN'
  rw [Fintype.card_fin] at hS₁c hT₁c
  have hS₁p : (0 : ℝ) < S₁.card := lt_of_lt_of_le (by positivity) hS₁c
  have hT₁p : (0 : ℝ) < T₁.card := lt_of_lt_of_le (by positivity) hT₁c
  have hp₁ : matrixDensity (N'.submatrix (fun i : S₁ ↦ i.1) (fun j : T₁ ↦ j.1)) ≤ 1 / 2 := by
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
      div_le_iff₀ (mul_pos hS₁p hT₁p)]
    have h1 : rectSum N' S₁ T₁ ≤ (S₁.card : ℝ) * ((1 / 4 : ℝ) * T₁.card) := by
      simpa [rectSum_eq_sum] using Finset.sum_le_card_nsmul S₁ (fun i ↦ ∑ j ∈ T₁, N' i j) _ hrow₁
    linarith [mul_pos hS₁p hT₁p]
  obtain ⟨A₂, B₂, hA₂c, hB₂c, hzero⟩ :=
    thm_all_zero_rect (hN'_bool.submatrix _ _) ((gamma2_submatrix_le N' _ _).trans hγN') hp₁
  rw [Fintype.card_coe] at hA₂c hB₂c
  have ht_le_lamd : (t : ℝ) ≤ lamf * d := by
    have hC : 2 / lamf ≤ C := le_max_right _ _
    have hmul : (2 / lamf) * (t : ℝ) ≤ d :=
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg t)).trans hd_ge_Ct
    have h2 : 2 * (t : ℝ) ≤ d * lamf :=
      (div_le_iff₀ hlam_pos).mp (by rwa [div_mul_eq_mul_div] at hmul)
    linarith
  have ht_le_A₂ : t ≤ A₂.card := by
    have h1 : lamf * (m₀ : ℝ) ≤ A₂.card := by
      calc lamf * m₀ = (2 : ℝ) ^ (-(allZeroConst * (γ + 1) ^ 3)) *
              ((1 / 4 : ℝ) ^ (sparsifyingConst * (γ + 1) / ε ^ 2) * m₀) := mul_assoc _ _ _
        _ ≤ (2 : ℝ) ^ (-(allZeroConst * (γ + 1) ^ 3)) * S₁.card :=
            mul_le_mul_of_nonneg_left hS₁c (by positivity)
        _ ≤ A₂.card := hA₂c
    have : (t : ℝ) ≤ A₂.card :=
      ht_le_lamd.trans ((mul_le_mul_of_nonneg_left hm₀_ge hlam_pos.le).trans h1)
    exact_mod_cast this
  have ht_le_B₂ : t ≤ B₂.card := by
    have h1 : lamf * (m₀ : ℝ) ≤ B₂.card := by
      calc lamf * m₀ = (2 : ℝ) ^ (-(allZeroConst * (γ + 1) ^ 3)) *
              ((1 / 4 : ℝ) ^ (sparsifyingConst * (γ + 1) / ε ^ 2) * m₀) := mul_assoc _ _ _
        _ ≤ (2 : ℝ) ^ (-(allZeroConst * (γ + 1) ^ 3)) * T₁.card :=
            mul_le_mul_of_nonneg_left hT₁c (by positivity)
        _ ≤ B₂.card := hB₂c
    have : (t : ℝ) ≤ B₂.card :=
      ht_le_lamd.trans ((mul_le_mul_of_nonneg_left hm₀_ge hlam_pos.le).trans h1)
    exact_mod_cast this
  -- Every `x ∈ A₂, y ∈ B₂` has `N x.1 y.1 = 1 ≠ 0`, so lies in `range fA × range fB`.
  obtain ⟨A₃, hA₃sub, hA₃c⟩ := Finset.exists_subset_card_eq ht_le_A₂
  obtain ⟨B₃, hB₃sub, hB₃c⟩ := Finset.exists_subset_card_eq ht_le_B₂
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < A₃.card by omega)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < B₃.card by omega)
  have hN1 : ∀ x ∈ A₃, ∀ y ∈ B₃, N x.1 y.1 = 1 := fun x hx y hy ↦ by
    have h0 : N' x.1 y.1 = 0 := hzero x (hA₃sub hx) y (hB₃sub hy)
    simp only [N', Matrix.sub_apply, onesMatrix_apply] at h0; linarith
  have hinA : ∀ x ∈ A₃, ∃ a : A₀, fA a = x.1 := fun x hx ↦ by
    by_contra hnot; have := hN_zero_out x.1 y₀.1 (Or.inl hnot); linarith [hN1 x hx y₀ hy₀]
  have hinB : ∀ y ∈ B₃, ∃ b : B₀, fB b = y.1 := fun y hy ↦ by
    by_contra hnot; have := hN_zero_out x₀.1 y.1 (Or.inr hnot); linarith [hN1 x₀ hx₀ y hy]
  let gA : A₃ → V := fun x ↦ (Classical.choose (hinA x.1 x.2)).1
  let gB : B₃ → V := fun y ↦ (Classical.choose (hinB y.1 y.2)).1
  have hgA_inj : Function.Injective gA := fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext <| by
    have ha : Classical.choose (hinA x₁.1 x₁.2) = Classical.choose (hinA x₂.1 x₂.2) :=
      Subtype.ext h
    rw [← Classical.choose_spec (hinA x₁.1 x₁.2), ← Classical.choose_spec (hinA x₂.1 x₂.2), ha])
  have hgB_inj : Function.Injective gB := fun y₁ y₂ h ↦ Subtype.ext (Subtype.ext <| by
    have hb : Classical.choose (hinB y₁.1 y₁.2) = Classical.choose (hinB y₂.1 y₂.2) :=
      Subtype.ext h
    rw [← Classical.choose_spec (hinB y₁.1 y₁.2), ← Classical.choose_spec (hinB y₂.1 y₂.2), hb])
  refine ⟨Finset.univ.image gA, Finset.univ.image gB,
    by rw [Finset.card_image_of_injective _ hgA_inj, Finset.card_univ, Fintype.card_coe, hA₃c],
    by rw [Finset.card_image_of_injective _ hgB_inj, Finset.card_univ, Fintype.card_coe, hB₃c],
    fun i hi j hj ↦ ?_⟩
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
  have hfx := Classical.choose_spec (hinA x.1 x.2)
  have hfy := Classical.choose_spec (hinB y.1 y.2)
  have h1 := hN1 x.1 x.2 y.1 y.2
  rwa [← hfx, ← hfy, hN_apply] at h1

/-! ### Section 7: Graphs of bounded smallest eigenvalue (Lemmas 7.1, 7.2 & Theorem 2.3) -/

/-- Rayleigh quotient upper bound for the minimum eigenvalue of a real symmetric matrix. -/
private theorem exists_eigenvalue₀_le_rayleigh [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {x : V → ℝ} (hx : ∑ v : V, x v ^ 2 = 1) :
    ∃ i : Fin (Fintype.card V), hA.eigenvalues₀ i ≤ dotProduct x (A.mulVec x) := by
  have : Nonempty V := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hx
  let U : Matrix V V ℝ := ↑hA.eigenvectorUnitary
  have hUstar : star U = Uᵀ := rfl
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    rw [← hUstar]; simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hUUT : U * Uᵀ = 1 := hUstar ▸ hA.eigenvectorUnitary.2.2
  let y : V → ℝ := Uᵀ.mulVec x
  have hy_norm : ∑ v : V, y v ^ 2 = 1 := by
    calc ∑ v : V, y v ^ 2 = dotProduct y y := by simp [dotProduct, sq]
      _ = dotProduct x ((U * Uᵀ).mulVec x) := by
          simp only [y]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec,
            dotProduct_comm]
      _ = 1 := by simp [hUUT, dotProduct, ← sq, hx]
  let ev := hA.eigenvalues
  have hray : dotProduct x (A.mulVec x) = ∑ v : V, ev v * y v ^ 2 := by
    have hAx : A.mulVec x = (U * (Matrix.diagonal ev * Uᵀ)).mulVec x := by
      rw [← Matrix.mul_assoc]; exact congrArg (·.mulVec x) hspec
    have hvx : U.vecMul x = y := by
      ext v; simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hAx, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvx, ← Matrix.mulVec_mulVec]
    simp only [y, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  obtain ⟨v₀, _, hv₀⟩ := Finset.univ.exists_min_image ev Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (Fintype.card V), hA.eigenvalues₀ i₀ = ev v₀ :=
    ⟨(Fintype.equivOfCardEq (by simp)).symm v₀, rfl⟩
  refine ⟨i₀, hi₀.trans_le ?_⟩
  rw [hray, ← mul_one (ev v₀), ← hy_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦
    mul_le_mul_of_nonneg_right (hv₀ v (Finset.mem_univ v)) (sq_nonneg _)

/-- **Lemma 7.1 (`lemma:forbidden_subgraph`)**: if the vertex set of a finite simple graph `H` is
partitioned into three `k`-element sets `A, B, C` (`k ≥ 1`) with no edges between `A` and `B` and
every edge between `A ∪ B` and `C` present, then the smallest eigenvalue of `H.adjMatrix ℝ` is at
most `-(k : ℝ) / 3`. -/
theorem lemma_forbidden_subgraph [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {A B C : Finset V} {k : ℕ} (hk : 0 < k)
    (hAc : A.card = k) (hBc : B.card = k) (hCc : C.card = k)
    (hdAB : Disjoint A B) (hdABC : Disjoint (A ∪ B) C)
    (hpart : (A ∪ B) ∪ C = Finset.univ)
    (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b)
    (hfullC : ∀ u ∈ A ∪ B, ∀ c ∈ C, H.Adj u c) :
    ∃ i : Fin (Fintype.card V),
      (isHermitian_adjMatrix_real H).eigenvalues₀ i ≤ -(k : ℝ) / 3 := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hVcard : Fintype.card V = 3 * k := by
    rw [← Finset.card_univ, ← hpart, Finset.card_union_of_disjoint hdABC,
      Finset.card_union_of_disjoint hdAB, hAc, hBc, hCc]; omega
  let s : ℝ := 1 / √(3 * (k : ℝ))
  have hs2 : s ^ 2 = 1 / (3 * (k : ℝ)) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  let x : V → ℝ := fun v ↦ if v ∈ C then -s else s
  have hx_norm : ∑ v : V, x v ^ 2 = 1 := by
    have hsq : ∀ v : V, x v ^ 2 = 1 / (3 * (k : ℝ)) := fun v ↦ by
      simp only [x]; split_ifs <;> simp [hs2]
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, hVcard, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hk_pos.ne']
  obtain ⟨i, hi⟩ := exists_eigenvalue₀_le_rayleigh (isHermitian_adjMatrix_real H) hx_norm
  refine ⟨i, hi.trans ?_⟩
  have hAB_iff : ∀ v : V, v ∉ C ↔ v ∈ A ∪ B := fun v ↦
    ⟨fun hvC ↦ (Finset.mem_union.mp (hpart ▸ Finset.mem_univ v)).resolve_right hvC,
     fun hvAB ↦ Finset.disjoint_left.mp hdABC hvAB⟩
  have hquad : dotProduct x ((H.adjMatrix ℝ).mulVec x) =
      s ^ 2 * ((∑ a ∈ A, ∑ a' ∈ A, (H.adjMatrix ℝ) a a') +
               (∑ b ∈ B, ∑ b' ∈ B, (H.adjMatrix ℝ) b b') +
               (∑ c ∈ C, ∑ c' ∈ C, (H.adjMatrix ℝ) c c') -
               4 * (k : ℝ) ^ 2) := by
    have hterm : dotProduct x ((H.adjMatrix ℝ).mulVec x) =
        ∑ u : V, ∑ v : V, (H.adjMatrix ℝ) u v * (x u * x v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hterm]
    have hsplit_sum : ∀ f : V → ℝ,
        (∑ v : V, f v) = (∑ a ∈ A, f a) + (∑ b ∈ B, f b) + ∑ c ∈ C, f c :=
      fun f ↦ by rw [← hpart, Finset.sum_union hdABC, Finset.sum_union hdAB]
    simp_rw [hsplit_sum]
    have hAC : ∀ a ∈ A, x a = s := fun a ha ↦ by
      have hn : a ∉ C := (hAB_iff a).mpr (Finset.mem_union_left B ha)
      simp [x, hn]
    have hBC : ∀ b ∈ B, x b = s := fun b hb ↦ by
      have hn : b ∉ C := (hAB_iff b).mpr (Finset.mem_union_right A hb)
      simp [x, hn]
    have hCC : ∀ c ∈ C, x c = -s := fun c hc ↦ by simp [x, hc]
    have hzeroAB : (∑ a ∈ A, ∑ b ∈ B, (H.adjMatrix ℝ) a b * (x a * x b)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        simp [SimpleGraph.adjMatrix_apply, hnoAB a ha b hb]
    have hzeroBA : (∑ b ∈ B, ∑ a ∈ A, (H.adjMatrix ℝ) b a * (x b * x a)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun a ha ↦ by
        have hn : ¬ H.Adj b a := fun h ↦ hnoAB a ha b hb h.symm
        simp [SimpleGraph.adjMatrix_apply, hn]
    have hcross_neg : ∀ (P Q : Finset V), P.card = k → Q.card = k →
        (∀ p ∈ P, ∀ q ∈ Q, H.Adj p q ∧ x p * x q = -(s ^ 2)) →
        (∑ p ∈ P, ∑ q ∈ Q, (H.adjMatrix ℝ) p q * (x p * x q)) = -(s ^ 2 * (k : ℝ) ^ 2) := by
      intro P Q hPc hQc hpq
      have hrw : (∑ p ∈ P, ∑ q ∈ Q, (H.adjMatrix ℝ) p q * (x p * x q)) =
          ∑ _p ∈ P, ∑ _q ∈ Q, -(s ^ 2) :=
        Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ by
          obtain ⟨hadj, hmul⟩ := hpq p hp q hq
          simp [SimpleGraph.adjMatrix_apply, hadj, hmul]
      rw [hrw]; simp only [Finset.sum_const, nsmul_eq_mul, hPc, hQc]; ring
    have hsumAC := hcross_neg A C hAc hCc fun a ha c hc ↦
      ⟨hfullC a (Finset.mem_union_left B ha) c hc, by rw [hAC a ha, hCC c hc]; ring⟩
    have hsumCA := hcross_neg C A hCc hAc fun c hc a ha ↦
      ⟨(hfullC a (Finset.mem_union_left B ha) c hc).symm, by rw [hAC a ha, hCC c hc]; ring⟩
    have hsumBC := hcross_neg B C hBc hCc fun b hb c hc ↦
      ⟨hfullC b (Finset.mem_union_right A hb) c hc, by rw [hBC b hb, hCC c hc]; ring⟩
    have hsumCB := hcross_neg C B hCc hBc fun c hc b hb ↦
      ⟨(hfullC b (Finset.mem_union_right A hb) c hc).symm, by rw [hBC b hb, hCC c hc]; ring⟩
    have hdiagS : ∀ S : Finset V, (∀ u ∈ S, x u = s ∨ x u = -s) →
        (∀ u ∈ S, ∀ v ∈ S, x u = x v) →
        (∑ u ∈ S, ∑ v ∈ S, (H.adjMatrix ℝ) u v * (x u * x v)) =
        s ^ 2 * ∑ u ∈ S, ∑ v ∈ S, (H.adjMatrix ℝ) u v := fun S hs heq ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← heq u hu v hv]; rcases hs u hu with h | h <;> rw [h] <;> ring
    simp only [Finset.sum_add_distrib, hzeroAB, hzeroBA, hsumAC, hsumCA, hsumBC, hsumCB,
      hdiagS A (fun a ha ↦ Or.inl (hAC a ha))
        (fun a ha a' ha' ↦ (hAC a ha).trans (hAC a' ha').symm),
      hdiagS B (fun b hb ↦ Or.inl (hBC b hb))
        (fun b hb b' hb' ↦ (hBC b hb).trans (hBC b' hb').symm),
      hdiagS C (fun c hc ↦ Or.inr (hCC c hc))
        (fun c hc c' hc' ↦ (hCC c hc).trans (hCC c' hc').symm)]
    ring
  have hblock_le : ∀ S : Finset V, S.card = k →
      (∑ u ∈ S, ∑ v ∈ S, (H.adjMatrix ℝ) u v) ≤ (k : ℝ) ^ 2 := fun S hSc ↦ by
    calc ∑ u ∈ S, ∑ v ∈ S, (H.adjMatrix ℝ) u v ≤ ∑ _u ∈ S, ∑ _v ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
            simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      _ = (k : ℝ) ^ 2 := by simp [hSc, sq]
  rw [hquad]
  have hsum3 := add_le_add (add_le_add (hblock_le A hAc) (hblock_le B hBc)) (hblock_le C hCc)
  calc s ^ 2 * ((∑ a ∈ A, ∑ a' ∈ A, (H.adjMatrix ℝ) a a') +
          (∑ b ∈ B, ∑ b' ∈ B, (H.adjMatrix ℝ) b b') +
          (∑ c ∈ C, ∑ c' ∈ C, (H.adjMatrix ℝ) c c') - 4 * (k : ℝ) ^ 2)
      ≤ s ^ 2 * (-(k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    _ = -(k : ℝ) / 3 := by rw [hs2]; field_simp [hk_pos.ne']

/-- **Lemma 7.2 (`lemma:smallest_eigenvalue`)**: if `λ > 0` and every eigenvalue of `G.adjMatrix ℝ`
is at least `-λ`, then `gamma2 (G.adjMatrix ℝ) ≤ 2 * λ`. -/
theorem lemma_smallest_eigenvalue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ v : V, -lam ≤ (isHermitian_adjMatrix_real G).eigenvalues v) :
    gamma2 (G.adjMatrix ℝ) ≤ 2 * lam := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := isHermitian_adjMatrix_real G
  have hpsd : (A + lam • (1 : Matrix V V ℝ)).PosSemidef := by
    let U : Matrix V V ℝ := ↑hA.eigenvectorUnitary
    have hUstar : star U = Uᵀ := rfl
    let ev := hA.eigenvalues
    have hspec : A = U * Matrix.diagonal ev * Uᵀ := by
      rw [← hUstar]; simpa [U, ev, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hUUT : U * Uᵀ = 1 := hUstar ▸ hA.eigenvectorUnitary.2.2
    have heq : A + lam • (1 : Matrix V V ℝ) =
        U * Matrix.diagonal (fun v ↦ ev v + lam) * Uᵀ := by
      have hdiag : Matrix.diagonal (fun v ↦ ev v + lam) =
          Matrix.diagonal ev + Matrix.diagonal (fun _ : V ↦ lam) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have hd : Matrix.diagonal (fun _ : V ↦ lam) = lam • (1 : Matrix V V ℝ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, ← hspec, hd,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.add (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)), fun x ↦ ?_⟩
    rw [heq]
    let y : V → ℝ := Uᵀ.mulVec x
    have hvx : U.vecMul x = y := by
      ext v; simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    have hq : star x ⬝ᵥ (U * Matrix.diagonal (fun v ↦ ev v + lam) * Uᵀ) *ᵥ x =
        ∑ v : V, (ev v + lam) * y v ^ 2 := by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        hvx, ← Matrix.mulVec_mulVec]
      simp only [y, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hq]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (by linarith [heig v]) (sq_nonneg _)
  have hγ1 : gamma2 (A + lam • (1 : Matrix V V ℝ)) ≤ lam :=
    gamma2_le_of_posSemidef hpsd hlam.le fun i ↦ by simp [A]
  have hγ2 : gamma2 (lam • (1 : Matrix V V ℝ)) ≤ lam := by
    rw [gamma2_smul, abs_of_pos hlam]
    exact mul_le_of_le_one_right hlam.le gamma2_one_le_one
  have hsub : gamma2 A = gamma2 ((A + lam • (1 : Matrix V V ℝ)) - lam • (1 : Matrix V V ℝ)) :=
    congrArg gamma2 (by simp)
  rw [hsub]
  linarith [gamma2_sub_le (A + lam • (1 : Matrix V V ℝ)) (lam • (1 : Matrix V V ℝ))]

/-- **Claim in Theorem 2.3 (`maxnorm.tex:654-660`)**: if `G` has smallest eigenvalue at least `-λ`,
`(X, Y)` forms a complete bipartite subgraph of `G` with `k ≤ Y.card` where `k = ⌊3 * λ⌋ + 1`, then
`X` contains no two disjoint `k`-element sets `A, B ⊆ X` with no edges between them. -/
theorem claim_no_disjoint_empty_sets [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ}
    (heig : ∀ v : V, -lam ≤ (isHermitian_adjMatrix_real G).eigenvalues v)
    {X Y : Finset V} (hcomp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (hYk : Nat.floor (3 * lam) + 1 ≤ Y.card) :
    ¬ ∃ (A B : Finset V), A ⊆ X ∧ B ⊆ X ∧ Disjoint A B ∧
        A.card = Nat.floor (3 * lam) + 1 ∧ B.card = Nat.floor (3 * lam) + 1 ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  rintro ⟨A, B, hAX, hBX, hdAB, hAc, hBc, hnoAB⟩
  set k : ℕ := Nat.floor (3 * lam) + 1
  have hk_gt : 3 * lam < (k : ℝ) := by
    simp only [k]; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨C, hCY, hCc⟩ := Finset.exists_subset_card_eq hYk
  have hdXY : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY ↦
    G.loopless.irrefl v (hcomp v hvX v hvY)
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun v hvAB hvC ↦
    Finset.disjoint_left.mp hdXY
      ((Finset.mem_union.mp hvAB).elim (fun h ↦ hAX h) (fun h ↦ hBX h)) (hCY hvC)
  let U : Finset V := (A ∪ B) ∪ C
  let H : SimpleGraph U := G.induce (U : Set V)
  let A' : Finset U := Finset.univ.filter fun u : U ↦ u.1 ∈ A
  let B' : Finset U := Finset.univ.filter fun u : U ↦ u.1 ∈ B
  let C' : Finset U := Finset.univ.filter fun u : U ↦ u.1 ∈ C
  have hcard' : ∀ S : Finset V, S ⊆ U → (Finset.univ.filter fun u : U ↦ u.1 ∈ S).card = S.card :=
    fun S hSU ↦ Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hSU hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hAU : A ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hBU : B ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hCU : C ⊆ U := Finset.subset_union_right
  obtain ⟨i, hi⟩ := lemma_forbidden_subgraph H (A := A') (B := B') (C := C') (Nat.succ_pos _)
    ((hcard' A hAU).trans hAc) ((hcard' B hBU).trans hBc) ((hcard' C hCU).trans hCc)
    (Finset.disjoint_left.mpr fun u h1 h2 ↦
      Finset.disjoint_left.mp hdAB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    (Finset.disjoint_left.mpr fun u h12 h3 ↦ Finset.disjoint_left.mp hdABC
      (Finset.mem_union.mpr <| (Finset.mem_union.mp h12).elim
        (fun h ↦ Or.inl (Finset.mem_filter.mp h).2) (fun h ↦ Or.inr (Finset.mem_filter.mp h).2))
      (Finset.mem_filter.mp h3).2)
    (by ext u
        simp only [A', B', C', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        simpa only [U, Finset.mem_union] using u.2)
    (fun a ha b hb ↦ hnoAB a.1 (Finset.mem_filter.mp ha).2 b.1 (Finset.mem_filter.mp hb).2)
    (fun u hu c hc ↦ hcomp u.1 ((Finset.mem_union.mp hu).elim
      (fun h ↦ hAX (Finset.mem_filter.mp h).2) (fun h ↦ hBX (Finset.mem_filter.mp h).2))
      c.1 (hCY (Finset.mem_filter.mp hc).2))
  let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : H.adjMatrix ℝ = (G.adjMatrix ℝ).submatrix emb emb := by
    ext x y; simp [H, emb, SimpleGraph.adjMatrix_apply]
  have hev_eq : (isHermitian_adjMatrix_real H).eigenvalues₀ i =
      ((isHermitian_adjMatrix_real G).submatrix emb).eigenvalues₀ i := by
    have hev_fn : ∀ (M : Matrix U U ℝ) (h₁ h₂ : M.IsHermitian),
        h₁.eigenvalues₀ i = h₂.eigenvalues₀ i := fun _ _ _ ↦ rfl
    cases hsub; exact hev_fn _ _ _
  have hint := (lemma_cauchy (isHermitian_adjMatrix_real G) emb i).1.trans (hev_eq ▸ hi)
  have hlow_all : ∀ j : Fin (Fintype.card V),
      -lam ≤ (isHermitian_adjMatrix_real G).eigenvalues₀ j := fun j ↦ by
    simpa [Matrix.IsHermitian.eigenvalues] using
      heig ((Fintype.equivOfCardEq (by simp)) j)
  have hcontra : -lam ≤ -(k : ℝ) / 3 := (hlow_all _).trans hint
  linarith

/-- Double-counting identity `oneCount (G.adjMatrix ℝ) = 2 * G.edgeFinset.card`. -/
private theorem oneCount_adjMatrix_eq_two_mul_edges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    oneCount (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have h1 : oneCount (G.adjMatrix ℝ) = ∑ v : V, (G.degree v : ℝ) :=
    Finset.sum_congr rfl fun v _ ↦ by
      simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
      rw [← G.card_neighborFinset_eq_degree v]
      congr 2; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [h1]; exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- **Theorem 2.3 (`thm:smallest_eigenval`)**: assuming `HMSTDenseC4Hypothesis` (Lemma 6.3,
`[HMST0]`), for every `λ > 0` there exists `c = c(λ) > 0` such that every finite simple graph `G`
of average degree at least `d` (`0 ≤ d`, `d * |V| ≤ 2 * |E(G)|`) and smallest eigenvalue at least
`-λ` contains a clique of size at least `c * d`. -/
theorem thm_smallest_eigenval (hHMST : HMSTDenseC4Hypothesis) (lam : ℝ) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ),
        0 ≤ d →
        d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
        (∀ v : V, -lam ≤ (isHermitian_adjMatrix_real G).eigenvalues v) →
        ∃ K : Finset V, G.IsClique (K : Set V) ∧ c * d ≤ (K.card : ℝ) := by
  obtain ⟨C₁, hC₁, hzar₁⟩ := thm_zarankiewicz hHMST (2 * lam) (by positivity)
  obtain ⟨C₂, hC₂, hzar₂⟩ := thm_zarankiewicz hHMST (2 * lam + 2) (by positivity)
  let k : ℕ := Nat.floor (3 * lam) + 1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_pos (Nat.floor (3 * lam))
  let c : ℝ := 1 / (2 * C₁ * (k : ℝ) * (C₂ * (k : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {V} _ hV_ne _ G _ d hd0 havg heig ↦ ?_⟩
  classical
  by_cases hd_eq0 : d = 0
  · subst hd_eq0; exact ⟨∅, by simp, by simp⟩
  have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_eq0)
  by_cases hsmall : c * d ≤ 1
  · obtain ⟨v₀⟩ := hV_ne
    exact ⟨{v₀}, by simp, by simpa using hsmall⟩
  push Not at hsmall
  have hd_ge : 2 * C₁ * (k : ℝ) ≤ d := by
    have hden_pos : 0 < 2 * C₁ * (k : ℝ) * (C₂ * (k : ℝ) + 1) := by positivity
    have hmul : 2 * C₁ * (k : ℝ) * (C₂ * (k : ℝ) + 1) < d :=
      (one_lt_div hden_pos).mp (by simpa only [c, one_div_mul_eq_div] using hsmall)
    have h1 : 2 * C₁ * (k : ℝ) ≤ 2 * C₁ * (k : ℝ) * (C₂ * (k : ℝ) + 1) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [show 0 < C₂ * (k : ℝ) by positivity])
    linarith
  let t : ℕ := Nat.floor (d / C₁)
  have ht_ge_k : k ≤ t := Nat.le_floor <| (le_div_iff₀ hC₁).mpr <| by
    have hCk : 0 < C₁ * (k : ℝ) := by positivity
    linarith
  have ht_ge_d : d / (2 * C₁) ≤ (t : ℝ) := by
    have hlt : d / C₁ < (t : ℝ) + 1 := Nat.lt_floor_add_one (d / C₁)
    have h2 : (2 : ℝ) ≤ d / C₁ := (le_div_iff₀ hC₁).mpr (by
      calc 2 * C₁ = 2 * C₁ * 1 := (mul_one _).symm
        _ ≤ 2 * C₁ * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ ≤ d := hd_ge)
    have hhalf : d / (2 * C₁) = (d / C₁) / 2 := by ring
    linarith
  have ht_pos_nat : 0 < t := lt_of_lt_of_le (Nat.succ_pos _) ht_ge_k
  -- Step 1: Apply `thm_zarankiewicz` to `G.adjMatrix ℝ` to find a `K_{t, t}` subgraph `(X, Y)`.
  have hA_bool : IsBooleanMatrix (G.adjMatrix ℝ) := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hA_ones : C₁ * (t : ℝ) * (Fintype.card V : ℝ) ≤ oneCount (G.adjMatrix ℝ) := by
    rw [oneCount_adjMatrix_eq_two_mul_edges]
    have hCt : C₁ * (t : ℝ) ≤ d :=
      mul_comm (t : ℝ) C₁ ▸ (le_div_iff₀ hC₁).mp (Nat.floor_le (by positivity))
    exact (mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg _)).trans havg
  obtain ⟨X, Y, hXc, hYc, hXY1⟩ :=
    hzar₁ (G.adjMatrix ℝ) t hA_bool (lemma_smallest_eigenvalue G hlam heig) hA_ones
  have hcomp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := fun x hx y hy ↦ by
    have h1 := hXY1 x hx y hy
    simp only [SimpleGraph.adjMatrix_apply] at h1
    by_contra hn; simp [hn] at h1
  -- Step 2: Bound the average degree `D ≤ C₂ * k` of `G' = (G.induce X)ᶜ` via `thm_zarankiewicz`
  -- and `claim_no_disjoint_empty_sets`.
  let G' : SimpleGraph X := (G.induce (X : Set V))ᶜ
  have hG'_avg : 2 * (G'.edgeFinset.card : ℝ) ≤ (C₂ * (k : ℝ)) * (Fintype.card X : ℝ) := by
    by_contra hgt; push Not at hgt
    have hG'_bool : IsBooleanMatrix (G'.adjMatrix ℝ) := fun i j ↦ by
      simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    have hG'_eq : G'.adjMatrix ℝ = onesMatrix X X - (1 : Matrix X X ℝ) -
        (G.adjMatrix ℝ).submatrix (fun x : X ↦ x.1) (fun x : X ↦ x.1) := by
      ext x y
      simp only [G', SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, SimpleGraph.induce_adj,
        Matrix.sub_apply, onesMatrix_apply, Matrix.one_apply, Matrix.submatrix_apply,
        Subtype.ext_iff]
      by_cases hxy : x = y
      · simp [hxy]
      · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        by_cases hadj : G.Adj x.1 y.1 <;> simp [hxy, hval, hadj]
    have hγG' : gamma2 (G'.adjMatrix ℝ) ≤ 2 * lam + 2 := by
      rw [hG'_eq]
      have h1 := gamma2_sub_le (onesMatrix X X - (1 : Matrix X X ℝ))
        ((G.adjMatrix ℝ).submatrix (fun x : X ↦ x.1) (fun x : X ↦ x.1))
      have h2 := gamma2_sub_le (onesMatrix X X) (1 : Matrix X X ℝ)
      have h3 := (gamma2_submatrix_le (G.adjMatrix ℝ) (fun x : X ↦ x.1) (fun x : X ↦ x.1)).trans
        (lemma_smallest_eigenvalue G hlam heig)
      linarith [gamma2_onesMatrix_le' (m := X) (n := X), gamma2_one_le_one (n := X)]
    have hG'_ones := oneCount_adjMatrix_eq_two_mul_edges G'
    have : Nonempty X := (Finset.card_pos.mp (hXc ▸ ht_pos_nat)).to_subtype
    obtain ⟨A₀, B₀, hA₀c, hB₀c, hAB1⟩ :=
      hzar₂ (G'.adjMatrix ℝ) k hG'_bool hγG' (by linarith)
    have hG'_adj : ∀ a ∈ A₀, ∀ b ∈ B₀, G'.Adj a b := fun a ha b hb ↦ by
      have h1 := hAB1 a ha b hb
      simp only [SimpleGraph.adjMatrix_apply] at h1
      by_contra hn; simp [hn] at h1
    exact claim_no_disjoint_empty_sets G heig hcomp (hYc ▸ ht_ge_k)
      ⟨A₀.image Subtype.val, B₀.image Subtype.val,
        fun v hv ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; exact a.2,
        fun v hv ↦ by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv; exact b.2,
        Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h2
          exact (hG'_adj a ha b hb).1 (Subtype.ext heq.symm),
        (Finset.card_image_of_injective _ Subtype.val_injective).trans hA₀c,
        (Finset.card_image_of_injective _ Subtype.val_injective).trans hB₀c,
        fun v₁ h1 v₂ h2 ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
          exact (hG'_adj a ha b hb).2⟩
  -- Step 3: Apply Turán's theorem (Theorem 3.1) to `G.induce X`.
  obtain ⟨K₀, hK₀_cliq, hK₀_card⟩ := thm_turan (G.induce (X : Set V)) (by positivity) hG'_avg
  refine ⟨K₀.image Subtype.val, fun u hu v hv huv ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact hK₀_cliq ha hb fun h ↦ huv (congrArg Subtype.val h)
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hXcard : Fintype.card (X : Set V) = t := (Fintype.card_coe X).trans hXc
    rw [hXcard] at hK₀_card
    refine le_trans ?_ hK₀_card
    calc c * d ≤ (d / (2 * C₁)) / (C₂ * (k : ℝ) + 1) := by
          simp only [c, div_div, one_div_mul_eq_div]
          refine div_le_div_of_nonneg_left hd_pos.le (by positivity) ?_
          calc 2 * C₁ * (C₂ * (k : ℝ) + 1)
              = (2 * C₁ * 1) * (C₂ * (k : ℝ) + 1) := by ring
            _ ≤ (2 * C₁ * (k : ℝ)) * (C₂ * (k : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hk1 (by positivity)) (by positivity)
        _ ≤ (t : ℝ) / (C₂ * (k : ℝ) + 1) := div_le_div_of_nonneg_right ht_ge_d (by positivity)

/-- **Joint non-vacuity witness for `thm_chhs_mod` and `thm_four_cycle`**: the non-degenerate
prime-modulus CHHS incidence matrix `chhsModMatrix 3 5` (of size `15 × 25`) satisfies all
hypotheses of `thm_chhs_mod` and `thm_four_cycle`, yielding both
`fourCycleConst * √3 ≤ gamma2 ≤ √3` and a strictly positive matrix degeneracy
`1 ≤ matrixDegeneracy (chhsModMatrix 3 5)`. -/
public theorem nonvacuity_thm_chhs_mod_and_four_cycle :
    IsBooleanMatrix (chhsModMatrix 3 5) ∧
    IsFourCycleFree (chhsModMatrix 3 5) ∧
    fourCycleConst * Real.sqrt 3 ≤ gamma2 (chhsModMatrix 3 5) ∧
    gamma2 (chhsModMatrix 3 5) ≤ Real.sqrt 3 ∧
    1 ≤ matrixDegeneracy (chhsModMatrix 3 5) := by
  have hp : Nat.Prime 5 := by decide
  have hbool : IsBooleanMatrix (chhsModMatrix 3 5) := isBooleanMatrix_chhsModMatrix 3 5
  have hc4 : IsFourCycleFree (chhsModMatrix 3 5) :=
    isFourCycleFree_chhsModMatrix_of_prime hp (by omega)
  have ⟨hlb, hub⟩ := thm_chhs_mod (q := 3) (p := 5) hp (by omega) (by omega)
  have hlb' : fourCycleConst * Real.sqrt 3 ≤ gamma2 (chhsModMatrix 3 5) := by
    norm_num at hlb; exact hlb
  have hub' : gamma2 (chhsModMatrix 3 5) ≤ Real.sqrt 3 := by norm_num at hub; exact hub
  have hdeg : 1 ≤ matrixDegeneracy (chhsModMatrix 3 5) := by
    by_contra h0
    have hd0 : matrixDegeneracy (chhsModMatrix 3 5) = 0 := by omega
    have ⟨_, hγ0⟩ := thm_four_cycle hbool hc4
    rw [hd0] at hγ0
    simp only [CharP.cast_eq_zero, Real.sqrt_zero, mul_zero] at hγ0
    have hpos : 0 < fourCycleConst * Real.sqrt 3 :=
      mul_pos fourCycleConst_pos (Real.sqrt_pos.mpr (by norm_num))
    linarith
  exact ⟨hbool, hc4, hlb', hub', hdeg⟩

end Papers.arxiv_2506_23989

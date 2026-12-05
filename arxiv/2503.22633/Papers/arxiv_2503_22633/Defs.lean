module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Moment Polytopes of 3-Tensors

This module defines 3-tensors over `ℂ`, flattenings, moment maps, spectra, moment polytopes,
Kronecker polytopes, `GL`- and `SL`-actions, semistability, restriction, equivalence, degeneration,
conciseness, minrank, maxrank, border subrank, Kronecker products/powers, asymptotic restriction,
and the specific tensor families (`unitTensor3`, `matmulTensor3`, `matmulTensorSq`,
`polyMulTensor`, `pencilTensor`, `skewTensor3`) studied in `arXiv:2503.22633`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-! ### 3-Tensors and Euclidean Structure -/

/-- The space of `a × b × c` complex 3-tensors `ℂ^a ⊗ ℂ^b ⊗ ℂ^c` in the standard basis. -/
abbrev Tensor3 (a b c : ℕ) := Fin a → Fin b → Fin c → ℂ

/-- Squared Euclidean (Frobenius / Hilbert–Schmidt) norm of a 3-tensor. -/
@[expose] noncomputable def normSq3 {a b c : ℕ} (T : Tensor3 a b c) : ℝ :=
  ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ‖T i j k‖ ^ 2

theorem normSq3_eq {a b c : ℕ} (T : Tensor3 a b c) :
    normSq3 T = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ‖T i j k‖ ^ 2 := by rfl

/-- Standard Hermitian inner product on `Tensor3 a b c`, conjugate-linear in the first argument. -/
@[expose] def innerProd3 {a b c : ℕ} (S T : Tensor3 a b c) : ℂ :=
  ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, star (S i j k) * T i j k

theorem normSq3_nonneg {a b c : ℕ} (T : Tensor3 a b c) : 0 ≤ normSq3 T := by
  unfold normSq3
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq3_eq_zero_iff {a b c : ℕ} {T : Tensor3 a b c} : normSq3 T = 0 ↔ T = 0 := by
  constructor
  · intro h
    unfold normSq3 at h
    ext i j k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg ‖T i j k‖)).mp h
      i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun k _ => sq_nonneg ‖T i j k‖)).mp h1 j (Finset.mem_univ j)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖T i j k‖)).mp h2
      k (Finset.mem_univ k)
    simpa using h3
  · rintro rfl
    simp [normSq3]

theorem normSq3_pos_iff {a b c : ℕ} {T : Tensor3 a b c} : 0 < normSq3 T ↔ T ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, normSq3_eq_zero_iff.mpr rfl] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (normSq3_nonneg T) (Ne.symm (mt normSq3_eq_zero_iff.mp h))

theorem normSq3_smul {a b c : ℕ} (z : ℂ) (T : Tensor3 a b c) :
    normSq3 (z • T) = ‖z‖ ^ 2 * normSq3 T := by
  simp only [normSq3, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem continuous_normSq3 (a b c : ℕ) : Continuous (normSq3 (a := a) (b := b) (c := c)) := by
  unfold normSq3
  fun_prop

/-! ### Flattenings, Moment Map, and Eigenvalue Spectra -/

/-- First flattening `T₁ : ℂ^a → ℂ^b ⊗ ℂ^c` represented as a `(b × c) × a` matrix. -/
@[expose] def flattening1 {a b c : ℕ} (T : Tensor3 a b c) : Matrix (Fin b × Fin c) (Fin a) ℂ :=
  fun jk i => T i jk.1 jk.2

/-- Second flattening `T₂ : ℂ^b → ℂ^a ⊗ ℂ^c` represented as an `(a × c) × b` matrix. -/
@[expose] def flattening2 {a b c : ℕ} (T : Tensor3 a b c) : Matrix (Fin a × Fin c) (Fin b) ℂ :=
  fun ik j => T ik.1 j ik.2

/-- Third flattening `T₃ : ℂ^c → ℂ^a ⊗ ℂ^b` represented as an `(a × b) × c` matrix. -/
@[expose] def flattening3 {a b c : ℕ} (T : Tensor3 a b c) : Matrix (Fin a × Fin b) (Fin c) ℂ :=
  fun ij k => T ij.1 ij.2 k

theorem flattening1_apply {a b c : ℕ} (T : Tensor3 a b c) (jk : Fin b × Fin c) (i : Fin a) :
    flattening1 T jk i = T i jk.1 jk.2 := by rfl

theorem flattening2_apply {a b c : ℕ} (T : Tensor3 a b c) (ik : Fin a × Fin c) (j : Fin b) :
    flattening2 T ik j = T ik.1 j ik.2 := by rfl

theorem flattening3_apply {a b c : ℕ} (T : Tensor3 a b c) (ij : Fin a × Fin b) (k : Fin c) :
    flattening3 T ij k = T ij.1 ij.2 k := by rfl

theorem flattening1_eq {a b c : ℕ} (T : Tensor3 a b c) :
    flattening1 T = fun jk i => T i jk.1 jk.2 := by rfl

theorem flattening2_eq {a b c : ℕ} (T : Tensor3 a b c) :
    flattening2 T = fun ik j => T ik.1 j ik.2 := by rfl

theorem flattening3_eq {a b c : ℕ} (T : Tensor3 a b c) :
    flattening3 T = fun ij k => T ij.1 ij.2 k := by rfl

theorem trace_conjTranspose_mul_flattening1 {a b c : ℕ} (T : Tensor3 a b c) :
    ((flattening1 T)ᴴ * flattening1 T).trace = (normSq3 T : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening1, normSq3, Complex.ofReal_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem trace_conjTranspose_mul_flattening2 {a b c : ℕ} (T : Tensor3 a b c) :
    ((flattening2 T)ᴴ * flattening2 T).trace = (normSq3 T : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening2, normSq3, Complex.ofReal_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem trace_conjTranspose_mul_flattening3 {a b c : ℕ} (T : Tensor3 a b c) :
    ((flattening3 T)ᴴ * flattening3 T).trace = (normSq3 T : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening3, normSq3, Complex.ofReal_sum, Fintype.sum_prod_type]
  calc
    ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, star (T i j k) * T i j k
        = ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b, star (T i j k) * T i j k := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, star (T i j k) * T i j k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ((‖T i j k‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- First marginal of the moment map `μ₁(T) = (T₁^* T₁) / Tr(T₁^* T₁)`. -/
@[expose] noncomputable def momentMarginal1 {a b c : ℕ} (T : Tensor3 a b c) :
    Matrix (Fin a) (Fin a) ℂ :=
  ((normSq3 T)⁻¹ : ℝ) • ((flattening1 T)ᴴ * flattening1 T)

/-- Second marginal of the moment map `μ₂(T) = (T₂^* T₂) / Tr(T₂^* T₂)`. -/
@[expose] noncomputable def momentMarginal2 {a b c : ℕ} (T : Tensor3 a b c) :
    Matrix (Fin b) (Fin b) ℂ :=
  ((normSq3 T)⁻¹ : ℝ) • ((flattening2 T)ᴴ * flattening2 T)

/-- Third marginal of the moment map `μ₃(T) = (T₃^* T₃) / Tr(T₃^* T₃)`. -/
@[expose] noncomputable def momentMarginal3 {a b c : ℕ} (T : Tensor3 a b c) :
    Matrix (Fin c) (Fin c) ℂ :=
  ((normSq3 T)⁻¹ : ℝ) • ((flattening3 T)ᴴ * flattening3 T)

theorem momentMarginal1_eq {a b c : ℕ} (T : Tensor3 a b c) :
    momentMarginal1 T = ((normSq3 T)⁻¹ : ℝ) • ((flattening1 T)ᴴ * flattening1 T) := by rfl

theorem momentMarginal2_eq {a b c : ℕ} (T : Tensor3 a b c) :
    momentMarginal2 T = ((normSq3 T)⁻¹ : ℝ) • ((flattening2 T)ᴴ * flattening2 T) := by rfl

theorem momentMarginal3_eq {a b c : ℕ} (T : Tensor3 a b c) :
    momentMarginal3 T = ((normSq3 T)⁻¹ : ℝ) • ((flattening3 T)ᴴ * flattening3 T) := by rfl

theorem momentMarginal1_posSemidef {a b c : ℕ} (T : Tensor3 a b c) :
    (momentMarginal1 T).PosSemidef := by
  unfold momentMarginal1
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr (normSq3_nonneg T))

theorem momentMarginal2_posSemidef {a b c : ℕ} (T : Tensor3 a b c) :
    (momentMarginal2 T).PosSemidef := by
  unfold momentMarginal2
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr (normSq3_nonneg T))

theorem momentMarginal3_posSemidef {a b c : ℕ} (T : Tensor3 a b c) :
    (momentMarginal3 T).PosSemidef := by
  unfold momentMarginal3
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr (normSq3_nonneg T))

theorem momentMarginal1_isHermitian {a b c : ℕ} (T : Tensor3 a b c) :
    (momentMarginal1 T).IsHermitian :=
  (momentMarginal1_posSemidef T).isHermitian

theorem momentMarginal2_isHermitian {a b c : ℕ} (T : Tensor3 a b c) :
    (momentMarginal2 T).IsHermitian :=
  (momentMarginal2_posSemidef T).isHermitian

theorem momentMarginal3_isHermitian {a b c : ℕ} (T : Tensor3 a b c) :
    (momentMarginal3 T).IsHermitian :=
  (momentMarginal3_posSemidef T).isHermitian

theorem momentMarginal1_smul {a b c : ℕ} {z : ℂ} (hz : z ≠ 0) (T : Tensor3 a b c) :
    momentMarginal1 (z • T) = momentMarginal1 T := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  ext i i'
  simp only [momentMarginal1, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening1, Pi.smul_apply, smul_eq_mul, Complex.real_smul, normSq3_smul, mul_inv]
  have hprod : ∀ x : Fin b × Fin c,
      star (z * T i x.1 x.2) * (z * T i' x.1 x.2) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (T i x.1 x.2) * T i' x.1 x.2) := by
    intro x
    rw [star_mul, Complex.star_def]
    calc
      (starRingEnd ℂ) (T i x.1 x.2) * (starRingEnd ℂ) z * (z * T i' x.1 x.2)
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) (T i x.1 x.2) * T i' x.1 x.2) := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (T i x.1 x.2) * T i' x.1 x.2) := by
          rw [Complex.conj_mul', Complex.ofReal_pow, Complex.star_def]
  simp_rw [hprod, ← Finset.mul_sum]
  push_cast
  have hz2c : ((‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hz2
  field_simp [hz2c]

theorem momentMarginal2_smul {a b c : ℕ} {z : ℂ} (hz : z ≠ 0) (T : Tensor3 a b c) :
    momentMarginal2 (z • T) = momentMarginal2 T := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  ext j j'
  simp only [momentMarginal2, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening2, Pi.smul_apply, smul_eq_mul, Complex.real_smul, normSq3_smul, mul_inv]
  have hprod : ∀ x : Fin a × Fin c,
      star (z * T x.1 j x.2) * (z * T x.1 j' x.2) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (T x.1 j x.2) * T x.1 j' x.2) := by
    intro x
    rw [star_mul, Complex.star_def]
    calc
      (starRingEnd ℂ) (T x.1 j x.2) * (starRingEnd ℂ) z * (z * T x.1 j' x.2)
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) (T x.1 j x.2) * T x.1 j' x.2) := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (T x.1 j x.2) * T x.1 j' x.2) := by
          rw [Complex.conj_mul', Complex.ofReal_pow, Complex.star_def]
  simp_rw [hprod, ← Finset.mul_sum]
  push_cast
  have hz2c : ((‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hz2
  field_simp [hz2c]

theorem momentMarginal3_smul {a b c : ℕ} {z : ℂ} (hz : z ≠ 0) (T : Tensor3 a b c) :
    momentMarginal3 (z • T) = momentMarginal3 T := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  ext k k'
  simp only [momentMarginal3, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening3, Pi.smul_apply, smul_eq_mul, Complex.real_smul, normSq3_smul, mul_inv]
  have hprod : ∀ x : Fin a × Fin b,
      star (z * T x.1 x.2 k) * (z * T x.1 x.2 k') =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (T x.1 x.2 k) * T x.1 x.2 k') := by
    intro x
    rw [star_mul, Complex.star_def]
    calc
      (starRingEnd ℂ) (T x.1 x.2 k) * (starRingEnd ℂ) z * (z * T x.1 x.2 k')
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) (T x.1 x.2 k) * T x.1 x.2 k') := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (T x.1 x.2 k) * T x.1 x.2 k') := by
          rw [Complex.conj_mul', Complex.ofReal_pow, Complex.star_def]
  simp_rw [hprod, ← Finset.mul_sum]
  push_cast
  have hz2c : ((‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hz2
  field_simp [hz2c]

/-- Non-increasingly ordered real eigenvalues of a Hermitian `n × n` complex matrix. -/
@[expose] noncomputable def specHerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    Fin n → ℝ :=
  fun i => hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

theorem specHerm_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (i : Fin n) :
    specHerm hM i = hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

theorem specHerm_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    specHerm hM = fun i => hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

theorem specHerm_antitone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    Antitone (specHerm hM) := by
  intro i j hij
  exact hM.eigenvalues₀_antitone (show Fin.cast (Fintype.card_fin n).symm i ≤
    Fin.cast (Fintype.card_fin n).symm j from hij)

theorem specHerm_congr {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (h : M = N) :
    specHerm hM = specHerm hN := by
  subst h
  rfl

/-- The triple of non-increasingly ordered marginal spectra `spec(μ(T))`. -/
@[expose] noncomputable def specMoment3 {a b c : ℕ} (T : Tensor3 a b c) :
    (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ) :=
  (specHerm (momentMarginal1_isHermitian T),
   specHerm (momentMarginal2_isHermitian T),
   specHerm (momentMarginal3_isHermitian T))

theorem specMoment3_eq {a b c : ℕ} (T : Tensor3 a b c) :
    specMoment3 T =
      (specHerm (momentMarginal1_isHermitian T),
       specHerm (momentMarginal2_isHermitian T),
       specHerm (momentMarginal3_isHermitian T)) := by rfl

theorem specMoment3_smul {a b c : ℕ} {z : ℂ} (hz : z ≠ 0) (T : Tensor3 a b c) :
    specMoment3 (z • T) = specMoment3 T := by
  unfold specMoment3
  refine Prod.ext
    (specHerm_congr (momentMarginal1_isHermitian (z • T)) (momentMarginal1_isHermitian T)
      (momentMarginal1_smul hz T))
    (Prod.ext
      (specHerm_congr (momentMarginal2_isHermitian (z • T)) (momentMarginal2_isHermitian T)
        (momentMarginal2_smul hz T))
      (specHerm_congr (momentMarginal3_isHermitian (z • T)) (momentMarginal3_isHermitian T)
        (momentMarginal3_smul hz T)))

theorem continuousAt_specMoment3 {a b c : ℕ} {T : Tensor3 a b c} (hT : T ≠ 0) :
    ContinuousAt (specMoment3 (a := a) (b := b) (c := c)) T := by
  have hnorm_pos : normSq3 T ≠ 0 := ne_of_gt (normSq3_pos_iff.mpr hT)
  have h_inv : ContinuousAt (fun S : Tensor3 a b c => (normSq3 S)⁻¹) T :=
    (continuous_normSq3 a b c).continuousAt.inv₀ hnorm_pos
  have h_entry : ∀ (i : Fin a) (j : Fin b) (k : Fin c),
      Continuous (fun S : Tensor3 a b c => S i j k) := fun i j k =>
    (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))
  have h_spec_of_mat : ∀ {n : ℕ} (M : Tensor3 a b c → Matrix (Fin n) (Fin n) ℂ)
      (hM : ∀ S, (M S).IsHermitian),
      (∀ p q : Fin n, ContinuousAt (fun S => M S p q) T) →
      ContinuousAt (fun S => specHerm (hM S)) T := by
    intro n M hM hcont_entry
    rw [continuousAt_pi]
    intro i
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hn : n = 0
    · exact absurd i.isLt (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hδ_pos : 0 < ε / (2 * n) := div_pos hε (by positivity)
    have hopen : ∀ᶠ S in 𝓝 T, ∀ p q : Fin n, ‖M S p q - M T p q‖ < ε / (2 * n) := by
      rw [Filter.eventually_all]
      intro p
      rw [Filter.eventually_all]
      intro q
      have h := (Metric.continuousAt_iff.mp (hcont_entry p q)) (ε / (2 * n)) hδ_pos
      rcases h with ⟨δ, hδ, hball⟩
      exact Filter.mem_of_superset (Metric.ball_mem_nhds T hδ) fun S hS => by
        simpa [dist_eq_norm] using hball hS
    rcases Metric.eventually_nhds_iff.mp hopen with ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, fun S hS => ?_⟩
    have hspec_le := (hM S).abs_eigenvalues₀_sub_le_of_entry_le (hM T)
      (ε := ε / (2 * n)) (fun p q => le_of_lt (hbound hS p q))
      (Fin.cast (Fintype.card_fin n).symm i)
    rw [Real.dist_eq]
    calc
      |specHerm (hM S) i - specHerm (hM T) i|
          ≤ (Fintype.card (Fin n) : ℝ) * (ε / (2 * n)) := hspec_le
      _ = ε / 2 := by
          rw [Fintype.card_fin]
          field_simp [ne_of_gt hn_pos]
      _ < ε := half_lt_self hε
  have h_m1 : ∀ i i' : Fin a, ContinuousAt (fun S => momentMarginal1 S i i') T := fun i i' => by
    have hsum : ContinuousAt (fun S : Tensor3 a b c =>
        ((flattening1 S)ᴴ * flattening1 S) i i') T := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flattening1]
      fun_prop
    have h1 : ContinuousAt (fun S : Tensor3 a b c => ((normSq3 S)⁻¹ : ℝ)) T := h_inv
    simp only [momentMarginal1, Matrix.smul_apply]
    exact h1.smul hsum
  have h_m2 : ∀ j j' : Fin b, ContinuousAt (fun S => momentMarginal2 S j j') T := fun j j' => by
    have hsum : ContinuousAt (fun S : Tensor3 a b c =>
        ((flattening2 S)ᴴ * flattening2 S) j j') T := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flattening2]
      fun_prop
    have h1 : ContinuousAt (fun S : Tensor3 a b c => ((normSq3 S)⁻¹ : ℝ)) T := h_inv
    simp only [momentMarginal2, Matrix.smul_apply]
    exact h1.smul hsum
  have h_m3 : ∀ k k' : Fin c, ContinuousAt (fun S => momentMarginal3 S k k') T := fun k k' => by
    have hsum : ContinuousAt (fun S : Tensor3 a b c =>
        ((flattening3 S)ᴴ * flattening3 S) k k') T := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flattening3]
      fun_prop
    have h1 : ContinuousAt (fun S : Tensor3 a b c => ((normSq3 S)⁻¹ : ℝ)) T := h_inv
    simp only [momentMarginal3, Matrix.smul_apply]
    exact h1.smul hsum
  exact (h_spec_of_mat _ _ h_m1).prodMk
    ((h_spec_of_mat _ _ h_m2).prodMk (h_spec_of_mat _ _ h_m3))

/-! ### Linear Actions, GL/SL Orbits, Restriction, Degeneration, and Moment Polytopes -/

/-- Multilinear action `(A ⊗ B ⊗ C) · T` of matrices on a 3-tensor. -/
@[expose] def map3 {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) : Tensor3 a' b' c' :=
  fun i' j' k' => ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
    A i' i * B j' j * C k' k * T i j k

theorem map3_apply {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) (i' j' k') :
    map3 A B C T i' j' k' =
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, A i' i * B j' j * C k' k * T i j k := by rfl

theorem map3_one {a b c : ℕ} (T : Tensor3 a b c) :
    map3 (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ)
      (1 : Matrix (Fin c) (Fin c) ℂ) T = T := by
  ext i j k
  simp [map3, Matrix.one_apply]

theorem map3_comp {a b c a' b' c' a'' b'' c'' : ℕ}
    (A₂ : Matrix (Fin a'') (Fin a') ℂ) (B₂ : Matrix (Fin b'') (Fin b') ℂ)
    (C₂ : Matrix (Fin c'') (Fin c') ℂ)
    (A₁ : Matrix (Fin a') (Fin a) ℂ) (B₁ : Matrix (Fin b') (Fin b) ℂ)
    (C₁ : Matrix (Fin c') (Fin c) ℂ) (T : Tensor3 a b c) :
    map3 A₂ B₂ C₂ (map3 A₁ B₁ C₁ T) = map3 (A₂ * A₁) (B₂ * B₁) (C₂ * C₁) T := by
  ext i'' j'' k''
  simp only [map3, Matrix.mul_apply]
  have hL :
      ∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
        A₂ i'' i' * B₂ j'' j' * C₂ k'' k' *
          ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, A₁ i' i * B₁ j' j * C₁ k' k * T i j k
      = ∑ p : (Fin a' × Fin b' × Fin c'), ∑ q : (Fin a × Fin b × Fin c),
          (A₂ i'' p.1 * A₁ p.1 q.1) * (B₂ j'' p.2.1 * B₁ p.2.1 q.2.1) *
            (C₂ k'' p.2.2 * C₁ p.2.2 q.2.2) * T q.1 q.2.1 q.2.2 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun k' _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR :
      ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
        (∑ i' : Fin a', A₂ i'' i' * A₁ i' i) *
          (∑ j' : Fin b', B₂ j'' j' * B₁ j' j) *
          (∑ k' : Fin c', C₂ k'' k' * C₁ k' k) * T i j k
      = ∑ q : (Fin a × Fin b × Fin c), ∑ p : (Fin a' × Fin b' × Fin c'),
          (A₂ i'' p.1 * A₁ p.1 q.1) * (B₂ j'' p.2.1 * B₁ p.2.1 q.2.1) *
            (C₂ k'' p.2.2 * C₁ p.2.2 q.2.2) * T q.1 q.2.1 q.2.2 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hL, hR, Finset.sum_comm]

theorem map3_add {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (S T : Tensor3 a b c) :
    map3 A B C (S + T) = map3 A B C S + map3 A B C T := by
  ext i j k
  simp [map3, mul_add, Finset.sum_add_distrib]

theorem map3_smul {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (z : ℂ) (T : Tensor3 a b c) :
    map3 A B C (z • T) = z • map3 A B C T := by
  ext i j k
  simp only [map3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun k₁ _ => by ring

theorem map3_zero {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) :
    map3 A B C (0 : Tensor3 a b c) = 0 := by
  ext i j k
  simp [map3]

theorem continuous_map3_tensor {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) :
    Continuous (map3 A B C) := by
  unfold map3
  fun_prop

theorem continuous_map3_all (a b c a' b' c' : ℕ) :
    Continuous (fun x : (Matrix (Fin a') (Fin a) ℂ × Matrix (Fin b') (Fin b) ℂ ×
        Matrix (Fin c') (Fin c) ℂ) × Tensor3 a b c =>
      map3 x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  unfold map3
  fun_prop

theorem continuous_map3_left {a b c a' b' c' : ℕ} (T : Tensor3 a b c) :
    Continuous (fun x : Matrix (Fin a') (Fin a) ℂ × Matrix (Fin b') (Fin b) ℂ ×
        Matrix (Fin c') (Fin c) ℂ => map3 x.1 x.2.1 x.2.2 T) := by
  unfold map3
  fun_prop

/-- The product general linear group `GL_a(ℂ) × GL_b(ℂ) × GL_c(ℂ)`. -/
abbrev GL3 (a b c : ℕ) :=
  Matrix.GeneralLinearGroup (Fin a) ℂ ×
  Matrix.GeneralLinearGroup (Fin b) ℂ ×
  Matrix.GeneralLinearGroup (Fin c) ℂ

/-- The product special linear group `SL_a(ℂ) × SL_b(ℂ) × SL_c(ℂ)`. -/
abbrev SL3 (a b c : ℕ) :=
  Matrix.SpecialLinearGroup (Fin a) ℂ ×
  Matrix.SpecialLinearGroup (Fin b) ℂ ×
  Matrix.SpecialLinearGroup (Fin c) ℂ

/-- Action of `GL_a × GL_b × GL_c` on `Tensor3 a b c`. -/
@[expose] def glAction3 {a b c : ℕ} (g : GL3 a b c) (T : Tensor3 a b c) : Tensor3 a b c :=
  map3 g.1.1 g.2.1.1 g.2.2.1 T

/-- Action of `SL_a × SL_b × SL_c` on `Tensor3 a b c`. -/
@[expose] def slAction3 {a b c : ℕ} (g : SL3 a b c) (T : Tensor3 a b c) : Tensor3 a b c :=
  map3 g.1.1 g.2.1.1 g.2.2.1 T

/-- The `GL`-orbit `GL · T`. -/
@[expose] def glOrbit3 {a b c : ℕ} (T : Tensor3 a b c) : Set (Tensor3 a b c) :=
  Set.range fun g : GL3 a b c => glAction3 g T

/-- The `SL`-orbit `SL · T`. -/
@[expose] def slOrbit3 {a b c : ℕ} (T : Tensor3 a b c) : Set (Tensor3 a b c) :=
  Set.range fun g : SL3 a b c => slAction3 g T

/-- A tensor `T` is `SL`-unstable if `0 ∈ closure (SL · T)`. -/
@[expose] def IsSLUnstable3 {a b c : ℕ} (T : Tensor3 a b c) : Prop :=
  (0 : Tensor3 a b c) ∈ closure (slOrbit3 T)

/-- A tensor `T` is `SL`-semistable if `0 ∉ closure (SL · T)`. -/
@[expose] def IsSLSemistable3 {a b c : ℕ} (T : Tensor3 a b c) : Prop :=
  (0 : Tensor3 a b c) ∉ closure (slOrbit3 T)

/-- A tensor `T` is `SL`-polystable if `SL · T` is closed. -/
@[expose] def IsSLPolystable3 {a b c : ℕ} (T : Tensor3 a b c) : Prop :=
  IsClosed (slOrbit3 T)

theorem isSLSemistable3_iff {a b c : ℕ} (T : Tensor3 a b c) :
    IsSLSemistable3 T ↔ (0 : Tensor3 a b c) ∉ closure (slOrbit3 T) := by rfl

theorem isSLPolystable3_iff {a b c : ℕ} (T : Tensor3 a b c) :
    IsSLPolystable3 T ↔ IsClosed (slOrbit3 T) := by rfl

/-- The moment polytope `Δ(W) = { spec(μ(S)) | S ∈ W \ {0} }` of a set `W` of 3-tensors. -/
@[expose] noncomputable def momentPolytopeOfSet3 {a b c : ℕ} (W : Set (Tensor3 a b c)) :
    Set ((Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :=
  {p | ∃ S ∈ W, S ≠ 0 ∧ specMoment3 S = p}

/-- The moment polytope `Δ(T) = Δ(closure (GL · T))` of a 3-tensor `T`. -/
@[expose] noncomputable def momentPolytope3 {a b c : ℕ} (T : Tensor3 a b c) :
    Set ((Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :=
  momentPolytopeOfSet3 (closure (glOrbit3 T))

/-- The Kronecker polytope `Δ(ℂ^a ⊗ ℂ^b ⊗ ℂ^c)`. -/
@[expose] noncomputable def kroneckerPolytope3 (a b c : ℕ) :
    Set ((Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :=
  momentPolytopeOfSet3 Set.univ

theorem momentPolytope3_eq {a b c : ℕ} (T : Tensor3 a b c) :
    momentPolytope3 T = momentPolytopeOfSet3 (closure (glOrbit3 T)) := by rfl

theorem kroneckerPolytope3_eq (a b c : ℕ) :
    kroneckerPolytope3 a b c = momentPolytopeOfSet3 Set.univ := by rfl

/-- `T` restricts to `S` (`S ≤ T`) if `S = (A ⊗ B ⊗ C) · T` for some linear maps `A, B, C`. -/
@[expose] def RestrictsTo3 {a b c a' b' c' : ℕ} (T : Tensor3 a b c) (S : Tensor3 a' b' c') :
    Prop :=
  ∃ (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ), map3 A B C T = S

/-- `T` and `S` are equivalent (`T ~ S`) if each restricts to the other. -/
@[expose] def Equiv3 {a b c a' b' c' : ℕ} (T : Tensor3 a b c) (S : Tensor3 a' b' c') : Prop :=
  RestrictsTo3 T S ∧ RestrictsTo3 S T

/-- `T` degenerates to `S` (`S ◁eq T`) if `S` lies in the closure of restrictions of `T`. -/
@[expose] def DegeneratesTo3 {a b c a' b' c' : ℕ} (T : Tensor3 a b c) (S : Tensor3 a' b' c') :
    Prop :=
  S ∈ closure {R : Tensor3 a' b' c' | RestrictsTo3 T R}

/-- `T` is concise if all three flattenings have full rank `a, b, c`. -/
@[expose] def IsConcise3 {a b c : ℕ} (T : Tensor3 a b c) : Prop :=
  (flattening1 T).rank = a ∧ (flattening2 T).rank = b ∧ (flattening3 T).rank = c

/-! ### Padding, Uniform Vectors, and Specific Tensor Families -/

/-- The uniform probability vector `u_m = (1/m, ..., 1/m) ∈ ℝ^m`. -/
@[expose] noncomputable def uniformVec (m : ℕ) : Fin m → ℝ :=
  fun _ => (m : ℝ)⁻¹

theorem uniformVec_apply (m : ℕ) (i : Fin m) : uniformVec m i = (m : ℝ)⁻¹ := by rfl

theorem uniformVec_eq (m : ℕ) : uniformVec m = fun _ => (m : ℝ)⁻¹ := by rfl

/-- Zero-padding (or truncation) of a real vector `v ∈ ℝ^m` to `ℝ^n`. -/
@[expose] def padVec {m : ℕ} (n : ℕ) (v : Fin m → ℝ) : Fin n → ℝ :=
  fun i => if hi : (i : ℕ) < m then v ⟨i, hi⟩ else 0

theorem padVec_apply {m : ℕ} (n : ℕ) (v : Fin m → ℝ) (i : Fin n) :
    padVec n v i = if hi : (i : ℕ) < m then v ⟨i, hi⟩ else 0 := by rfl

/-- Zero-padding of a point `p ∈ ℝ^a × ℝ^b × ℝ^c` to `ℝ^{a'} × ℝ^{b'} × ℝ^{c'}`. -/
@[expose] def padPoint3 {a b c : ℕ} (a' b' c' : ℕ)
    (p : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :
    (Fin a' → ℝ) × (Fin b' → ℝ) × (Fin c' → ℝ) :=
  (padVec a' p.1, padVec b' p.2.1, padVec c' p.2.2)

theorem padPoint3_eq {a b c : ℕ} (a' b' c' : ℕ)
    (p : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) :
    padPoint3 a' b' c' p = (padVec a' p.1, padVec b' p.2.1, padVec c' p.2.2) := by rfl

/-- Zero-padding `T ⊕ 0` of a 3-tensor from `a × b × c` to `a' × b' × c'`. -/
@[expose] def padTensor3 {a b c : ℕ} (a' b' c' : ℕ) (T : Tensor3 a b c) : Tensor3 a' b' c' :=
  fun i j k =>
    if h : (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then
      T ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩
    else 0

theorem padTensor3_apply {a b c : ℕ} (a' b' c' : ℕ) (T : Tensor3 a b c)
    (i : Fin a') (j : Fin b') (k : Fin c') :
    padTensor3 a' b' c' T i j k =
      if h : (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then
        T ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩
      else 0 := by rfl

/-- The unit (diagonal) tensor `U_r = ∑_{i=1}^r e_i ⊗ e_i ⊗ e_i ∈ ℂ^r ⊗ ℂ^r ⊗ ℂ^r`. -/
@[expose] def unitTensor3 (r : ℕ) : Tensor3 r r r :=
  fun i j k => if i = j ∧ j = k then 1 else 0

theorem unitTensor3_apply (r : ℕ) (i j k : Fin r) :
    unitTensor3 r i j k = if i = j ∧ j = k then 1 else 0 := by rfl

/-- The rectangular matrix multiplication tensor
`M_{n₁, n₂, n₃} ∈ ℂ^{n₁ n₂} ⊗ ℂ^{n₂ n₃} ⊗ ℂ^{n₃ n₁}`. -/
@[expose] def matmulTensor3 (n₁ n₂ n₃ : ℕ) : Tensor3 (n₁ * n₂) (n₂ * n₃) (n₃ * n₁) :=
  fun ij jk ki =>
    let p := finProdFinEquiv.symm ij
    let q := finProdFinEquiv.symm jk
    let r := finProdFinEquiv.symm ki
    if p.2 = q.1 ∧ q.2 = r.1 ∧ r.2 = p.1 then 1 else 0

theorem matmulTensor3_apply (n₁ n₂ n₃ : ℕ)
    (ij : Fin (n₁ * n₂)) (jk : Fin (n₂ * n₃)) (ki : Fin (n₃ * n₁)) :
    matmulTensor3 n₁ n₂ n₃ ij jk ki =
      if (finProdFinEquiv.symm ij).2 = (finProdFinEquiv.symm jk).1 ∧
         (finProdFinEquiv.symm jk).2 = (finProdFinEquiv.symm ki).1 ∧
         (finProdFinEquiv.symm ki).2 = (finProdFinEquiv.symm ij).1
      then 1 else 0 := by rfl

/-- The square matrix multiplication tensor `M_n = M_{n,n,n} ∈ ℂ^{n²} ⊗ ℂ^{n²} ⊗ ℂ^{n²}`. -/
@[expose] def matmulTensorSq (n : ℕ) : Tensor3 (n * n) (n * n) (n * n) :=
  matmulTensor3 n n n

theorem matmulTensorSq_eq (n : ℕ) : matmulTensorSq n = matmulTensor3 n n n := by rfl

/-- The polynomial multiplication tensor
`P_{a,b} = ∑_{i ∈ [a]} ∑_{j ∈ [b]} e_i ⊗ e_j ⊗ e_{i+j-1} ∈ ℂ^a ⊗ ℂ^b ⊗ ℂ^{a+b-1}`. -/
@[expose] def polyMulTensor (a b : ℕ) : Tensor3 a b (a + b - 1) :=
  fun i j k => if (i : ℕ) + (j : ℕ) = (k : ℕ) then 1 else 0

theorem polyMulTensor_apply (a b : ℕ) (i : Fin a) (j : Fin b) (k : Fin (a + b - 1)) :
    polyMulTensor a b i j k = if (i : ℕ) + (j : ℕ) = (k : ℕ) then 1 else 0 := by rfl

/-- The matrix pencil tensor `P_c = P_{2, c-1} ∈ ℂ^2 ⊗ ℂ^{c-1} ⊗ ℂ^c` (for `c ≥ 1`). -/
@[expose] def pencilTensor (c : ℕ) : Tensor3 2 (c - 1) c :=
  fun i j k => if (i : ℕ) + (j : ℕ) = (k : ℕ) then 1 else 0

theorem pencilTensor_apply (c : ℕ) (i : Fin 2) (j : Fin (c - 1)) (k : Fin c) :
    pencilTensor c i j k = if (i : ℕ) + (j : ℕ) = (k : ℕ) then 1 else 0 := by rfl

/-- The skew-symmetric 3-tensor `e₁ ∧ e₂ ∧ e₃ ∈ ℂ^3 ⊗ ℂ^3 ⊗ ℂ^3`. -/
@[expose] def skewTensor3 : Tensor3 3 3 3 :=
  fun i j k =>
    if (i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 2 ∧ k.1 = 0) ∨
       (i.1 = 2 ∧ j.1 = 0 ∧ k.1 = 1) then 1
    else if (i.1 = 0 ∧ j.1 = 2 ∧ k.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0 ∧ k.1 = 2) ∨
            (i.1 = 2 ∧ j.1 = 1 ∧ k.1 = 0) then -1
    else 0

theorem skewTensor3_apply (i j k : Fin 3) :
    skewTensor3 i j k =
      if (i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 2 ∧ k.1 = 0) ∨
         (i.1 = 2 ∧ j.1 = 0 ∧ k.1 = 1) then 1
      else if (i.1 = 0 ∧ j.1 = 2 ∧ k.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0 ∧ k.1 = 2) ∨
              (i.1 = 2 ∧ j.1 = 1 ∧ k.1 = 0) then -1
      else 0 := by rfl

/-! ### Slices, Minrank, Maxrank, Border Subrank, and Asymptotic Restriction -/

/-- First-mode linear combination of slices `(β ⊗ I_b ⊗ I_c) T ∈ Mat_{b × c}(ℂ)`. -/
@[expose] def sliceComb1 {a b c : ℕ} (T : Tensor3 a b c) (β : Fin a → ℂ) :
    Matrix (Fin b) (Fin c) ℂ :=
  fun j k => ∑ i : Fin a, β i * T i j k

theorem sliceComb1_apply {a b c : ℕ} (T : Tensor3 a b c) (β : Fin a → ℂ)
    (j : Fin b) (k : Fin c) :
    sliceComb1 T β j k = ∑ i : Fin a, β i * T i j k := by rfl

theorem sliceComb1_eq {a b c : ℕ} (T : Tensor3 a b c) (β : Fin a → ℂ) :
    sliceComb1 T β = fun j k => ∑ i : Fin a, β i * T i j k := by rfl

/-- The minrank of a 3-tensor: smallest nonzero matrix rank of a slice combination
`(β ⊗ I_b ⊗ I_c) T`. -/
@[expose] noncomputable def minrank3 {a b c : ℕ} (T : Tensor3 a b c) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 T β).rank = r}

theorem minrank3_eq {a b c : ℕ} (T : Tensor3 a b c) :
    minrank3 T = sInf {r : ℕ | 0 < r ∧ ∃ β : Fin a → ℂ, (sliceComb1 T β).rank = r} := by rfl

/-- The maxrank of a 3-tensor: largest matrix rank of a slice combination `(β ⊗ I_b ⊗ I_c) T`. -/
@[expose] noncomputable def maxrank3 {a b c : ℕ} (T : Tensor3 a b c) : ℕ :=
  sSup {r : ℕ | ∃ β : Fin a → ℂ, (sliceComb1 T β).rank = r}

/-- Border subrank `Q_underline(T)`: largest `r` such that `T` degenerates to `U_r`. -/
@[expose] noncomputable def borderSubrank {a b c : ℕ} (T : Tensor3 a b c) : ℕ :=
  sSup {r : ℕ | DegeneratesTo3 T (unitTensor3 r)}

theorem borderSubrank_eq {a b c : ℕ} (T : Tensor3 a b c) :
    borderSubrank T = sSup {r : ℕ | DegeneratesTo3 T (unitTensor3 r)} := by rfl

/-- Kronecker product `S ⊠ T` of two 3-tensors. -/
@[expose] def kronProd3 {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (S : Tensor3 a₁ b₁ c₁) (T : Tensor3 a₂ b₂ c₂) :
    Tensor3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) :=
  fun i j k =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    let pk := finProdFinEquiv.symm k
    S pi.1 pj.1 pk.1 * T pi.2 pj.2 pk.2

theorem kronProd3_apply {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (S : Tensor3 a₁ b₁ c₁) (T : Tensor3 a₂ b₂ c₂)
    (i : Fin (a₁ * a₂)) (j : Fin (b₁ * b₂)) (k : Fin (c₁ * c₂)) :
    kronProd3 S T i j k =
      S (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
        T (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
          (finProdFinEquiv.symm k).2 := by rfl

/-- Kronecker power `T^{⊠ k}` of a 3-tensor. -/
@[expose] def kronPow3 {a b c : ℕ} (T : Tensor3 a b c) :
    (k : ℕ) → Tensor3 (a ^ k) (b ^ k) (c ^ k)
  | 0 => fun _ _ _ => 1
  | k + 1 => kronProd3 (kronPow3 T k) T

/-- Asymptotic restriction `S ≲ T`: `∃ f(n) = o(n)` with
`S^{⊠ n} ≤ T^{⊠ (n + f(n))}` for all `n`. -/
@[expose] def AsympLe3 {a b c a' b' c' : ℕ} (S : Tensor3 a b c) (T : Tensor3 a' b' c') : Prop :=
  ∃ f : ℕ → ℕ,
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ n : ℕ, RestrictsTo3 (kronPow3 T (n + f n)) (kronPow3 S n)

/-! ### Basic Unitary, Orbit, Restriction, and Compactness API -/

theorem glAction3_apply {a b c : ℕ} (g : GL3 a b c) (T : Tensor3 a b c) :
    glAction3 g T = map3 g.1.1 g.2.1.1 g.2.2.1 T := by rfl

theorem slAction3_apply {a b c : ℕ} (g : SL3 a b c) (T : Tensor3 a b c) :
    slAction3 g T = map3 g.1.1 g.2.1.1 g.2.2.1 T := by rfl

theorem glAction3_mul {a b c : ℕ} (g₁ g₂ : GL3 a b c) (T : Tensor3 a b c) :
    glAction3 (g₁ * g₂) T = glAction3 g₁ (glAction3 g₂ T) := by
  simp [glAction3, map3_comp]

theorem glAction3_one {a b c : ℕ} (T : Tensor3 a b c) :
    glAction3 (1 : GL3 a b c) T = T := by
  simp [glAction3, map3_one]

theorem slAction3_mul {a b c : ℕ} (g₁ g₂ : SL3 a b c) (T : Tensor3 a b c) :
    slAction3 (g₁ * g₂) T = slAction3 g₁ (slAction3 g₂ T) := by
  simp [slAction3, map3_comp]

theorem slAction3_one {a b c : ℕ} (T : Tensor3 a b c) :
    slAction3 (1 : SL3 a b c) T = T := by
  simp [slAction3, map3_one]

theorem self_mem_glOrbit3 {a b c : ℕ} (T : Tensor3 a b c) : T ∈ glOrbit3 T :=
  ⟨1, glAction3_one T⟩

theorem self_mem_slOrbit3 {a b c : ℕ} (T : Tensor3 a b c) : T ∈ slOrbit3 T :=
  ⟨1, slAction3_one T⟩

theorem RestrictsTo3.refl {a b c : ℕ} (T : Tensor3 a b c) : RestrictsTo3 T T :=
  ⟨1, 1, 1, map3_one T⟩

theorem RestrictsTo3.trans {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℕ}
    {T₁ : Tensor3 a₁ b₁ c₁} {T₂ : Tensor3 a₂ b₂ c₂} {T₃ : Tensor3 a₃ b₃ c₃}
    (h₁₂ : RestrictsTo3 T₁ T₂) (h₂₃ : RestrictsTo3 T₂ T₃) : RestrictsTo3 T₁ T₃ := by
  rcases h₁₂ with ⟨A₁, B₁, C₁, rfl⟩
  rcases h₂₃ with ⟨A₂, B₂, C₂, rfl⟩
  exact ⟨A₂ * A₁, B₂ * B₁, C₂ * C₁, (map3_comp A₂ B₂ C₂ A₁ B₁ C₁ T₁).symm⟩

theorem DegeneratesTo3.of_restrictsTo3 {a b c a' b' c' : ℕ}
    {T : Tensor3 a b c} {S : Tensor3 a' b' c'} (h : RestrictsTo3 T S) :
    DegeneratesTo3 T S :=
  subset_closure h

theorem DegeneratesTo3.refl {a b c : ℕ} (T : Tensor3 a b c) : DegeneratesTo3 T T :=
  .of_restrictsTo3 (.refl T)

theorem DegeneratesTo3.trans {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℕ}
    {T₁ : Tensor3 a₁ b₁ c₁} {T₂ : Tensor3 a₂ b₂ c₂} {T₃ : Tensor3 a₃ b₃ c₃}
    (h₁₂ : DegeneratesTo3 T₁ T₂) (h₂₃ : DegeneratesTo3 T₂ T₃) : DegeneratesTo3 T₁ T₃ := by
  unfold DegeneratesTo3 at *
  have hsub : {R : Tensor3 a₃ b₃ c₃ | RestrictsTo3 T₂ R} ⊆
      closure {R : Tensor3 a₃ b₃ c₃ | RestrictsTo3 T₁ R} := by
    rintro R ⟨A, B, C, rfl⟩
    have hcont : Continuous (map3 A B C) := continuous_map3_tensor A B C
    have hmem : map3 A B C T₂ ∈ closure (map3 A B C '' {Q | RestrictsTo3 T₁ Q}) :=
      image_closure_subset_closure_image hcont ⟨T₂, h₁₂, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨Q, hQ, rfl⟩
    exact hQ.trans ⟨A, B, C, rfl⟩
  exact closure_minimal hsub isClosed_closure h₂₃

theorem isClosed_glOrbit3_closure_iff_eq {a b c : ℕ} {T S : Tensor3 a b c}
    (hS : S ∈ glOrbit3 T) : closure (glOrbit3 S) = closure (glOrbit3 T) := by
  rcases hS with ⟨g, rfl⟩
  have hEq : glOrbit3 (glAction3 g T) = glOrbit3 T := by
    ext R
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h * g, glAction3_mul h g T⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h * g⁻¹, by
        dsimp only
        rw [← glAction3_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  rw [hEq]

/-- A closed cone's moment polytope is compact (hence closed). -/
theorem isCompact_momentPolytopeOfSet3 {a b c : ℕ} {W : Set (Tensor3 a b c)}
    (hclosed : IsClosed W) (hcone : ∀ z : ℂ, z ≠ 0 → ∀ T ∈ W, z • T ∈ W) :
    IsCompact (momentPolytopeOfSet3 W) := by
  let S : Set (Tensor3 a b c) := W ∩ {T | normSq3 T = 1}
  have hS_closed : IsClosed S :=
    hclosed.inter (isClosed_eq (continuous_normSq3 a b c) continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun T hT => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro j
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro k
    have hsq : ‖T i j k‖ ^ 2 ≤ 1 := by
      have h1 : ‖T i j k‖ ^ 2 ≤ ∑ k' : Fin c, ‖T i j k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' => ‖T i j k'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : ∑ k' : Fin c, ‖T i j k'‖ ^ 2 ≤ ∑ j' : Fin b, ∑ k' : Fin c, ‖T i j' k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ∑ k' : Fin c, ‖T i j' k'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h3 : ∑ j' : Fin b, ∑ k' : Fin c, ‖T i j' k'‖ ^ 2 ≤ normSq3 T :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin b, ∑ k' : Fin c, ‖T i' j' k'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      have hT2 : normSq3 T = 1 := hT.2
      linarith
    nlinarith [norm_nonneg (T i j k)]
  have hS_compact : IsCompact S :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hcontOn : ContinuousOn (specMoment3 (a := a) (b := b) (c := c)) S := by
    intro T hT
    have hne : T ≠ 0 := normSq3_pos_iff.mp (by rw [hT.2]; norm_num)
    exact (continuousAt_specMoment3 hne).continuousWithinAt
  have himg : specMoment3 '' S = momentPolytopeOfSet3 W := by
    ext p
    constructor
    · rintro ⟨T, hT, rfl⟩
      have hne : T ≠ 0 := normSq3_pos_iff.mp (by rw [hT.2]; norm_num)
      exact ⟨T, hT.1, hne, rfl⟩
    · rintro ⟨T, hTW, hne, rfl⟩
      have hpos : 0 < normSq3 T := normSq3_pos_iff.mpr hne
      let r : ℝ := (Real.sqrt (normSq3 T))⁻¹
      have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
      have hzr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      refine ⟨(r : ℂ) • T, ⟨hcone (r : ℂ) hzr T hTW, ?_⟩, specMoment3_smul hzr T⟩
      change normSq3 ((r : ℂ) • T) = 1
      rw [normSq3_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  rw [← himg]
  exact hS_compact.image_of_continuousOn hcontOn

theorem isCompact_momentPolytope3 {a b c : ℕ} (T : Tensor3 a b c) :
    IsCompact (momentPolytope3 T) := by
  refine isCompact_momentPolytopeOfSet3 isClosed_closure fun z hz S hS => ?_
  have hcont : Continuous (fun R : Tensor3 a b c => z • R) := continuous_const_smul z
  have hmem : z • S ∈ closure ((fun R => z • R) '' glOrbit3 T) :=
    image_closure_subset_closure_image hcont ⟨S, hS, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  let u : ℂˣ := Units.mk0 z hz
  let A : Matrix.GeneralLinearGroup (Fin a) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (z • (1 : Matrix (Fin a) (Fin a) ℂ)) (by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hz)
  refine ⟨(A * g.1, g.2.1, g.2.2), ?_⟩
  ext i j k
  simp [glAction3, map3, A, Matrix.mul_apply, Matrix.one_apply, Finset.mul_sum, mul_assoc]

theorem isClosed_momentPolytope3 {a b c : ℕ} (T : Tensor3 a b c) :
    IsClosed (momentPolytope3 T) :=
  (isCompact_momentPolytope3 T).isClosed

end Papers.arxiv_2503_22633

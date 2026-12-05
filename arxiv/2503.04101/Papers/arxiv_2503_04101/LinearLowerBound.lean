module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.BarnesWallMinimal
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import PaperLib.LinearAlgebra.Matrix.FrobeniusRayleigh.GramRayleigh
import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# Linear-over-Log Lower Bound on Stabilizer Rank

This module formalizes Section 2.2 (Minkowski's Theorem, `main.tex:414-417`), Section 3
(`main.tex:426-490`), and the corresponding main theorems and corollary from Section 1
(`main.tex:177-188`):
- `minkowski_lattice` and `minkowski_gram`: Minkowski's first theorem in `ℝᵐ` and in Gram-matrix
  form on real subspaces.
- `det_le_exp_mul_minEigenval`: `det(G) ≤ e · λ_min(G)` for positive-semidefinite real symmetric
  matrices with trace `m` (Claim, `main.tex:457-459`).
- `thm_extent_vs_rank` / `thm_extent_vs_rank_restated`: for any unit state
  `|φ⟩ = ∑_{j=1}^k c_j |s_j⟩` on linearly independent stabilizer states,
  `‖c‖₁ ≤ √e · (2k)^{(2k+1)/2}` (`main.tex:177-180, 426-429`).
- `thm_fid_vs_rank` and `thm_fid_vs_rank_asymptotic`:
  `|⟨φ|ψ⟩| / √F(φ) ≤ √e · (2 χ(ψ))^{(2 χ(ψ) + 1)/2}`, and `Ω(n / log n)` when the ratio is
  `2^{Ω(n)}` (`main.tex:182-184, 470-474`).
- `cor_linear_over_log_ketHPow`: any state `ψ` with `F(ψ, |H⟩^{⊗ n}) ≥ c^n` for `c > cos²(π/8)`
  satisfies `χ(ψ) = Ω(n / log n)` (`main.tex:186-188`).
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset MeasureTheory Module
open PaperLib

/-! ### Minkowski's Theorem for Lattices (`main.tex:414-417`) -/

/-- Minkowski's theorem for a full-rank `ℤ`-lattice in `ℝᵐ` (`main.tex:414-417`),
derived from `CslibFrontier`'s `ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow`. -/
theorem minkowski_lattice {m : ℕ} [NeZero m] (v : Fin m → EuclideanSpace ℝ (Fin m))
    (hv : LinearIndependent ℝ v) :
    ∃ x ∈ Submodule.span ℤ (Set.range v), x ≠ 0 ∧
      ‖x‖ ≤ Real.sqrt m * |(Matrix.of fun i j ↦ (v i).ofLp j).det| ^ ((m : ℝ)⁻¹) := by
  let vpi : Fin m → (Fin m → ℝ) := fun i ↦ (v i).ofLp
  have hvpi_li : LinearIndependent ℝ vpi :=
    hv.map' (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap (LinearEquiv.ker _)
  let b : Basis (Fin m) ℝ (Fin m → ℝ) :=
    Basis.mk hvpi_li (by
      have hcard : Module.finrank ℝ (Fin m → ℝ) = Fintype.card (Fin m) := by simp
      exact (hvpi_li.span_eq_top_of_card_eq_finrank hcard.symm).ge)
  have hb_apply : ∀ i, b i = vpi i := fun i ↦ Basis.mk_apply hvpi_li _ i
  let L : Submodule ℤ (Fin m → ℝ) := Submodule.span ℤ (Set.range b)
  have : DiscreteTopology L := inferInstance
  have : IsZLattice ℝ L := ⟨ZSpan.span_top b⟩
  have hcov : ZLattice.covolume L = |(Matrix.of b).det| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b _),
      ZSpan.volume_real_fundamentalDomain b]
  have hdet_eq : (Matrix.of b).det = (Matrix.of fun i j ↦ (v i).ofLp j).det := by
    congr 1; ext i j; exact congrFun (hb_apply i) j
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  obtain ⟨u, huL, hu0, hule⟩ := ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow L
  rw [hcov, hdet_eq, Fintype.card_fin] at hule
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
  have hxL : x ∈ Submodule.span ℤ (Set.range v) := by
    have hrange : Set.range b = (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp) '' Set.range v := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨v i, ⟨i, rfl⟩, (hb_apply i).symm⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, hb_apply i⟩
    have hmap : L = Submodule.map
        ((EuclideanSpace.equiv (Fin m) ℝ).toLinearMap.restrictScalars ℤ)
        (Submodule.span ℤ (Set.range v)) := by
      dsimp only [L]
      rw [Submodule.map_span]
      congr 1
    rw [hmap] at huL
    rcases huL with ⟨z, hz, hzu⟩
    have hzx : z = x := by ext j; exact congrFun hzu j
    rwa [← hzx]
  have hx0 : x ≠ 0 := fun h ↦
    hu0 (by ext j; exact congrArg (fun q : EuclideanSpace ℝ (Fin m) ↦ q.ofLp j) h)
  have hx_norm : ‖x‖ ≤ Real.sqrt m * ‖u‖ := by
    calc ‖x‖ = Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2) := by simp [x, EuclideanSpace.norm_eq]
      _ ≤ Real.sqrt (∑ _i : Fin m, ‖u‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2)
      _ = Real.sqrt m * ‖u‖ := by
          simp [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact ⟨x, hxL, hx0, hx_norm.trans (mul_le_mul_of_nonneg_left hule (Real.sqrt_nonneg _))⟩

/-- Gram-matrix form of Minkowski's theorem for `m ≥ 1` linearly independent vectors in
`EuclideanSpace ℝ ι` (`main.tex:414-419`). -/
theorem minkowski_gram {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]
    (v : Fin m → EuclideanSpace ℝ ι) (hv : LinearIndependent ℝ v) :
    ∃ x ∈ Submodule.span ℤ (Set.range v), x ≠ 0 ∧
      ‖x‖ ≤ Real.sqrt m * ((Matrix.gram ℝ v).det) ^ ((2 * m : ℝ)⁻¹) := by
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range v)
  have hfin : Module.finrank ℝ W = m := by
    have h := finrank_span_eq_card hv
    simpa [W] using h
  let ob : OrthonormalBasis (Fin m) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hfin)
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := ob.repr
  let w : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ e ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hw_li : LinearIndependent ℝ w := by
    have hvW : LinearIndependent ℝ (fun i ↦ (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W)) := by
      refine LinearIndependent.of_comp W.subtype ?_
      exact hv
    exact hvW.map' e.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (w i).ofLp j
  have hMMT : M * Mᵀ = Matrix.gram ℝ v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.gram_apply]
    have hinner : inner ℝ (w i) (w j) = inner ℝ (v i) (v j) := by
      simp [w, e]
    rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  have hdet_sq : (Matrix.gram ℝ v).det = |M.det| ^ 2 := by
    rw [← hMMT, Matrix.det_mul, Matrix.det_transpose, ← sq, sq_abs]
  obtain ⟨y, hyL, hy0, hyle⟩ := minkowski_lattice w hw_li
  have hrpow : |M.det| ^ ((m : ℝ)⁻¹) = ((Matrix.gram ℝ v).det) ^ ((2 * m : ℝ)⁻¹) := by
    rw [hdet_sq, ← Real.rpow_natCast |M.det| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp [hm]
  rw [hrpow] at hyle
  let x : EuclideanSpace ℝ ι := (e.symm y : W)
  have hxL : x ∈ Submodule.span ℤ (Set.range v) := by
    let f : EuclideanSpace ℝ (Fin m) →ₗ[ℤ] EuclideanSpace ℝ ι :=
      (W.subtype.comp e.symm.toLinearEquiv.toLinearMap).restrictScalars ℤ
    have hfx : x = f y := rfl
    rw [hfx]
    have hmem : f y ∈ Submodule.map f (Submodule.span ℤ (Set.range w)) := ⟨y, hyL, rfl⟩
    rw [Submodule.map_span] at hmem
    have himg : f '' Set.range w = Set.range v := by
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨i, ?_⟩
        simp [f, w]
      · rintro ⟨i, rfl⟩
        exact ⟨w i, ⟨i, rfl⟩, by simp [f, w]⟩
    rwa [himg] at hmem
  have hx0 : x ≠ 0 := by
    intro h
    have hW : e.symm y = 0 := Subtype.ext h
    exact hy0 (by simpa using congrArg e hW)
  have hx_norm : ‖x‖ = ‖y‖ := by
    change ‖(e.symm y : W)‖ = ‖y‖
    exact e.symm.norm_map y
  exact ⟨x, hxL, hx0, hx_norm ▸ hyle⟩

/-- If every nonzero vector in the `ℤ`-lattice spanned by `m ≥ 1` linearly independent vectors
has norm at least `1`, then `det(G) ≥ m^{-m}` (`main.tex:433`). -/
theorem det_gram_ge_of_min_norm_ge_one {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]
    (v : Fin m → EuclideanSpace ℝ ι) (hv : LinearIndependent ℝ v)
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range v), x ≠ 0 → 1 ≤ ‖x‖) :
    ((m : ℝ) ^ m)⁻¹ ≤ (Matrix.gram ℝ v).det := by
  obtain ⟨x, hxL, hx0, hxle⟩ := minkowski_gram v hv
  have h1 : (1 : ℝ) ≤ Real.sqrt m * ((Matrix.gram ℝ v).det) ^ ((2 * m : ℝ)⁻¹) :=
    (hmin x hxL hx0).trans hxle
  have hdet_pos : 0 < (Matrix.gram ℝ v).det := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
  have hpow : (1 : ℝ) ^ (2 * m) ≤
      (Real.sqrt m * ((Matrix.gram ℝ v).det) ^ ((2 * m : ℝ)⁻¹)) ^ (2 * m) :=
    pow_le_pow_left₀ zero_le_one h1 (2 * m)
  rw [one_pow, mul_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)] at hpow
  have hrpow : (((Matrix.gram ℝ v).det) ^ ((2 * m : ℝ)⁻¹)) ^ (2 * m) = (Matrix.gram ℝ v).det := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
    have hm : (2 * m : ℝ) ≠ 0 := by
      have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      positivity
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast, inv_mul_cancel₀ hm, Real.rpow_one]
  rw [hrpow] at hpow
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ m := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    positivity
  rw [inv_le_iff_one_le_mul₀ hm_pos, mul_comm]
  exact hpow

/-! ### Determinant vs. Minimum Eigenvalue (`main.tex:457-459`) -/

/-- Claim (`main.tex:457-459`): for any positive-semidefinite real symmetric `m × m` matrix `G`
with `Tr(G) = m` (`m ≥ 1`), `det(G) ≤ e · λ_min(G)`. -/
theorem det_le_exp_mul_minEigenval {m : ℕ} [NeZero m] {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (htr : G.trace = m) :
    G.det ≤ Real.exp 1 * PaperLib.Matrix.IsHermitian.minEigenval hG.isHermitian := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  let hH := hG.isHermitian
  let μ : ℝ := PaperLib.Matrix.IsHermitian.minEigenval hH
  have hμ_nonneg : 0 ≤ μ :=
    (PaperLib.Matrix.IsHermitian.posSemidef_iff_minEigenval_nonneg hH).mp hG
  have hμ_eq : μ = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues :=
    PaperLib.Matrix.IsHermitian.minEigenval_eq_inf' hH
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  have hli₀ : hH.eigenvalues i₀ = μ := hi₀.symm.trans hμ_eq.symm
  have hdet : G.det = μ * ∏ i ∈ Finset.univ.erase i₀, hH.eigenvalues i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀), hli₀]
  have hsum : ∑ i ∈ Finset.univ.erase i₀, hH.eigenvalues i = (m : ℝ) - μ := by
    have ht := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀), hli₀] at ht
    linarith
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m))) with hm1 | hm2
  · have herase : (Finset.univ.erase i₀ : Finset (Fin m)) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    rw [hdet, herase, Finset.prod_empty, mul_one]
    have hexp : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  · let s : Finset (Fin m) := Finset.univ.erase i₀
    have hscard : s.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have hscard_pos : (0 : ℝ) < (s.card : ℝ) := by
      rw [hscard]; exact Nat.cast_pos.mpr (by omega)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, hH.eigenvalues i :=
      Finset.prod_nonneg fun i _ ↦ hG.eigenvalues_nonneg i
    have hamgm := Real.geom_mean_le_arith_mean s (fun _ ↦ (1 : ℝ)) hH.eigenvalues
      (fun _ _ ↦ zero_le_one) (by simpa using hscard_pos) (fun i _ ↦ hG.eigenvalues_nonneg i)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hamgm
    have hmean_le : (∑ i ∈ s, hH.eigenvalues i) / (s.card : ℝ) ≤ Real.exp ((s.card : ℝ)⁻¹) := by
      have hsc_eq : (s.card : ℝ) = (m : ℝ) - 1 := by
        rw [hscard, Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : (∑ i ∈ s, hH.eigenvalues i) / (s.card : ℝ) ≤ 1 + (s.card : ℝ)⁻¹ := by
        rw [hsum, div_le_iff₀ hscard_pos]
        have hmul : (1 + (s.card : ℝ)⁻¹) * (s.card : ℝ) = (s.card : ℝ) + 1 := by
          field_simp [hscard_pos.ne']
        rw [hmul, hsc_eq]
        linarith
      exact h1.trans (by linarith [Real.add_one_le_exp ((s.card : ℝ)⁻¹)])
    have hbase : (∏ i ∈ s, hH.eigenvalues i) ^ ((s.card : ℝ)⁻¹) ≤ Real.exp ((s.card : ℝ)⁻¹) :=
      hamgm.trans hmean_le
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hbase s.card
    have hlhs : ((∏ i ∈ s, hH.eigenvalues i) ^ ((s.card : ℝ)⁻¹)) ^ s.card =
        ∏ i ∈ s, hH.eigenvalues i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hscard_pos.ne',
        Real.rpow_one]
    have hrhs : (Real.exp ((s.card : ℝ)⁻¹)) ^ s.card = Real.exp 1 := by
      rw [← Real.exp_nat_mul, mul_inv_cancel₀ hscard_pos.ne']
    rw [hlhs, hrhs] at hpow
    rw [hdet, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left hpow hμ_nonneg

/-! ### Real Isometry from `Qubits n` to `EuclideanSpace ℝ` -/

private noncomputable def qubitsToReal (n : ℕ) :
    Qubits n →ₗᵢ[ℝ] EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) where
  toLinearMap :=
    (TauCeti.complexToRealEuclidean (Fin n → Bool)).toLinearMap.comp
      ((WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → ℂ)).toLinearMap.restrictScalars ℝ)
  norm_map' x := by
    have hsq : ‖TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean]
      have h1 : (star x.ofLp ⬝ᵥ x.ofLp).re = (inner ℂ x x).re := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
        congr 1; refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      rw [h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    change ‖TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp‖ = ‖x‖
    nlinarith [norm_nonneg (TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp), norm_nonneg x]

private theorem qubitsToReal_inner {n : ℕ} (x y : Qubits n) :
    inner ℝ (qubitsToReal n x) (qubitsToReal n y) = (inner ℂ x y).re := by
  change inner ℝ (TauCeti.complexToRealEuclidean (Fin n → Bool) x.ofLp)
    (TauCeti.complexToRealEuclidean (Fin n → Bool) y.ofLp) = (inner ℂ x y).re
  rw [TauCeti.inner_complexToRealEuclidean, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-! ### Stabilizer Extent vs. Stabilizer Rank (`main.tex:177-180, 426-429`) -/

/-- Theorem (`main.tex:177-180`): for any unit pure state `|φ⟩ = ∑_{j=1}^k c_j |s_j⟩` written on
`k` linearly independent stabilizer states, `‖c‖₁ ≤ √e · (2k)^{(2k+1)/2}`. -/
theorem thm_extent_vs_rank {n k : ℕ} {φ : Qubits n} {s : Fin k → Qubits n} {c : Fin k → ℂ}
    (hφ : ‖φ‖ = 1) (hs : ∀ j, IsStabilizerState (s j)) (hli : LinearIndependent ℂ s)
    (hdec : φ = ∑ j, c j • s j) :
    ∑ j, ‖c j‖ ≤ Real.sqrt (Real.exp 1) * ((2 * k : ℝ) ^ ((2 * k + 1 : ℝ) / 2)) := by
  have hk_ne : k ≠ 0 := by
    intro hk0
    subst hk0
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hdec
    rw [hdec, norm_zero] at hφ
    norm_num at hφ
  have : NeZero (2 * k) := ⟨by omega⟩
  have hphase : ∀ j : Fin k, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • s j ∈ barnesWallLattice n :=
    fun j ↦ isStabilizerState_mem_barnesWallLattice_upToPhase (hs j)
  choose ω hω hω_bw using hphase
  let s' : Fin k → Qubits n := fun j ↦ ω j • s j
  let c' : Fin k → ℂ := fun j ↦ (ω j)⁻¹ * c j
  have hω_ne : ∀ j, ω j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (by rw [hω j]; norm_num)
  have hs'_norm : ∀ j, ‖s' j‖ = 1 := fun j ↦ by
    rw [norm_smul, hω j, (hs j).norm_eq_one, mul_one]
  have hc'_norm : ∀ j, ‖c' j‖ = ‖c j‖ := fun j ↦ by
    rw [norm_mul, norm_inv, hω j, inv_one, one_mul]
  have hdec' : φ = ∑ j, c' j • s' j := by
    rw [hdec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [s', c']
    rw [smul_smul, mul_assoc, mul_comm (c j), ← mul_assoc, inv_mul_cancel₀ (hω_ne j), one_mul]
  have hli' : LinearIndependent ℂ s' := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha j
    have ha' : ∑ i, (a i * ω i) • s i = 0 := by
      simpa [s', mul_smul] using ha
    have h0 := hli (fun i ↦ a i * ω i) ha' j
    exact (mul_eq_zero.mp h0).resolve_right (hω_ne j)
  let eqv : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    finSumFinEquiv.trans (finCongr (by omega : k + k = 2 * k))
  let u : Fin (2 * k) → Qubits n := fun i ↦
    match eqv.symm i with
    | Sum.inl j => s' j
    | Sum.inr j => Complex.I • s' j
  let v : Fin (2 * k) → EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) :=
    fun i ↦ qubitsToReal n (u i)
  have hu_bw : ∀ i, u i ∈ barnesWallLattice n := fun i ↦ by
    dsimp only [u]
    cases eqv.symm i with
    | inl j => exact hω_bw j
    | inr j =>
      have hI : Complex.I = ((⟨0, 1⟩ : GaussianInt) : ℂ) := by
        rw [GaussianInt.toComplex_def']; simp
      rw [hI]
      exact gaussianInt_smul_mem_barnesWallLattice ⟨0, 1⟩ (hω_bw j)
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    dsimp only [u]
    cases eqv.symm i with
    | inl j => exact hs'_norm j
    | inr j => rw [norm_smul, Complex.norm_I, one_mul, hs'_norm j]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hsum_q : ∑ r : Fin (2 * k), (a r : ℂ) • u r = 0 := by
      apply (qubitsToReal n).injective
      rw [map_zero, map_sum]
      simpa [v, Complex.real_smul] using ha
    have hsum_split :
        ∑ j : Fin k, ((a (eqv (Sum.inl j)) : ℂ) + (a (eqv (Sum.inr j)) : ℂ) * Complex.I) • s' j =
          0 := by
      rw [← hsum_q, ← eqv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [u, add_smul, mul_smul]
    have hcoeff := Fintype.linearIndependent_iff.mp hli' _ hsum_split
    cases hi : eqv.symm i with
    | inl j =>
      have h0 := congrArg Complex.re (hcoeff j)
      have heq : eqv (Sum.inl j) = i := by rw [← hi, Equiv.apply_symm_apply]
      simpa [heq] using h0
    | inr j =>
      have h0 := congrArg Complex.im (hcoeff j)
      have heq : eqv (Sum.inr j) = i := by rw [← hi, Equiv.apply_symm_apply]
      simpa [heq] using h0
  have hv_min : ∀ x ∈ Submodule.span ℤ (Set.range v), x ≠ 0 → 1 ≤ ‖x‖ := by
    intro x hx hx0
    let f : Qubits n →ₗ[ℤ] EuclideanSpace ℝ ((Fin n → Bool) ⊕ (Fin n → Bool)) :=
      (qubitsToReal n).toLinearMap.restrictScalars ℤ
    have hmap : Submodule.span ℤ (Set.range v) = Submodule.map f (Submodule.span ℤ (Set.range u)) :=
      by
      rw [Submodule.map_span]
      congr 1; ext y; simp [f, v]
    rw [hmap] at hx
    rcases hx with ⟨z, hz, rfl⟩
    have hz_bw : z ∈ barnesWallLattice n := by
      refine Submodule.span_induction (fun y hy ↦ ?_) (barnesWallLattice n).zero_mem
        (fun a b _ _ ha hb ↦ (barnesWallLattice n).add_mem ha hb) (fun r a _ ha ↦ ?_) hz
      · rcases hy with ⟨i, rfl⟩; exact hu_bw i
      · have hr : (r • a : Qubits n) = ((r : GaussianInt) : ℂ) • a := by
          rw [← Int.cast_smul_eq_zsmul ℂ r a]
          congr 1
          rw [GaussianInt.toComplex_def']; simp
        rw [hr]
        exact gaussianInt_smul_mem_barnesWallLattice r ha
    have hz0 : z ≠ 0 := fun h ↦ hx0 (by simp [f, h])
    have hnorm_eq : ‖f z‖ = ‖z‖ := (qubitsToReal n).norm_map z
    rw [hnorm_eq]
    exact norm_ge_one_of_mem_barnesWallLattice hz_bw hz0
  let G : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.gram ℝ v
  have hdet_ge : ((2 * k : ℝ) ^ (2 * k))⁻¹ ≤ G.det := by
    have h := det_gram_ge_of_min_norm_ge_one v hv_li hv_min
    simpa [G, Nat.cast_mul, Nat.cast_ofNat] using h
  have htr : G.trace = (2 * k : ℕ) := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin (2 * k), G i i = 1 := fun i ↦ by
      simp only [G, Matrix.gram_apply, real_inner_self_eq_norm_sq, v,
        LinearIsometry.norm_map, hu_norm i, one_pow]
    simp [Matrix.diag, hdiag]
  have hGpsd : G.PosSemidef := Matrix.posSemidef_gram ℝ v
  have hdet_le := det_le_exp_mul_minEigenval hGpsd htr
  let w : EuclideanSpace ℝ (Fin (2 * k)) := WithLp.toLp 2 fun i ↦
    match eqv.symm i with
    | Sum.inl j => (c' j).re
    | Sum.inr j => (c' j).im
  have hw_lin : ∑ i : Fin (2 * k), w.ofLp i • v i = qubitsToReal n φ := by
    rw [← eqv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib, hdec', map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hre : ((c' j).re : ℂ) • s' j + ((c' j).im : ℂ) • (Complex.I • s' j) = c' j • s' j := by
      rw [smul_smul ((c' j).im : ℂ) Complex.I (s' j), ← add_smul, Complex.re_add_im]
    simp only [w, v, u, Equiv.symm_apply_apply]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
  have hquad : inner ℝ w (G.toEuclideanLin w) = 1 := by
    have h1 : inner ℝ w (G.toEuclideanLin w) = star w.ofLp ⬝ᵥ G *ᵥ w.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (G *ᵥ w.ofLp) ⬝ᵥ star w.ofLp = star w.ofLp ⬝ᵥ G *ᵥ w.ofLp
      simp [dotProduct, mul_comm]
    rw [h1, Matrix.star_dotProduct_gram_mulVec, hw_lin, real_inner_self_eq_norm_sq,
      (qubitsToReal n).norm_map, hφ, one_pow]
  let μ : ℝ := PaperLib.Matrix.IsHermitian.minEigenval hGpsd.isHermitian
  have hμw : μ * ‖w‖ ^ 2 ≤ 1 := by
    have h := PaperLib.Matrix.IsHermitian.minEigenval_mul_sq_norm_le_re_inner
      hGpsd.isHermitian w
    simpa [μ, hquad] using h
  have hc_le_w : ∑ j, ‖c j‖ ≤ ∑ i : Fin (2 * k), |w.ofLp i| := by
    rw [← eqv.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hc'_norm j]
    simp only [w, Equiv.symm_apply_apply]
    have hsq : ‖c' j‖ ^ 2 ≤ (|(c' j).re| + |(c' j).im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_abs (c' j).re, sq_abs (c' j).im, abs_nonneg (c' j).re, abs_nonneg (c' j).im]
    nlinarith [norm_nonneg (c' j), abs_nonneg (c' j).re, abs_nonneg (c' j).im]
  have hcs : (∑ j, ‖c j‖) ^ 2 ≤ (2 * k : ℝ) * ‖w‖ ^ 2 := by
    have h1 : (∑ j, ‖c j‖) ^ 2 ≤ (∑ i : Fin (2 * k), |w.ofLp i|) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hc_le_w 2
    have h2 : (∑ i : Fin (2 * k), |w.ofLp i|) ^ 2 ≤
        (Fintype.card (Fin (2 * k)) : ℝ) * ∑ i : Fin (2 * k), |w.ofLp i| ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin (2 * k) ↦ |w.ofLp i|)
    have h3 : ∑ i : Fin (2 * k), |w.ofLp i| ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
    rw [h3, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h2
    exact h1.trans h2
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
    positivity
  have hsq_bound : (∑ j, ‖c j‖) ^ 2 ≤ Real.exp 1 * (2 * k : ℝ) ^ (2 * k + 1) := by
    have hchain : ((2 * k : ℝ) ^ (2 * k))⁻¹ * (∑ j, ‖c j‖) ^ 2 ≤ Real.exp 1 * (2 * k : ℝ) := by
      calc ((2 * k : ℝ) ^ (2 * k))⁻¹ * (∑ j, ‖c j‖) ^ 2
          ≤ G.det * ((2 * k : ℝ) * ‖w‖ ^ 2) :=
            mul_le_mul hdet_ge hcs (sq_nonneg _) (Matrix.PosSemidef.det_nonneg hGpsd)
        _ ≤ (Real.exp 1 * μ) * ((2 * k : ℝ) * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hdet_le (by positivity)
        _ = Real.exp 1 * (2 * k : ℝ) * (μ * ‖w‖ ^ 2) := by ring
        _ ≤ Real.exp 1 * (2 * k : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hμw (by positivity)
        _ = Real.exp 1 * (2 * k : ℝ) := mul_one _
    have hmul := mul_le_mul_of_nonneg_left hchain (pow_nonneg h2k_pos.le (2 * k))
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * k) h2k_pos.ne'), one_mul] at hmul
    calc (∑ j, ‖c j‖) ^ 2 ≤ (2 * k : ℝ) ^ (2 * k) * (Real.exp 1 * (2 * k : ℝ)) := hmul
      _ = Real.exp 1 * (2 * k : ℝ) ^ (2 * k + 1) := by rw [pow_succ]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.sqrt_mul (Real.exp_pos 1).le] at hsqrt
  have hrpow_eq : Real.sqrt ((2 * k : ℝ) ^ (2 * k + 1)) =
      (2 * k : ℝ) ^ ((2 * k + 1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2k_pos.le]
    congr 1; push_cast; ring
  rwa [hrpow_eq] at hsqrt

/-- Restated form of Theorem `thm_extent_vs_rank` (`main.tex:426-429`). -/
theorem thm_extent_vs_rank_restated {n k : ℕ} {φ : Qubits n} {s : Fin k → Qubits n}
    {c : Fin k → ℂ} {α : ℝ} (hφ : ‖φ‖ = 1) (hs : ∀ j, IsStabilizerState (s j))
    (hli : LinearIndependent ℂ s) (hdec : φ = ∑ j, c j • s j) (hα : α ≤ ∑ j, ‖c j‖) :
    α ≤ Real.sqrt (Real.exp 1) * ((2 * k : ℝ) ^ ((2 * k + 1 : ℝ) / 2)) :=
  hα.trans (thm_extent_vs_rank hφ hs hli hdec)

/-! ### Lower Bound on Stabilizer Rank via Stabilizer Fidelity (`main.tex:182-188, 470-490`) -/

/-- Theorem (`main.tex:182-184, 470-474`): for any unit pure states `φ, ψ`,
`|⟨φ|ψ⟩| / √(F(φ)) ≤ √e · (2 χ(ψ))^{(2 χ(ψ) + 1)/2}`. -/
theorem thm_fid_vs_rank {n : ℕ} {φ ψ : Qubits n} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ φ ψ‖ / Real.sqrt (stabilizerFidelity φ) ≤
      Real.sqrt (Real.exp 1) *
        ((2 * stabilizerRank ψ : ℝ) ^ ((2 * stabilizerRank ψ + 1 : ℝ) / 2)) := by
  have hψ0 : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ]; norm_num)
  have hφ0 : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ]; norm_num)
  have hFpos : 0 < stabilizerFidelity φ := stabilizerFidelity_pos hφ0
  have hsqrtF_pos : 0 < Real.sqrt (stabilizerFidelity φ) := Real.sqrt_pos.mpr hFpos
  set k : ℕ := stabilizerRank ψ
  obtain ⟨s, d, hs, hli, hψ_dec⟩ := exists_linearIndependent_stabilizerDecomp ψ
  let V : Submodule ℂ (Qubits n) := Submodule.span ℂ (Set.range s)
  let p : Qubits n := (V.orthogonalProjectionOnto φ : Qubits n)
  have hψV : ψ ∈ V := by
    rw [hψ_dec]
    exact Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V (d j) (Submodule.subset_span ⟨j, rfl⟩)
  have hsub_orth : φ - p ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal φ
  have hinner_eq : inner ℂ φ ψ = inner ℂ p ψ := by
    have h0 : inner ℂ (φ - p) ψ = 0 := by
      rw [Submodule.mem_orthogonal'] at hsub_orth
      exact hsub_orth ψ hψV
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0
  have hinner_le_p : ‖inner ℂ φ ψ‖ ≤ ‖p‖ := by
    rw [hinner_eq]
    calc ‖inner ℂ p ψ‖ ≤ ‖p‖ * ‖ψ‖ := norm_inner_le_norm p ψ
      _ = ‖p‖ := by rw [hψ, mul_one]
  by_cases hp0 : p = 0
  · have hzero : ‖inner ℂ φ ψ‖ = 0 := by
      rw [hinner_eq, hp0, inner_zero_left, norm_zero]
    rw [hzero, zero_div]
    positivity
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    let ψ₀ : Qubits n := ((‖p‖⁻¹ : ℝ) : ℂ) • p
    have hψ₀_norm : ‖ψ₀‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
        inv_mul_cancel₀ hp_pos.ne']
    have hψ₀V : ψ₀ ∈ V := Submodule.smul_mem V _ (V.orthogonalProjectionOnto φ).2
    have hcoeff : ∃ c : Fin k → ℂ, ψ₀ = ∑ j, c j • s j := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hψ₀V
      rcases hψ₀V with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    rcases hcoeff with ⟨c, hc_dec⟩
    have hinner_sj : ∀ j : Fin k, ‖inner ℂ ψ₀ (s j)‖ ≤ Real.sqrt (stabilizerFidelity φ) / ‖p‖ := by
      intro j
      have hsjV : s j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      have h0 : inner ℂ (φ - p) (s j) = 0 := by
        rw [Submodule.mem_orthogonal'] at hsub_orth
        exact hsub_orth (s j) hsjV
      rw [inner_sub_left, sub_eq_zero] at h0
      have hpj : inner ℂ p (s j) = inner ℂ φ (s j) := h0.symm
      rw [inner_smul_left, hpj, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp_pos.le)
      have hfid : pureFidelity (s j) φ ≤ stabilizerFidelity φ :=
        pureFidelity_le_stabilizerFidelity (hs j) φ
      have hsq : ‖inner ℂ φ (s j)‖ ^ 2 ≤ stabilizerFidelity φ := by
        simpa [pureFidelity_eq, norm_inner_symm] using hfid
      exact Real.le_sqrt_of_sq_le hsq
    have hinner_expand : inner ℂ ψ₀ ψ₀ = ∑ j, c j * inner ℂ ψ₀ (s j) := by
      conv_lhs => rw [hc_dec]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hc_dec, inner_smul_right]
    have h1_le : (1 : ℝ) ≤ (∑ j, ‖c j‖) * (Real.sqrt (stabilizerFidelity φ) / ‖p‖) := by
      calc (1 : ℝ) = ‖inner ℂ ψ₀ ψ₀‖ := by
            rw [inner_self_eq_norm_sq_to_K, hψ₀_norm]; simp
        _ = ‖∑ j, c j * inner ℂ ψ₀ (s j)‖ := by rw [hinner_expand]
        _ ≤ ∑ j, ‖c j * inner ℂ ψ₀ (s j)‖ := norm_sum_le _ _
        _ = ∑ j, ‖c j‖ * ‖inner ℂ ψ₀ (s j)‖ :=
            Finset.sum_congr rfl fun j _ ↦ norm_mul (c j) _
        _ ≤ ∑ j, ‖c j‖ * (Real.sqrt (stabilizerFidelity φ) / ‖p‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hinner_sj j) (norm_nonneg _)
        _ = (∑ j, ‖c j‖) * (Real.sqrt (stabilizerFidelity φ) / ‖p‖) := by
            rw [← Finset.sum_mul]
    have hratio_le : ‖inner ℂ φ ψ‖ / Real.sqrt (stabilizerFidelity φ) ≤ ∑ j, ‖c j‖ := by
      have hp_le : ‖p‖ / Real.sqrt (stabilizerFidelity φ) ≤ ∑ j, ‖c j‖ := by
        rw [div_le_iff₀ hsqrtF_pos]
        have hmul := mul_le_mul_of_nonneg_left h1_le hp_pos.le
        rw [mul_one, mul_comm, mul_assoc, div_mul_cancel₀ _ hp_pos.ne'] at hmul
        exact hmul
      exact (div_le_div_of_nonneg_right hinner_le_p hsqrtF_pos.le).trans hp_le
    exact hratio_le.trans (thm_extent_vs_rank hψ₀_norm hs hli hc_dec)

/-- Asymptotic `Ω(n / log n)` consequence of Theorem `thm_fid_vs_rank` (`main.tex:183, 473`):
if `|⟨φ|ψ⟩| / √F(φ) ≥ 2^{γ n}` for a constant `γ > 0`, then `χ(ψ) ≥ C · n / log n` for all
sufficiently large `n`. -/
theorem thm_fid_vs_rank_asymptotic {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (φ ψ : Qubits n), ‖φ‖ = 1 → ‖ψ‖ = 1 →
      (2 : ℝ) ^ (γ * n) ≤ ‖inner ℂ φ ψ‖ / Real.sqrt (stabilizerFidelity φ) →
      C * ((n : ℝ) / Real.log n) ≤ (stabilizerRank ψ : ℝ) := by
  let a : ℝ := γ * Real.log 2
  have ha_pos : 0 < a := mul_pos hγ (Real.log_pos (by norm_num))
  let C : ℝ := a / 8
  have hC_pos : 0 < C := by positivity
  let N₀ : ℕ := max 3 (max (Nat.ceil (5 / a)) (Nat.ceil a))
  refine ⟨C, hC_pos, N₀, fun n hn φ ψ hφ hψ hlb ↦ ?_⟩
  have hψ0 : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ]; norm_num)
  set k : ℕ := stabilizerRank ψ
  have hk_pos : 1 ≤ k := stabilizerRank_pos hψ0
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hna : a ≤ (n : ℝ) :=
    (Nat.le_ceil a).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  have hn5a : 5 / a ≤ (n : ℝ) :=
    (Nat.le_ceil (5 / a)).trans
      (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  let A : ℝ := a * n
  have hA5 : 5 ≤ A := by
    dsimp only [A]
    have h := mul_le_mul_of_nonneg_left hn5a ha_pos.le
    rwa [mul_div_cancel₀ _ ha_pos.ne'] at h
  have hA4 : 4 ≤ A := by linarith
  have hA_pos : 0 < A := by linarith
  have hlogA_gt1 : 1 < Real.log A := by
    have he4 : Real.exp 1 < A := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hpos_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at hhalf
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right hhalf hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      have he_le4 : Real.exp 1 ≤ 4 := by
        have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [h1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he4
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
    linarith
  have hbound : (2 : ℝ) ^ (γ * n) ≤
      Real.sqrt (Real.exp 1) * ((2 * k : ℝ) ^ ((2 * k + 1 : ℝ) / 2)) :=
    hlb.trans (thm_fid_vs_rank hφ hψ)
  have hlog_bound : A ≤ 1 / 2 + ((2 * k + 1 : ℝ) / 2) * Real.log (2 * k : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hbound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_mul (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne' (Real.rpow_pos_of_pos h2k_pos _).ne',
      Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp, Real.log_rpow h2k_pos] at h
    have hAeq : γ * (n : ℝ) * Real.log 2 = A := by dsimp only [A, a]; ring
    linarith
  have hk_ge_A : A / (4 * Real.log A) ≤ (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h2k_lt_A : (2 * k : ℝ) < A := by
      have h1 : (2 * k : ℝ) < A / (2 * Real.log A) := by
        have hmul := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
        have hsimp : 2 * (A / (4 * Real.log A)) = A / (2 * Real.log A) := by
          field_simp [(by linarith : (0 : ℝ) < Real.log A).ne']
          ring
        linarith
      have h2 : A / (2 * Real.log A) < A := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      exact h1.trans h2
    have hlog2k : Real.log (2 * k : ℝ) ≤ Real.log A := Real.log_le_log h2k_pos h2k_lt_A.le
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
    have h3k : (2 * k + 1 : ℝ) / 2 ≤ (3 / 2) * (k : ℝ) := by linarith
    have hterm : ((2 * k + 1 : ℝ) / 2) * Real.log (2 * k : ℝ) < (3 / 8) * A := by
      have hlog2k_nonneg : 0 ≤ Real.log (2 * k : ℝ) :=
        Real.log_nonneg (by linarith)
      calc ((2 * k + 1 : ℝ) / 2) * Real.log (2 * k : ℝ)
          ≤ ((3 / 2) * (k : ℝ)) * Real.log A :=
            mul_le_mul h3k hlog2k hlog2k_nonneg (by linarith)
        _ < ((3 / 2) * (A / (4 * Real.log A))) * Real.log A := by
            have h1 := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 3 / 2)
            exact mul_lt_mul_of_pos_right h1 (by linarith)
        _ = (3 / 8) * A := by field_simp [(by linarith : (0 : ℝ) < Real.log A).ne']; ring
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogA_le : Real.log A ≤ 2 * Real.log (n : ℝ) := by
    have hAn2 : A ≤ (n : ℝ) ^ 2 := by
      dsimp only [A]; nlinarith
    calc Real.log A ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hA_pos hAn2
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hC_le : C * ((n : ℝ) / Real.log n) ≤ A / (4 * Real.log A) := by
    have h1 : A / (4 * (2 * Real.log (n : ℝ))) ≤ A / (4 * Real.log A) :=
      div_le_div_of_nonneg_left hA_pos.le (by positivity) (by linarith)
    have h2 : C * ((n : ℝ) / Real.log n) = A / (4 * (2 * Real.log (n : ℝ))) := by
      dsimp only [C, A]; ring
    rwa [h2]
  exact hC_le.trans hk_ge_A

/-- Corollary (`main.tex:186-188`): for any constant `c > cos²(π/8)`, every unit state `ψ`
with `F(ψ, |H⟩^{⊗ n}) ≥ c^n` has stabilizer rank `χ(ψ) = Ω(n / log n)`. -/
theorem cor_linear_over_log_ketHPow {c : ℝ} (hc : Real.cos (Real.pi / 8) ^ 2 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      c ^ n ≤ pureFidelity ψ (ketHPow n) →
      C * ((n : ℝ) / Real.log n) ≤ (stabilizerRank ψ : ℝ) := by
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos2_pos : 0 < Real.cos (Real.pi / 8) ^ 2 := sq_pos_of_pos hcos_pos
  have hc_pos : 0 < c := hcos2_pos.trans hc
  have hratio_gt1 : 1 < c / Real.cos (Real.pi / 8) ^ 2 := (one_lt_div hcos2_pos).mpr hc
  let γ : ℝ := Real.log (c / Real.cos (Real.pi / 8) ^ 2) / (2 * Real.log 2)
  have hγ_pos : 0 < γ :=
    div_pos (Real.log_pos hratio_gt1) (mul_pos two_pos (Real.log_pos (by norm_num)))
  obtain ⟨C, hC_pos, N₀, hN₀⟩ := thm_fid_vs_rank_asymptotic hγ_pos
  refine ⟨C, hC_pos, N₀, fun n hn ψ hψ hfid ↦ ?_⟩
  refine hN₀ n hn (ketHPow n) ψ (norm_ketHPow n) hψ ?_
  rw [stabilizerFidelity_ketHPow]
  have hsqrt : Real.sqrt (Real.cos (Real.pi / 8) ^ (2 * n)) = Real.cos (Real.pi / 8) ^ n := by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg hcos_pos.le n)]
  rw [hsqrt]
  have h2pow : (2 : ℝ) ^ (γ * n) = (Real.sqrt c / Real.cos (Real.pi / 8)) ^ n := by
    have hbase : (2 : ℝ) ^ γ = Real.sqrt c / Real.cos (Real.pi / 8) := by
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have harg : Real.log 2 * γ = Real.log (Real.sqrt c / Real.cos (Real.pi / 8)) := by
        dsimp only [γ]
        rw [Real.log_div (Real.sqrt_pos.mpr hc_pos).ne' hcos_pos.ne', Real.log_sqrt hc_pos.le,
          Real.log_div hc_pos.ne' hcos2_pos.ne', Real.log_pow]
        field_simp [hlog2]
        ring
      rw [harg, Real.exp_log (div_pos (Real.sqrt_pos.mpr hc_pos) hcos_pos)]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase, Real.rpow_natCast]
  rw [h2pow, div_pow]
  have hsq_fid : Real.sqrt c ^ n ≤ ‖inner ℂ (ketHPow n) ψ‖ := by
    have h1 : (Real.sqrt c ^ n) ^ 2 ≤ ‖inner ℂ (ketHPow n) ψ‖ ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hc_pos.le]
      simpa [pureFidelity_eq, norm_inner_symm] using hfid
    nlinarith [pow_nonneg (Real.sqrt_nonneg c) n, norm_nonneg (inner ℂ (ketHPow n) ψ)]
  have hle : Real.sqrt c ^ n / Real.cos (Real.pi / 8) ^ n ≤
      ‖inner ℂ (ketHPow n) ψ‖ / Real.cos (Real.pi / 8) ^ n :=
    div_le_div_of_nonneg_right hsq_fid (pow_nonneg hcos_pos.le n)
  simpa [div_pow] using hle

end Papers.arxiv_2503_04101

end

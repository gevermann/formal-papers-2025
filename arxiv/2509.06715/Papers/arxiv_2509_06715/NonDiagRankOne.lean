module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06715.Defs

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Schur Stability for Non-Diagonal Rank-One Perturbations (`arXiv:2509.06715`)

This module formalizes Proposition 1.2 (`prop:nondiagB`) of Banerjee and Chaudhury
(`arXiv:2509.06715`, Section 3.4) under standard Lean axioms:

* `nondiagRankOne_schurStable`: if `W` is primitive and row-stochastic and `B = α I + β E` is
  positive semidefinite with `B e ≠ 0` (where `E = allOnesMat ι` is the all-ones matrix and
  `e = 1` is the all-ones vector), then `0 < B.realSpectralRadius` and, for all
  `0 < t < 2 / B.realSpectralRadius`, the matrix `1 + t • B` is invertible and both
  `opP W B t` and `opR W B t` are Schur stable (`Matrix.IsSchurStable`).
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex

public section

section RankOneAlgebra

private lemma nonempty_of_mulVec_one_ne_zero {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0) : Nonempty ι := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  apply hBe
  ext i
  exact hEmpty.elim i

private lemma two_le_card_of_ne_zero_of_dotProduct_one_eq_zero {ι : Type*} [Fintype ι]
    {u : ι → ℂ} (hu0 : u ≠ 0) (hudot : (1 : ι → ℂ) ⬝ᵥ u = 0) : 2 ≤ Fintype.card ι := by
  by_contra hlt
  have hSub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply hu0
  ext i
  have hu1 : ∑ j : ι, u j = 0 := by simpa [dotProduct] using hudot
  rw [Finset.sum_eq_single i (fun j _ hji ↦ absurd (Subsingleton.elim j i) hji)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hu1
  exact hu1

private lemma allOnesMat_mul_allOnesMat {ι : Type*} [Fintype ι] :
    allOnesMat ι * allOnesMat ι = (Fintype.card ι : ℝ) • allOnesMat ι := by
  ext i j
  simp [Matrix.mul_apply, allOnesMat_apply]

private lemma allOnesMat_eq_one_of_subsingleton {ι : Type*} [DecidableEq ι] [Subsingleton ι] :
    allOnesMat ι = 1 := by
  ext i j
  simp [Matrix.one_apply, allOnesMat_apply, Subsingleton.elim i j]

private lemma rankOne_ofRealHom_transpose {ι : Type*} [DecidableEq ι] (α β : ℝ) :
    ((α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).map Complex.ofRealHom)ᵀ =
      (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).map Complex.ofRealHom := by
  ext i j
  simp [Matrix.one_apply, allOnesMat_apply, eq_comm]

private lemma rankOne_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : ℝ) :
    (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι) *ᵥ (1 : ι → ℝ) =
      (α + (Fintype.card ι : ℝ) * β) • (1 : ι → ℝ) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, allOnesMat_apply, mul_comm]

private lemma rankOne_ofRealHom_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (u : ι → ℂ) :
    ((α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).map Complex.ofRealHom) *ᵥ u =
      (α : ℂ) • u + ((β : ℂ) * ((1 : ι → ℂ) ⬝ᵥ u)) • (1 : ι → ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnesMat_apply, Complex.ofRealHom_eq_coe, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, apply_ite Complex.ofReal, ite_mul, zero_mul, Finset.mem_univ, ↓reduceIte]

private lemma dotProduct_one_transpose_map_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hStoch : W ∈ Matrix.rowStochastic ℝ ι) (u : ι → ℂ) :
    (1 : ι → ℂ) ⬝ᵥ ((W.map Complex.ofRealHom)ᵀ *ᵥ u) = (1 : ι → ℂ) ⬝ᵥ u := by
  have hWe : W *ᵥ (1 : ι → ℝ) = 1 := (Matrix.mem_rowStochastic.mp hStoch).2
  have hWeC : W.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = 1 := by
    ext i
    have hi := congrArg Complex.ofReal (congrFun hWe i)
    simpa [Matrix.mulVec, dotProduct, Complex.ofRealHom_eq_coe] using hi
  calc
    (1 : ι → ℂ) ⬝ᵥ ((W.map Complex.ofRealHom)ᵀ *ᵥ u)
        = (((W.map Complex.ofRealHom)ᵀ)ᵀ *ᵥ (1 : ι → ℂ)) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (1 : ι → ℂ) ⬝ᵥ u := by
      rw [Matrix.transpose_transpose, hWeC]

end RankOneAlgebra

section RankOneSpectrum

private lemma rankOne_alpha_add_n_beta_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α β : ℝ} (hPSD : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).PosSemidef)
    (hBe : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι) *ᵥ (1 : ι → ℝ) ≠ 0) :
    0 < α + (Fintype.card ι : ℝ) * β := by
  have hne : α + (Fintype.card ι : ℝ) * β ≠ 0 := by
    intro h0
    apply hBe
    rw [rankOne_mulVec_one, h0, zero_smul]
  have hquad := hPSD.dotProduct_mulVec_nonneg (1 : ι → ℝ)
  rw [rankOne_mulVec_one] at hquad
  have hquad' : 0 ≤ (α + (Fintype.card ι : ℝ) * β) * (Fintype.card ι : ℝ) := by
    simp only [dotProduct, Pi.one_apply, Pi.smul_apply, smul_eq_mul, star_one, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hquad
    nlinarith
  have hnonneg : 0 ≤ α + (Fintype.card ι : ℝ) * β :=
    nonneg_of_mul_nonneg_left hquad' (Nat.cast_pos.mpr Fintype.card_pos)
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma rankOne_alpha_add_n_beta_le_realSpectralRadius {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (α β : ℝ) (hpos : 0 < α + (Fintype.card ι : ℝ) * β) :
    α + (Fintype.card ι : ℝ) * β ≤
      (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).realSpectralRadius := by
  have hmem :
      ((α + (Fintype.card ι : ℝ) * β : ℝ) : ℂ) ∈
        spectrum ℂ
          ((α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).map Complex.ofRealHom) := by
    refine mem_spectrum_of_mulVec_eq_smul (v := (1 : ι → ℂ)) ?_ ?_
    · intro h0
      obtain ⟨i⟩ := ‹Nonempty ι›
      simpa using congrFun h0 i
    · ext i
      have hi := congrArg Complex.ofReal (congrFun (rankOne_mulVec_one α β) i)
      simpa [Matrix.mulVec, dotProduct, Complex.ofRealHom_eq_coe, Complex.ofReal_add,
        Complex.ofReal_mul] using hi
  have hle := norm_le_realSpectralRadius hmem
  rwa [Complex.norm_real, Real.norm_of_nonneg hpos.le] at hle

private lemma rankOne_alpha_nonneg_and_le_realSpectralRadius {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α β : ℝ}
    (hPSD : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).PosSemidef)
    (hcard : 2 ≤ Fintype.card ι) :
    0 ≤ α ∧ α ≤ (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).realSpectralRadius := by
  obtain ⟨i₁, i₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let w : ι → ℝ := Pi.single i₁ (1 : ℝ) - Pi.single i₂ (1 : ℝ)
  have hw0 : w ≠ 0 := by
    intro h0
    have := congrFun h0 i₁
    simp [w, hne] at this
  have hdot1 : (1 : ι → ℝ) ⬝ᵥ w = 0 := by
    simp [w, dotProduct, Finset.sum_sub_distrib]
  have hBw : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι) *ᵥ w = α • w := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hE : (allOnesMat ι *ᵥ w) i = 0 := by
      simpa [Matrix.mulVec, dotProduct, allOnesMat_apply] using hdot1
    simp [hE]
  have hquad := hPSD.dotProduct_mulVec_nonneg w
  rw [hBw] at hquad
  have hww : w ⬝ᵥ w = 2 := by
    simp only [w, dotProduct, Pi.sub_apply]
    have hsum :
        ∑ j : ι, (Pi.single i₁ (1 : ℝ) j - Pi.single i₂ (1 : ℝ) j) *
            (Pi.single i₁ (1 : ℝ) j - Pi.single i₂ (1 : ℝ) j) =
          (∑ j : ι, Pi.single i₁ (1 : ℝ) j * Pi.single i₁ (1 : ℝ) j) +
            (∑ j : ι, Pi.single i₂ (1 : ℝ) j * Pi.single i₂ (1 : ℝ) j) -
            (2 : ℝ) * ∑ j : ι, Pi.single i₁ (1 : ℝ) j * Pi.single i₂ (1 : ℝ) j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    simp [Pi.single_apply, hne.symm]
    norm_num
  have hα0 : 0 ≤ α := by
    have hquad' : ∑ x : ι, w x * (α * w x) = α * (w ⬝ᵥ w) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have : 0 ≤ α * (w ⬝ᵥ w) := by
      rw [← hquad']
      simpa [dotProduct, smul_eq_mul] using hquad
    rw [hww] at this
    linarith
  have hmem :
      (α : ℂ) ∈
        spectrum ℂ ((α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).map Complex.ofRealHom) := by
    refine mem_spectrum_of_mulVec_eq_smul (v := fun i ↦ (w i : ℂ)) ?_ ?_
    · intro h0
      apply hw0
      ext i
      exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
    · ext i
      have hi := congrArg Complex.ofReal (congrFun hBw i)
      simpa [Matrix.mulVec, dotProduct, Complex.ofRealHom_eq_coe] using hi
  have hle := norm_le_realSpectralRadius hmem
  rw [Complex.norm_real, Real.norm_of_nonneg hα0] at hle
  exact ⟨hα0, hle⟩

private lemma isUnit_one_add_smul_rankOne_of_ge_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β t : ℝ} (h1 : 1 + t * α ≠ 0) (h2 : 1 + t * (α + (Fintype.card ι : ℝ) * β) ≠ 0) :
    IsUnit ((1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι)) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  let M : Matrix ι ι ℝ :=
    (1 + t * α)⁻¹ • (1 : Matrix ι ι ℝ) -
      (t * β / ((1 + t * α) * (1 + t * (α + n * β)))) • allOnesMat ι
  have hdecomp :
      (1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι) =
        (1 + t * α) • (1 : Matrix ι ι ℝ) + (t * β) • allOnesMat ι := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hcoeff :
      t * β * (1 + t * α)⁻¹ -
        (1 + t * α) * (t * β / ((1 + t * α) * (1 + t * (α + n * β)))) -
        t * β * (t * β / ((1 + t * α) * (1 + t * (α + n * β)))) * n = 0 := by
    have h2' : 1 + t * (α + n * β) ≠ 0 := h2
    have hrew :
        t * β * (1 + t * α)⁻¹ =
          (t * β * (1 + t * (α + n * β))) / ((1 + t * α) * (1 + t * (α + n * β))) := by
      rw [← div_eq_mul_inv, mul_div_mul_right _ _ h2']
    rw [hrew]
    ring
  have hmul : ((1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι)) * M = 1 := by
    rw [hdecomp]
    have hmul' :
        ((1 + t * α) • (1 : Matrix ι ι ℝ) + (t * β) • allOnesMat ι) * M =
          ((1 + t * α) * (1 + t * α)⁻¹) • (1 : Matrix ι ι ℝ) +
            (t * β * (1 + t * α)⁻¹ -
              (1 + t * α) * (t * β / ((1 + t * α) * (1 + t * (α + n * β)))) -
              t * β * (t * β / ((1 + t * α) * (1 + t * (α + n * β)))) * n) •
                allOnesMat ι := by
      simp only [M, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        allOnesMat_mul_allOnesMat, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      dsimp only [n]
      split_ifs <;> ring
    rw [hmul', mul_inv_cancel₀ h1, one_smul, hcoeff, zero_smul, add_zero]
  have hdet : (((1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι)) * M).det = 1 := by
    rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul] at hdet
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  intro h0
  rw [h0, zero_mul] at hdet
  exact zero_ne_one hdet

private lemma isUnit_one_add_smul_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α β t : ℝ} (hPSD : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).PosSemidef)
    (ht0 : 0 < t) (htsum_pos : 0 < t * (α + (Fintype.card ι : ℝ) * β)) :
    IsUnit ((1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι)) := by
  by_cases hcard1 : Fintype.card ι ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hn1 : (Fintype.card ι : ℝ) = 1 := by
      have hc : Fintype.card ι = 1 := le_antisymm hcard1 Fintype.card_pos
      simp [hc]
    have h1B :
        (1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι) =
          (1 + t * (α + (Fintype.card ι : ℝ) * β)) • 1 := by
      ext i j
      simp only [allOnesMat_eq_one_of_subsingleton, hn1, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hc_ne : 1 + t * (α + (Fintype.card ι : ℝ) * β) ≠ 0 := by linarith
    have hdet :
        (((1 : Matrix ι ι ℝ) + t • (α • 1 + β • allOnesMat ι)) *
          ((1 + t * (α + (Fintype.card ι : ℝ) * β))⁻¹ • 1)).det = 1 := by
      rw [h1B, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_inv_cancel₀ hc_ne,
        one_smul, Matrix.det_one]
    rw [Matrix.det_mul] at hdet
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  · obtain ⟨hα0, _⟩ :=
      rankOne_alpha_nonneg_and_le_realSpectralRadius hPSD (by omega : 2 ≤ Fintype.card ι)
    have htα0 : 0 ≤ t * α := mul_nonneg ht0.le hα0
    exact isUnit_one_add_smul_rankOne_of_ge_two (by linarith) (by linarith)

private lemma norm_lt_one_of_transpose_mulVec_eq_smul_of_dotProduct_one_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    {u : ι → ℂ} (hu0 : u ≠ 0) (hudot : (1 : ι → ℂ) ⬝ᵥ u = 0)
    {ν : ℂ} (hWu : (W.map Complex.ofRealHom)ᵀ *ᵥ u = ν • u) :
    ‖ν‖ < 1 := by
  let π : ι → ℝ := leftPerronVec hPrim.isIrreducible hStoch
  have hπW : Wᵀ *ᵥ π = (1 : ℝ) • π := by
    simpa using transpose_mulVec_leftPerronVec hPrim.isIrreducible hStoch
  have hπpos : ∀ i, 0 < π i := leftPerronVec_pos hPrim.isIrreducible hStoch
  have hmap : Wᵀ.map ((↑) : ℝ → ℂ) = (W.map Complex.ofRealHom)ᵀ := by
    ext i j
    simp [Complex.ofRealHom_eq_coe]
  have hWu' : Wᵀ.map ((↑) : ℝ → ℂ) *ᵥ u = ν • u := hmap ▸ hWu
  have hν_ne1 : ν ≠ 1 := by
    intro h1
    have hWu1 : Wᵀ.map ((↑) : ℝ → ℂ) *ᵥ u = ((1 : ℝ) : ℂ) • u := by
      simpa [h1] using hWu'
    obtain ⟨c, hc⟩ :=
      hPrim.transpose.isIrreducible.exists_eq_smul_of_map_mulVec_eq_smul hπpos hπW hWu1
    have hdot := congrArg (fun z ↦ (1 : ι → ℂ) ⬝ᵥ z) hc
    rw [hudot] at hdot
    have hπ1C : (1 : ι → ℂ) ⬝ᵥ (fun i ↦ (π i : ℂ)) = 1 := by
      have hπ1 : (1 : ι → ℝ) ⬝ᵥ π = 1 := by
        rw [dotProduct_comm]
        exact dotProduct_leftPerronVec_one hPrim.isIrreducible hStoch
      have hπ1' : ∑ i, (π i : ℂ) = 1 := by
        exact_mod_cast (by simpa [dotProduct] using hπ1 : ∑ i, π i = 1)
      simpa [dotProduct] using hπ1'
    have hc0 : c = 0 := by
      have h0c : (0 : ℂ) = c * 1 := by
        calc
          (0 : ℂ) = (1 : ι → ℂ) ⬝ᵥ (c • fun i ↦ (π i : ℂ)) := hdot
          _ = c * ((1 : ι → ℂ) ⬝ᵥ (fun i ↦ (π i : ℂ))) := by
            simp [dotProduct, Finset.mul_sum]
          _ = c * 1 := by rw [hπ1C]
      simpa using h0c.symm
    apply hu0
    rw [hc, hc0, zero_smul]
  exact hPrim.transpose.norm_lt_of_mulVec_eq_smul hπpos hπW hu0 hWu' hν_ne1

end RankOneSpectrum

section OperatorStability

private lemma isSchurStable_opP_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    {α β : ℝ} (hPSD : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).PosSemidef)
    (hρB : 0 < (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).realSpectralRadius)
    {t : ℝ} (ht0 : 0 < t)
    (ht2 : t < 2 / (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).realSpectralRadius)
    (htsum_pos : 0 < t * (α + (Fintype.card ι : ℝ) * β))
    (htsum_lt2 : t * (α + (Fintype.card ι : ℝ) * β) < 2) :
    (opP W (α • 1 + β • allOnesMat ι) t).IsSchurStable := by
  set B : Matrix ι ι ℝ := α • 1 + β • allOnesMat ι
  let n : ℝ := (Fintype.card ι : ℝ)
  rw [isSchurStable_iff_forall_mem_spectrum]
  intro μ hμ
  obtain ⟨u, hu0, hPu⟩ := exists_transpose_mulVec_eq_smul_of_mem_spectrum hμ
  have hBTℂ : (B.map Complex.ofRealHom)ᵀ = B.map Complex.ofRealHom :=
    rankOne_ofRealHom_transpose α β
  have hPT :
      ((opP W B t).map Complex.ofRealHom)ᵀ =
        (1 - (t : ℂ) • B.map Complex.ofRealHom) * (W.map Complex.ofRealHom)ᵀ := by
    rw [← opPC_ofReal, opPC_def, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul, hBTℂ]
  rw [hPT, ← Matrix.mulVec_mulVec] at hPu
  set w : ι → ℂ := (W.map Complex.ofRealHom)ᵀ *ᵥ u
  have hwdot : (1 : ι → ℂ) ⬝ᵥ w = (1 : ι → ℂ) ⬝ᵥ u :=
    dotProduct_one_transpose_map_mulVec hStoch u
  have hdot_eq :
      μ * ((1 : ι → ℂ) ⬝ᵥ u) = ((1 - t * (α + n * β) : ℝ) : ℂ) * ((1 : ι → ℂ) ⬝ᵥ u) := by
    have h1 := congrArg (fun z ↦ (1 : ι → ℂ) ⬝ᵥ z) hPu
    have h2 :
        (1 : ι → ℂ) ⬝ᵥ ((1 - (t : ℂ) • B.map Complex.ofRealHom) *ᵥ w) =
          ((1 - t * (α + n * β) : ℝ) : ℂ) * ((1 : ι → ℂ) ⬝ᵥ w) := by
      have hBw := rankOne_ofRealHom_mulVec α β w
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hBw]
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply,
        smul_eq_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, n]
      ring
    rw [h2, hwdot] at h1
    simpa [dotProduct, Finset.mul_sum] using h1.symm
  by_cases hudot : (1 : ι → ℂ) ⬝ᵥ u = 0
  · have hcard2 := two_le_card_of_ne_zero_of_dotProduct_one_eq_zero hu0 hudot
    obtain ⟨hα0, hαle⟩ := rankOne_alpha_nonneg_and_le_realSpectralRadius hPSD hcard2
    have hPu' : ((1 - t * α : ℝ) : ℂ) • w = μ • u := by
      have hBw : (1 - (t : ℂ) • B.map Complex.ofRealHom) *ᵥ w = ((1 - t * α : ℝ) : ℂ) • w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          rankOne_ofRealHom_mulVec α β w, hwdot, hudot]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul,
          mul_zero, zero_mul, add_zero, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_mul]
        ring
      rwa [hBw] at hPu
    by_cases h1tα : 1 - t * α = 0
    · have hμ0 : μ = 0 := by
        rw [h1tα, Complex.ofReal_zero, zero_smul] at hPu'
        exact (smul_eq_zero.mp hPu'.symm).resolve_right hu0
      rw [hμ0, norm_zero]
      exact zero_lt_one
    · have h1tαC : ((1 - t * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1tα
      set ν : ℂ := μ / ((1 - t * α : ℝ) : ℂ)
      have hWu : (W.map Complex.ofRealHom)ᵀ *ᵥ u = ν • u := by
        have h1 := congrArg (fun z ↦ (((1 - t * α : ℝ) : ℂ))⁻¹ • z) hPu'
        rw [smul_smul, inv_mul_cancel₀ h1tαC, one_smul] at h1
        ext i
        have hi := congrFun h1 i
        simp only [w, ν, Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [div_eq_inv_mul]
        linear_combination hi
      have hν_lt :=
        norm_lt_one_of_transpose_mulVec_eq_smul_of_dotProduct_one_eq_zero hPrim hStoch hu0
          hudot hWu
      have hμ_eq : μ = ((1 - t * α : ℝ) : ℂ) * ν := by
        dsimp only [ν]
        rw [mul_div_cancel₀ _ h1tαC]
      rw [hμ_eq, norm_mul, Complex.norm_real]
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simpa using hν_lt
      · have htα_lt2 : t * α < 2 := by
          calc
            t * α ≤ t * B.realSpectralRadius := mul_le_mul_of_nonneg_left hαle ht0.le
            _ < (2 / B.realSpectralRadius) * B.realSpectralRadius :=
              mul_lt_mul_of_pos_right ht2 hρB
            _ = 2 := div_mul_cancel₀ _ hρB.ne'
        have h1tα_lt1 : |1 - t * α| < 1 :=
          abs_lt.mpr ⟨by linarith, by linarith [mul_pos ht0 hα_pos]⟩
        calc
          |1 - t * α| * ‖ν‖ ≤ |1 - t * α| * 1 :=
            mul_le_mul_of_nonneg_left hν_lt.le (abs_nonneg _)
          _ = |1 - t * α| := mul_one _
          _ < 1 := h1tα_lt1
  · have hμ_eq : μ = ((1 - t * (α + n * β) : ℝ) : ℂ) :=
      mul_right_cancel₀ hudot hdot_eq
    rw [hμ_eq, Complex.norm_real]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma isSchurStable_opR_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    {α β : ℝ} (hPSD : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).PosSemidef)
    (hρB : 0 < (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).realSpectralRadius)
    {t : ℝ} (ht0 : 0 < t)
    (ht2 : t < 2 / (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).realSpectralRadius)
    (htsum_pos : 0 < t * (α + (Fintype.card ι : ℝ) * β))
    (hUnit : IsUnit (1 + t • (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι))) :
    (opR W (α • 1 + β • allOnesMat ι) t).IsSchurStable := by
  set B : Matrix ι ι ℝ := α • 1 + β • allOnesMat ι
  let n : ℝ := (Fintype.card ι : ℝ)
  set A : Matrix ι ι ℂ := 1 + (t : ℂ) • B.map Complex.ofRealHom
  have hA_map : A = (1 + t • B).map Complex.ofRealHom := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    split_ifs <;> simp
  have hA_unit : IsUnit A := by
    rw [hA_map]
    exact hUnit.map (RingHom.mapMatrix Complex.ofRealHom)
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA_unit
  have hBTℂ : (B.map Complex.ofRealHom)ᵀ = B.map Complex.ofRealHom :=
    rankOne_ofRealHom_transpose α β
  have hAT : Aᵀ = A := by
    simp only [A, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hBTℂ]
  have hAinvT : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAT]
  have hA_one : A *ᵥ (1 : ι → ℂ) = ((1 + t * (α + n * β) : ℝ) : ℂ) • (1 : ι → ℂ) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      rankOne_ofRealHom_mulVec α β (1 : ι → ℂ)]
    ext i
    simp [dotProduct, n, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    ring
  have hAinv_one : A⁻¹ *ᵥ (1 : ι → ℂ) = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ • (1 : ι → ℂ) := by
    have hc_ne : ((1 + t * (α + n * β) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    calc
      A⁻¹ *ᵥ (1 : ι → ℂ) =
          ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ • (A⁻¹ *ᵥ (A *ᵥ (1 : ι → ℂ))) := by
        rw [hA_one, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      _ = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ • ((A⁻¹ * A) *ᵥ (1 : ι → ℂ)) := by
        rw [Matrix.mulVec_mulVec]
      _ = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ • (1 : ι → ℂ) := by
        rw [Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
  rw [isSchurStable_iff_forall_mem_spectrum]
  intro μ hμ
  obtain ⟨u, hu0, hRu⟩ := exists_transpose_mulVec_eq_smul_of_mem_spectrum hμ
  set WT : Matrix ι ι ℂ := (W.map Complex.ofRealHom)ᵀ
  have hRT :
      ((opR W B t).map Complex.ofRealHom)ᵀ = (1 - WT) + (2 • WT - 1) * A⁻¹ := by
    rw [← opRC_ofReal, opRC_def]
    simp only [WT, A, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, two_smul, hAinvT]
  rw [hRT, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hRu
  have hAinv_dot :
      (1 : ι → ℂ) ⬝ᵥ (A⁻¹ *ᵥ u) = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ * ((1 : ι → ℂ) ⬝ᵥ u) := by
    calc
      (1 : ι → ℂ) ⬝ᵥ (A⁻¹ *ᵥ u) = ((A⁻¹)ᵀ *ᵥ (1 : ι → ℂ)) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (A⁻¹ *ᵥ (1 : ι → ℂ)) ⬝ᵥ u := by rw [hAinvT]
      _ = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ * ((1 : ι → ℂ) ⬝ᵥ u) := by
        rw [hAinv_one, smul_dotProduct, smul_eq_mul]
  have hdot_eq :
      μ * ((1 : ι → ℂ) ⬝ᵥ u) = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ * ((1 : ι → ℂ) ⬝ᵥ u) := by
    have h1 := congrArg (fun z ↦ (1 : ι → ℂ) ⬝ᵥ z) hRu
    have h1_sub : (1 : ι → ℂ) ⬝ᵥ ((1 - WT) *ᵥ u) = 0 := by
      have hw := dotProduct_one_transpose_map_mulVec hStoch u
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hw, sub_self]
    have h2_part : (1 : ι → ℂ) ⬝ᵥ ((2 • WT - 1) *ᵥ (A⁻¹ *ᵥ u)) = (1 : ι → ℂ) ⬝ᵥ (A⁻¹ *ᵥ u) := by
      have hw := dotProduct_one_transpose_map_mulVec hStoch (A⁻¹ *ᵥ u)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, two_smul, Matrix.add_mulVec, dotProduct_sub,
        dotProduct_add, hw]
      ring
    rw [dotProduct_add, h1_sub, zero_add, h2_part, hAinv_dot] at h1
    simpa [dotProduct, Finset.mul_sum] using h1.symm
  by_cases hudot : (1 : ι → ℂ) ⬝ᵥ u = 0
  · have hcard2 := two_le_card_of_ne_zero_of_dotProduct_one_eq_zero hu0 hudot
    obtain ⟨hα0, hαle⟩ := rankOne_alpha_nonneg_and_le_realSpectralRadius hPSD hcard2
    have h1tα_pos : 0 < 1 + t * α := by linarith [mul_nonneg ht0.le hα0]
    have h1tαC_ne : ((1 + t * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1tα_pos.ne'
    have hAu : A *ᵥ u = ((1 + t * α : ℝ) : ℂ) • u := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        rankOne_ofRealHom_mulVec α β u, hudot]
      ext i
      simp [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    have hAinv_u : A⁻¹ *ᵥ u = ((1 + t * α : ℝ) : ℂ)⁻¹ • u := by
      calc
        A⁻¹ *ᵥ u = ((1 + t * α : ℝ) : ℂ)⁻¹ • (A⁻¹ *ᵥ (A *ᵥ u)) := by
          rw [hAu, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ h1tαC_ne, one_smul]
        _ = ((1 + t * α : ℝ) : ℂ)⁻¹ • ((A⁻¹ * A) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = ((1 + t * α : ℝ) : ℂ)⁻¹ • u := by
          rw [Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
    rw [hAinv_u] at hRu
    have hRu' :
        ((t * α : ℝ) : ℂ) • u + ((1 - t * α : ℝ) : ℂ) • (WT *ᵥ u) =
          (μ * ((1 + t * α : ℝ) : ℂ)) • u := by
      ext i
      have hi := congrArg (fun z ↦ z * ((1 + t * α : ℝ) : ℂ)) (congrFun hRu i)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.sub_mulVec,
        Matrix.one_mulVec, two_smul, Matrix.add_mulVec] at hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul_inv :
          ((1 + t * α : ℝ) : ℂ)⁻¹ * ((WT *ᵥ u) i + (WT *ᵥ u) i - u i) *
              ((1 + t * α : ℝ) : ℂ) =
            (WT *ᵥ u) i + (WT *ᵥ u) i - u i := by
        rw [mul_right_comm, inv_mul_cancel₀ h1tαC_ne, one_mul]
      rw [add_mul, hmul_inv] at hi
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_add] at hi ⊢
      linear_combination hi
    by_cases h1tα : 1 - t * α = 0
    · have htα1 : t * α = 1 := by linarith
      have hμ_half : μ = 1 / 2 := by
        have hRu'' : (1 : ℂ) • u = (μ * 2) • u := by
          have h12 : ((1 + t * α : ℝ) : ℂ) = 2 := by exact_mod_cast (by linarith : 1 + t * α = 2)
          have htαC : ((t * α : ℝ) : ℂ) = 1 := by exact_mod_cast htα1
          have h0C : ((1 - t * α : ℝ) : ℂ) = 0 := by rw [h1tα, Complex.ofReal_zero]
          rwa [htαC, h0C, zero_smul, add_zero, h12] at hRu'
        have hsub0 : (μ * 2 - 1) • u = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero, ← hRu'', one_smul]
        have h2 := sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hu0)
        linear_combination h2 / 2
      rw [hμ_half]
      norm_num
    · have h1tα_ne : ((1 - t * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1tα
      set ν : ℂ := (μ * ((1 + t * α : ℝ) : ℂ) - ((t * α : ℝ) : ℂ)) / ((1 - t * α : ℝ) : ℂ)
      have hWu : WT *ᵥ u = ν • u := by
        ext i
        have hi := congrFun hRu' i
        simp only [ν, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [h1tα_ne] at hi ⊢
        linear_combination hi
      have hν_lt :=
        norm_lt_one_of_transpose_mulVec_eq_smul_of_dotProduct_one_eq_zero hPrim hStoch hu0
          hudot hWu
      have hμ_eq :
          μ = (((t * α : ℝ) : ℂ) + ((1 - t * α : ℝ) : ℂ) * ν) / ((1 + t * α : ℝ) : ℂ) := by
        simp only [ν]
        field_simp [h1tα_ne, h1tαC_ne]
        ring
      rw [hμ_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg h1tα_pos.le]
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simpa using hν_lt
      · have htα_pos : 0 < t * α := mul_pos ht0 hα_pos
        have htα_lt2 : t * α < 2 := by
          calc
            t * α ≤ t * B.realSpectralRadius := mul_le_mul_of_nonneg_left hαle ht0.le
            _ < (2 / B.realSpectralRadius) * B.realSpectralRadius :=
              mul_lt_mul_of_pos_right ht2 hρB
            _ = 2 := div_mul_cancel₀ _ hρB.ne'
        have h1tα_lt1 : |1 - t * α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hnum_lt : ‖((t * α : ℝ) : ℂ) + ((1 - t * α : ℝ) : ℂ) * ν‖ < 1 + t * α := by
          calc
            ‖((t * α : ℝ) : ℂ) + ((1 - t * α : ℝ) : ℂ) * ν‖ ≤
                ‖((t * α : ℝ) : ℂ)‖ + ‖((1 - t * α : ℝ) : ℂ) * ν‖ := norm_add_le _ _
            _ = t * α + |1 - t * α| * ‖ν‖ := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg htα_pos.le, Real.norm_eq_abs]
            _ ≤ t * α + |1 - t * α| * 1 :=
              add_le_add_right (mul_le_mul_of_nonneg_left hν_lt.le (abs_nonneg _)) _
            _ = t * α + |1 - t * α| := by ring
            _ < 1 + t * α := by linarith
        exact (div_lt_one h1tα_pos).mpr hnum_lt
  · have hμ_eq : μ = ((1 + t * (α + n * β) : ℝ) : ℂ)⁻¹ :=
      mul_right_cancel₀ hudot hdot_eq
    rw [hμ_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (by linarith)

end OperatorStability

section PropositionOneTwo

/-- Proposition 1.2 (`prop:nondiagB`, `arXiv:2509.06715`): if `W` is primitive and row-stochastic
and `B = α I + β E` is positive semidefinite with `B e ≠ 0`, then `0 < B.realSpectralRadius` and
`P(t)` and `R(t)` are Schur stable for all `0 < t < 2 / B.realSpectralRadius`. -/
theorem nondiagRankOne_schurStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hPrim : W.IsPrimitive) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (α β : ℝ) (hPSD : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι).PosSemidef)
    (hBe : (α • (1 : Matrix ι ι ℝ) + β • allOnesMat ι) *ᵥ (1 : ι → ℝ) ≠ 0) :
    let B : Matrix ι ι ℝ := α • 1 + β • allOnesMat ι
    0 < B.realSpectralRadius ∧
      ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
        IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  have : Nonempty ι := nonempty_of_mulVec_one_ne_zero hBe
  dsimp only
  set B : Matrix ι ι ℝ := α • 1 + β • allOnesMat ι
  let n : ℝ := (Fintype.card ι : ℝ)
  have hsum_pos : 0 < α + n * β := rankOne_alpha_add_n_beta_pos hPSD hBe
  have hsum_le : α + n * β ≤ B.realSpectralRadius :=
    rankOne_alpha_add_n_beta_le_realSpectralRadius α β hsum_pos
  have hρB : 0 < B.realSpectralRadius := lt_of_lt_of_le hsum_pos hsum_le
  refine ⟨hρB, fun t ht0 ht2 ↦ ?_⟩
  have htsum_pos : 0 < t * (α + n * β) := mul_pos ht0 hsum_pos
  have htsum_lt2 : t * (α + n * β) < 2 := by
    calc
      t * (α + n * β) ≤ t * B.realSpectralRadius := mul_le_mul_of_nonneg_left hsum_le ht0.le
      _ < (2 / B.realSpectralRadius) * B.realSpectralRadius := mul_lt_mul_of_pos_right ht2 hρB
      _ = 2 := div_mul_cancel₀ _ hρB.ne'
  have hUnit : IsUnit (1 + t • B) := isUnit_one_add_smul_rankOne hPSD ht0 htsum_pos
  exact ⟨hUnit,
    isSchurStable_opP_rankOne hPrim hStoch hPSD hρB ht0 ht2 htsum_pos htsum_lt2,
    isSchurStable_opR_rankOne hPrim hStoch hPSD hρB ht0 ht2 htsum_pos hUnit⟩

end PropositionOneTwo

end

end Papers.arxiv_2509_06715

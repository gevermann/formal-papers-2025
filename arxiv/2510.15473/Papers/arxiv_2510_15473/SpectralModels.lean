module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_15473.Model

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Concrete Matching Models, Spectral Parameters, and Exponential Mixing

Formalizes Section 2.3 model bridges and Appendix A / B spectral decay and smoothing bounds of
`arXiv:2510.15473v1`: `IsBalancingCircuitModel.periodic_mod`,
`IsAsyncModel.isRandomMatchingModel`, doubly stochastic spectral/`ℓ₂` contraction, Lemma 22
(`Camera-Ready-arXiv-long.tex:2416-2421`), Lemma 23 (`Camera-Ready-arXiv-long.tex:2423-2428`),
and Theorem 9.2 (`Camera-Ready-arXiv-long.tex:2430-2436`). All proofs use standard Lean axioms
only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Matrix ENNReal InnerProductSpace

namespace Papers.arxiv_2510_15473

section ConcreteModelBridges

/-- Shifting a balancing circuit by a multiple of its period `Δ` preserves the matching. -/
theorem IsBalancingCircuitModel.periodic_add_mul {V : Type*} {G : SimpleGraph V}
    {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ) {s : ℕ} (hs : 1 ≤ s) :
    ∀ k : ℕ, M (s + k * Δ) = M s
  | 0 => by simp
  | k + 1 => by
    have hM' := (isBalancingCircuitModel_iff M Δ).mp hM
    rw [show s + (k + 1) * Δ = s + k * Δ + Δ by ring,
      hM'.2.2 _ (hs.trans (Nat.le_add_right s (k * Δ))), periodic_add_mul hM hs k]

/-- Periodicity modulo `Δ` for a balancing circuit model: `M s = M ((s - 1) % Δ + 1)`. -/
theorem IsBalancingCircuitModel.periodic_mod {V : Type*} {G : SimpleGraph V}
    {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ) {s : ℕ} (hs : 1 ≤ s) :
    M s = M ((s - 1) % Δ + 1) := by
  have hdiv := Nat.div_add_mod (s - 1) Δ; rw [mul_comm] at hdiv
  conv_lhs => rw [show s = ((s - 1) % Δ + 1) + ((s - 1) / Δ) * Δ by omega]
  exact hM.periodic_add_mul (by omega) ((s - 1) / Δ)

/-- Asynchronous model on a nonempty-edge graph is a random matching model with `pMin = |E|⁻¹`. -/
theorem IsAsyncModel.isRandomMatchingModel {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {P : Measure Ω} (hM : IsAsyncModel M P)
    (hE : 0 < G.edgeFinset.card) : IsRandomMatchingModel M (G.edgeFinset.card : ℝ)⁻¹ P := by
  rw [isAsyncModel_iff] at hM; rw [isRandomMatchingModel_iff]
  exact ⟨hM.1, hM.2.1, hM.2.2.1, inv_pos.mpr (Nat.cast_pos.mpr hE),
    fun t {_ _} h ↦ (hM.2.2.2.2 t h).ge⟩

/-- Shifting the time index of a random matching model preserves `IsRandomMatchingModel`. -/
theorem IsRandomMatchingModel.shift {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {P : Measure Ω}
    (hM : IsRandomMatchingModel M pMin P) (a : ℕ) :
    IsRandomMatchingModel (fun s ↦ M (a + s)) pMin P := by
  rw [isRandomMatchingModel_iff] at hM ⊢
  exact ⟨fun t ω ↦ hM.1 (a + t) ω, fun t ↦ hM.2.1 (a + t),
    hM.2.2.1.precomp (fun _ _ h ↦ Nat.add_left_cancel h), hM.2.2.2.1,
    fun t {_ _} h ↦ hM.2.2.2.2 (a + t) h⟩

private lemma isSmoothingSeq_of_rowDistSqUniform_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : ℕ → Subgraph G} {t : ℕ} (ht : 1 ≤ t) (hM : ∀ s, (M s).IsMatching)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε)
    (hrow : ∀ u : V, rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) 1 t) u ≤
      (ε / (2 * K * (Fintype.card V : ℝ))) ^ 2) : IsSmoothingSeq M t K ε := by
  rw [isSmoothingSeq_iff]; refine ⟨ht, fun x₀ hx₀ ↦ ?_⟩
  by_cases hne : Nonempty V
  · set A := matrixProd (fun s ↦ balancingMatrix (M s)) 1 t; set n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hAds := matrixProd_mem_doublyStochastic
      (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) 1 t
    let y₀ : V → ℝ := fun v ↦ x₀ v - univ.inf' univ_nonempty x₀
    have hy₀ : ∀ u, |y₀ u| ≤ K := fun u ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (inf'_le _ (mem_univ u)))]
      exact (sub_le_sub_right (le_sup' x₀ (mem_univ u)) _).trans
        ((discr_eq_sup'_sub_inf' x₀).symm ▸ hx₀)
    have h_ent : ∀ u w, |A u w - n⁻¹| ≤ ε / (2 * K * n) := fun u w ↦ abs_le.mpr <|
      abs_le_of_sq_le_sq' (((single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ w)).trans_eq
        (rowDistSqUniform_apply A u).symm).trans (hrow u)) (by positivity)
    have hshift : x₀ ᵥ* A = fun w ↦ (y₀ ᵥ* A) w + univ.inf' univ_nonempty x₀ := by
      ext w; simp only [Matrix.vecMul, dotProduct, y₀, sub_mul, sum_sub_distrib]
      rw [← mul_sum, sum_col_of_mem_doublyStochastic hAds w, mul_one]; ring
    rw [hshift, discr_add_const, discr_eq_sup'_sub_inf', sub_le_iff_le_add]
    refine sup'_le _ _ fun w₁ _ ↦ ?_; rw [add_comm ε, ← sub_le_iff_le_add]
    refine le_inf' _ _ fun w₂ _ ↦ ?_; rw [sub_le_comm]
    have hdiff : (y₀ ᵥ* A) w₁ - (y₀ ᵥ* A) w₂ =
        ∑ u : V, y₀ u * ((A u w₁ - n⁻¹) - (A u w₂ - n⁻¹)) := by
      simp only [Matrix.vecMul, dotProduct, ← sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_bound : ∑ u : V, |y₀ u| * |(A u w₁ - n⁻¹) - (A u w₂ - n⁻¹)| ≤ ε := by
      calc ∑ u : V, |y₀ u| * |(A u w₁ - n⁻¹) - (A u w₂ - n⁻¹)|
          ≤ ∑ _ : V, K * (ε / (2 * K * n) + ε / (2 * K * n)) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul (hy₀ u)
              ((abs_sub _ _).trans (add_le_add (h_ent u w₁) (h_ent u w₂)))
              (abs_nonneg _) hK.le
        _ = n * (K * (ε / (2 * K * n) + ε / (2 * K * n))) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ = ε := by field_simp [hn_pos.ne', hK.ne']; ring
    exact (le_abs_self _).trans <| hdiff ▸ (abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun u _ ↦ (abs_mul _ _).le).trans hsum_bound
  · simp [discr_def, hne, hε]

end ConcreteModelBridges

section SpectralContraction

private lemma abs_eigenvalues₀_le_symSpectralParam {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {k : Fin (Fintype.card V)} (hk : 0 < (k : ℕ)) :
    |hA.eigenvalues₀ k| ≤ symSpectralParam A := by
  rw [symSpectralParam_def]; simp only [hA, ↓reduceDIte]
  exact (congrArg (fun d ↦ |@Matrix.IsHermitian.eigenvalues₀ ℝ _ V _ A d hA k|)
    (Subsingleton.elim _ _)).trans_le (le_ciSup (Set.Finite.bddAbove (Set.finite_range
    fun i : {i : Fin (Fintype.card V) // 0 < (i : ℕ)} ↦ |hA.eigenvalues₀ i.1|)) ⟨k, hk⟩)

/-- `symSpectralParam A` is always nonnegative. -/
theorem symSpectralParam_nonneg {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    0 ≤ symSpectralParam A := by
  classical
  rw [symSpectralParam_def]; split_ifs with hA
  · by_cases hne : Nonempty {i : Fin (Fintype.card V) // 0 < (i : ℕ)}
    · exact (abs_nonneg _).trans (le_ciSup (Set.Finite.bddAbove (Set.finite_range
        fun i : {i : Fin (Fintype.card V) // 0 < (i : ℕ)} ↦ |hA.eigenvalues₀ i.1|)) hne.some)
    · rw [not_nonempty_iff] at hne; simp
  · rfl

/-- `matrixSpectralParam A` is always nonnegative. -/
theorem matrixSpectralParam_nonneg {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    0 ≤ matrixSpectralParam A := by
  rw [matrixSpectralParam_def]; split_ifs <;> exact symSpectralParam_nonneg _

/-- Every sorted eigenvalue `eigenvalues₀ k` of a symmetric doubly stochastic matrix lies in
`[-1, 1]`. -/
theorem abs_eigenvalues₀_le_one_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAds : A ∈ doublyStochastic ℝ V) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) : |hA.eigenvalues₀ k| ≤ 1 := by
  let i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k
  have hi : hA.eigenvalues i = hA.eigenvalues₀ k := by simp [Matrix.IsHermitian.eigenvalues, i]
  rw [← hi]; let v : V → ℝ := ⇑(hA.eigenvectorBasis i)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image (univ : Finset V) (fun w ↦ |v w|) ⟨i, mem_univ i⟩
  have hpos : 0 < |v u₀| := by
    by_contra hle; have hz : |v u₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    exact hA.eigenvectorBasis.orthonormal.ne_zero i <| PiLp.ext fun w ↦
      abs_eq_zero.mp (le_antisymm (hz ▸ hu₀ w (mem_univ w)) (abs_nonneg _))
  refine le_of_mul_le_mul_right ((?_ : |hA.eigenvalues i| * |v u₀| ≤ 1 * |v u₀|)) hpos
  calc |hA.eigenvalues i| * |v u₀| = |(A *ᵥ v) u₀| := by
        rw [hA.mulVec_eigenvectorBasis i, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ w : V, A u₀ w * |v u₀| := by
        simpa [Matrix.mulVec, dotProduct] using (abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun w hw ↦ by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hAds)]
            exact mul_le_mul_of_nonneg_left (hu₀ w hw) (nonneg_of_mem_doublyStochastic hAds)
    _ = 1 * |v u₀| := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hAds u₀]

/-- Largest eigenvalue `eigenvalues₀ 0` of a symmetric doubly stochastic matrix equals `1`. -/
theorem eigenvalues₀_zero_eq_one_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hAds : A ∈ doublyStochastic ℝ V) (hA : A.IsHermitian) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let e : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have he_ne : e ≠ 0 := fun hz ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›; simpa [e] using congrFun (congrArg WithLp.ofLp hz) v₀
  have he_eig : A.toEuclideanLin e = (1 : ℝ) • e := by
    ext v; simpa [e, Matrix.toLpLin_apply] using
      congrFun (mulVec_one_of_mem_doublyStochastic hAds) v
  obtain ⟨k, hk⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).exists_eigenvalues_eq
    finrank_euclideanSpace
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he_eig, he_ne⟩)
  exact le_antisymm (abs_le.mp (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hAds hA
    ⟨0, Fintype.card_pos⟩)).2 (hk ▸ hA.eigenvalues₀_antitone (Fin.zero_le k))

/-- For any doubly stochastic matrix `A`, `symSpectralParam A ≤ 1`. -/
theorem symSpectralParam_le_one_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAds : A ∈ doublyStochastic ℝ V) : symSpectralParam A ≤ 1 := by
  classical
  rw [symSpectralParam_def]; split_ifs with hA
  · by_cases hne : Nonempty {i : Fin (Fintype.card V) // 0 < (i : ℕ)}
    · exact ciSup_le fun i ↦ abs_eigenvalues₀_le_one_of_mem_doublyStochastic hAds hA i.1
    · rw [not_nonempty_iff] at hne; simp
  · exact zero_le_one

/-- For any doubly stochastic matrix `B`, `matrixSpectralParam B ≤ 1`. -/
theorem matrixSpectralParam_le_one_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) : matrixSpectralParam B ≤ 1 := by
  rw [matrixSpectralParam_def]; split_ifs
  · exact symSpectralParam_le_one_of_mem_doublyStochastic hB
  · exact symSpectralParam_le_one_of_mem_doublyStochastic
      ((doublyStochastic ℝ V).mul_mem hB (transpose_mem_doublyStochastic_iff.mpr hB))

/-- Every doubly stochastic matrix is non-expansive on `ℓ₂` under left vector multiplication. -/
theorem sum_sq_vecMul_le_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    ∑ v : V, ((x ᵥ* B) v) ^ 2 ≤ ∑ v : V, (x v) ^ 2 := by
  have hpt : ∀ v : V, ((x ᵥ* B) v) ^ 2 ≤ ∑ u : V, B u v * (x u) ^ 2 := fun v ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
      (fun u ↦ Real.sqrt (B u v)) (fun u ↦ Real.sqrt (B u v) * x u)
    have hnn := fun u ↦ nonneg_of_mem_doublyStochastic hB (i := u) (j := v)
    rw [show ∑ u, Real.sqrt (B u v) * (Real.sqrt (B u v) * x u) = (x ᵥ* B) v by
        simp only [Matrix.vecMul, dotProduct]; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (hnn u), mul_comm],
      show ∑ u, Real.sqrt (B u v) ^ 2 = 1 by
        simpa [Real.sq_sqrt (hnn _)] using sum_col_of_mem_doublyStochastic hB v, one_mul] at hcs
    exact hcs.trans_eq (Finset.sum_congr rfl fun u _ ↦ by rw [mul_pow, Real.sq_sqrt (hnn u)])
  refine (Finset.sum_le_sum fun v _ ↦ hpt v).trans_eq ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ by
    rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hB u, one_mul]

/-- Left multiplication by a doubly stochastic matrix preserves vector sum. -/
theorem sum_vecMul_of_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    ∑ v : V, (x ᵥ* B) v = ∑ v : V, x v := by
  simpa [dotProduct, mulVec_one_of_mem_doublyStochastic hB] using
    (Matrix.dotProduct_mulVec x B 1).symm

private lemma eigenCoord_zero_or_abs_eigenvalue_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hAds : A ∈ doublyStochastic ℝ V) (hA : A.IsHermitian)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) (k : Fin (Fintype.card V)) :
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace).repr (WithLp.toLp 2 x) k = 0 ∨
      |hA.eigenvalues₀ k| ≤ symSpectralParam A := by
  by_cases hk : 0 < (k : ℕ)
  · exact Or.inr (abs_eigenvalues₀_le_symSpectralParam hA hk)
  · have hk0 : k = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos hk); subst hk0
    by_cases hmult : ∃ j : Fin (Fintype.card V), 0 < (j : ℕ) ∧ hA.eigenvalues₀ j = 1
    · obtain ⟨j, hjpos, hjeq⟩ := hmult
      exact Or.inr ((abs_eigenvalues₀_le_one_of_mem_doublyStochastic hAds hA _).trans
        ((by rw [hjeq, abs_one] : (1 : ℝ) = |hA.eigenvalues₀ j|).symm ▸
          abs_eigenvalues₀_le_symSpectralParam hA hjpos))
    · left; push Not at hmult; have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
      let b := hT.eigenvectorBasis finrank_euclideanSpace
      let e : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
      have he_eig : A.toEuclideanLin e = e := by
        ext v; simpa [e, Matrix.toLpLin_apply] using
          congrFun (mulVec_one_of_mem_doublyStochastic hAds) v
      have hrepr : ∀ j : Fin (Fintype.card V), 0 < (j : ℕ) → (b.repr e).ofLp j = 0 :=
        fun j hjpos ↦ by
          have h2 := hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace e j
          change (b.repr (A.toEuclideanLin e)).ofLp j =
            hA.eigenvalues₀ j * (b.repr e).ofLp j at h2
          rw [he_eig] at h2; exact (mul_eq_zero.mp (by linarith)).resolve_left <| sub_ne_zero.mpr
            (lt_of_le_of_ne (abs_le.mp (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hAds hA
              j)).2 (hmult j hjpos)).ne'
      let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      have he_ne : (b.repr e).ofLp i0 ≠ 0 := fun hz ↦ by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hb0 : b.repr e = 0 := PiLp.ext fun j ↦ by
          by_cases hj : j = i0
          · subst hj; exact hz
          · exact hrepr j (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
        simpa [e] using congrFun (congrArg WithLp.ofLp (b.repr.map_eq_zero_iff.mp hb0)) v₀
      have hinner : ⟪b.repr e, b.repr (WithLp.toLp 2 x)⟫_ℝ = 0 := by
        rw [b.repr.inner_map_map, PiLp.inner_apply]; simpa [e] using hx
      rw [PiLp.inner_apply, Finset.sum_eq_single i0 (fun j _ hj ↦ by
        simp [hrepr j (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))]) (by simp)] at hinner
      change (b.repr (WithLp.toLp 2 x)).ofLp i0 = 0
      exact (mul_eq_zero.mp hinner).resolve_right (by simpa using he_ne)

/-- Spectral `ℓ₂`-norm contraction for a symmetric doubly stochastic matrix acting on a mean-zero
vector: `‖A *ᵥ x‖₂² ≤ symSpectralParam A ^ 2 * ‖x‖₂²`. -/
theorem sum_sq_mulVec_le_symSpectralParam_sq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAds : A ∈ doublyStochastic ℝ V) (hA : A.IsSymm)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    ∑ v : V, ((A *ᵥ x) v) ^ 2 ≤ (symSpectralParam A) ^ 2 * ∑ v : V, (x v) ^ 2 := by
  by_cases hne : Nonempty V
  · have hAh : A.IsHermitian := hA; have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAh
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let x' : EuclideanSpace ℝ V := WithLp.toLp 2 x
    rw [show ∑ v : V, ((A *ᵥ x) v) ^ 2 = ‖A.toEuclideanLin x'‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp [x', Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs],
      show ∑ v : V, (x v) ^ 2 = ‖x'‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp [x', Real.norm_eq_abs, sq_abs],
      LinearMap.sq_norm_apply_eq_sum_of_eigenbasis A.toEuclideanLin b
        (hT.apply_eigenvectorBasis finrank_euclideanSpace) x', ← b.sum_sq_norm_inner_right x',
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← b.repr_apply_apply x' k]
    rcases eigenCoord_zero_or_abs_eigenvalue_le hAds hAh hx k with h0 | hle
    · have h0' : (b.repr x').ofLp k = 0 := h0; simp [h0']
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_eq_abs, sq_abs]
      change hAh.eigenvalues₀ k ^ 2 ≤ symSpectralParam A ^ 2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp

/-- Rayleigh-quotient spectral bound for a symmetric doubly stochastic matrix on a mean-zero
vector: `x ⬝ᵥ (A *ᵥ x) ≤ symSpectralParam A * ∑ v, (x v) ^ 2`. -/
theorem dotProduct_mulVec_le_symSpectralParam {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAds : A ∈ doublyStochastic ℝ V) (hA : A.IsSymm)
    {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    x ⬝ᵥ (A *ᵥ x) ≤ symSpectralParam A * ∑ v : V, (x v) ^ 2 := by
  by_cases hne : Nonempty V
  · have hAh : A.IsHermitian := hA; have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAh
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let x' : EuclideanSpace ℝ V := WithLp.toLp 2 x
    rw [show x ⬝ᵥ (A *ᵥ x) = RCLike.re ⟪A.toEuclideanLin x', x'⟫_ℝ by
        simp [x', Matrix.toLpLin_apply, dotProduct, PiLp.inner_apply],
      show ∑ v : V, (x v) ^ 2 = ‖x'‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; simp [x', Real.norm_eq_abs, sq_abs],
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x',
      ← b.sum_sq_norm_inner_right x', Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← b.repr_apply_apply x' k]
    rcases eigenCoord_zero_or_abs_eigenvalue_le hAds hAh hx k with h0 | hle
    · have h0' : (b.repr x').ofLp k = 0 := h0; dsimp only [b]; rw [h0']; simp
    · dsimp only [b]; change hAh.eigenvalues₀ k * ‖(b.repr x').ofLp k‖ ^ 2 ≤ _
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hle) (sq_nonneg _)
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp

/-- Spectral `ℓ₂` contraction for ANY doubly stochastic matrix `B` on a mean-zero vector `x`. -/
theorem sum_sq_vecMul_le_matrixSpectralParam {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    ∑ v : V, ((x ᵥ* B) v) ^ 2 ≤ matrixSpectralParam B * ∑ v : V, (x v) ^ 2 := by
  rw [matrixSpectralParam_def]; split_ifs with hsymm
  · have hvec : x ᵥ* B = B *ᵥ x := by
      ext v; have hBv : ∀ u, B u v = B v u := fun u ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm v) u
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hBv, mul_comm]
    have := symSpectralParam_nonneg B; have := symSpectralParam_le_one_of_mem_doublyStochastic hB
    rw [hvec]; exact (sum_sq_mulVec_le_symSpectralParam_sq hB hsymm hx).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · have heq : ∑ v : V, ((x ᵥ* B) v) ^ 2 = x ⬝ᵥ ((B * Bᵀ) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply,
        Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact dotProduct_mulVec_le_symSpectralParam
      ((doublyStochastic ℝ V).mul_mem hB (transpose_mem_doublyStochastic_iff.mpr hB))
      (Matrix.isSymm_mul_transpose_self B) hx

/-- Iterated `ℓ₂` contraction for powers of a doubly stochastic matrix on mean-zero vectors. -/
theorem sum_sq_vecMul_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B ∈ doublyStochastic ℝ V) {x : V → ℝ} (hx : ∑ v : V, x v = 0) :
    ∀ k : ℕ, ∑ v : V, ((x ᵥ* (B ^ k)) v) ^ 2 ≤
      (matrixSpectralParam B) ^ k * ∑ v : V, (x v) ^ 2
  | 0 => by simp
  | k + 1 => by
    have hsum := (sum_vecMul_of_mem_doublyStochastic
      ((doublyStochastic ℝ V).pow_mem hB k) x).trans hx
    rw [pow_succ, pow_succ', mul_assoc, ← Matrix.vecMul_vecMul]
    exact (sum_sq_vecMul_le_matrixSpectralParam hB hsum).trans
      (mul_le_mul_of_nonneg_left (sum_sq_vecMul_pow_le hB hx k) (matrixSpectralParam_nonneg B))

private noncomputable def centeredBasisVec {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    V → ℝ := fun v ↦ (if v = u then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹

private lemma centeredBasisVec_sum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (u : V) :
    ∑ v : V, centeredBasisVec u v = 0 := by
  simp [centeredBasisVec, sum_sub_distrib, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma centeredBasisVec_sum_sq_le_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (u : V) : ∑ v : V, (centeredBasisVec u v) ^ 2 ≤ 1 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt : ∀ v : V, (centeredBasisVec u v) ^ 2 = (if v = u then (1 : ℝ) else 0) -
      2 * (if v = u then (1 : ℝ) else 0) * (Fintype.card V : ℝ)⁻¹ +
        (Fintype.card V : ℝ)⁻¹ ^ 2 := fun v ↦ by
    by_cases hv : v = u <;> simp [centeredBasisVec, hv]; ring
  simp_rw [hpt, sum_add_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    inv_pow, sum_const, card_univ, nsmul_eq_mul]
  rw [show (1 : ℝ) - 2 * (Fintype.card V : ℝ)⁻¹ +
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2)⁻¹ = 1 - (Fintype.card V : ℝ)⁻¹ by
    field_simp; ring]; exact sub_le_self 1 (by positivity)

private lemma rowDistSqUniform_eq_sum_sq_vecMul {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M ∈ doublyStochastic ℝ V) (u : V) :
    rowDistSqUniform M u = ∑ v : V, ((centeredBasisVec u ᵥ* M) v) ^ 2 := by
  rw [rowDistSqUniform_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.vecMul, dotProduct, centeredBasisVec, sub_mul, sum_sub_distrib, ← mul_sum,
    sum_col_of_mem_doublyStochastic hM v, mul_one, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

/-- Sandwich contraction bound for `rowDistSqUniform (L * M ^ k * R) u`. -/
theorem rowDistSqUniform_mul_pow_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {L M R : Matrix V V ℝ} (hL : L ∈ doublyStochastic ℝ V) (hM : M ∈ doublyStochastic ℝ V)
    (hR : R ∈ doublyStochastic ℝ V) (k : ℕ) (u : V) :
    rowDistSqUniform (L * M ^ k * R) u ≤ (matrixSpectralParam M) ^ k := by
  have : Nonempty V := ⟨u⟩
  have hprod := (doublyStochastic ℝ V).mul_mem
    ((doublyStochastic ℝ V).mul_mem hL ((doublyStochastic ℝ V).pow_mem hM k)) hR
  have hsum : ∑ v : V, (centeredBasisVec u ᵥ* L) v = 0 := by
    rw [sum_vecMul_of_mem_doublyStochastic hL, centeredBasisVec_sum]
  rw [rowDistSqUniform_eq_sum_sq_vecMul hprod u, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  exact (sum_sq_vecMul_le_of_mem_doublyStochastic hR _).trans
    ((sum_sq_vecMul_pow_le hM hsum k).trans <| (mul_le_mul_of_nonneg_left
      ((sum_sq_vecMul_le_of_mem_doublyStochastic hL _).trans (centeredBasisVec_sum_sq_le_one u))
      (pow_nonneg (matrixSpectralParam_nonneg M) k)).trans_eq (mul_one _))

end SpectralContraction

section BalancingCircuitDecay

private lemma matrixProdFrom_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A₁ A₂ : ℕ → Matrix V V ℝ} {s₁ s₂ : ℕ} :
    ∀ len : ℕ, (∀ k < len, A₁ (s₁ + k) = A₂ (s₂ + k)) →
      matrixProdFrom A₁ s₁ len = matrixProdFrom A₂ s₂ len
  | 0, _ => by simp
  | len + 1, h => by
    rw [matrixProdFrom_succ, matrixProdFrom_succ, matrixProdFrom_congr len fun k hk ↦
      h k (Nat.lt_succ_of_lt hk), h len (Nat.lt_succ_self len)]

private lemma matrixProd_periodic_shift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ)
    {a : ℕ} (ha : 1 ≤ a) (b q : ℕ) :
    matrixProd (fun s ↦ balancingMatrix (M s)) (q * Δ + a) (q * Δ + b) =
      matrixProd (fun s ↦ balancingMatrix (M s)) a b := by
  by_cases hab : a ≤ b
  · simp only [matrixProd_def, hab, Nat.add_le_add_left hab (q * Δ), ↓reduceIte,
      show q * Δ + b - (q * Δ + a) + 1 = b - a + 1 by omega]
    refine matrixProdFrom_congr (b - a + 1) fun k _ ↦ ?_
    congr 1; rw [show q * Δ + a + k = a + k + q * Δ by omega]
    exact hM.periodic_add_mul (ha.trans (Nat.le_add_right a k)) q
  · simp [matrixProd_of_lt, Nat.lt_of_not_ge hab,
      Nat.add_lt_add_left (Nat.lt_of_not_ge hab) (q * Δ)]

private lemma matrixProd_balancingCircuit_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ) :
    ∀ t : ℕ, matrixProd (fun s ↦ balancingMatrix (M s)) 1 (t * Δ) =
      (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) ^ t
  | 0 => by simp
  | t + 1 => by
    rw [Nat.succ_mul, ← matrixProd_mul_matrixProd _ (m := t * Δ) (by omega) (by omega),
      matrixProd_balancingCircuit_mul hM t, pow_succ]
    congr 1; exact matrixProd_periodic_shift hM le_rfl Δ t

/-- Lemma 22 (`Camera-Ready-arXiv-long.tex:2416-2421`):
`rowDistSqUniform M^[1, t*Δ] u ≤ λ(M^[1,Δ]) ^ t`. -/
theorem rowDistSqUniform_balancingCircuit_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : ℕ → Subgraph G} {Δ : ℕ}
    (hM : IsBalancingCircuitModel M Δ) (t : ℕ) (u : V) :
    rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) 1 (t * Δ)) u ≤
      (matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)) ^ t := by
  have hM' := (isBalancingCircuitModel_iff M Δ).mp hM
  rw [show matrixProd (fun s ↦ balancingMatrix (M s)) 1 (t * Δ) =
    1 * (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) ^ t * 1 by
    rw [matrixProd_balancingCircuit_mul hM t, one_mul, mul_one]]
  exact rowDistSqUniform_mul_pow_mul_le (doublyStochastic ℝ V).one_mem
    (matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM'.2.1 s)) 1 Δ)
    (doublyStochastic ℝ V).one_mem t u

/-- Arbitrary-window variant of Lemma 22 (`Camera-Ready-arXiv-long.tex:2416-2421`): over
`[a + 1, a + L]` with `L ≥ k * Δ + Δ - 1`, `rowDistSqUniform M^[a+1, a+L] u ≤ λ(M^[1,Δ]) ^ k`. -/
theorem rowDistSqUniform_balancingCircuit_window_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : ℕ → Subgraph G} {Δ : ℕ}
    (hM : IsBalancingCircuitModel M Δ) (a k L : ℕ) (hL : k * Δ + Δ - 1 ≤ L) (u : V) :
    rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) (a + 1) (a + L)) u ≤
      (matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)) ^ k := by
  have hM' := (isBalancingCircuitModel_iff M Δ).mp hM
  let A : ℕ → Matrix V V ℝ := fun s ↦ balancingMatrix (M s)
  have hAds : ∀ s, A s ∈ doublyStochastic ℝ V :=
    fun s ↦ balancingMatrix_mem_doublyStochastic (hM'.2.1 s)
  let q := (a + Δ - 1) / Δ; let m₁ := q * Δ; let m₂ := m₁ + k * Δ
  have hdiv : q * Δ + (a + Δ - 1) % Δ = a + Δ - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (a + Δ - 1) Δ
  have hmod := Nat.mod_lt (a + Δ - 1) hM'.1; have hΔ1 := hM'.1
  have ha_le_m₁ : a ≤ m₁ := by dsimp [m₁]; omega
  have hm₂_le : m₂ ≤ a + L := by dsimp [m₂, m₁]; omega
  rw [← matrixProd_mul_matrixProd A (m := m₂) ((Nat.succ_le_succ ha_le_m₁).trans
      (Nat.add_le_add_right (Nat.le_add_right m₁ _) 1)) hm₂_le,
    ← matrixProd_mul_matrixProd A (m := m₁) (Nat.succ_le_succ ha_le_m₁) (Nat.le_add_right m₁ _),
    show matrixProd A (m₁ + 1) m₂ = (matrixProd A 1 Δ) ^ k by
      rw [show matrixProd A (m₁ + 1) m₂ = matrixProd A 1 (k * Δ) by
        simpa [m₁, m₂, add_comm, add_left_comm, add_assoc] using
          matrixProd_periodic_shift hM le_rfl (k * Δ) q, matrixProd_balancingCircuit_mul hM k]]
  exact rowDistSqUniform_mul_pow_mul_le (matrixProd_mem_doublyStochastic hAds _ _)
    (matrixProd_mem_doublyStochastic hAds 1 Δ) (matrixProd_mem_doublyStochastic hAds _ _) k u

/-- Shifted `(k + 1)`-period variant of Lemma 22 used in Corollary 2
(`Camera-Ready-arXiv-long.tex:2277-2282, 2416-2421`). -/
theorem rowDistSqUniform_balancingCircuit_shift_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : ℕ → Subgraph G} {Δ : ℕ}
    (hM : IsBalancingCircuitModel M Δ) (a k : ℕ) (u : V) :
    rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) (a + 1) (a + (k + 1) * Δ)) u ≤
      (matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)) ^ k :=
  rowDistSqUniform_balancingCircuit_window_le hM a k ((k + 1) * Δ)
    (by rw [Nat.add_mul, one_mul]; exact Nat.sub_le _ _) u

end BalancingCircuitDecay

section RandomMatchingDecay

private lemma sum_ite_adj_eq_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (f : V → ℝ) :
    ∑ v : V, (if G.Adj u v then f v else 0) = ∑ v ∈ G.neighborFinset u, f v := by
  classical
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl

private lemma sum_neighborFinset_comm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v = ∑ u : V, ∑ v ∈ G.neighborFinset u, f v u := by
  classical
  have h : ∀ g : V → V → ℝ, ∑ u : V, ∑ v ∈ G.neighborFinset u, g u v =
      ∑ u : V, ∑ v : V, (if G.Adj u v then g u v else 0) := fun g ↦
    Finset.sum_congr rfl fun u _ ↦ (sum_ite_adj_eq_neighborFinset G u (g u)).symm
  rw [h, h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]

private lemma diffusionMatrix_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    diffusionMatrix G Δ u v = (if G.Adj u v then (2 * (Δ : ℝ))⁻¹ else 0) +
      (if u = v then 1 - (G.degree u : ℝ) / (2 * (Δ : ℝ)) else 0) := by
  by_cases hadj : G.Adj u v <;> by_cases heq : u = v
  · subst heq; exact absurd hadj (G.loopless.irrefl _)
  · simp [diffusionMatrix_apply, hadj, heq]
  · subst heq; simp [diffusionMatrix_apply]
  · simp [diffusionMatrix_apply, hadj, heq]

/-- The diffusion matrix `diffusionMatrix G Δ` is symmetric. -/
theorem diffusionMatrix_isSymm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : (diffusionMatrix G Δ).IsSymm := by
  classical
  ext u v; simp only [Matrix.transpose_apply, diffusionMatrix_apply]
  by_cases huv : G.Adj v u
  · simp [huv, huv.symm]
  · by_cases heq : v = u
    · subst heq; simp
    · simp [huv, mt SimpleGraph.Adj.symm huv, heq, Ne.symm heq]

/-- When `0 < Δ` and every vertex has degree at most `Δ`, `diffusionMatrix G Δ` is doubly
stochastic. -/
theorem diffusionMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 0 < Δ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) : diffusionMatrix G Δ ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]; have hΔr : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hrow : ∀ u : V, ∑ v : V, diffusionMatrix G Δ u v = 1 := fun u ↦ by
    simp_rw [diffusionMatrix_split G Δ u, Finset.sum_add_distrib, sum_ite_adj_eq_neighborFinset,
      Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, Finset.sum_ite_eq,
      mem_univ, ite_true]; field_simp; ring
  refine ⟨fun u v ↦ ?_, hrow, fun v ↦ ?_⟩
  · simp only [diffusionMatrix_apply]; split_ifs
    · positivity
    · have hd : (G.degree u : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg u)
      linarith [(div_le_one (by positivity : (0 : ℝ) < 2 * (Δ : ℝ))).mpr (by linarith)]
    · rfl
  · simp_rw [show ∀ u, diffusionMatrix G Δ u v = diffusionMatrix G Δ v u from fun u ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm G Δ) v) u]
    exact hrow v

/-- Dirichlet quadratic form identity for `1 - diffusionMatrix G Δ`. -/
theorem diffusionMatrix_dirichlet_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (y : V → ℝ) :
    y ⬝ᵥ ((1 - diffusionMatrix G Δ) *ᵥ y) = (1 / (2 * (Δ : ℝ))) * ((1 / 2 : ℝ) *
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2) := by
  have hstep : ∀ u : V, ((1 - diffusionMatrix G Δ) *ᵥ y) u =
      (1 / (2 * (Δ : ℝ))) * ∑ v ∈ G.neighborFinset u, (y u - y v) := fun u ↦ by
    have hsum : ∑ v : V, diffusionMatrix G Δ u v * y v = (1 - (G.degree u : ℝ) / (2 * (Δ : ℝ))) *
        y u + ∑ v ∈ G.neighborFinset u, (2 * (Δ : ℝ))⁻¹ * y v := by
      simp_rw [diffusionMatrix_split G Δ u, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        sum_ite_adj_eq_neighborFinset, Finset.sum_ite_eq, mem_univ, ite_true]; ring
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec]
    simp only [dotProduct] at hsum ⊢; rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, one_div]; ring
  calc y ⬝ᵥ ((1 - diffusionMatrix G Δ) *ᵥ y)
      = (1 / (2 * (Δ : ℝ))) * ∑ u : V, ∑ v ∈ G.neighborFinset u, y u * (y u - y v) := by
        simp only [dotProduct, hstep, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (1 / (2 * (Δ : ℝ))) * ((1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ G.neighborFinset u,
          y u * (y u - y v) + ∑ u : V, ∑ v ∈ G.neighborFinset u, y v * (y v - y u))) := by
        rw [← sum_neighborFinset_comm G (fun u v ↦ y u * (y u - y v))]; ring
    _ = (1 / (2 * (Δ : ℝ))) * ((1 / 2 : ℝ) *
          ∑ u : V, ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2) := by
        congr 2; simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sq_sub_sum_sq_vecMul_balancingMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Subgraph G} [DecidableRel M.Adj]
    (hM : M.IsMatching) (y : V → ℝ) :
    ∑ v : V, (y v) ^ 2 - ∑ v : V, ((y ᵥ* balancingMatrix M) v) ^ 2 = (1 / 4 : ℝ) *
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (if M.Adj u v then (y u - y v) ^ 2 else 0) := by
  classical
  let f : V → V → ℝ :=
    fun u v ↦ if M.Adj u v then 3 * (y u) ^ 2 - 2 * y u * y v - (y v) ^ 2 else 0
  have hterm : ∀ u, (y u) ^ 2 - ((y ᵥ* balancingMatrix M) u) ^ 2 =
      (1 / 4 : ℝ) * ∑ v ∈ G.neighborFinset u, f u v := fun u ↦ by
    by_cases hu : u ∈ M.support
    · obtain ⟨w, hw, huniq⟩ := matching_partner_exists_unique hM hu
      have hrow : (y ᵥ* balancingMatrix M) u = (y u + y w) / 2 := by
        simp only [Matrix.vecMul, dotProduct]
        rw [← Finset.add_sum_erase _ _ (mem_univ u),
          ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨(M.adj_sub hw).ne.symm, mem_univ w⟩),
          Finset.sum_eq_zero (fun k hk ↦ by
            rw [balancingMatrix_of_ne_of_not_adj (mem_erase.mp (mem_erase.mp hk).2).1
              (fun h ↦ (mem_erase.mp hk).1 (huniq k h.symm)), mul_zero]),
          add_zero, balancingMatrix_self_of_mem hu, balancingMatrix_of_adj hw.symm]; ring
      rw [hrow, Finset.sum_eq_single w (fun v _ hvw ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (huniq v h) hvw) (fun h ↦ absurd ((SimpleGraph.mem_neighborFinset G u w).mpr
          (M.adj_sub hw)) h)]; simp [hw]; ring
    · have hrow : (y ᵥ* balancingMatrix M) u = y u := by
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single u (fun k _ hku ↦ by
          rw [balancingMatrix_of_ne_of_not_adj hku
            fun h ↦ hu ((Subgraph.mem_support M).mpr ⟨k, h.symm⟩), mul_zero]) (by simp),
          balancingMatrix_self_of_not_mem hu, mul_one]
      rw [hrow, Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ((Subgraph.mem_support M).mpr ⟨v, h⟩) hu]; ring
  rw [← Finset.sum_sub_distrib]; simp_rw [hterm, ← Finset.mul_sum]
  have hcomm : ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v = ∑ u : V, ∑ v ∈ G.neighborFinset u,
      (if M.Adj u v then 3 * (y v) ^ 2 - 2 * y v * y u - (y u) ^ 2 else 0) :=
    (sum_neighborFinset_comm G f).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [f, M.adj_comm])
  have h2 : 2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v =
      2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, (if M.Adj u v then (y u - y v) ^ 2 else 0) := by
    rw [two_mul]; nth_rw 2 [hcomm]; simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp [f]; split_ifs <;> ring
  linarith

private lemma finite_subgraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurableSingletonClass_pi {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) :=
  ⟨fun g ↦ (show ({g} : Set (ι → α)) = Set.pi Set.univ fun i ↦ {g i} by
    ext x; simp [funext_iff]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩

private lemma measurable_of_finite_dom {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma integrable_comp_subgraph {V ι Ω : Type*} [Finite V] [Finite ι] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : ι → Ω → Subgraph G}
    (hg : ∀ i, Measurable (g i)) (φ : (ι → Subgraph G) → ℝ) :
    Integrable (fun ω ↦ φ (fun i ↦ g i ω)) P := by
  have := finite_subgraph G; have := Fintype.ofFinite (ι → Subgraph G)
  have := measurableSingletonClass_pi (ι := ι) (α := Subgraph G)
  exact Integrable.of_bound
    ((measurable_of_finite_dom φ).comp (Measurable.of_eval hg)).aestronglyMeasurable
    (∑ x : ι → Subgraph G, |φ x|) <| Filter.Eventually.of_forall fun ω ↦
      (Real.norm_eq_abs _).symm ▸
        Finset.single_le_sum (fun x _ ↦ abs_nonneg (φ x)) (mem_univ (fun i ↦ g i ω))

/-- Single-round expected `ℓ₂` energy contraction for a random matching step on any mean-zero
vector `y`. -/
theorem expected_rowDistSqUniform_step_le {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ms : Ω → Subgraph G} (hMs_match : ∀ ω, (Ms ω).IsMatching) (hMs_meas : Measurable Ms)
    {Δ : ℕ} (hΔ : 0 < Δ) (hdeg : ∀ u : V, G.degree u ≤ Δ) {pMin : ℝ} (hpMin0 : 0 ≤ pMin)
    (hpMin : ∀ {u v : V}, G.Adj u v → pMin ≤ P.real {ω | (Ms ω).Adj u v})
    {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    ∫ ω, ∑ v : V, ((y ᵥ* balancingMatrix (Ms ω)) v) ^ 2 ∂P ≤
      (1 - pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ))) *
        ∑ v : V, (y v) ^ 2 := by
  classical
  have := finite_subgraph G
  have hm : ∀ u v : V, MeasurableSet {ω | (Ms ω).Adj u v} := fun u v ↦
    hMs_meas (Set.toFinite {H : Subgraph G | H.Adj u v}).measurableSet
  have hi : ∀ u v, Integrable ({ω' | (Ms ω').Adj u v}.indicator (fun _ ↦ (y u - y v) ^ 2)) P :=
    fun u v ↦ (integrable_const _).indicator (hm u v)
  have hint_eq : ∫ ω, ∑ v : V, ((y ᵥ* balancingMatrix (Ms ω)) v) ^ 2 ∂P = (∑ v : V, (y v) ^ 2) -
      (1 / 4 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
        P.real {ω' | (Ms ω').Adj u v} * (y u - y v) ^ 2 := by
    have hpt : ∀ ω, ∑ v : V, ((y ᵥ* balancingMatrix (Ms ω)) v) ^ 2 = (∑ v : V, (y v) ^ 2) -
        (1 / 4 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ({ω' | (Ms ω').Adj u v}.indicator (fun _ ↦ (y u - y v) ^ 2) ω) := fun ω ↦ by
      have h := sum_sq_sub_sum_sq_vecMul_balancingMatrix G (hMs_match ω) y
      change ∑ v, (y v) ^ 2 - ∑ v, ((y ᵥ* balancingMatrix (Ms ω)) v) ^ 2 = (1 / 4 : ℝ) *
        ∑ u, ∑ v ∈ G.neighborFinset u,
          {ω' | (Ms ω').Adj u v}.indicator (fun _ ↦ (y u - y v) ^ 2) ω at h; linarith
    simp_rw [hpt]; rw [integral_sub (integrable_const _) (Integrable.const_mul
        (integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hi u v) _),
      integral_const, smul_eq_mul, show P.real Set.univ = 1 by simp [measureReal_def], one_mul,
      integral_const_mul, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hi u v]
    congr 2; refine Finset.sum_congr rfl fun u _ ↦ (integral_finsetSum _ fun v _ ↦
      hi u v).trans (Finset.sum_congr rfl fun v _ ↦ by
      rw [integral_indicator_const _ (hm u v), smul_eq_mul])
  have hlower : pMin * (Δ : ℝ) * (y ⬝ᵥ ((1 - diffusionMatrix G Δ) *ᵥ y)) ≤ (1 / 4 : ℝ) *
      ∑ u : V, ∑ v ∈ G.neighborFinset u, P.real {ω' | (Ms ω').Adj u v} * (y u - y v) ^ 2 := by
    have hΔ0 : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
    rw [mul_assoc, show (Δ : ℝ) * (y ⬝ᵥ ((1 - diffusionMatrix G Δ) *ᵥ y)) =
        (1 / 4 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2 by
      rw [diffusionMatrix_dirichlet_eq G Δ y]; field_simp; ring,
      show pMin * ((1 / 4 : ℝ) * ∑ u, ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2) = (1 / 4 : ℝ) *
        ∑ u, ∑ v ∈ G.neighborFinset u, pMin * (y u - y v) ^ 2 by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_right (hpMin ((SimpleGraph.mem_neighborFinset G u v).mp hv))
        (sq_nonneg _)) (by positivity)
  have hspec : (1 - symSpectralParam (diffusionMatrix G Δ)) * ∑ v : V, (y v) ^ 2 ≤
      y ⬝ᵥ ((1 - diffusionMatrix G Δ) *ᵥ y) := by
    have hle := dotProduct_mulVec_le_symSpectralParam
      (diffusionMatrix_mem_doublyStochastic hΔ hdeg) (diffusionMatrix_isSymm G Δ) hy
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      show y ⬝ᵥ y = ∑ v : V, (y v) ^ 2 by simp [dotProduct, sq]]; linarith
  linarith [mul_le_mul_of_nonneg_left hspec (mul_nonneg hpMin0 (Nat.cast_nonneg Δ))]

private noncomputable def restrictedBalancingProd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (t : ℕ) (f : Finset.Icc 1 t → Subgraph G) : Matrix V V ℝ :=
  matrixProd (fun s ↦ if hs : s ∈ Finset.Icc 1 t then balancingMatrix (f ⟨s, hs⟩) else 1) 1 t

private lemma restrictedBalancingProd_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (t : ℕ) :
    restrictedBalancingProd t (fun i ↦ M i.1) =
      matrixProd (fun s ↦ balancingMatrix (M s)) 1 t := by
  by_cases ht : 1 ≤ t
  · simp only [restrictedBalancingProd, matrixProd_def, ht, ↓reduceIte]
    refine matrixProdFrom_congr (t - 1 + 1) fun k hk ↦ ?_
    have hmem : 1 + k ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩; simp [hmem]
  · simp [restrictedBalancingProd, matrixProd_of_lt, Nat.lt_of_not_ge ht]

private lemma measurable_rowDistSqUniform_balancing {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hM : ∀ t, Measurable (M t))
    (t : ℕ) (u : V) :
    Measurable (fun ω ↦
      rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u) := by
  have := finite_subgraph G
  have := measurableSingletonClass_pi (ι := Finset.Icc 1 t) (α := Subgraph G)
  rw [show (fun ω ↦ rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u) =
      (fun f : Finset.Icc 1 t → Subgraph G ↦ rowDistSqUniform (restrictedBalancingProd t f) u) ∘
        (fun ω i ↦ M i.1 ω) from funext fun ω ↦
    congrArg (rowDistSqUniform · u) (restrictedBalancingProd_eq (fun s ↦ M s ω) t).symm]
  exact (measurable_of_finite_dom _).comp (Measurable.of_eval fun i ↦ hM i.1)

private lemma integral_comp_indep_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (F : α → β → ℝ) (G : α → ℝ) (hFG : ∀ ω', ∫ ω, F (X ω') (Y ω) ∂P ≤ G (X ω')) :
    ∫ ω, F (X ω) (Y ω) ∂P ≤ ∫ ω', G (X ω') ∂P := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  let ind : α → Ω → ℝ := fun a ↦ {ω | X ω = a}.indicator (fun _ ↦ (1 : ℝ))
  have hi : ∀ a, Integrable (ind a) P := fun a ↦
    (integrable_const _).indicator (hX (measurableSet_singleton a))
  have hFY_int : ∀ a, Integrable (fun ω ↦ F a (Y ω)) P := fun a ↦
    Integrable.of_bound ((measurable_of_finite_dom (F a)).comp hY).aestronglyMeasurable
      (∑ b : β, |F a b|) <| Filter.Eventually.of_forall fun ω ↦
        (Real.norm_eq_abs _).symm ▸ Finset.single_le_sum (fun b _ ↦ abs_nonneg (F a b))
          (mem_univ (Y ω))
  have hindep : ∀ a, IndepFun (ind a) (fun ω ↦ F a (Y ω)) P := fun a ↦
    hXY.comp (measurable_const.indicator (measurableSet_singleton a))
      (measurable_of_finite_dom (F a))
  have hsum : ∀ (φ : α → ℝ) (ω : Ω), φ (X ω) = ∑ a : α, ind a ω * φ a := fun φ ω ↦ by
    rw [Finset.sum_eq_single (X ω) (fun a _ ha ↦ by simp [ind, Ne.symm ha]) (by simp)]; simp [ind]
  calc ∫ ω, F (X ω) (Y ω) ∂P
      = ∑ a : α, ∫ ω, ind a ω * F a (Y ω) ∂P := by
        simp_rw [fun ω ↦ hsum (fun a ↦ F a (Y ω)) ω]
        exact integral_finsetSum _ fun a _ ↦ (hindep a).integrable_mul (hi a) (hFY_int a)
    _ = ∑ a : α, (∫ ω, ind a ω ∂P) * ∫ ω, F a (Y ω) ∂P := Finset.sum_congr rfl fun a _ ↦
        (hindep a).integral_fun_mul_eq_mul_integral
          (hi a).aestronglyMeasurable (hFY_int a).aestronglyMeasurable
    _ ≤ ∑ a : α, (∫ ω, ind a ω ∂P) * G a := Finset.sum_le_sum fun a _ ↦ by
        by_cases ha : ∃ ω₀, X ω₀ = a
        · obtain ⟨ω₀, rfl⟩ := ha
          exact mul_le_mul_of_nonneg_left (hFG ω₀)
            (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        · push Not at ha
          have hz : ∫ ω, ind a ω ∂P = 0 := integral_eq_zero_of_ae
            (Filter.Eventually.of_forall fun ω ↦ by simp [ind, ha ω])
          simp [hz]
    _ = ∫ ω', G (X ω') ∂P := by
        simp_rw [fun ω' ↦ hsum G ω', ← integral_mul_const]
        exact (integral_finsetSum _ fun a _ ↦ (hi a).mul_const _).symm

private lemma expected_sum_sq_vecMul_matrixProd_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [DecidableRel G.Adj]
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsRandomMatchingModel M pMin P) {Δ : ℕ} (hΔ : 0 < Δ) (hdeg : ∀ u : V, G.degree u ≤ Δ)
    (hstep_nn : 0 ≤ 1 - pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ)))
    {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    ∀ t : ℕ, ∫ ω, ∑ v : V, ((y ᵥ* matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) v) ^ 2 ∂P ≤
      (1 - pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ))) ^ t *
        ∑ v : V, (y v) ^ 2
  | 0 => by simp
  | t + 1 => by
    classical
    have := finite_subgraph G
    have := measurableSingletonClass_pi (ι := Finset.Icc 1 t) (α := Subgraph G)
    have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
    let α : ℝ := pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ))
    have hind : IndepFun (fun ω (i : Finset.Icc 1 t) ↦ M i.1 ω) (M (t + 1)) P := by
      simpa [Function.comp_def] using (hMr.2.2.1.indepFun_finset (Finset.Icc 1 t) {t + 1}
        (Finset.disjoint_singleton_right.mpr (by simp)) hMr.2.1).comp measurable_id
        (measurable_pi_apply (⟨t + 1, mem_singleton_self _⟩ : ({t + 1} : Finset ℕ)))
    let F : (Finset.Icc 1 t → Subgraph G) → Subgraph G → ℝ :=
      fun f H ↦ ∑ v : V, (((y ᵥ* restrictedBalancingProd t f) ᵥ* balancingMatrix H) v) ^ 2
    let Gf : (Finset.Icc 1 t → Subgraph G) → ℝ :=
      fun f ↦ (1 - α) * ∑ v : V, ((y ᵥ* restrictedBalancingProd t f) v) ^ 2
    have hstep := integral_comp_indep_le (Measurable.of_eval fun i ↦ hMr.2.1 i.1)
      (hMr.2.1 (t + 1)) hind F Gf fun ω' ↦ by
      simp only [F, Gf, restrictedBalancingProd_eq (fun s ↦ M s ω') t]
      exact expected_rowDistSqUniform_step_le (hMr.1 (t + 1)) (hMr.2.1 (t + 1)) hΔ hdeg
        hMr.2.2.2.1.le (fun {u v} huv ↦ hMr.2.2.2.2 (t + 1) huv)
        ((sum_vecMul_of_mem_doublyStochastic (matrixProd_mem_doublyStochastic
          (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.1 s ω')) 1 t) y).trans hy)
    have hL : (fun ω ↦ ∑ v : V,
          ((y ᵥ* matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 (t + 1)) v) ^ 2) =
        fun ω ↦ F (fun i ↦ M i.1 ω) (M (t + 1) ω) := funext fun ω ↦ by
      simp only [F, restrictedBalancingProd_eq (fun s ↦ M s ω) t]
      rw [matrixProd_succ_right _ (by omega), ← Matrix.vecMul_vecMul]
    have hR : (fun ω' ↦ Gf (fun i ↦ M i.1 ω')) = fun ω' ↦
        (1 - α) * ∑ v : V, ((y ᵥ* matrixProd (fun s ↦ balancingMatrix (M s ω')) 1 t) v) ^ 2 :=
      funext fun ω' ↦ by simp only [Gf, restrictedBalancingProd_eq (fun s ↦ M s ω') t]
    rw [← hL, hR, integral_const_mul] at hstep
    exact hstep.trans <| (mul_le_mul_of_nonneg_left
      (expected_sum_sq_vecMul_matrixProd_le hM hΔ hdeg hstep_nn hy t) hstep_nn).trans_eq
      (by ring)

/-- Lemma 23 (`Camera-Ready-arXiv-long.tex:2423-2428`): in the random matching
model on a graph of max degree `Δ`, for every node `u` and round `t ≥ 1`,
`P[ ‖M^[1,t]_{u,.} - 1/n‖₂² ≤ exp(-(pMin * Δ / 2)(1 - λ(P))t) ] ≥ 1 - exp(...)`. -/
theorem prob_rowDistSqUniform_randomMatching_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [DecidableRel G.Adj]
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsRandomMatchingModel M pMin P) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) (u : V) {t : ℕ} (_ht : 1 ≤ t) :
    P.real {ω | rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u ≤
        Real.exp (-(pMin * (Δ : ℝ) / 2) *
          (1 - symSpectralParam (diffusionMatrix G Δ)) * (t : ℝ))} ≥
      1 - Real.exp (-(pMin * (Δ : ℝ) / 2) *
        (1 - symSpectralParam (diffusionMatrix G Δ)) * (t : ℝ)) := by
  classical
  have : Nonempty V := ⟨u⟩; have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
  let α : ℝ := pMin * (Δ : ℝ) * (1 - symSpectralParam (diffusionMatrix G Δ))
  let ε : ℝ := Real.exp (-(pMin * (Δ : ℝ) / 2) *
    (1 - symSpectralParam (diffusionMatrix G Δ)) * (t : ℝ))
  let X : Ω → ℝ := fun ω ↦ rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u
  have hX_meas : Measurable X := measurable_rowDistSqUniform_balancing hMr.2.1 t u
  by_cases hcard : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hcard1 : Fintype.card V = 1 := le_antisymm hcard Fintype.card_pos
    have heq0 : ∀ ω, X ω = 0 := fun ω ↦ by
      have hcol : matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t u u = 1 := by
        simpa [Fintype.sum_subsingleton _ u] using sum_row_of_mem_doublyStochastic
          (matrixProd_mem_doublyStochastic
            (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.1 s ω)) 1 t) u
      simp only [X, rowDistSqUniform_apply, hcard1, Nat.cast_one, inv_one]
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [Subsingleton.elim v u, hcol, sub_self, sq_eq_zero_iff]
    rw [show {ω | X ω ≤ ε} = Set.univ from Set.eq_univ_of_forall fun ω ↦ by
      change X ω ≤ ε; rw [heq0]; exact (Real.exp_pos _).le,
      show P.real Set.univ = 1 by simp [measureReal_def]]
    linarith [Real.exp_pos (-(pMin * (Δ : ℝ) / 2) *
      (1 - symSpectralParam (diffusionMatrix G Δ)) * (t : ℝ))]
  · obtain ⟨u₀, v₀, huv⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_not_ge hcard)
    have hstep_nn : 0 ≤ 1 - α := by
      let z : V → ℝ := fun w ↦ (if w = u₀ then (1 : ℝ) else 0) - (if w = v₀ then 1 else 0)
      have hz_pos : 0 < ∑ w : V, (z w) ^ 2 :=
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨u₀, mem_univ _, by simp [z, huv]⟩
      exact nonneg_of_mul_nonneg_left ((integral_nonneg fun ω ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
          (expected_rowDistSqUniform_step_le (hMr.1 0) (hMr.2.1 0) hΔ hdeg hMr.2.2.2.1.le
            (fun {a b} hab ↦ hMr.2.2.2.2 0 hab) (y := z) (by simp [z, sum_sub_distrib]))) hz_pos
    have hX_int : Integrable X P := by
      let φX : (Finset.Icc 1 t → Subgraph G) → ℝ :=
        fun f ↦ rowDistSqUniform (restrictedBalancingProd t f) u
      rw [show X = fun ω ↦ φX (fun i ↦ M i.1 ω) from
        funext fun ω ↦ by simp only [φX, X, restrictedBalancingProd_eq (fun s ↦ M s ω) t]]
      exact integrable_comp_subgraph P (fun i ↦ hMr.2.1 i.1) φX
    have hEX : ∫ ω, X ω ∂P ≤ Real.exp (-α * (t : ℝ)) := by
      simp_rw [show ∀ ω, X ω = ∑ v : V, ((centeredBasisVec u ᵥ*
          matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) v) ^ 2 from fun ω ↦
        rowDistSqUniform_eq_sum_sq_vecMul (matrixProd_mem_doublyStochastic
          (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.1 s ω)) 1 t) u]
      have hpow : (1 - α) ^ t ≤ Real.exp (-α * (t : ℝ)) :=
        (pow_le_pow_left₀ hstep_nn
          (by linarith [Real.add_one_le_exp (-α)] : 1 - α ≤ Real.exp (-α)) t).trans_eq
          (by rw [← Real.exp_nat_mul, mul_comm])
      exact (expected_sum_sq_vecMul_matrixProd_le hM hΔ hdeg hstep_nn (centeredBasisVec_sum u)
        t).trans <| ((mul_le_mul_of_nonneg_left (centeredBasisVec_sum_sq_le_one u)
          (pow_nonneg hstep_nn t)).trans_eq (mul_one _)).trans hpow
    have hε_pos : 0 < ε := Real.exp_pos _
    have hsub_compl : {ω | X ω ≤ ε}ᶜ ⊆ {ω | ε ≤ X ω} := fun ω hω ↦
      (not_le.mp (show ¬ X ω ≤ ε from hω)).le
    have hnn_X : ∀ ω, 0 ≤ X ω := fun ω ↦ by
      dsimp only [X]; rw [rowDistSqUniform_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcompl_le : P.real {ω | X ω ≤ ε}ᶜ ≤ ε := le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub_compl) hε_pos.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn_X) hX_int ε).trans
          (hEX.trans_eq (by rw [← Real.exp_add]; congr 1; simp only [α]; ring)))) hε_pos
    have hcompl_eq : P.real {ω | X ω ≤ ε}ᶜ = 1 - P.real {ω | X ω ≤ ε} := by
      have h := measureReal_compl (hX_meas (measurableSet_Iic (a := ε))) (μ := P)
      rw [probReal_univ] at h; exact h
    change 1 - ε ≤ P.real {ω | X ω ≤ ε}; linarith

/-- Theorem `tauCount:RM`: in the random matching model on a graph of max
degree `Δ` with `λ(P) < 1`, for `K ≥ 1` and
`t = ⌈8 / (Δ * pMin * (1 - λ(P))) * log(4 * K * n²)⌉`, the matching sequence is
`(K, 1/(2n))`-smoothing with probability at least `1 - n⁻¹`. -/
theorem prob_isSmoothingSeq_randomMatching {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [DecidableRel G.Adj]
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Ω → Subgraph G} {pMin : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : IsRandomMatchingModel M pMin P) {Δ : ℕ} (hΔ : 0 < Δ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ)
    (hlam : symSpectralParam (diffusionMatrix G Δ) < 1) {K : ℝ} (hK : 1 ≤ K) :
    let t := Nat.ceil (8 / ((Δ : ℝ) * pMin * (1 - symSpectralParam (diffusionMatrix G Δ))) *
      Real.log (4 * K * (Fintype.card V : ℝ) ^ 2))
    P.real {ω | IsSmoothingSeq (fun s ↦ M s ω) t K (1 / (2 * (Fintype.card V : ℝ)))} ≥
      1 - (Fintype.card V : ℝ)⁻¹ := by
  intro t; have hMr := (isRandomMatchingModel_iff M pMin P).mp hM
  set n : ℝ := (Fintype.card V : ℝ); set lam : ℝ := symSpectralParam (diffusionMatrix G Δ)
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := V)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam; have hp0 : pMin ≠ 0 := hMr.2.2.2.1.ne'
  set c : ℝ := 4 * K * n ^ 2; have hc4 : 4 ≤ c := by dsimp [c]; nlinarith
  have hc_pos : 0 < c := by linarith
  have ht1 : 1 ≤ t := Nat.ceil_pos.mpr (mul_pos (div_pos (by norm_num)
    (mul_pos (mul_pos (Nat.cast_pos.mpr hΔ) hMr.2.2.2.1) h1lam)) (Real.log_pos (by linarith)))
  set r : ℝ := (pMin * (Δ : ℝ) / 2) * (1 - lam) * (t : ℝ)
  have hr_ge : 4 * Real.log c ≤ r := by
    have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil _ : _ ≤ (t : ℝ))
      (mul_nonneg (div_nonneg (mul_nonneg hMr.2.2.2.1.le (Nat.cast_nonneg Δ)) zero_le_two)
        h1lam.le)
    have hΔ0 : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'; have h10 : 1 - lam ≠ 0 := h1lam.ne'
    have h2 : (pMin * (Δ : ℝ) / 2) * (1 - lam) *
        (8 / ((Δ : ℝ) * pMin * (1 - lam)) * Real.log c) = 4 * Real.log c := by field_simp; ring
    change _ ≤ r at h1; linarith
  have hexp_le : Real.exp (-r) ≤ (c ^ 4)⁻¹ :=
    (Real.exp_le_exp.mpr (neg_le_neg hr_ge)).trans_eq <| by
      rw [Real.exp_neg, show (4 : ℝ) * Real.log c = ((4 : ℕ) : ℝ) * Real.log c by norm_num,
        Real.exp_nat_mul, Real.exp_log hc_pos]
  have hsmooth_bnd : Real.exp (-r) ≤ ((1 / (2 * n)) / (2 * K * n)) ^ 2 := by
    rw [show ((1 / (2 * n)) / (2 * K * n)) ^ 2 = (c ^ 2)⁻¹ by dsimp [c]; field_simp; norm_num]
    exact hexp_le.trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  let good : V → Set Ω := fun u ↦
    {ω | rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u ≤ Real.exp (-r)}
  let E : Set Ω := {ω | ∀ u : V,
    rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u ≤ Real.exp (-r)}
  have hgood_meas : ∀ u, MeasurableSet (good u) := fun u ↦
    (measurable_rowDistSqUniform_balancing hMr.2.1 t u) measurableSet_Iic
  have hgood_c (u : V) : P.real (good u)ᶜ ≤ Real.exp (-r) := by
    have hprob := prob_rowDistSqUniform_randomMatching_le hM hΔ hdeg u ht1
    have hcompl := measureReal_compl (hgood_meas u) (μ := P)
    rw [probReal_univ] at hcompl
    rw [show -(pMin * (Δ : ℝ) / 2) * (1 - symSpectralParam (diffusionMatrix G Δ)) *
      (t : ℝ) = -r by dsimp [r, lam]; ring] at hprob
    change 1 - Real.exp (-r) ≤ P.real (good u) at hprob
    linarith
  have h_inv_le : n * (c ^ 4)⁻¹ ≤ n⁻¹ := by
    have hle : n ^ 2 ≤ c := by dsimp [c]; nlinarith
    have hn2 : n ^ 2 ≤ c ^ 4 := hle.trans (by
      have hsq : c ≤ c ^ 2 := by nlinarith
      have hc2 : c ^ 2 ≤ c ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - 1)]
      exact hsq.trans hc2)
    calc n * (c ^ 4)⁻¹ ≤ n * (n ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hn2) (by positivity)
      _ = n⁻¹ := by field_simp [show n ≠ 0 by linarith]
  have hP_Ec : P.real Eᶜ ≤ n⁻¹ := by
    rw [show Eᶜ = ⋃ u ∈ (univ : Finset V), (good u)ᶜ by ext ω; simp [E, good]]
    calc P.real (⋃ u ∈ (univ : Finset V), (good u)ᶜ)
        ≤ ∑ u : V, P.real (good u)ᶜ := measureReal_biUnion_finset_le univ fun u ↦ (good u)ᶜ
      _ ≤ ∑ _ : V, Real.exp (-r) := Finset.sum_le_sum fun u _ ↦ hgood_c u
      _ = n * Real.exp (-r) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ n * (c ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ n⁻¹ := h_inv_le
  have hcompl := measureReal_compl (show MeasurableSet E by
    rw [show E = ⋂ u : V, good u by ext ω; simp [E, good]]
    exact MeasurableSet.iInter hgood_meas) (μ := P)
  rw [probReal_univ] at hcompl
  exact (by linarith : 1 - n⁻¹ ≤ P.real E).trans (measureReal_mono fun ω hω ↦
    isSmoothingSeq_of_rowDistSqUniform_le ht1 (fun s ↦ hMr.1 s ω) (by linarith) (by positivity)
      fun u ↦ (hω u).trans hsmooth_bnd)

end RandomMatchingDecay

end Papers.arxiv_2510_15473

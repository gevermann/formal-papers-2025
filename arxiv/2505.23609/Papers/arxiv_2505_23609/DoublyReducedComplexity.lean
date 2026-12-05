module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.RepresentationTheory.Symmetric.SubgroupFourierSparsity
public import Papers.arxiv_2505_23609.Defs
public import Papers.arxiv_2505_23609.HornerCosetFourier
import Papers.arxiv_2505_23609.NonZeroBounds
import Papers.arxiv_2505_23609.Precomputation
import Papers.arxiv_2505_23609.QuotientReduction
import Papers.arxiv_2505_23609.Sparsity

/-!
# Doubly-Reduced $k$-Spectrum Algorithm, DP Bounds, and End-to-End Complexity

Formalizes Algorithm 1 (`algDoublyReducedKSpectrum`), Algorithm 2 dynamic-programming space and
operation bounds (`precomputeSSpace_bound`, `precomputeSOps_bound`), active-subblock matrix
multiplication (`activeBlockMul`), and end-to-end complexity and sparsity theorems for the
Doubly-Reduced $k$-Spectrum (Theorem 6.2), Reduced Multi-Orbit Skew Spectrum (Theorem 3.2), and
Reduced Skew Spectrum (Theorem 2.4) of `arXiv:2505.23609v1`, proved under standard Lean axioms.
-/

public section
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2505_23609
open Equiv (Perm)
open Representation
open TauCeti (StandardYoungTableau)

section ActiveBlockAndAlgorithmOne

private lemma toMatrix_yorBasis_apply {n : ℕ} (lam : n.Partition)
    (L : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)))
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        L T₁ T₂ =
      ⟪EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ T₁,
        L (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
          T₂)⟫_ℂ := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  rw [LinearMap.toMatrix_apply, bℂ.coe_toBasis, bℂ.coe_toBasis_repr_apply, bℂ.repr_apply_apply]

/-- Constructive active-subblock matrix multiplication $\widehat{s}^\dagger \widehat{f}$ on
$V_\lambda$: computes inner products of columns $(T_1, T_2)$ strictly on the active block
$T_1.\mathrm{IsTwoLastTrivial} \wedge T_2.\mathrm{IsTwoLastTrivial}$. -/
noncomputable def activeBlockMul {n : ℕ} (lam : n.Partition)
    (Shat Fhat :
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
        EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  let b := (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
  Matrix.toLin b b fun T₁ T₂ ↦
    if T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial then
      ∑ T' : StandardYoungTableau (YoungDiagram.ofPartition lam),
        star (LinearMap.toMatrix b b Shat T' T₁) * LinearMap.toMatrix b b Fhat T' T₂
    else 0

theorem activeBlockMul_def {n : ℕ} (lam : n.Partition)
    (Shat Fhat :
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
        EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
    activeBlockMul lam Shat Fhat =
      Matrix.toLin
          (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
          (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
          fun T₁ T₂ ↦
        if T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial then
          ∑ T' : StandardYoungTableau (YoungDiagram.ofPartition lam),
            star (LinearMap.toMatrix
                (EuclideanSpace.basisFun
                  (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
                (EuclideanSpace.basisFun
                  (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis Shat T' T₁) *
              LinearMap.toMatrix
                (EuclideanSpace.basisFun
                  (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
                (EuclideanSpace.basisFun
                  (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis Fhat T' T₂
        else 0 :=
  (rfl)

@[simp, grind =]
theorem toMatrix_activeBlockMul {n : ℕ} (lam : n.Partition)
    (Shat Fhat :
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
        EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)))
    (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (activeBlockMul lam Shat Fhat) T₁ T₂ =
      if T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial then
        ∑ T' : StandardYoungTableau (YoungDiagram.ofPartition lam),
          star (LinearMap.toMatrix
              (EuclideanSpace.basisFun
                (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
              (EuclideanSpace.basisFun
                (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis Shat T' T₁) *
            LinearMap.toMatrix
              (EuclideanSpace.basisFun
                (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
              (EuclideanSpace.basisFun
                (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis Fhat T' T₂
      else 0 := by
  rw [activeBlockMul_def]
  exact congrFun (congrFun (LinearMap.toMatrix_toLin _ _ _) T₁) T₂

/-- Exact equality between constructive `activeBlockMul` and `reducedKSpectrum` for any
right-$S_{n-2}$-invariant multi-orbit function $f$. -/
theorem activeBlockMul_eq_reducedKSpectrum {n : ℕ} (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f)
    (Gtuple : Fin (k - 2) → Perm (Fin n)) (lam : n.Partition) (I : Fin k → Fin d) :
    activeBlockMul lam
        (reducedKSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩)
          lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n))
        (normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩))
          lam.spechtUnitaryRep) =
      reducedKSpectrum k d hk f Gtuple lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) I := by
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  set Shat := reducedKSpectrumRFactor k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩)
    lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)
  set Fhat := normalizedFourierTransform (fun g ↦ f g (I ⟨k - 1, by omega⟩))
    lam.spechtUnitaryRep
  apply (LinearMap.toMatrix bℂ.toBasis bℂ.toBasis).injective
  ext T₁ T₂
  rw [toMatrix_activeBlockMul]
  by_cases hT : T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial
  · rw [ite_eq_left_iff.mpr (absurd hT), toMatrix_yorBasis_apply, reducedKSpectrum_apply,
      LinearMap.adjoint_inner_right]
    conv_rhs =>
      rw [← bℂ.sum_repr' (Shat (bℂ T₁)), ← bℂ.sum_repr' (Fhat (bℂ T₂)), inner_sum]
    simp_rw [sum_inner, inner_smul_left, inner_smul_right,
      (orthonormal_iff_ite.mp bℂ.orthonormal)]
    refine (Finset.sum_congr rfl fun T' _ ↦ ?_).symm
    rw [Finset.sum_eq_single T']
    · simp only [↓reduceIte, mul_one]
      rw [toMatrix_yorBasis_apply, toMatrix_yorBasis_apply]; rfl
    · intro T'' _ hne; simp [hne]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT]
    exact (toMatrix_reducedKSpectrum_eq_zero_of_not_isTwoLastTrivial k d hk hf Gtuple lam
      I T₁ T₂ hT).symm

/-- Total arithmetic operation count of `activeBlockMul` across all active representations
$\lambda \in \Lambda_n$. -/
noncomputable def activeBlockMulOps (n : ℕ) : ℕ :=
  ∑ lam ∈ Nat.Partition.twoLastActiveSet n,
    Nat.card
        {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ^ 2 *
      Module.finrank ℂ (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) * 2

theorem activeBlockMulOps_def (n : ℕ) :
    activeBlockMulOps n =
      ∑ lam ∈ Nat.Partition.twoLastActiveSet n,
        Nat.card
            {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ^ 2 *
          Module.finrank ℂ
            (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) * 2 :=
  (rfl)

/-- Constructive $O(n^2)$ operation bound for `activeBlockMulOps`: for $n \ge 4$, multiplying
active columns across $\Lambda_n$ uses at most $14 n^2$ scalar arithmetic operations. -/
theorem activeBlockMulOps_le {n : ℕ} (hn : 4 ≤ n) :
    activeBlockMulOps n ≤ 14 * n ^ 2 := by
  classical
  have hdim : ∀ lam ∈ Nat.Partition.twoLastActiveSet n,
      Module.finrank ℂ (EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) ≤
        n ^ 2 := by
    intro lam hlam
    rcases Nat.Partition.mem_twoLastActiveSet_iff.mp hlam with rfl | rfl | rfl | rfl
    · rw [Nat.Partition.finrank_spechtUnitaryRep_indiscrete]; nlinarith [hn]
    · rw [Nat.Partition.finrank_spechtUnitaryRep_hookPartition_one (by omega)]
      exact (Nat.sub_le n 1).trans ((Nat.le_mul_self n).trans_eq (sq n).symm)
    · rw [Nat.Partition.finrank_spechtUnitaryRep_schreyerPartition_two hn]
      refine (Nat.div_le_self _ 2).trans ?_
      rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 3)
    · rw [Nat.Partition.finrank_spechtUnitaryRep_hookPartition_two (by omega)]
      refine (Nat.div_le_self _ 2).trans ?_
      rw [sq]; exact Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2)
  rw [activeBlockMulOps_def]
  simp_rw [Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum fun lam hlam ↦
    Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ (hdim lam hlam))).trans ?_
  have heq : (∑ lam ∈ Nat.Partition.twoLastActiveSet n,
      Fintype.card
        {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ^ 2 *
        n ^ 2 * 2) =
      (∑ lam : n.Partition, Fintype.card
        {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ^ 2) *
        (2 * n ^ 2) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_subset (Finset.subset_univ _) fun lam _ hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun lam _ ↦ by ring)
    rw [Nat.Partition.card_twoLastTrivial_of_not_mem hn hnot]; simp
  rw [heq, Nat.Partition.sum_sq_card_twoLastTrivial hn]; ring_nf; rfl

/-- Constructive multi-stage operator implementing the full Doubly-Reduced $k$-Spectrum
pipeline on $S_{m+2}$: restricts to $\lambda \in \Lambda_{m+2}$, transforms $s^{(k)}$ and
$f_{i_k}$ via `hornerCosetFourier`, and multiplies active blocks via `activeBlockMul`. -/
noncomputable def algDoublyReducedKSpectrum {m : ℕ} (hm : 4 ≤ m + 2) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin (m + 2)) → Fin d → ℂ) (S : {S : Finset (Fin 7) // S.card = k - 2})
    (lam : (m + 2).Partition) (I : Fin k → Fin d) :
    EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) →ₗ[ℂ]
      EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
  if lam ∈ Nat.Partition.twoLastActiveSet (m + 2) then
    activeBlockMul lam
      (hornerCosetFourier
        (sPrecomp k d hk f (combDoubleCosetTuple hm k S) (fun l ↦ I ⟨l.1, by omega⟩)) lam)
      (hornerCosetFourier (fun g ↦ f g (I ⟨k - 1, by omega⟩)) lam)
  else 0

theorem algDoublyReducedKSpectrum_def {m : ℕ} (hm : 4 ≤ m + 2) (k d : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin (m + 2)) → Fin d → ℂ) (S : {S : Finset (Fin 7) // S.card = k - 2})
    (lam : (m + 2).Partition) (I : Fin k → Fin d) :
    algDoublyReducedKSpectrum hm k d hk f S lam I =
      if lam ∈ Nat.Partition.twoLastActiveSet (m + 2) then
        activeBlockMul lam
          (hornerCosetFourier
            (sPrecomp k d hk f (combDoubleCosetTuple hm k S) (fun l ↦ I ⟨l.1, by omega⟩)) lam)
          (hornerCosetFourier (fun g ↦ f g (I ⟨k - 1, by omega⟩)) lam)
      else 0 := (rfl)

/-- Exact end-to-end functional correctness of `algDoublyReducedKSpectrum` with respect to
`doublyReducedKSpectrum` for every right-$S_m$-invariant multi-orbit function $f$. -/
theorem algDoublyReducedKSpectrum_eq_doublyReducedKSpectrum {m : ℕ} (hm : 4 ≤ m + 2)
    (k d : ℕ) (hk : 2 ≤ k) {f : Perm (Fin (m + 2)) → Fin d → ℂ}
    (hf : IsRightTwoLastInvariant f) (S : {S : Finset (Fin 7) // S.card = k - 2})
    (lam : (m + 2).Partition) (I : Fin k → Fin d) :
    algDoublyReducedKSpectrum hm k d hk f S lam I =
      doublyReducedKSpectrum hm k d hk f S lam I := by
  rw [algDoublyReducedKSpectrum_def, doublyReducedKSpectrum_def]
  by_cases hlam : lam ∈ Nat.Partition.twoLastActiveSet (m + 2)
  · rw [ite_eq_left_iff.mpr (absurd hlam),
      hornerCosetFourier_eq_normalizedFourierTransform
        (isRightTwoLastInvariant_sPrecomp k d hk hf _ _) lam,
      hornerCosetFourier_eq_normalizedFourierTransform
        (isRightTwoLastInvariant_pi_iff.mp hf _) lam,
      normalizedFourierTransform_sPrecomp_eq_reducedKSpectrumRFactor k d hk hf _ _
        lam.spechtUnitaryRep,
      activeBlockMul_eq_reducedKSpectrum k d hk hf _ lam I]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlam,
      reducedKSpectrum_eq_zero_of_not_mem_twoLastActiveSet hm k d hk hf _ hlam
        (Perm.finTwoLastStabilizer (m + 2)) I]

end ActiveBlockAndAlgorithmOne

section PrecompAndMainComplexity

/-- Finite index domain of the vertex-sum table $F_i(v)$ in dynamic-programming precomputation
of $s^{(k)}$. -/
@[expose] def PrecompTableFIndex (n d : ℕ) : Type := Fin d × Fin n

theorem precompTableFIndex_def (n d : ℕ) : PrecompTableFIndex n d = (Fin d × Fin n) := (rfl)

/-- Finite index domain of the double-coset slice table $P_i(g_r, \sigma, j)$. -/
@[expose] def PrecompTablePIndex (n d : ℕ) : Type :=
  Fin d × Fin 7 × (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) × Fin (n - 2)

theorem precompTablePIndex_def (n d : ℕ) : PrecompTablePIndex n d =
    (Fin d × Fin 7 × (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) × Fin (n - 2)) := (rfl)

/-- Finite index domain of the product-sum table $Q_{I_{k-2}}(G_{k-2}, \sigma)$. -/
@[expose] def PrecompTableQIndex (n k d : ℕ) : Type :=
  (Fin (k - 2) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
    (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)

theorem precompTableQIndex_def (n k d : ℕ) : PrecompTableQIndex n k d =
    ((Fin (k - 2) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
      (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)) := (rfl)

/-- Finite index domain of the precomputed output table $s^{(k)}_{I_{k-1}}(G_{k-2}, \sigma)$. -/
@[expose] def PrecompTableSIndex (n k d : ℕ) : Type :=
  (Fin (k - 1) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
    (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)

theorem precompTableSIndex_def (n k d : ℕ) : PrecompTableSIndex n k d =
    ((Fin (k - 1) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
      (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)) := (rfl)

instance instFintypePrecompTableFIndex (n d : ℕ) : Fintype (PrecompTableFIndex n d) :=
  inferInstanceAs (Fintype (Fin d × Fin n))

noncomputable instance instFintypePrecompTablePIndex (n d : ℕ) :
    Fintype (PrecompTablePIndex n d) :=
  inferInstanceAs
    (Fintype (Fin d × Fin 7 × (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) × Fin (n - 2)))

noncomputable instance instFintypePrecompTableQIndex (n k d : ℕ) :
    Fintype (PrecompTableQIndex n k d) :=
  inferInstanceAs
    (Fintype ((Fin (k - 2) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
      (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)))

noncomputable instance instFintypePrecompTableSIndex (n k d : ℕ) :
    Fintype (PrecompTableSIndex n k d) :=
  inferInstanceAs
    (Fintype ((Fin (k - 1) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
      (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)))

@[simp]
theorem card_precompTableFIndex (n d : ℕ) :
    Fintype.card (PrecompTableFIndex n d) = d * n := by
  change Fintype.card (Fin d × Fin n) = d * n
  simp

@[simp]
theorem card_precompTablePIndex {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    Fintype.card (PrecompTablePIndex n d) = d * 7 * (n * (n - 1)) * (n - 2) := by
  change Fintype.card (Fin d × Fin 7 ×
    (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n) × Fin (n - 2)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Perm.card_quotient_finTwoLastStabilizer n hn, Fintype.card_fin]
  ring

@[simp]
theorem card_precompTableQIndex {n : ℕ} (hn : 2 ≤ n) (k d : ℕ) :
    Fintype.card (PrecompTableQIndex n k d) =
      d ^ (k - 2) * Nat.choose 7 (k - 2) * (n * (n - 1)) := by
  change Fintype.card ((Fin (k - 2) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
    (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, card_combinations_fin_seven,
    Perm.card_quotient_finTwoLastStabilizer n hn]
  ring

@[simp]
theorem card_precompTableSIndex {n : ℕ} (hn : 2 ≤ n) (k d : ℕ) :
    Fintype.card (PrecompTableSIndex n k d) =
      d ^ (k - 1) * Nat.choose 7 (k - 2) * (n * (n - 1)) := by
  change Fintype.card ((Fin (k - 1) → Fin d) × {S : Finset (Fin 7) // S.card = k - 2} ×
    (Perm (Fin n) ⧸ Perm.finTwoLastStabilizer n)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, card_combinations_fin_seven,
    Perm.card_quotient_finTwoLastStabilizer n hn]
  ring

/-- Total stored scalar-entry count across the four dynamic-programming tables $(F, P, Q, s)$
precomputing $s^{(k)}$, defined directly from `Fintype.card` of their index types. -/
noncomputable def precomputeSSpace (n k d : ℕ) : ℕ :=
  Fintype.card (PrecompTableFIndex n d) +
    Fintype.card (PrecompTablePIndex n d) +
    Fintype.card (PrecompTableQIndex n k d) +
    Fintype.card (PrecompTableSIndex n k d)

theorem precomputeSSpace_def (n k d : ℕ) :
    precomputeSSpace n k d =
      Fintype.card (PrecompTableFIndex n d) +
        Fintype.card (PrecompTablePIndex n d) +
        Fintype.card (PrecompTableQIndex n k d) +
        Fintype.card (PrecompTableSIndex n k d) := (rfl)

/-- Exact loop-domain arithmetic operation count of the four dynamic-programming stages
$(F, P, Q, s)$ precomputing $s^{(k)}$. -/
noncomputable def precomputeSOps (n k d : ℕ) : ℕ :=
  Fintype.card (PrecompTableFIndex n d) * (2 * (n - 1)) +
    Fintype.card (PrecompTablePIndex n d) * 5 +
    Fintype.card (PrecompTableQIndex n k d) * ((k - 1) * (n - 2)) +
    Fintype.card (PrecompTableSIndex n k d) * 2

theorem precomputeSOps_def (n k d : ℕ) :
    precomputeSOps n k d =
      Fintype.card (PrecompTableFIndex n d) * (2 * (n - 1)) +
        Fintype.card (PrecompTablePIndex n d) * 5 +
        Fintype.card (PrecompTableQIndex n k d) * ((k - 1) * (n - 2)) +
        Fintype.card (PrecompTableSIndex n k d) * 2 := (rfl)

/-- Dynamic-programming operation bound for precomputing $s^{(k)}$ ($n \ge 4$, $k \ge 3$,
$d \ge 1$): requires $O(d^{k-2} n^3 + d^{k-1} n^2)$ arithmetic operations. -/
theorem precomputeSOps_bound {n k d : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k) (hd : 1 ≤ d) :
    precomputeSOps n k d ≤
      (42 + (k - 1) * Nat.choose 7 (k - 2)) * d ^ (k - 2) * n ^ 3 +
        (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  rw [precomputeSOps_def, card_precompTableFIndex, card_precompTablePIndex hn2,
    card_precompTableQIndex hn2, card_precompTableSIndex hn2]
  have hd_pow : d ≤ d ^ (k - 2) := by
    simpa using Nat.pow_le_pow_right hd (by omega : 1 ≤ k - 2)
  have hFP : d * n * (2 * (n - 1)) + d * 7 * (n * (n - 1)) * (n - 2) * 5 ≤
      42 * d ^ (k - 2) * n ^ 3 := by
    have h1 : d * n * (2 * (n - 1)) ≤ 2 * d * n ^ 3 :=
      calc d * n * (2 * (n - 1)) ≤ d * n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * d * n ^ 2 := by ring
        _ ≤ 2 * d * n ^ 3 := Nat.mul_le_mul_left _ (by nlinarith [hn])
    have h2 : d * 7 * (n * (n - 1)) * (n - 2) * 5 ≤ 35 * d * n ^ 3 := by
      have hsub : (n - 1) * (n - 2) ≤ n ^ 2 := by
        calc (n - 1) * (n - 2) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
          _ = n ^ 2 := (sq n).symm
      calc d * 7 * (n * (n - 1)) * (n - 2) * 5
          = 35 * d * n * ((n - 1) * (n - 2)) := by ring
        _ ≤ 35 * d * n * n ^ 2 := Nat.mul_le_mul_left _ hsub
        _ = 35 * d * n ^ 3 := by ring
    have h3 : 37 * d ≤ 42 * d ^ (k - 2) := by nlinarith
    calc d * n * (2 * (n - 1)) + d * 7 * (n * (n - 1)) * (n - 2) * 5
        ≤ 37 * d * n ^ 3 := by linarith
      _ ≤ 42 * d ^ (k - 2) * n ^ 3 := Nat.mul_le_mul_right _ h3
  have hQ : d ^ (k - 2) * Nat.choose 7 (k - 2) * (n * (n - 1)) * ((k - 1) * (n - 2)) ≤
      (k - 1) * Nat.choose 7 (k - 2) * d ^ (k - 2) * n ^ 3 := by
    have hcube : n * (n - 1) * (n - 2) ≤ n ^ 3 := by
      calc n * (n - 1) * (n - 2) ≤ n * n * n :=
            Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) (by omega)
        _ = n ^ 3 := by ring
    calc d ^ (k - 2) * Nat.choose 7 (k - 2) * (n * (n - 1)) * ((k - 1) * (n - 2))
        = (k - 1) * Nat.choose 7 (k - 2) * d ^ (k - 2) * (n * (n - 1) * (n - 2)) := by ring
      _ ≤ (k - 1) * Nat.choose 7 (k - 2) * d ^ (k - 2) * n ^ 3 :=
          Nat.mul_le_mul_left _ hcube
  have hS : d ^ (k - 1) * Nat.choose 7 (k - 2) * (n * (n - 1)) * 2 ≤
      (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := by
    have hsq : n * (n - 1) ≤ n ^ 2 := by
      calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
        _ = n ^ 2 := (sq n).symm
    calc d ^ (k - 1) * Nat.choose 7 (k - 2) * (n * (n - 1)) * 2
        = (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * (n * (n - 1)) := by ring
      _ ≤ (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := Nat.mul_le_mul_left _ hsq
  calc _ ≤ 42 * d ^ (k - 2) * n ^ 3 +
          (k - 1) * Nat.choose 7 (k - 2) * d ^ (k - 2) * n ^ 3 +
          (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := by omega
    _ = (42 + (k - 1) * Nat.choose 7 (k - 2)) * d ^ (k - 2) * n ^ 3 +
          (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := by ring

/-- Dynamic-programming space bound for precomputing $s^{(k)}$ ($n \ge 4$, $k \ge 3$,
$d \ge 1$): stores at most $7 d n^3 + (1 + 2 \binom{7}{k-2}) d^{k-1} n^2$ scalar entries. -/
theorem precomputeSSpace_bound {n k d : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k) (hd : 1 ≤ d) :
    precomputeSSpace n k d ≤
      7 * d * n ^ 3 + (1 + 2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  rw [precomputeSSpace_def, card_precompTableFIndex, card_precompTablePIndex hn2,
    card_precompTableQIndex hn2, card_precompTableSIndex hn2]
  have hd1 : d ≤ d ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right hd (by omega : 1 ≤ k - 1)
  have hd2 : d ^ (k - 2) ≤ d ^ (k - 1) :=
    Nat.pow_le_pow_right hd (by omega : k - 2 ≤ k - 1)
  have hsq : n * (n - 1) ≤ n ^ 2 := by
    calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
      _ = n ^ 2 := (sq n).symm
  have hF : d * n ≤ d ^ (k - 1) * n ^ 2 :=
    Nat.mul_le_mul hd1 (by nlinarith [hn])
  have hP : d * 7 * (n * (n - 1)) * (n - 2) ≤ 7 * d * n ^ 3 := by
    have hcube : n * (n - 1) * (n - 2) ≤ n ^ 3 := by
      calc n * (n - 1) * (n - 2) ≤ n * n * n :=
            Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) (by omega)
        _ = n ^ 3 := by ring
    calc d * 7 * (n * (n - 1)) * (n - 2) = 7 * d * (n * (n - 1) * (n - 2)) := by ring
      _ ≤ 7 * d * n ^ 3 := Nat.mul_le_mul_left _ hcube
  have hQ : d ^ (k - 2) * Nat.choose 7 (k - 2) * (n * (n - 1)) ≤
      Nat.choose 7 (k - 2) * d ^ (k - 1) * n ^ 2 := by
    calc d ^ (k - 2) * Nat.choose 7 (k - 2) * (n * (n - 1))
        = Nat.choose 7 (k - 2) * (d ^ (k - 2) * (n * (n - 1))) := by ring
      _ ≤ Nat.choose 7 (k - 2) * (d ^ (k - 1) * n ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hd2 hsq)
      _ = Nat.choose 7 (k - 2) * d ^ (k - 1) * n ^ 2 := by ring
  have hS : d ^ (k - 1) * Nat.choose 7 (k - 2) * (n * (n - 1)) ≤
      Nat.choose 7 (k - 2) * d ^ (k - 1) * n ^ 2 := by
    calc d ^ (k - 1) * Nat.choose 7 (k - 2) * (n * (n - 1))
        = Nat.choose 7 (k - 2) * d ^ (k - 1) * (n * (n - 1)) := by ring
      _ ≤ Nat.choose 7 (k - 2) * d ^ (k - 1) * n ^ 2 := Nat.mul_le_mul_left _ hsq
  calc _ ≤ d ^ (k - 1) * n ^ 2 + 7 * d * n ^ 3 +
          Nat.choose 7 (k - 2) * d ^ (k - 1) * n ^ 2 +
          Nat.choose 7 (k - 2) * d ^ (k - 1) * n ^ 2 := by omega
    _ = 7 * d * n ^ 3 + (1 + 2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 := by ring

/-- Total constructive arithmetic operation count of the full Doubly-Reduced $k$-Spectrum
algorithm: sums precomputation of $s^{(k)}$, $(\binom{7}{k-2} d^{k-1} + d)$ fast coset YOR
Fourier transforms across $\Lambda_n$, and $\binom{7}{k-2} d^k$ active-block matrix
multiplications. -/
noncomputable def doublyReducedKSpectrumOps (n k d : ℕ) : ℕ :=
  precomputeSOps n k d +
    (Nat.choose 7 (k - 2) * d ^ (k - 1) + d) * hornerCosetFourierOps n +
    (Nat.choose 7 (k - 2) * d ^ k) * activeBlockMulOps n

theorem doublyReducedKSpectrumOps_def (n k d : ℕ) :
    doublyReducedKSpectrumOps n k d =
      precomputeSOps n k d +
        (Nat.choose 7 (k - 2) * d ^ (k - 1) + d) * hornerCosetFourierOps n +
        (Nat.choose 7 (k - 2) * d ^ k) * activeBlockMulOps n := (rfl)

/-- Explicit elementary complexity constant $C_k = 87 + (k + 44) \binom{7}{k-2}$ depending
only on $k$, independent of $n$ and $d$. -/
def doublyReducedKSpectrumConst (k : ℕ) : ℕ :=
  87 + (k + 44) * Nat.choose 7 (k - 2)

theorem doublyReducedKSpectrumConst_def (k : ℕ) :
    doublyReducedKSpectrumConst k = 87 + (k + 44) * Nat.choose 7 (k - 2) := (rfl)

/-- Complexity and sparsity of the Doubly-Reduced $k$-Spectrum ($n \ge 4$, $k \ge 3$,
$d \ge 1$): computed in $O(d^{k-1} n^3 + d^k n^2)$ operations with explicit constant
`doublyReducedKSpectrumConst k`, and having at most $\binom{7}{k - 2} 7 d^k$ non-zero scalar
matrix entries. -/
theorem doublyReducedKSpectrum_complexity_and_sparsity {n : ℕ} (hn : 4 ≤ n) {k d : ℕ}
    (hk : 3 ≤ k) (hd : 1 ≤ d) {f : Perm (Fin n) → Fin d → ℂ}
    (hf : IsRightTwoLastInvariant f) :
    doublyReducedKSpectrumOps n k d ≤
        doublyReducedKSpectrumConst k * (d ^ (k - 1) * n ^ 3 + d ^ k * n ^ 2) ∧
      Nat.card { e : {S : Finset (Fin 7) // S.card = k - 2} × (Fin k → Fin d) ×
          Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
            StandardYoungTableau (YoungDiagram.ofPartition lam) //
        LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
          (EuclideanSpace.basisFun _ ℂ).toBasis
          (doublyReducedKSpectrum hn k d (by omega) f e.1 e.2.2.1 e.2.1)
          e.2.2.2.1 e.2.2.2.2 ≠ 0 } ≤
        Nat.choose 7 (k - 2) * 7 * d ^ k := by
  refine ⟨?_, card_nonzero_doublyReducedKSpectrum_le hn k d (by omega) hf⟩
  rw [doublyReducedKSpectrumOps_def, doublyReducedKSpectrumConst_def]
  have hp := precomputeSOps_bound hn hk hd
  have hf_ops := hornerCosetFourierOps_le hn
  have hm_ops := activeBlockMulOps_le hn
  have hd_km2 : d ^ (k - 2) ≤ d ^ (k - 1) :=
    Nat.pow_le_pow_right hd (by omega : k - 2 ≤ k - 1)
  have hd_km1 : d ^ (k - 1) ≤ d ^ k :=
    Nat.pow_le_pow_right hd (by omega : k - 1 ≤ k)
  have hd_one : d ≤ d ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right hd (by omega : 1 ≤ k - 1)
  have hp' : precomputeSOps n k d ≤
      (42 + (k - 1) * Nat.choose 7 (k - 2)) * (d ^ (k - 1) * n ^ 3) +
        (2 * Nat.choose 7 (k - 2)) * (d ^ k * n ^ 2) := by
    refine hp.trans ?_
    have h1 : (42 + (k - 1) * Nat.choose 7 (k - 2)) * d ^ (k - 2) * n ^ 3 ≤
        (42 + (k - 1) * Nat.choose 7 (k - 2)) * (d ^ (k - 1) * n ^ 3) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd_km2)
    have h2 : (2 * Nat.choose 7 (k - 2)) * d ^ (k - 1) * n ^ 2 ≤
        (2 * Nat.choose 7 (k - 2)) * (d ^ k * n ^ 2) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd_km1)
    omega
  have hft : (Nat.choose 7 (k - 2) * d ^ (k - 1) + d) * hornerCosetFourierOps n ≤
      (45 + 45 * Nat.choose 7 (k - 2)) * (d ^ (k - 1) * n ^ 3) := by
    have hdom : Nat.choose 7 (k - 2) * d ^ (k - 1) + d ≤
        (Nat.choose 7 (k - 2) + 1) * d ^ (k - 1) := by nlinarith
    calc (Nat.choose 7 (k - 2) * d ^ (k - 1) + d) * hornerCosetFourierOps n
        ≤ ((Nat.choose 7 (k - 2) + 1) * d ^ (k - 1)) * (45 * n ^ 3) :=
          Nat.mul_le_mul hdom hf_ops
      _ = (45 + 45 * Nat.choose 7 (k - 2)) * (d ^ (k - 1) * n ^ 3) := by ring
  have hbm : (Nat.choose 7 (k - 2) * d ^ k) * activeBlockMulOps n ≤
      (14 * Nat.choose 7 (k - 2)) * (d ^ k * n ^ 2) := by
    calc (Nat.choose 7 (k - 2) * d ^ k) * activeBlockMulOps n
        ≤ (Nat.choose 7 (k - 2) * d ^ k) * (14 * n ^ 2) := Nat.mul_le_mul_left _ hm_ops
      _ = (14 * Nat.choose 7 (k - 2)) * (d ^ k * n ^ 2) := by ring
  set C := Nat.choose 7 (k - 2)
  have hC1 : (42 + (k - 1) * C) + (45 + 45 * C) = 87 + (k + 44) * C := by
    cases k with
    | zero => omega
    | succ k' => simp only [Nat.add_sub_cancel]; ring
  have hC2 : 2 * C + 14 * C ≤ 87 + (k + 44) * C := by
    have h16 : 16 * C ≤ (k + 44) * C := Nat.mul_le_mul_right C (by omega)
    omega
  calc precomputeSOps n k d +
          (C * d ^ (k - 1) + d) * hornerCosetFourierOps n + (C * d ^ k) * activeBlockMulOps n
      ≤ ((42 + (k - 1) * C) + (45 + 45 * C)) * (d ^ (k - 1) * n ^ 3) +
          (2 * C + 14 * C) * (d ^ k * n ^ 2) := by nlinarith
    _ ≤ (87 + (k + 44) * C) * (d ^ (k - 1) * n ^ 3) +
          (87 + (k + 44) * C) * (d ^ k * n ^ 2) := by
        rw [hC1]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hC2) _
    _ = (87 + (k + 44) * C) * (d ^ (k - 1) * n ^ 3 + d ^ k * n ^ 2) := by ring

/-- Complexity and sparsity of the Reduced Multi-Orbit Skew Spectrum ($k = 3$ specialization,
$n \ge 4$, $d \ge 1$): computed in at most $416 (d^2 n^3 + d^3 n^2)$ operations and having at
most $49 d^3$ non-zero scalar matrix entries. -/
theorem reducedMultiOrbitSkewSpectrum_complexity_and_sparsity {n : ℕ} (hn : 4 ≤ n) {d : ℕ}
    (hd : 1 ≤ d) {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f) :
    doublyReducedKSpectrumOps n 3 d ≤ 416 * (d ^ 2 * n ^ 3 + d ^ 3 * n ^ 2) ∧
      Nat.card { e : Fin 7 × (Fin 3 → Fin d) ×
          Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
            StandardYoungTableau (YoungDiagram.ofPartition lam) //
        LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
          (EuclideanSpace.basisFun _ ℂ).toBasis
          (reducedMultiOrbitSkewSpectrum d f (Perm.doubleCosetRep n hn e.1)
            e.2.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n) e.2.1)
          e.2.2.2.1 e.2.2.2.2 ≠ 0 } ≤ 49 * d ^ 3 := by
  refine ⟨?_, card_nonzero_reducedMultiOrbitSkewSpectrum_le hn d hf⟩
  have h := (doublyReducedKSpectrum_complexity_and_sparsity hn (k := 3) le_rfl hd hf).1
  have hc : doublyReducedKSpectrumConst 3 = 416 := by decide
  simpa [hc] using h

/-- Complexity and sparsity of the Reduced Skew Spectrum ($k = 3, d = 1$ specialization,
$n \ge 4$): computed in at most $832 n^3$ operations and having at most $49$ non-zero scalar
matrix entries. -/
theorem reducedSkewSpectrum_complexity_and_sparsity {n : ℕ} (hn : 4 ≤ n)
    {f : Perm (Fin n) → ℂ} (hf : IsRightTwoLastInvariant f) :
    doublyReducedKSpectrumOps n 3 1 ≤ 832 * n ^ 3 ∧
      Nat.card { e : Fin 7 × Σ lam : n.Partition,
          StandardYoungTableau (YoungDiagram.ofPartition lam) ×
            StandardYoungTableau (YoungDiagram.ofPartition lam) //
        LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
          (EuclideanSpace.basisFun _ ℂ).toBasis
          (reducedSkewSpectrum f (Perm.doubleCosetRep n hn e.1)
            e.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n))
          e.2.2.1 e.2.2.2 ≠ 0 } ≤ 49 := by
  refine ⟨?_, card_nonzero_reducedSkewSpectrum_le hn hf⟩
  have hf1 : IsRightTwoLastInvariant (fun g (_ : Fin 1) ↦ f g) :=
    isRightTwoLastInvariant_pi_iff.mpr fun _ ↦ hf
  have h := (reducedMultiOrbitSkewSpectrum_complexity_and_sparsity hn (d := 1) le_rfl hf1).1
  refine h.trans ?_
  have hsq : n ^ 2 ≤ n ^ 3 := by nlinarith [hn]
  nlinarith

end PrecompAndMainComplexity
end Papers.arxiv_2505_23609

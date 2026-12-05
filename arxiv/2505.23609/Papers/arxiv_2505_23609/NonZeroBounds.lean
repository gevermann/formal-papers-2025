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
public import Papers.arxiv_2505_23609.Sparsity
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Active-Block Sparsity and Exact Non-Zero Entry Bounds

Establishes exact upper bounds on the number of non-zero scalar matrix entries in the Young
orthogonal basis for `doublyReducedKSpectrum` ($\binom{7}{k - 2} 7 d^k$),
`reducedMultiOrbitSkewSpectrum` ($49 d^3$), and `reducedSkewSpectrum` ($49$), together with
non-vacuity lower-bound witnesses on $f = 1$ ($7 \le \mathrm{card} \le 49$) from
`arXiv:2505.23609v1` (Theorems 2.4, 3.2, 6.2), proved under standard Lean axioms.
-/

public section
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation
open TauCeti (StandardYoungTableau)

section NonZeroBounds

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

private lemma skewSpectrum_apply_eq_comp_normalizedFourierTransform {G V : Type*} [Group G]
    [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (f : G → ℂ) (g₁ : G) (ρ : Representation ℂ G V) (v : V) :
    skewSpectrum f g₁ ρ v =
      ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, (f g * f (g * g₁)) • (ρ g).adjoint)
        (normalizedFourierTransform f ρ v) := by
  rw [skewSpectrum_apply, normalizedFourierTransform_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.smul_sum]
  simp only [LinearMap.smul_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
  congr 1; rw [sq, mul_inv]; ring

open Nat.Partition in
private lemma toMatrix_reducedSkewSpectrum_eq_zero_of_not_and {n : ℕ}
    {f : Perm (Fin n) → ℂ} (hf : IsRightTwoLastInvariant f) (g₁ : Perm (Fin n))
    (lam : n.Partition) (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (hT : ¬ (T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial)) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ).toBasis
        (reducedSkewSpectrum f g₁ lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)) T₁ T₂ =
      0 := by
  rw [toMatrix_yorBasis_apply]
  let bℂ := EuclideanSpace.basisFun (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ
  let H := Perm.finTwoLastStabilizer n
  rw [reducedSkewSpectrum_eq_subgroupTrivialProjector_comp f g₁ lam.spechtUnitaryRep
    (spechtUnitaryRep_isUnitary lam) H, LinearMap.comp_apply]
  by_cases hT₂ : T₂.IsTwoLastTrivial
  · have hT₁ : ¬ T₁.IsTwoLastTrivial := fun h₁ ↦ hT ⟨h₁, hT₂⟩
    have hsymm := (isSymmetricProjection_subgroupTrivialProjector lam.spechtUnitaryRep H
      (spechtUnitaryRep_isUnitary lam)).isSymmetric
    rw [← hsymm (bℂ T₁) _, subgroupTrivialProjector_spechtUnitaryRep_basisFun,
      ite_eq_right_iff.mpr fun h ↦ absurd h hT₁, inner_zero_left]
  · rw [skewSpectrum_apply_eq_comp_normalizedFourierTransform,
      normalizedFourierTransform_spechtUnitaryRep_apply_eq_zero_of_not_isTwoLastTrivial
        lam f (isRightTwoLastInvariant_iff.mp hf) T₂ hT₂,
      map_zero, map_zero, inner_zero_right]

/-- Number of `m`-element subsets of `Fin 7` equals `Nat.choose 7 m`. -/
theorem card_combinations_fin_seven (m : ℕ) :
    Fintype.card {S : Finset (Fin 7) // S.card = m} = Nat.choose 7 m := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun S : Finset (Fin 7) ↦ S.card = m) =
      Finset.powersetCard m (Finset.univ : Finset (Fin 7)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_active_syt_pairs {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (Σ lam : n.Partition,
      {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ×
      {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial}) = 7 := by
  simp_rw [Fintype.card_sigma, Fintype.card_prod, ← sq]
  exact Nat.Partition.sum_sq_card_twoLastTrivial hn

private lemma card_nonzero_active_subblock_le {n : ℕ} (hn : 4 ≤ n) {α : Type*} [Fintype α]
    (M : α → ∀ lam : n.Partition,
      Matrix (StandardYoungTableau (YoungDiagram.ofPartition lam))
        (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ)
    (hzero : ∀ (a : α) (lam : n.Partition)
      (T₁ T₂ : StandardYoungTableau (YoungDiagram.ofPartition lam)),
      ¬ (T₁.IsTwoLastTrivial ∧ T₂.IsTwoLastTrivial) → M a lam T₁ T₂ = 0) :
    Nat.card { e : α × Σ lam : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) //
      M e.1 e.2.1 e.2.2.1 e.2.2.2 ≠ 0 } ≤ Fintype.card α * 7 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let Active := Σ lam : n.Partition,
    {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial} ×
    {T : StandardYoungTableau (YoungDiagram.ofPartition lam) // T.IsTwoLastTrivial}
  have hact : ∀ e : { e : α × Σ lam : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) //
      M e.1 e.2.1 e.2.2.1 e.2.2.2 ≠ 0 },
      e.1.2.2.1.IsTwoLastTrivial ∧ e.1.2.2.2.IsTwoLastTrivial := fun e ↦ by
    by_contra hnot; exact e.2 (hzero e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hnot)
  let emb : { e : α × Σ lam : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam) //
      M e.1 e.2.1 e.2.2.1 e.2.2.2 ≠ 0 } → α × Active :=
    fun e ↦ (e.1.1, ⟨e.1.2.1, (⟨e.1.2.2.1, (hact e).1⟩, ⟨e.1.2.2.2, (hact e).2⟩)⟩)
  have hinj : Function.Injective emb := by
    rintro ⟨⟨a₁, ⟨l₁, t₁₁, t₁₂⟩⟩, _⟩ ⟨⟨a₂, ⟨l₂, t₂₁, t₂₂⟩⟩, _⟩ h
    injection h with ha hs
    subst ha
    have hl : l₁ = l₂ := congrArg Sigma.fst hs
    subst hl
    have hp := eq_of_heq (Sigma.ext_iff.mp hs).2
    injection hp with ht₁ ht₂
    injection ht₁ with ht₁'
    injection ht₂ with ht₂'
    subst ht₁' ht₂'; rfl
  calc Fintype.card _ ≤ Fintype.card (α × Active) := Fintype.card_le_of_injective emb hinj
    _ = Fintype.card α * 7 := by rw [Fintype.card_prod, card_active_syt_pairs hn]

/-- Exact non-zero scalar matrix-entry bound for `doublyReducedKSpectrum` ($n \ge 4$,
$k \ge 2$): across all combinations $S$, orbit index tuples $I \in [d]^k$, partitions
$\lambda \vdash n$, and standard Young tableaux $T_1, T_2$, at most $\binom{7}{k - 2} 7 d^k$
scalar entries are non-zero. -/
theorem card_nonzero_doublyReducedKSpectrum_le {n : ℕ} (hn : 4 ≤ n) (k d : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f) :
    Nat.card { e : {S : Finset (Fin 7) // S.card = k - 2} × (Fin k → Fin d) ×
        Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (doublyReducedKSpectrum hn k d hk f e.1 e.2.2.1 e.2.1) e.2.2.2.1 e.2.2.2.2 ≠ 0 } ≤
      Nat.choose 7 (k - 2) * 7 * d ^ k := by
  classical
  let α := {S : Finset (Fin 7) // S.card = k - 2} × (Fin k → Fin d)
  let eqv : ({S : Finset (Fin 7) // S.card = k - 2} × (Fin k → Fin d) ×
      Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam)) ≃
      (α × Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
    (Equiv.prodAssoc _ _ _).symm
  let M : α → ∀ lam : n.Partition,
      Matrix (StandardYoungTableau (YoungDiagram.ofPartition lam))
        (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ := fun p lam ↦
    LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis
      (doublyReducedKSpectrum hn k d hk f p.1 lam p.2)
  have hcard_eq : Nat.card { e : {S : Finset (Fin 7) // S.card = k - 2} × (Fin k → Fin d) ×
        Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (doublyReducedKSpectrum hn k d hk f e.1 e.2.2.1 e.2.1) e.2.2.2.1 e.2.2.2.2 ≠ 0 } =
      Nat.card { x : α × Σ lam : n.Partition,
          StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
        M x.1 x.2.1 x.2.2.1 x.2.2.2 ≠ 0 } :=
    Nat.card_congr
      { toFun := fun e ↦ ⟨eqv e.1, e.2⟩
        invFun := fun x ↦ ⟨eqv.symm x.1, x.2⟩
        left_inv := fun e ↦ Subtype.ext (eqv.symm_apply_apply e.1)
        right_inv := fun x ↦ Subtype.ext (eqv.apply_symm_apply x.1) }
  rw [hcard_eq]
  refine (card_nonzero_active_subblock_le hn M fun p lam T₁ T₂ hT ↦ ?_).trans ?_
  · dsimp only [M]
    rw [doublyReducedKSpectrum_def]
    exact toMatrix_reducedKSpectrum_eq_zero_of_not_isTwoLastTrivial k d hk hf _ lam p.2
      T₁ T₂ hT
  · rw [Fintype.card_prod, card_combinations_fin_seven, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]; ring_nf; rfl

/-- Exact non-zero scalar matrix-entry bound for `reducedMultiOrbitSkewSpectrum` ($n \ge 4$):
across all seven double-coset representatives, orbit triples $I \in [d]^3$, partitions
$\lambda \vdash n$, and tableaux $T_1, T_2$, at most $49 d^3$ scalar entries are non-zero. -/
theorem card_nonzero_reducedMultiOrbitSkewSpectrum_le {n : ℕ} (hn : 4 ≤ n) (d : ℕ)
    {f : Perm (Fin n) → Fin d → ℂ} (hf : IsRightTwoLastInvariant f) :
    Nat.card { e : Fin 7 × (Fin 3 → Fin d) ×
        Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedMultiOrbitSkewSpectrum d f (Perm.doubleCosetRep n hn e.1)
          e.2.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n) e.2.1)
        e.2.2.2.1 e.2.2.2.2 ≠ 0 } ≤ 49 * d ^ 3 := by
  classical
  let α := Fin 7 × (Fin 3 → Fin d)
  let eqv : (Fin 7 × (Fin 3 → Fin d) × Σ lam : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition lam) ×
      StandardYoungTableau (YoungDiagram.ofPartition lam)) ≃
      (α × Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
        StandardYoungTableau (YoungDiagram.ofPartition lam)) :=
    (Equiv.prodAssoc _ _ _).symm
  let M : α → ∀ lam : n.Partition,
      Matrix (StandardYoungTableau (YoungDiagram.ofPartition lam))
        (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ := fun p lam ↦
    LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis
      (reducedMultiOrbitSkewSpectrum d f (Perm.doubleCosetRep n hn p.1)
        lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) p.2)
  have hcard_eq : Nat.card { e : Fin 7 × (Fin 3 → Fin d) ×
        Σ lam : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedMultiOrbitSkewSpectrum d f (Perm.doubleCosetRep n hn e.1)
          e.2.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n) e.2.1)
        e.2.2.2.1 e.2.2.2.2 ≠ 0 } =
      Nat.card { x : α × Σ lam : n.Partition,
          StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
        M x.1 x.2.1 x.2.2.1 x.2.2.2 ≠ 0 } :=
    Nat.card_congr
      { toFun := fun e ↦ ⟨eqv e.1, e.2⟩
        invFun := fun x ↦ ⟨eqv.symm x.1, x.2⟩
        left_inv := fun e ↦ Subtype.ext (eqv.symm_apply_apply e.1)
        right_inv := fun x ↦ Subtype.ext (eqv.apply_symm_apply x.1) }
  rw [hcard_eq]
  refine (card_nonzero_active_subblock_le hn M fun p lam T₁ T₂ hT ↦ ?_).trans ?_
  · have hswap : p.2 = (p.2 ∘ swap 0 1) ∘ swap 0 1 := funext fun j ↦ by simp
    dsimp only [M]
    rw [hswap, ← reducedKSpectrum_three_eq_reducedMultiOrbitSkewSpectrum d f
      (fun _ ↦ Perm.doubleCosetRep n hn p.1) lam.spechtUnitaryRep
      (Perm.finTwoLastStabilizer n) (p.2 ∘ swap 0 1)]
    exact toMatrix_reducedKSpectrum_eq_zero_of_not_isTwoLastTrivial 3 d (by decide) hf _
      lam _ T₁ T₂ hT
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]; ring_nf; rfl

/-- Exact non-zero scalar matrix-entry bound for `reducedSkewSpectrum` ($n \ge 4$): for any
real- or complex-valued right-$S_{n-2}$-invariant function $f : S_n \to \mathbb{C}$, across
all seven double-coset representatives, partitions $\lambda \vdash n$, and tableaux
$T_1, T_2$, at most $49$ scalar entries are non-zero. -/
theorem card_nonzero_reducedSkewSpectrum_le {n : ℕ} (hn : 4 ≤ n) {f : Perm (Fin n) → ℂ}
    (hf : IsRightTwoLastInvariant f) :
    Nat.card { e : Fin 7 × Σ lam : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedSkewSpectrum f (Perm.doubleCosetRep n hn e.1)
          e.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n))
        e.2.2.1 e.2.2.2 ≠ 0 } ≤ 49 := by
  classical
  let M : Fin 7 → ∀ lam : n.Partition,
      Matrix (StandardYoungTableau (YoungDiagram.ofPartition lam))
        (StandardYoungTableau (YoungDiagram.ofPartition lam)) ℂ := fun r lam ↦
    LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis
      (reducedSkewSpectrum f (Perm.doubleCosetRep n hn r)
        lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n))
  refine (card_nonzero_active_subblock_le hn M fun r lam T₁ T₂ hT ↦
    toMatrix_reducedSkewSpectrum_eq_zero_of_not_and hf _ lam T₁ T₂ hT).trans ?_
  rw [Fintype.card_fin]

private lemma spechtUnitaryRep_indiscrete_eq_id {n : ℕ} (g : Perm (Fin n)) :
    (Nat.Partition.indiscrete n).spechtUnitaryRep g = LinearMap.id := by
  let lam := Nat.Partition.indiscrete n
  let SYTlam := StandardYoungTableau (YoungDiagram.ofPartition lam)
  let bℂ := EuclideanSpace.basisFun SYTlam ℂ
  have hcard : Fintype.card SYTlam = 1 := by
    have hfin := Nat.Partition.finrank_spechtUnitaryRep_indiscrete n
    rwa [finrank_euclideanSpace] at hfin
  obtain ⟨T₀, hT₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ SYTlam) (lam.spechtUnitaryRep g) = 1 := by
    change lam.spechtUnitaryRep.character g = 1
    rw [Nat.Partition.character_spechtUnitaryRep, TauCeti.spechtChar_indiscrete, Int.cast_one]
  have huniv : (Finset.univ : Finset SYTlam) = {T₀} := by
    ext T; simp [hT₀ T]
  rw [LinearMap.trace_eq_matrix_trace ℂ bℂ.toBasis, Matrix.trace,
    huniv, Finset.sum_singleton] at htr
  dsimp [Matrix.diag] at htr
  refine bℂ.toBasis.ext fun T ↦ ?_
  rw [bℂ.coe_toBasis, hT₀ T, LinearMap.id_apply]
  conv_lhs => rw [← bℂ.sum_repr' (lam.spechtUnitaryRep g (bℂ T₀))]
  rw [huniv, Finset.sum_singleton]
  have hcoeff : ⟪bℂ T₀, lam.spechtUnitaryRep g (bℂ T₀)⟫_ℂ =
      LinearMap.toMatrix bℂ.toBasis bℂ.toBasis (lam.spechtUnitaryRep g) T₀ T₀ :=
    (toMatrix_yorBasis_apply lam (lam.spechtUnitaryRep g) T₀ T₀).symm
  rw [hcoeff, htr, one_smul]

/-- Concrete non-vacuity witness ($n \ge 4$, including $n = 4$): for the constant right-invariant
function $f = 1$, the trivial partition $(n)$ contributes $7$ non-zero scalar entries across the
$7$ double-coset representatives, so $7 \le \text{card\_nonzero} \le 49$. -/
theorem seven_le_card_nonzero_reducedSkewSpectrum_const_one {n : ℕ} (hn : 4 ≤ n) :
    7 ≤ Nat.card { e : Fin 7 × Σ lam : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedSkewSpectrum (fun _ ↦ (1 : ℂ)) (Perm.doubleCosetRep n hn e.1)
          e.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n))
        e.2.2.1 e.2.2.2 ≠ 0 } := by
  classical
  rw [Nat.card_eq_fintype_card]
  let lam := Nat.Partition.indiscrete n
  let SYTlam := StandardYoungTableau (YoungDiagram.ofPartition lam)
  have hcard : Fintype.card SYTlam = 1 := by
    have hfin := Nat.Partition.finrank_spechtUnitaryRep_indiscrete n
    rwa [finrank_euclideanSpace] at hfin
  obtain ⟨T₀, _⟩ := Fintype.card_eq_one_iff.mp hcard
  let bℂ := EuclideanSpace.basisFun SYTlam ℂ
  have hnz : ∀ r : Fin 7, LinearMap.toMatrix bℂ.toBasis bℂ.toBasis
      (reducedSkewSpectrum (fun _ ↦ (1 : ℂ)) (Perm.doubleCosetRep n hn r)
        lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)) T₀ T₀ ≠ 0 := fun r ↦ by
    rw [toMatrix_yorBasis_apply, reducedSkewSpectrum_apply]
    have hproj : subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n) =
        LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      rw [subgroupTrivialProjector_apply]
      have hid : ∀ h : Perm.finTwoLastStabilizer n, lam.spechtUnitaryRep h.1 v = v := fun h ↦ by
        rw [spechtUnitaryRep_indiscrete_eq_id, LinearMap.id_apply]
      simp_rw [hid]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul,
        LinearMap.id_apply]
    have hterm : ∀ g g₂ : Perm (Fin n),
        (lam.spechtUnitaryRep g ∘ₗ
          subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)).adjoint
          (lam.spechtUnitaryRep g₂ (bℂ T₀)) = bℂ T₀ := fun g g₂ ↦ by
      rw [hproj, LinearMap.comp_id, spechtUnitaryRep_indiscrete_eq_id,
        spechtUnitaryRep_indiscrete_eq_id, LinearMap.adjoint_id, LinearMap.id_apply,
        LinearMap.id_apply]
    have hsum : (∑ g : Perm (Fin n), ∑ g₂ : Perm (Fin n),
        ((1 : ℂ) * 1 * 1) • (lam.spechtUnitaryRep g ∘ₗ
          subgroupTrivialProjector lam.spechtUnitaryRep (Perm.finTwoLastStabilizer n)).adjoint
          (lam.spechtUnitaryRep g₂ (bℂ T₀))) =
        ∑ _g : Perm (Fin n), ∑ _g₂ : Perm (Fin n), bℂ T₀ :=
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ by
        rw [hterm g g₂, mul_one, mul_one, one_smul]
    rw [hsum]
    simp_rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hG : (Fintype.card (Perm (Fin n)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [show ((Fintype.card (Perm (Fin n)) : ℂ) ^ 2)⁻¹ *
        ((Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin n)) : ℂ)) = 1 by
      rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 hG)], one_smul,
      (orthonormal_iff_ite.mp bℂ.orthonormal) T₀ T₀, ite_eq_left_iff.mpr (absurd rfl)]
    exact one_ne_zero
  let emb : Fin 7 → { e : Fin 7 × Σ p : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition p) ×
        StandardYoungTableau (YoungDiagram.ofPartition p) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedSkewSpectrum (fun _ ↦ (1 : ℂ)) (Perm.doubleCosetRep n hn e.1)
          e.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer n)) e.2.2.1 e.2.2.2 ≠ 0 } :=
    fun r ↦ ⟨(r, ⟨lam, (T₀, T₀)⟩), hnz r⟩
  have hinj : Function.Injective emb := fun r₁ r₂ h ↦ congrArg (fun x ↦ x.1.1) h
  simpa using Fintype.card_le_of_injective emb hinj

/-- Concrete $S_4$ non-vacuity benchmark ($n = 4$): `reducedSkewSpectrum` on constant $f = 1$
has between $7$ and $49$ non-zero scalar matrix entries. -/
theorem card_nonzero_reducedSkewSpectrum_four_const_one :
    1 ≤ Nat.card { e : Fin 7 × Σ lam : (4 : ℕ).Partition,
        StandardYoungTableau (YoungDiagram.ofPartition lam) ×
          StandardYoungTableau (YoungDiagram.ofPartition lam) //
      LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
        (EuclideanSpace.basisFun _ ℂ).toBasis
        (reducedSkewSpectrum (fun _ ↦ (1 : ℂ)) (Perm.doubleCosetRep 4 le_rfl e.1)
          e.2.1.spechtUnitaryRep (Perm.finTwoLastStabilizer 4))
        e.2.2.1 e.2.2.2 ≠ 0 } :=
  (by decide : 1 ≤ 7).trans (seven_le_card_nonzero_reducedSkewSpectrum_const_one le_rfl)

end NonZeroBounds
end Papers.arxiv_2505_23609

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.Aggregation
public import Papers.arxiv_2503_08627.InfiniteFamilyDistinguishing
public import Papers.arxiv_2503_08627.SwitchingOverview
import Mathlib.Tactic.FinCases

/-!
# Bridge Between `Q(k, 2, ±1)` and `GM_{2k}` / `WQH_{2k}`, Stabilizers, and Half-Complementation

This module bridges the general infinite family `qInfFam` (`InfiniteFamily`,
`InfiniteFamilyDistinguishing`) and aggregation machinery (`Aggregation`) to the concrete infinite
families `qGM` and `qWQH` (`SwitchingOverview`) of Abiad, van de Berg, and Simoens,
*Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`):

1. **Right column-permutation transport**: right-multiplying `Q` by `τ.permMatrix ℝ` preserves
   `IsQSwitchingMatrix`, `Q.respectingVecs`, `SimpleGraph.respectingVecsStab Q`,
   `switchingGraphs Q`, `Γ.autQ Q`, `IsDistinguishing` (`isDistinguishing_mul_permMatrix_iff`),
   `IsSwitchingDistinguishing`, `HasCospectralMateViaQGamma`, and `qMateCount`.
2. **Identification of `qGM k` and `qWQH k` with `qInfFam k 2 (-1)` and `qInfFam k 2 1`**: via
   `swapBlocksPerm k` and index reindexing `Fin (k * 2) ≃ Fin (2 * k)`, yielding
   `|𝒱_{GM_{2k}}|`, `|𝒱_{WQH_{2k}}|`, distinguishing, and switching-distinguishing.
3. **Stabilizers, matrix symmetries, and asymptotic template**: full symmetry `⊤` (`(2k)!`) for
   `qGM k` (`2 ≤ k`), block-preserving/swapping stabilizer (`2 * (k!)^2`) for `qWQH k` (`3 ≤ k`),
   and asymptotic formulas for `qMateCount (qGM k)` and `qMateCount (qWQH k)`.
4. **Half-complementation bijection and regular-graph counts**: `halfCompl` gives
   `|ℬ_{WQH_{2k}}| = |ℬ_{GM_{2k}}|`, complement symmetry halves the regular-degree sum,
   and exact counts of `0`-regular (`1`) and `1`-regular (`(2m - 1)!!`) graphs on `Fin (2 * m)`.

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Section 4.2 (`sec:infinitefam`, line 676 and applications for $\mathrm{GM}_{2k}$ and
$\mathrm{WQH}_{2k}$).

-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Matrix Topology

/-! ### Private Matrix-Permutation & Reindex Helpers -/

private lemma permMatrix_mul_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : Equiv.Perm n) (A : Matrix n n R) (i j : n) :
    (σ.permMatrix R * A) i j = A (σ i) j :=
  congrFun (Matrix.permMatrix_mulVec σ (v := fun x ↦ A x j)) i

private lemma mul_permMatrix_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (τ : Equiv.Perm n) (i j : n) :
    (A * τ.permMatrix R) i j = A i (τ⁻¹ j) := by
  have h : (A * τ.permMatrix R)ᵀ j i = Aᵀ (τ⁻¹ j) i := by
    rw [Matrix.transpose_mul, Matrix.transpose_permMatrix, permMatrix_mul_apply]
  simpa only [Matrix.transpose_apply] using h

private lemma permMatrix_conj_eq_reindex {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (τ : Equiv.Perm n) (M : Matrix n n R) :
    (τ.permMatrix R)ᵀ * M * τ.permMatrix R = M.reindex τ τ := by
  ext i j
  rw [Matrix.transpose_permMatrix, Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply]
  rfl

private lemma reindex_mulVec_apply {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (M : Matrix V V ℝ) (v : W → ℝ) (j : W) :
    (M.reindex e e *ᵥ v) j = (M *ᵥ (v ∘ e)) (e.symm j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← e.sum_comp (fun w ↦ M (e.symm j) (e.symm w) * v w)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [e.symm_apply_apply]

private lemma mem_respectingVecs_reindex_iff {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (Q : Matrix V V ℝ) (v : W → ℝ) :
    v ∈ (Q.reindex e e).respectingVecs ↔ (v ∘ e) ∈ Q.respectingVecs := by
  rw [Matrix.mem_respectingVecs, Matrix.mem_respectingVecs]
  have htr : (Q.reindex e e)ᵀ = Qᵀ.reindex e e := by ext i j; rfl
  simp only [Matrix.isBinaryVec_iff, htr, reindex_mulVec_apply, Function.comp_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x ↦ h1 (e x), fun x ↦ by
      simpa only [Equiv.symm_apply_apply] using h2 (e x)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun y ↦ by
      simpa only [Equiv.apply_symm_apply] using h1 (e.symm y), fun y ↦ h2 (e.symm y)⟩⟩

private lemma card_respectingVecs_reindex {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (Q : Matrix V V ℝ) :
    Nat.card (Q.reindex e e).respectingVecs = Nat.card Q.respectingVecs := by
  refine Nat.card_congr
    { toFun := fun v ↦ ⟨v.1 ∘ e, (mem_respectingVecs_reindex_iff e Q v.1).mp v.2⟩
      invFun := fun w ↦ ⟨w.1 ∘ e.symm, (mem_respectingVecs_reindex_iff e Q (w.1 ∘ e.symm)).mpr
        (by
          have hw : (w.1 ∘ e.symm) ∘ e = w.1 := funext fun x ↦ congrArg w.1 (e.symm_apply_apply x)
          rw [hw]; exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun y ↦ congrArg v.1 (e.apply_symm_apply y)
      right_inv := fun w ↦ Subtype.ext <| funext fun x ↦ congrArg w.1 (e.symm_apply_apply x) }

private lemma isDistinguishing_reindex {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {Q : Matrix V V ℝ} {Γ : SimpleGraph W}
    (h : SimpleGraph.IsDistinguishing Q (Γ.comap e.toEmbedding)) :
    SimpleGraph.IsDistinguishing (Q.reindex e e) Γ := by
  intro φ hφ hfix
  let φ' : Γ.comap e.toEmbedding ≃g Γ.comap e.toEmbedding :=
    { toEquiv := (e.trans φ.toEquiv).trans e.symm
      map_rel_iff' := by simp [SimpleGraph.comap_adj, φ.map_rel_iff] }
  have comp_pre : ∀ w : V → ℝ, (w ∘ e.symm) ∈ (Q.reindex e e).respectingVecs ↔
      w ∈ Q.respectingVecs := fun w ↦ by
    rw [mem_respectingVecs_reindex_iff]
    have hw : (w ∘ e.symm) ∘ e = w := funext fun x ↦ congrArg w (e.symm_apply_apply x)
    rw [hw]
  have hφ'_aut : φ' ∈ (Γ.comap e.toEmbedding).autQ Q := by
    rw [SimpleGraph.mem_autQ_iff_mapsTo]
    intro w hw
    have hact := (SimpleGraph.mem_autQ_iff_mapsTo _ _ φ).mp hφ ((comp_pre w).mpr hw)
    rw [mem_respectingVecs_reindex_iff] at hact
    convert hact using 1
    ext x; simp [SimpleGraph.permVecAct_apply, φ', Equiv.Perm.inv_def]
  have hφ'_fix : ∀ w ∈ Q.respectingVecs, SimpleGraph.permVecAct φ'.toEquiv w = w := by
    intro w hw
    ext x
    have hx := congrFun (hfix (w ∘ e.symm) ((comp_pre w).mpr hw)) (e x)
    simpa [SimpleGraph.permVecAct_apply, φ', Equiv.Perm.inv_def] using hx
  have h1 := h φ' hφ'_aut hφ'_fix
  ext j
  simpa [φ'] using congrArg (fun (ψ : Γ.comap e.toEmbedding ≃g Γ.comap e.toEmbedding) ↦
    e (ψ (e.symm j))) h1

private lemma switchedAdjMatrix_reindex {V W : Type*} [Fintype V]
    [Fintype W] (e : V ≃ W) (Q : Matrix V V ℝ) (Γ : SimpleGraph W)
    [DecidableRel Γ.Adj] :
    Matrix.switchedAdjMatrix (Q.reindex e e) Γ =
      (Matrix.switchedAdjMatrix Q (Γ.comap e.toEmbedding)).reindex e e := by
  ext i j
  simp only [Matrix.switchedAdjMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp (fun x ↦ (∑ y, Q (e.symm y) (e.symm i) * Γ.adjMatrix ℝ y x) *
    Q (e.symm x) (e.symm j))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [e.symm_apply_apply]
  refine congrArg (· * Q k (e.symm j)) ?_
  rw [← e.sum_comp (fun y ↦ Q (e.symm y) (e.symm i) * Γ.adjMatrix ℝ y (e k))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [SimpleGraph.adjMatrix_apply]

private lemma isSwitchingDistinguishing_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) {Q : Matrix V V ℝ} {Γ : SimpleGraph W}
    [DecidableRel Γ.Adj]
    (h : SimpleGraph.IsSwitchingDistinguishing Q (Γ.comap e.toEmbedding)) :
    SimpleGraph.IsSwitchingDistinguishing (Q.reindex e e) Γ := by
  classical
  rintro ⟨φ, hmat, hvec⟩
  apply h
  let φ' : Equiv.Perm V := (e.trans φ).trans e.symm
  refine ⟨φ', ?_, ?_⟩
  · ext i₁ i₂
    have h1 := congrFun (congrFun hmat (e i₁)) (e i₂)
    have hL : ((φ'.permMatrix ℝ)ᵀ * (Γ.comap e.toEmbedding).adjMatrix ℝ * φ'.permMatrix ℝ)
        i₁ i₂ = ((φ.permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ * φ.permMatrix ℝ) (e i₁) (e i₂) := by
      rw [permMatrix_conj_eq_reindex, permMatrix_conj_eq_reindex]
      simp [Matrix.reindex_apply, SimpleGraph.adjMatrix_apply, φ']
    have hR : Matrix.switchedAdjMatrix Q (Γ.comap e.toEmbedding) i₁ i₂ =
        Matrix.switchedAdjMatrix (Q.reindex e e) Γ (e i₁) (e i₂) := by
      rw [switchedAdjMatrix_reindex]
      simp [Matrix.reindex_apply]
    rw [hL, hR, h1]
  · intro w hw i
    have hw' : (w ∘ e.symm) ∈ (Q.reindex e e).respectingVecs := by
      rw [mem_respectingVecs_reindex_iff]
      have hwe : (w ∘ e.symm) ∘ e = w := funext fun x ↦ congrArg w (e.symm_apply_apply x)
      rw [hwe]; exact hw
    have hi := hvec (w ∘ e.symm) hw' (e i)
    have htr : (Q.reindex e e)ᵀ = Qᵀ.reindex e e := by ext a b; rfl
    rw [htr, reindex_mulVec_apply] at hi
    simpa [Function.comp_def, φ'] using hi

/-! ### 1. Right Column-Permutation Transport -/

/-- Right-multiplying `Q` by a permutation matrix produces a permutation-equivalent matrix. -/
theorem areMatrixEquivalent_mul_permMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) : Matrix.AreMatrixEquivalent (Q * τ.permMatrix ℝ) Q :=
  ⟨1, τ, by simp⟩

/-- Right column-permutation preserves `IsQSwitchingMatrix`. -/
theorem isQSwitchingMatrix_mul_permMatrix_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) :
    IsQSwitchingMatrix (Q * τ.permMatrix ℝ) ↔ IsQSwitchingMatrix Q := by
  have heq := areMatrixEquivalent_mul_permMatrix Q τ
  rw [isQSwitchingMatrix_iff, isQSwitchingMatrix_iff]
  exact and_congr heq.mem_orthogonalGroup_iff heq.hasNoIntegralCols_iff

/-- Right column-permutation preserves `respectingVecs` identically. -/
theorem respectingVecs_mul_permMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) : (Q * τ.permMatrix ℝ).respectingVecs = Q.respectingVecs := by
  ext v
  rw [Matrix.mem_respectingVecs, Matrix.mem_respectingVecs]
  refine and_congr_right fun _ ↦ ?_
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    ← SimpleGraph.permVecAct_eq_transpose_permMatrix_mulVec]
  simp only [Matrix.isBinaryVec_iff, SimpleGraph.permVecAct_apply]
  exact ⟨fun h j ↦ by simpa using h (τ j), fun h i ↦ h (τ⁻¹ i)⟩

/-- Right column-permutation preserves `SimpleGraph.respectingVecsStab` identically. -/
theorem respectingVecsStab_mul_permMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) :
    SimpleGraph.respectingVecsStab (Q * τ.permMatrix ℝ) = SimpleGraph.respectingVecsStab Q := by
  ext σ
  simp [SimpleGraph.mem_respectingVecsStab_iff, respectingVecs_mul_permMatrix]

/-- Conjugation formula for `Matrix.switchedAdjMatrix` under right column-permutation. -/
theorem switchedAdjMatrix_mul_permMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (Γ : SimpleGraph (Fin m)) [DecidableRel Γ.Adj] :
    Matrix.switchedAdjMatrix (Q * τ.permMatrix ℝ) Γ =
      (Matrix.switchedAdjMatrix Q Γ).reindex τ τ := by
  rw [Matrix.switchedAdjMatrix_def, Matrix.switchedAdjMatrix_def, Matrix.transpose_mul,
    ← permMatrix_conj_eq_reindex]
  simp only [Matrix.mul_assoc]

/-- Right column-permutation preserves `Matrix.IsSwitchingGraph`. -/
theorem isSwitchingGraph_mul_permMatrix_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (Γ : SimpleGraph (Fin m)) [DecidableRel Γ.Adj] :
    Matrix.IsSwitchingGraph (Q * τ.permMatrix ℝ) Γ ↔ Matrix.IsSwitchingGraph Q Γ := by
  rw [Matrix.isSwitchingGraph_iff, Matrix.isSwitchingGraph_iff, switchedAdjMatrix_mul_permMatrix,
    Matrix.isAdjMatrix_reindex_iff]

/-- Right column-permutation preserves `switchingGraphs` identically. -/
theorem switchingGraphs_mul_permMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) : switchingGraphs (Q * τ.permMatrix ℝ) = switchingGraphs Q := by
  classical
  ext Γ
  simp [mem_switchingGraphs_iff, isSwitchingGraph_mul_permMatrix_iff]

/-- Right column-permutation preserves `Γ.autQ` identically. -/
theorem autQ_mul_permMatrix {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (τ : Equiv.Perm (Fin m))
    (Γ : SimpleGraph (Fin m)) : Γ.autQ (Q * τ.permMatrix ℝ) = Γ.autQ Q := by
  ext φ
  simp [SimpleGraph.mem_autQ_iff_mapsTo, respectingVecs_mul_permMatrix]

/-- Right column-permutation preserves `SimpleGraph.IsDistinguishing`. -/
theorem isDistinguishing_mul_permMatrix_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (Γ : SimpleGraph (Fin m)) :
    SimpleGraph.IsDistinguishing (Q * τ.permMatrix ℝ) Γ ↔ SimpleGraph.IsDistinguishing Q Γ := by
  simp [SimpleGraph.isDistinguishing_iff, autQ_mul_permMatrix, respectingVecs_mul_permMatrix]

/-- Right column-permutation preserves `SimpleGraph.IsSwitchingDistinguishing`. -/
theorem isSwitchingDistinguishing_mul_permMatrix_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (Γ : SimpleGraph (Fin m)) [DecidableRel Γ.Adj] :
    SimpleGraph.IsSwitchingDistinguishing (Q * τ.permMatrix ℝ) Γ ↔
      SimpleGraph.IsSwitchingDistinguishing Q Γ := by
  rw [SimpleGraph.isSwitchingDistinguishing_iff, SimpleGraph.isSwitchingDistinguishing_iff]
  have hre_inj : ∀ A B : Matrix (Fin m) (Fin m) ℝ, A.reindex τ τ = B.reindex τ τ ↔ A = B :=
    fun A B ↦ ⟨fun h ↦ by ext i j; simpa using congrFun (congrFun h (τ i)) (τ j),
      fun h ↦ h ▸ rfl⟩
  have hstep : ∀ φ : Equiv.Perm (Fin m),
      (((τ * φ).permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ * (τ * φ).permMatrix ℝ =
        Matrix.switchedAdjMatrix (Q * τ.permMatrix ℝ) Γ ∧
        ∀ v ∈ (Q * τ.permMatrix ℝ).respectingVecs,
          ∀ i : Fin m, v i = ((Q * τ.permMatrix ℝ)ᵀ *ᵥ v) ((τ * φ) i)) ↔
      ((φ.permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ * φ.permMatrix ℝ = Matrix.switchedAdjMatrix Q Γ ∧
        ∀ v ∈ Q.respectingVecs, ∀ i : Fin m, v i = (Qᵀ *ᵥ v) (φ i)) := fun φ ↦ by
    refine and_congr ?_ ?_
    · rw [Matrix.permMatrix_mul, Matrix.transpose_mul,
        show (τ.permMatrix ℝ)ᵀ * (φ.permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ *
            (φ.permMatrix ℝ * τ.permMatrix ℝ) =
          (τ.permMatrix ℝ)ᵀ * ((φ.permMatrix ℝ)ᵀ * Γ.adjMatrix ℝ * φ.permMatrix ℝ) *
            τ.permMatrix ℝ by simp only [Matrix.mul_assoc],
        permMatrix_conj_eq_reindex, switchedAdjMatrix_mul_permMatrix, hre_inj]
    · rw [respectingVecs_mul_permMatrix]
      refine forall₂_congr fun v _ ↦ forall_congr' fun i ↦ ?_
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        ← SimpleGraph.permVecAct_eq_transpose_permMatrix_mulVec, SimpleGraph.permVecAct_apply]
      simp
  refine not_congr ⟨fun ⟨ψ, hψ⟩ ↦ ⟨τ⁻¹ * ψ, (hstep (τ⁻¹ * ψ)).mp (by simpa using hψ)⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨τ * φ, (hstep φ).mpr hφ⟩⟩

/-- Right column-permutation preserves `SimpleGraph.HasQSwitchingTuple` on the same tuple `X`. -/
theorem hasQSwitchingTuple_mul_permMatrix_iff {m : ℕ} {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (Q : Matrix (Fin m) (Fin m) ℝ) (τ : Equiv.Perm (Fin m))
    (X : Fin m ↪ W) :
    G.HasQSwitchingTuple (Q * τ.permMatrix ℝ) X ↔ G.HasQSwitchingTuple Q X := by
  rw [SimpleGraph.hasQSwitchingTuple_iff, SimpleGraph.hasQSwitchingTuple_iff]
  refine and_congr (isSwitchingGraph_mul_permMatrix_iff Q τ (G.comap X))
    (forall₂_congr fun w _ ↦ ?_)
  exact (Matrix.mem_respectingVecs _ _).symm.trans <| by
    rw [respectingVecs_mul_permMatrix]; exact Matrix.mem_respectingVecs Q _

/-- Right column-permutation preserves `SimpleGraph.HasQGammaSwitchingTuple` on the same `X`. -/
theorem hasQGammaSwitchingTuple_mul_permMatrix_iff {m : ℕ} {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (Q : Matrix (Fin m) (Fin m) ℝ) (τ : Equiv.Perm (Fin m))
    (Γ : SimpleGraph (Fin m)) (X : Fin m ↪ W) :
    G.HasQGammaSwitchingTuple (Q * τ.permMatrix ℝ) Γ X ↔ G.HasQGammaSwitchingTuple Q Γ X := by
  rw [SimpleGraph.hasQGammaSwitchingTuple_iff, SimpleGraph.hasQGammaSwitchingTuple_iff,
    hasQSwitchingTuple_mul_permMatrix_iff]

/-- The switched graph `G.qSwitch (Q * τ.permMatrix ℝ) X` is isomorphic to `G.qSwitch Q X` via
permuting the vertices in `X` by `τ⁻¹` and fixing outside vertices. -/
noncomputable def qSwitch_mul_permMatrix_iso {m : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (X : Fin m ↪ W) :
    G.qSwitch (Q * τ.permMatrix ℝ) X ≃g G.qSwitch Q X where
  toEquiv :=
    (SimpleGraph.splitEquiv X).symm.trans
      ((Equiv.sumCongr τ⁻¹ (Equiv.refl _)).trans (SimpleGraph.splitEquiv X))
  map_rel_iff' := by
    classical
    intro u v
    let π : W ≃ W :=
      (SimpleGraph.splitEquiv X).symm.trans
        ((Equiv.sumCongr τ⁻¹ (Equiv.refl _)).trans (SimpleGraph.splitEquiv X))
    have hπ_in : ∀ i : Fin m, π (X i) = X (τ⁻¹ i) := fun i ↦ by
      dsimp [π]; rw [← SimpleGraph.splitEquiv_inl X i, Equiv.symm_apply_apply]; rfl
    have hπ_out : ∀ y : {w : W // w ∉ Set.range X}, π y.1 = y.1 := fun y ↦ by
      dsimp [π]; rw [← SimpleGraph.splitEquiv_inr X y, Equiv.symm_apply_apply]; rfl
    have hmul : ∀ (w : W) (i : Fin m),
        ((Q * τ.permMatrix ℝ)ᵀ *ᵥ fun k ↦ if G.Adj (X k) w then (1 : ℝ) else 0) i =
          (Qᵀ *ᵥ fun k ↦ if G.Adj (X k) w then (1 : ℝ) else 0) (τ⁻¹ i) := fun w i ↦ by
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        ← SimpleGraph.permVecAct_eq_transpose_permMatrix_mulVec, SimpleGraph.permVecAct_apply]
    obtain ⟨a, rfl⟩ := (SimpleGraph.splitEquiv X).surjective u
    obtain ⟨b, rfl⟩ := (SimpleGraph.splitEquiv X).surjective v
    rcases a with i | y <;> rcases b with j | z
    · simp only [SimpleGraph.splitEquiv_inl]
      change (G.qSwitch Q X).Adj (π (X i)) (π (X j)) ↔
        (G.qSwitch (Q * τ.permMatrix ℝ) X).Adj (X i) (X j)
      rw [hπ_in i, hπ_in j]
      have h1 : (G.qSwitch Q X).Adj (X (τ⁻¹ i)) (X (τ⁻¹ j)) ↔
          ((G.qSwitch Q X).comap X).Adj (τ⁻¹ i) (τ⁻¹ j) := Iff.rfl
      have h2 : (G.qSwitch (Q * τ.permMatrix ℝ) X).Adj (X i) (X j) ↔
          ((G.qSwitch (Q * τ.permMatrix ℝ) X).comap X).Adj i j := Iff.rfl
      rw [h1, h2, SimpleGraph.comap_qSwitch_adj_iff, SimpleGraph.comap_qSwitch_adj_iff,
        switchedAdjMatrix_mul_permMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
        τ⁻¹.injective.ne_iff]
      rfl
    · simp only [SimpleGraph.splitEquiv_inl, SimpleGraph.splitEquiv_inr]
      change (G.qSwitch Q X).Adj (π (X i)) (π z.1) ↔
        (G.qSwitch (Q * τ.permMatrix ℝ) X).Adj (X i) z.1
      rw [hπ_in i, hπ_out z, SimpleGraph.qSwitch_adj_tuple_outside G Q X (τ⁻¹ i) z.2,
        SimpleGraph.qSwitch_adj_tuple_outside G (Q * τ.permMatrix ℝ) X i z.2, hmul z.1 i]
    · simp only [SimpleGraph.splitEquiv_inr, SimpleGraph.splitEquiv_inl]
      change (G.qSwitch Q X).Adj (π y.1) (π (X j)) ↔
        (G.qSwitch (Q * τ.permMatrix ℝ) X).Adj y.1 (X j)
      rw [hπ_out y, hπ_in j, SimpleGraph.adj_comm (G := G.qSwitch Q X),
        SimpleGraph.adj_comm (G := G.qSwitch (Q * τ.permMatrix ℝ) X),
        SimpleGraph.qSwitch_adj_tuple_outside G Q X (τ⁻¹ j) y.2,
        SimpleGraph.qSwitch_adj_tuple_outside G (Q * τ.permMatrix ℝ) X j y.2, hmul y.1 j]
    · simp only [SimpleGraph.splitEquiv_inr]
      change (G.qSwitch Q X).Adj (π y.1) (π z.1) ↔
        (G.qSwitch (Q * τ.permMatrix ℝ) X).Adj y.1 z.1
      rw [hπ_out y, hπ_out z, SimpleGraph.qSwitch_adj_outside G Q X y.2 z.2,
        SimpleGraph.qSwitch_adj_outside G (Q * τ.permMatrix ℝ) X y.2 z.2]

/-- Right column-permutation preserves `HasCospectralMateViaQGamma`. -/
theorem hasCospectralMateViaQGamma_mul_permMatrix_iff {m : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (G : SimpleGraph W) (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (Γ : SimpleGraph (Fin m)) :
    HasCospectralMateViaQGamma G (Q * τ.permMatrix ℝ) Γ ↔ HasCospectralMateViaQGamma G Q Γ := by
  classical
  rw [hasCospectralMateViaQGamma_iff, hasCospectralMateViaQGamma_iff]
  refine exists_congr fun X ↦ and_congr (hasQGammaSwitchingTuple_mul_permMatrix_iff G Q τ Γ X) ?_
  let e := qSwitch_mul_permMatrix_iso G Q τ X
  rw [isCospectralMate_iff, isCospectralMate_iff]
  exact and_congr ⟨fun h ↦ h.trans e.areCospectral, fun h ↦ h.trans e.symm.areCospectral⟩
    ⟨fun h ↦ ⟨fun φ ↦ h.false (φ.trans e.symm)⟩, fun h ↦ ⟨fun φ ↦ h.false (φ.trans e)⟩⟩

/-- Right column-permutation preserves `HasCospectralMateViaQ`. -/
theorem hasCospectralMateViaQ_mul_permMatrix_iff {m : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (Q : Matrix (Fin m) (Fin m) ℝ) (τ : Equiv.Perm (Fin m)) :
    HasCospectralMateViaQ G (Q * τ.permMatrix ℝ) ↔ HasCospectralMateViaQ G Q := by
  classical
  rw [hasCospectralMateViaQ_iff, hasCospectralMateViaQ_iff]
  refine exists_congr fun X ↦ and_congr (hasQSwitchingTuple_mul_permMatrix_iff G Q τ X) ?_
  let e := qSwitch_mul_permMatrix_iso G Q τ X
  rw [isCospectralMate_iff, isCospectralMate_iff]
  exact and_congr ⟨fun h ↦ h.trans e.areCospectral, fun h ↦ h.trans e.symm.areCospectral⟩
    ⟨fun h ↦ ⟨fun φ ↦ h.false (φ.trans e.symm)⟩, fun h ↦ ⟨fun φ ↦ h.false (φ.trans e)⟩⟩

/-- Right column-permutation preserves `qMateCount`. -/
theorem qMateCount_mul_permMatrix_eq {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (τ : Equiv.Perm (Fin m)) (n : ℕ) : qMateCount (Q * τ.permMatrix ℝ) n = qMateCount Q n := by
  rw [qMateCount_def, qMateCount_def]
  exact SimpleGraph.unlabeledCount_congr fun C ↦
    SimpleGraph.liftUnlabeled_congr (fun G ↦ hasCospectralMateViaQ_mul_permMatrix_iff G Q τ) C

/-! ### 2. Identification of `qGM k` and `qWQH k` with `qInfFam k 2 (-1)` and `qInfFam k 2 1` -/

/-- Involutive block-swap permutation on `Fin (2 * k)` exchanging `{0, ..., k - 1}` and
`{k, ..., 2 * k - 1}` while preserving in-block offsets. -/
def swapBlocksPerm (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun i := if h : i.1 < k then ⟨i.1 + k, by omega⟩ else ⟨i.1 - k, by omega⟩
  invFun i := if h : i.1 < k then ⟨i.1 + k, by omega⟩ else ⟨i.1 - k, by omega⟩
  left_inv i := by
    apply Fin.ext; have := i.2
    by_cases h : i.1 < k
    · simp [h, show ¬ i.1 + k < k by omega]
    · simp [h, show i.1 - k < k by omega]; omega
  right_inv i := by
    apply Fin.ext; have := i.2
    by_cases h : i.1 < k
    · simp [h, show ¬ i.1 + k < k by omega]
    · simp [h, show i.1 - k < k by omega]; omega

@[simp]
theorem swapBlocksPerm_apply (k : ℕ) (i : Fin (2 * k)) :
    swapBlocksPerm k i = if h : i.1 < k then ⟨i.1 + k, by omega⟩ else ⟨i.1 - k, by omega⟩ := by
  rfl

@[simp]
theorem swapBlocksPerm_symm (k : ℕ) : (swapBlocksPerm k)⁻¹ = swapBlocksPerm k := by
  ext i; rfl

private def blockEquiv2k (k : ℕ) : Fin 2 × Fin k ≃ Fin (2 * k) :=
  (blockEquiv k 2).trans (finCongr (Nat.mul_comm k 2))

private lemma swapBlocksPerm_blockEquiv2k (k : ℕ) (r : Fin 2) (s : Fin k) :
    swapBlocksPerm k (blockEquiv2k k (r, s)) =
      blockEquiv2k k (Equiv.swap (0 : Fin 2) 1 r, s) := by
  apply Fin.ext; have := s.2
  fin_cases r <;> simp [blockEquiv2k, swapBlocksPerm_apply]
  omega

private lemma blockEquiv2k_lt_iff (k : ℕ) (r : Fin 2) (s : Fin k) :
    (blockEquiv2k k (r, s)).1 < k ↔ r = 0 := by
  fin_cases r <;> simp [blockEquiv2k]

private lemma cycNext_two_zero : cycNext (0 : Fin 2) = 1 := by
  have h : (cycNext (0 : Fin 2)).1 ≠ (0 : Fin 2).1 := fun h0 ↦
    cycNext_ne_self (le_refl 2) 0 (Fin.ext h0)
  exact Fin.ext (by have := (cycNext (0 : Fin 2)).2; dsimp at h ⊢; omega)

private lemma cycNext_two_one : cycNext (1 : Fin 2) = 0 := by
  have h : (cycNext (1 : Fin 2)).1 ≠ (1 : Fin 2).1 := fun h1 ↦
    cycNext_ne_self (le_refl 2) 1 (Fin.ext h1)
  exact Fin.ext (by have := (cycNext (1 : Fin 2)).2; dsimp at h ⊢; omega)

private lemma qInfFam_two_apply {k : ℕ} (hk : 1 ≤ k) (c : ℤ) (r₁ r₂ : Fin 2) (s₁ s₂ : Fin k) :
    qInfFam k 2 c (blockEquiv k 2 (r₁, s₁)) (blockEquiv k 2 (r₂, s₂)) =
      if r₁ = r₂ then 1 / (k : ℝ)
      else if s₁ = s₂ then (c : ℝ) * ((k : ℝ) - 1) / (k : ℝ)
      else -(c : ℝ) / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x := blockEquiv k 2 (r₁, s₁)
  let v : Fin (k * 2) → ℝ := fun z ↦ if z = x then 1 else 0
  have hv : Matrix.IsBinaryVec v := fun z ↦ by dsimp [v]; split_ifs <;> simp
  have hmv : ((qInfFam k 2 c)ᵀ *ᵥ v) (blockEquiv k 2 (r₂, s₂)) =
      qInfFam k 2 c x (blockEquiv k 2 (r₂, s₂)) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp [v, Matrix.transpose_apply]
    · intro z _ hz; simp [v, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul := a_mul_transpose_qInfFam_mulVec hk (le_refl 2) c hv r₂ s₂
  rw [hmv] at hmul
  have hsum : ∀ r : Fin 2, blockIntSum v r = if r = r₁ then 1 else 0 := fun r ↦ by
    rw [blockIntSum_def]
    by_cases hr : r = r₁
    · subst hr
      have hf : (∑ s : Fin k, if v (blockEquiv k 2 (r, s)) = 1 then (1 : ℤ) else 0) =
          ∑ s : Fin k, if s = s₁ then (1 : ℤ) else 0 := Finset.sum_congr rfl fun s _ ↦ by
        simp [v, x, (blockEquiv k 2).injective.eq_iff]
      rw [hf, Finset.sum_ite_eq']
      simp
    · have hf : ∑ s : Fin k, (if v (blockEquiv k 2 (r, s)) = 1 then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          have hne : blockEquiv k 2 (r, s) ≠ x := fun heq ↦
            hr (congrArg Prod.fst ((blockEquiv k 2).injective heq))
          simp [v, hne]
      rw [hf, ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)]
  rw [hsum r₂, hsum (cycNext r₂)] at hmul
  dsimp [v, x] at hmul
  simp only [(blockEquiv k 2).injective.eq_iff] at hmul
  have hval : qInfFam k 2 c x (blockEquiv k 2 (r₂, s₂)) =
      ((if r₂ = r₁ then (1 : ℤ) else 0) - c * (if cycNext r₂ = r₁ then 1 else 0) : ℤ) / k +
        c * (if (cycNext r₂, s₂) = (r₁, s₁) then (1 : ℝ) else 0) := by
    apply mul_left_cancel₀ hk0
    rw [mul_add, hmul, mul_div_cancel₀ _ hk0]
    ring
  have hcyc_eq : ∀ {a b : Fin 2}, a ≠ b → cycNext a = b := fun {a b} hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact cycNext_two_zero |
      exact cycNext_two_one
  rw [hval]
  by_cases hr : r₁ = r₂
  · subst hr
    have hne := cycNext_ne_self (le_refl 2) r₁
    have hne' : (cycNext r₁, s₂) ≠ (r₁, s₁) := fun h ↦ hne (congrArg Prod.fst h)
    split_ifs <;> try (exfalso; tauto)
    norm_num
  · have hcyc : cycNext r₂ = r₁ := hcyc_eq (Ne.symm hr)
    by_cases hs : s₁ = s₂
    · subst hs
      have hpeq : (cycNext r₂, s₁) = (r₁, s₁) := Prod.ext hcyc rfl
      split_ifs <;> try (exfalso; tauto)
      push_cast; field_simp [hk0]; ring
    · have hpne : (cycNext r₂, s₂) ≠ (r₁, s₁) := fun h ↦ hs (congrArg Prod.snd h).symm
      split_ifs <;> try (exfalso; tauto)
      push_cast; ring

private lemma blockEquiv2k_symm_finCongr (k : ℕ) (x : Fin 2 × Fin k) :
    (finCongr (Nat.mul_comm k 2)).symm (blockEquiv2k k x) = blockEquiv k 2 x :=
  Equiv.symm_apply_apply _ _

/-- `qGM k` equals the reindexed `qInfFam k 2 (-1)` right-multiplied by
`(swapBlocksPerm k).permMatrix ℝ` (Section 4.2, line 676). -/
theorem qGM_eq_qInfFam_mul_swapBlocks (k : ℕ) :
    qGM k =
      (qInfFam k 2 (-1)).reindex (finCongr (Nat.mul_comm k 2)) (finCongr (Nat.mul_comm k 2)) *
        (swapBlocksPerm k).permMatrix ℝ := by
  by_cases hk0 : k = 0
  · subst hk0; ext i; exact i.elim0
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hsw_ne : ∀ r : Fin 2, Equiv.swap (0 : Fin 2) 1 r ≠ r := by decide
  have hsw_eq : ∀ {a b : Fin 2}, a ≠ b → Equiv.swap (0 : Fin 2) 1 a = b := by decide
  ext i j
  obtain ⟨⟨r₁, s₁⟩, rfl⟩ := (blockEquiv2k k).surjective i
  obtain ⟨⟨r₂, s₂⟩, rfl⟩ := (blockEquiv2k k).surjective j
  rw [mul_permMatrix_apply, swapBlocksPerm_symm, swapBlocksPerm_blockEquiv2k,
    Matrix.reindex_apply, Matrix.submatrix_apply, blockEquiv2k_symm_finCongr,
    blockEquiv2k_symm_finCongr, qInfFam_two_apply (Nat.pos_of_ne_zero hk0), qGM_apply]
  by_cases hr : r₁ = r₂
  · subst hr
    have hne := (hsw_ne r₁).symm
    by_cases hs : s₁ = s₂
    · subst hs
      split_ifs <;> try (exfalso; tauto)
      push_cast; field_simp [hkr]; ring
    · have hne_be : blockEquiv2k k (r₁, s₁) ≠ blockEquiv2k k (r₁, s₂) := fun h ↦
        hs (congrArg Prod.snd ((blockEquiv2k k).injective h))
      split_ifs <;> try (exfalso; tauto)
      push_cast; ring
  · have hsw := hsw_eq (Ne.symm hr)
    have hne_be : blockEquiv2k k (r₁, s₁) ≠ blockEquiv2k k (r₂, s₂) := fun h ↦
      hr (congrArg Prod.fst ((blockEquiv2k k).injective h))
    split_ifs <;> try (exfalso; tauto)
    rfl

/-- `qGM k` is permutation-equivalent to the reindexed `qInfFam k 2 (-1)`. -/
theorem areMatrixEquivalent_qGM_qInfFam (k : ℕ) :
    Matrix.AreMatrixEquivalent (qGM k)
      ((qInfFam k 2 (-1)).reindex (finCongr (Nat.mul_comm k 2)) (finCongr (Nat.mul_comm k 2))) := by
  rw [qGM_eq_qInfFam_mul_swapBlocks]
  exact areMatrixEquivalent_mul_permMatrix _ _

/-- `qWQH k` equals the reindexed `qInfFam k 2 1` right-multiplied by
`(swapBlocksPerm k).permMatrix ℝ` (Section 4.2, line 676). -/
theorem qWQH_eq_qInfFam_mul_swapBlocks (k : ℕ) :
    qWQH k =
      (qInfFam k 2 1).reindex (finCongr (Nat.mul_comm k 2)) (finCongr (Nat.mul_comm k 2)) *
        (swapBlocksPerm k).permMatrix ℝ := by
  by_cases hk0 : k = 0
  · subst hk0; ext i; exact i.elim0
  have hsw_ne : ∀ r : Fin 2, Equiv.swap (0 : Fin 2) 1 r ≠ r := by decide
  have hsw_eq : ∀ {a b : Fin 2}, a ≠ b → Equiv.swap (0 : Fin 2) 1 a = b := by decide
  ext i j
  obtain ⟨⟨r₁, s₁⟩, rfl⟩ := (blockEquiv2k k).surjective i
  obtain ⟨⟨r₂, s₂⟩, rfl⟩ := (blockEquiv2k k).surjective j
  rw [mul_permMatrix_apply, swapBlocksPerm_symm, swapBlocksPerm_blockEquiv2k,
    Matrix.reindex_apply, Matrix.submatrix_apply, blockEquiv2k_symm_finCongr,
    blockEquiv2k_symm_finCongr, qInfFam_two_apply (Nat.pos_of_ne_zero hk0), qWQH_apply]
  have hlt₁ : (blockEquiv2k k (r₁, s₁)).1 < k ↔ r₁ = 0 := blockEquiv2k_lt_iff k r₁ s₁
  have hlt₂ : (blockEquiv2k k (r₂, s₂)).1 < k ↔ r₂ = 0 := blockEquiv2k_lt_iff k r₂ s₂
  by_cases hr : r₁ = r₂
  · subst hr
    have hne := (hsw_ne r₁).symm
    have htrue : (blockEquiv2k k (r₁, s₁)).1 < k ↔ (blockEquiv2k k (r₁, s₂)).1 < k :=
      hlt₁.trans hlt₂.symm
    by_cases hs : s₁ = s₂
    · subst hs
      split_ifs <;> try (exfalso; tauto)
      push_cast; ring
    · have hne_be : blockEquiv2k k (r₁, s₁) ≠ blockEquiv2k k (r₁, s₂) := fun h ↦
        hs (congrArg Prod.snd ((blockEquiv2k k).injective h))
      split_ifs <;> try (exfalso; tauto)
      push_cast; ring
  · have hsw := hsw_eq (Ne.symm hr)
    have hnot : ¬ (r₁ = 0 ↔ r₂ = 0) := fun hiff ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all
    have hfalse : ¬ ((blockEquiv2k k (r₁, s₁)).1 < k ↔ (blockEquiv2k k (r₂, s₂)).1 < k) := fun h ↦
      hnot (hlt₁.symm.trans (h.trans hlt₂))
    have hne_be : blockEquiv2k k (r₁, s₁) ≠ blockEquiv2k k (r₂, s₂) := fun h ↦
      hr (congrArg Prod.fst ((blockEquiv2k k).injective h))
    split_ifs <;> try (exfalso; tauto)
    rfl

/-- `qWQH k` is permutation-equivalent to the reindexed `qInfFam k 2 1`. -/
theorem areMatrixEquivalent_qWQH_qInfFam (k : ℕ) :
    Matrix.AreMatrixEquivalent (qWQH k)
      ((qInfFam k 2 1).reindex (finCongr (Nat.mul_comm k 2)) (finCongr (Nat.mul_comm k 2))) := by
  rw [qWQH_eq_qInfFam_mul_swapBlocks]
  exact areMatrixEquivalent_mul_permMatrix _ _

/-- Number of `Q_{GM_{2k}}`-respecting vectors for `1 ≤ k`. -/
theorem card_respectingVecs_qGM {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (qGM k).respectingVecs = 4 + ∑ i ∈ Finset.Ico 1 k, (k.choose i) ^ 2 := by
  rw [qGM_eq_qInfFam_mul_swapBlocks, respectingVecs_mul_permMatrix, card_respectingVecs_reindex]
  have h := card_respectingVecs_qInfFam hk (le_refl 2) (Or.inr rfl)
  simpa [show ¬ Odd 2 by decide] using h

/-- Number of `Q_{WQH_{2k}}`-respecting vectors for `1 ≤ k`. -/
theorem card_respectingVecs_qWQH {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (qWQH k).respectingVecs = 4 + ∑ i ∈ Finset.Ico 1 k, (k.choose i) ^ 2 := by
  rw [qWQH_eq_qInfFam_mul_swapBlocks, respectingVecs_mul_permMatrix, card_respectingVecs_reindex]
  have h := card_respectingVecs_qInfFam hk (le_refl 2) (Or.inl rfl)
  simpa [show ¬ Odd 2 by decide] using h

/-- Every `(qGM k, Γ)`-switching (`2 ≤ k`) is distinguishing and switching-distinguishing. -/
theorem distinguishing_qGM {k : ℕ} (hk : 2 ≤ k) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] :
    SimpleGraph.IsDistinguishing (qGM k) Γ ∧
      SimpleGraph.IsSwitchingDistinguishing (qGM k) Γ := by
  rw [qGM_eq_qInfFam_mul_swapBlocks, isDistinguishing_mul_permMatrix_iff,
    isSwitchingDistinguishing_mul_permMatrix_iff]
  have hinf := distinguishing_qInfFam hk (le_refl 2) (Or.inr rfl) (fun ⟨_, ho, _⟩ ↦ by
    cases ho; omega) (Γ.comap (finCongr (Nat.mul_comm k 2)).toEmbedding)
  exact ⟨isDistinguishing_reindex _ hinf.1, isSwitchingDistinguishing_reindex _ hinf.2⟩

/-- Every `(qWQH k, Γ)`-switching (`2 ≤ k`) is distinguishing and switching-distinguishing. -/
theorem distinguishing_qWQH {k : ℕ} (hk : 2 ≤ k) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] :
    SimpleGraph.IsDistinguishing (qWQH k) Γ ∧
      SimpleGraph.IsSwitchingDistinguishing (qWQH k) Γ := by
  rw [qWQH_eq_qInfFam_mul_swapBlocks, isDistinguishing_mul_permMatrix_iff,
    isSwitchingDistinguishing_mul_permMatrix_iff]
  have hinf := distinguishing_qInfFam hk (le_refl 2) (Or.inl rfl) (fun ⟨_, ho, _⟩ ↦ by
    cases ho; omega) (Γ.comap (finCongr (Nat.mul_comm k 2)).toEmbedding)
  exact ⟨isDistinguishing_reindex _ hinf.1, isSwitchingDistinguishing_reindex _ hinf.2⟩

/-! ### 3. Stabilizers, Matrix Symmetries, and `GM_{2k}` / `WQH_{2k}` Asymptotics -/

/-- Every permutation `σ` commutes with `(qGM k)ᵀ`. -/
theorem qGM_stabQ_matrixSymm (k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) :
    (qGM k)ᵀ * σ.permMatrix ℝ = σ.permMatrix ℝ * (qGM k)ᵀ := by
  ext i j
  rw [qGM_transpose, mul_permMatrix_apply, permMatrix_mul_apply, qGM_apply, qGM_apply]
  have heq : (i = σ.symm j) ↔ (σ i = j) := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  simp only [Equiv.Perm.inv_def, heq]

/-- For `2 ≤ k`, `SimpleGraph.respectingVecsStab (qGM k)` is the full symmetric group. -/
theorem respectingVecsStab_qGM_eq_top {k : ℕ} (hk : 2 ≤ k) :
    SimpleGraph.respectingVecsStab (qGM k) = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  exact (hasCospectralMateViaQGamma_map_of_permMatrix_conj
    (qGM_isRegularOrthogonal (by omega)).mem_orthogonalGroup (qGM_stabQ_matrixSymm k σ)).1

/-- Cardinality of `SimpleGraph.respectingVecsStab (qGM k)` for `2 ≤ k`. -/
theorem card_respectingVecsStab_qGM {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (SimpleGraph.respectingVecsStab (qGM k)) = (2 * k).factorial := by
  rw [respectingVecsStab_qGM_eq_top hk, Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma qWQH_permMatrix_comm_of_halves {k : ℕ} {σ : Equiv.Perm (Fin (2 * k))}
    (h : (∀ i : Fin (2 * k), (σ i).1 < k ↔ i.1 < k) ∨
      (∀ i : Fin (2 * k), (σ i).1 < k ↔ ¬ i.1 < k)) :
    (qWQH k)ᵀ * σ.permMatrix ℝ = σ.permMatrix ℝ * (qWQH k)ᵀ := by
  ext i j
  rw [qWQH_transpose, mul_permMatrix_apply, permMatrix_mul_apply, qWQH_apply, qWQH_apply]
  have heq : (i = σ.symm j) ↔ (σ i = j) := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  have hσj : σ (σ.symm j) = j := σ.apply_symm_apply j
  have hhalf : (i.1 < k ↔ (σ.symm j).1 < k) ↔ ((σ i).1 < k ↔ j.1 < k) := by
    rcases h with hpres | hswap
    · have h1 := hpres i; have h2 := hpres (σ.symm j); rw [hσj] at h2; tauto
    · have h1 := hswap i; have h2 := hswap (σ.symm j); rw [hσj] at h2; tauto
  simp only [Equiv.Perm.inv_def, heq, hhalf]

private lemma pairVec_mem_respectingVecs_qWQH_iff {k : ℕ} (hk : 3 ≤ k)
    {a b : Fin (2 * k)} (hab : a ≠ b) :
    (fun i : Fin (2 * k) ↦ if i = a ∨ i = b then (1 : ℝ) else 0) ∈ (qWQH k).respectingVecs ↔
      ¬ (a.1 < k ↔ b.1 < k) := by
  let v : Fin (2 * k) → ℝ := fun i ↦ if i = a ∨ i = b then 1 else 0
  have hvbin : Matrix.IsBinaryVec v := fun i ↦ by dsimp [v]; split_ifs <;> simp
  have hvcomp : Matrix.IsBinaryVec (v ∘ finCongr (Nat.mul_comm k 2)) := fun i ↦ hvbin _
  change v ∈ _ ↔ _
  rw [qWQH_eq_qInfFam_mul_swapBlocks, respectingVecs_mul_permMatrix, mem_respectingVecs_reindex_iff,
    mem_respectingVecs_qInfFam_iff (by omega) (le_refl 2) (Or.inl rfl),
    and_iff_right hvcomp]
  have hsum_pair : ∀ r : Fin 2,
      (∑ s : Fin k, if (v ∘ finCongr (Nat.mul_comm k 2)) (blockEquiv k 2 (r, s)) = 1 then (1 : ℤ)
        else 0) =
      (if (a.1 < k ↔ r = 0) then 1 else 0) + (if (b.1 < k ↔ r = 0) then 1 else 0) := by
    intro r
    have hsplit : ∀ s : Fin k,
        (if (v ∘ finCongr (Nat.mul_comm k 2)) (blockEquiv k 2 (r, s)) = 1 then (1 : ℤ) else 0) =
        (if blockEquiv2k k (r, s) = a then 1 else 0) +
          (if blockEquiv2k k (r, s) = b then 1 else 0) := fun s ↦ by
      change (if v (blockEquiv2k k (r, s)) = 1 then (1 : ℤ) else 0) = _
      by_cases ha : blockEquiv2k k (r, s) = a <;> by_cases hb : blockEquiv2k k (r, s) = b
      · exact absurd (ha.symm.trans hb) hab
      · simp [v, ha, hab]
      · simp [v, hb, hab.symm]
      · simp [v, ha, hb]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsingle : ∀ x : Fin (2 * k),
        (∑ s : Fin k, if blockEquiv2k k (r, s) = x then (1 : ℤ) else 0) =
          if (x.1 < k ↔ r = 0) then 1 else 0 := fun x ↦ by
      obtain ⟨⟨rx, sx⟩, rfl⟩ := (blockEquiv2k k).surjective x
      simp only [blockEquiv2k_lt_iff]
      by_cases hrx : rx = r
      · subst hrx
        have hsum : (∑ s : Fin k, if blockEquiv2k k (rx, s) = blockEquiv2k k (rx, sx) then (1 : ℤ)
            else 0) = ∑ s : Fin k, if s = sx then (1 : ℤ) else 0 := Finset.sum_congr rfl fun s _ ↦
          by simp [(blockEquiv2k k).injective.eq_iff]
        rw [hsum, Finset.sum_ite_eq']; simp
      · have hzero : ∀ s : Fin k, blockEquiv2k k (r, s) ≠ blockEquiv2k k (rx, sx) := fun s h ↦
          hrx (congrArg Prod.fst ((blockEquiv2k k).injective h)).symm
        have hnot : ¬ (rx = 0 ↔ r = 0) := by fin_cases rx <;> fin_cases r <;> simp_all
        simp [hzero, hnot]
    rw [hsingle a, hsingle b]
  simp_rw [hsum_pair]
  have h01 : (∀ r : Fin 2,
      (if a.1 < k ↔ r = 0 then (1 : ℤ) else 0) + (if b.1 < k ↔ r = 0 then 1 else 0) ≡
        1 * ((if a.1 < k ↔ cycNext r = 0 then (1 : ℤ) else 0) +
          (if b.1 < k ↔ cycNext r = 0 then 1 else 0)) [ZMOD (k : ℤ)]) ↔
      ((if a.1 < k then (1 : ℤ) else 0) + (if b.1 < k then 1 else 0) ≡
        (if ¬ a.1 < k then (1 : ℤ) else 0) + (if ¬ b.1 < k then 1 else 0) [ZMOD (k : ℤ)]) := by
    refine ⟨fun h ↦ by simpa [cycNext_two_zero] using h 0, fun h r ↦ ?_⟩
    fin_cases r
    · simpa [cycNext_two_zero] using h
    · simpa [cycNext_two_one] using h.symm
  rw [h01]
  have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
  · simp only [ha, hb, ↓reduceIte, not_true_eq_false, Int.modEq_iff_dvd, iff_false]
    rintro ⟨q, hq⟩; have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
    rcases this with hle | rfl | hge <;> nlinarith
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceIte, not_false_eq_true, iff_self, not_true_eq_false, iff_false,
      Int.modEq_iff_dvd]
    rintro ⟨q, hq⟩; have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
    rcases this with hle | rfl | hge <;> nlinarith

/-- For `3 ≤ k`, a permutation stabilizes `(qWQH k).respectingVecs` iff it either preserves both
halves `{0, ..., k - 1}` and `{k, ..., 2k - 1}` or swaps them. -/
theorem mem_respectingVecsStab_qWQH_iff {k : ℕ} (hk : 3 ≤ k) (σ : Equiv.Perm (Fin (2 * k))) :
    σ ∈ SimpleGraph.respectingVecsStab (qWQH k) ↔
      (∀ i : Fin (2 * k), (σ i).1 < k ↔ i.1 < k) ∨
        (∀ i : Fin (2 * k), (σ i).1 < k ↔ ¬ i.1 < k) := by
  constructor
  · intro hσ
    have hmaps := (SimpleGraph.mem_respectingVecsStab_iff (qWQH k) σ).mp hσ
    have hσinv := (SimpleGraph.mem_respectingVecsStab_iff (qWQH k) σ⁻¹).mp (Subgroup.inv_mem _ hσ)
    have hsame : ∀ a b : Fin (2 * k),
        ((σ a).1 < k ↔ (σ b).1 < k) ↔ (a.1 < k ↔ b.1 < k) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hact : ∀ (π : Equiv.Perm (Fin (2 * k))) (x y : Fin (2 * k)),
            SimpleGraph.permVecAct π (fun i : Fin (2 * k) ↦ if i = x ∨ i = y then (1 : ℝ) else 0) =
              fun i : Fin (2 * k) ↦ if i = π x ∨ i = π y then (1 : ℝ) else 0 := fun π x y ↦ by
          ext i; simp only [SimpleGraph.permVecAct_apply]
          have heq : (π.symm i = x ∨ π.symm i = y) ↔ (i = π x ∨ i = π y) := by
            rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
          simp only [Equiv.Perm.inv_def, heq]
        have h1 := pairVec_mem_respectingVecs_qWQH_iff hk hab
        have h2 := pairVec_mem_respectingVecs_qWQH_iff hk (σ.injective.ne hab)
        refine not_iff_not.mp ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hv := hσinv (h2.mpr h)
          rw [hact σ⁻¹ (σ a) (σ b)] at hv
          have hv' : (fun i : Fin (2 * k) ↦ if i = a ∨ i = b then (1 : ℝ) else 0) ∈
              (qWQH k).respectingVecs := by
            simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hv
          exact h1.mp hv'
        · have hv := hmaps (h1.mpr h); rw [hact σ a b] at hv; exact h2.mp hv
    let i0 : Fin (2 * k) := ⟨0, by omega⟩
    have hi0 : i0.1 < k := by simp [i0]; omega
    by_cases h0 : (σ i0).1 < k
    · left; intro i; have hi := hsame i i0; simp only [h0, hi0, iff_true] at hi; exact hi
    · right; intro i; have hi := hsame i i0; simp only [h0, hi0, iff_true, iff_false] at hi
      tauto
  · intro h
    exact (hasCospectralMateViaQGamma_map_of_permMatrix_conj
      (qWQH_isRegularOrthogonal (by omega)).mem_orthogonalGroup
      (qWQH_permMatrix_comm_of_halves h)).1

/-- Matrix-symmetry relation `(qWQH k)ᵀ * σ.permMatrix ℝ = σ.permMatrix ℝ * (qWQH k)ᵀ` for
every stabilizer element `σ ∈ SimpleGraph.respectingVecsStab (qWQH k)` (`3 ≤ k`). -/
theorem qWQH_stabQ_matrixSymm {k : ℕ} (hk : 3 ≤ k) {σ : Equiv.Perm (Fin (2 * k))}
    (hσ : σ ∈ SimpleGraph.respectingVecsStab (qWQH k)) :
    (qWQH k)ᵀ * σ.permMatrix ℝ = σ.permMatrix ℝ * (qWQH k)ᵀ :=
  qWQH_permMatrix_comm_of_halves ((mem_respectingVecsStab_qWQH_iff hk σ).mp hσ)

private def splitHalfEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

private lemma splitHalfEquiv_lt_iff (k : ℕ) (x : Fin k ⊕ Fin k) :
    (splitHalfEquiv k x).1 < k ↔ x.isLeft := by
  rcases x with s | s <;> simp [splitHalfEquiv, s.2]

private def permSumInl {α : Type*} (τ : Equiv.Perm (α ⊕ α))
    (hτ : ∀ x, (τ x).isLeft ↔ x.isLeft) : Equiv.Perm α where
  toFun a := match τ (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a
  invFun b := match τ.symm (Sum.inl b) with | Sum.inl a => a | Sum.inr _ => b
  left_inv a := by
    have h1 : (τ (Sum.inl a)).isLeft := (hτ (Sum.inl a)).mpr rfl
    cases h : τ (Sum.inl a) with
    | inl b =>
      have hinv : τ.symm (Sum.inl b) = Sum.inl a := by
        rw [← h]; exact τ.symm_apply_apply (Sum.inl a)
      dsimp only
      rw [h]; dsimp only; rw [hinv]
    | inr c => simp [h] at h1
  right_inv b := by
    have h1 : (τ.symm (Sum.inl b)).isLeft := by
      have h' := (hτ (τ.symm (Sum.inl b))).mp
      rw [τ.apply_symm_apply] at h'
      exact h' rfl
    cases h : τ.symm (Sum.inl b) with
    | inl a =>
      have hf : τ (Sum.inl a) = Sum.inl b := by
        rw [← h]; exact τ.apply_symm_apply (Sum.inl b)
      dsimp only
      rw [h]; dsimp only; rw [hf]
    | inr c => simp [h] at h1

private def permSumInr {α : Type*} (τ : Equiv.Perm (α ⊕ α))
    (hτ : ∀ x, (τ x).isLeft ↔ x.isLeft) : Equiv.Perm α :=
  permSumInl ((Equiv.permCongr (Equiv.sumComm α α)) τ) fun x ↦ by
    cases hx : x with
    | inl a =>
      have h' := (hτ (Sum.inr a)).not
      simp only [Bool.not_eq_true, Sum.isLeft_inr, Bool.false_eq_true] at h'
      cases hτr : τ (Sum.inr a) with
      | inl b => simp [hτr] at h'
      | inr c => simp [hτr]
    | inr a =>
      have h' := (hτ (Sum.inl a)).mpr rfl
      cases hτl : τ (Sum.inl a) with
      | inl b => simp [hτl]
      | inr c => simp [hτl] at h'

private lemma sumCongr_permSum {α : Type*} (τ : Equiv.Perm (α ⊕ α))
    (hτ : ∀ x, (τ x).isLeft ↔ x.isLeft) :
    Equiv.sumCongr (permSumInl τ hτ) (permSumInr τ hτ) = τ := by
  ext x; rcases x with a | a
  · have h1 : (τ (Sum.inl a)).isLeft := (hτ (Sum.inl a)).mpr rfl
    cases h : τ (Sum.inl a) with
    | inl b =>
      rw [Equiv.sumCongr_apply, Sum.map_inl]
      change Sum.inl (match τ (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a) = Sum.inl b
      rw [h]
    | inr c => simp [h] at h1
  · have h1 : ¬ (τ (Sum.inr a)).isLeft := by simp [hτ]
    cases h : τ (Sum.inr a) with
    | inl b => simp [h] at h1
    | inr c =>
      rw [Equiv.sumCongr_apply, Sum.map_inr]
      change Sum.inr (match (Equiv.sumComm α α) (τ ((Equiv.sumComm α α) (Sum.inl a))) with
        | Sum.inl b => b | Sum.inr _ => a) = Sum.inr c
      simp [h]

private lemma permSumInl_sumCongr {α : Type*} (π₀ π₁ : Equiv.Perm α)
    (h : ∀ x, ((Equiv.sumCongr π₀ π₁) x).isLeft ↔ x.isLeft) :
    permSumInl (Equiv.sumCongr π₀ π₁) h = π₀ := by
  ext a
  change (match (Equiv.sumCongr π₀ π₁) (Sum.inl a) with | Sum.inl b => b | Sum.inr _ => a) = π₀ a
  simp

private lemma permSumInr_sumCongr {α : Type*} (π₀ π₁ : Equiv.Perm α)
    (h : ∀ x, ((Equiv.sumCongr π₀ π₁) x).isLeft ↔ x.isLeft) :
    permSumInr (Equiv.sumCongr π₀ π₁) h = π₁ := by
  ext a
  change (match (Equiv.sumComm α α) ((Equiv.sumCongr π₀ π₁) ((Equiv.sumComm α α) (Sum.inl a)))
    with | Sum.inl b => b | Sum.inr _ => a) = π₁ a
  simp

private lemma permSumInl_eq_of_eq {α : Type*} {τ₁ : Equiv.Perm (α ⊕ α)}
    {π₀ π₁ : Equiv.Perm α} (h₁ : ∀ x, (τ₁ x).isLeft ↔ x.isLeft)
    (heq : τ₁ = Equiv.sumCongr π₀ π₁) : permSumInl τ₁ h₁ = π₀ := by
  subst heq; exact permSumInl_sumCongr π₀ π₁ h₁

private lemma permSumInr_eq_of_eq {α : Type*} {τ₁ : Equiv.Perm (α ⊕ α)}
    {π₀ π₁ : Equiv.Perm α} (h₁ : ∀ x, (τ₁ x).isLeft ↔ x.isLeft)
    (heq : τ₁ = Equiv.sumCongr π₀ π₁) : permSumInr τ₁ h₁ = π₁ := by
  subst heq; exact permSumInr_sumCongr π₀ π₁ h₁

/-- Cardinality of `SimpleGraph.respectingVecsStab (qWQH k)` for `3 ≤ k`. -/
theorem card_respectingVecsStab_qWQH {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (SimpleGraph.respectingVecsStab (qWQH k)) = 2 * k.factorial ^ 2 := by
  let c : Equiv.Perm (Fin k ⊕ Fin k) ≃ Equiv.Perm (Fin (2 * k)) :=
    Equiv.permCongr (splitHalfEquiv k)
  let sw : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsw_sq : sw * sw = 1 := by ext x; rcases x with a | a <;> rfl
  have hpres_iff : ∀ τ : Equiv.Perm (Fin k ⊕ Fin k),
      (∀ x, (τ x).isLeft ↔ x.isLeft) ↔ ∀ i : Fin (2 * k), (c τ i).1 < k ↔ i.1 < k :=
    fun τ ↦ ⟨fun h i ↦ by
      obtain ⟨x, rfl⟩ := (splitHalfEquiv k).surjective i
      simp only [c, Equiv.permCongr_apply, Equiv.symm_apply_apply, splitHalfEquiv_lt_iff]
      exact h x,
    fun h x ↦ by
      have hi := h (splitHalfEquiv k x)
      simp only [c, Equiv.permCongr_apply, Equiv.symm_apply_apply, splitHalfEquiv_lt_iff] at hi
      exact hi⟩
  have hswap_iff : ∀ τ : Equiv.Perm (Fin k ⊕ Fin k),
      (∀ x, (τ x).isLeft ↔ ¬ x.isLeft) ↔ ∀ i : Fin (2 * k), (c τ i).1 < k ↔ ¬ i.1 < k :=
    fun τ ↦ ⟨fun h i ↦ by
      obtain ⟨x, rfl⟩ := (splitHalfEquiv k).surjective i
      simp only [c, Equiv.permCongr_apply, Equiv.symm_apply_apply, splitHalfEquiv_lt_iff]
      exact h x,
    fun h x ↦ by
      have hi := h (splitHalfEquiv k x)
      simp only [c, Equiv.permCongr_apply, Equiv.symm_apply_apply, splitHalfEquiv_lt_iff] at hi
      exact hi⟩
  have hsw_swap : ∀ τ : Equiv.Perm (Fin k ⊕ Fin k),
      (∀ x, ((sw * τ) x).isLeft ↔ x.isLeft) ↔ (∀ x, (τ x).isLeft ↔ ¬ x.isLeft) := fun τ ↦
    forall_congr' fun x ↦ by
      have : (sw (τ x)).isLeft ↔ ¬ (τ x).isLeft := by rcases τ x with a | a <;> simp [sw]
      rw [Equiv.Perm.mul_apply]
      tauto
  let e : (Bool × Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) ≃
      SimpleGraph.respectingVecsStab (qWQH k) :=
    { toFun := fun ⟨b, π₀, π₁⟩ ↦
        ⟨match b with | false => c (Equiv.sumCongr π₀ π₁) | true => c (sw * Equiv.sumCongr π₀ π₁),
          (mem_respectingVecsStab_qWQH_iff hk _).mpr (by
            have h0 : ∀ x, ((Equiv.sumCongr π₀ π₁) x).isLeft ↔ x.isLeft := by
              rintro (a | a) <;> simp
            cases b
            · left; exact (hpres_iff _).mp h0
            · right; refine (hswap_iff _).mp ((hsw_swap _).mp ?_)
              rwa [← mul_assoc, hsw_sq, one_mul])⟩
      invFun := fun ⟨σ, hσ⟩ ↦
        let τ := c.symm σ
        if h : ∀ x, (τ x).isLeft ↔ x.isLeft then (false, permSumInl τ h, permSumInr τ h)
        else
          have hs : ∀ x, (τ x).isLeft ↔ ¬ x.isLeft := ((hswap_iff τ).mpr (by
            have h' := (mem_respectingVecsStab_qWQH_iff hk σ).mp hσ
            rw [← c.apply_symm_apply σ] at h'
            exact h'.resolve_left ((hpres_iff τ).not.mp h)))
          have hp : ∀ x, ((sw * τ) x).isLeft ↔ x.isLeft := (hsw_swap τ).mpr hs
          (true, permSumInl (sw * τ) hp, permSumInr (sw * τ) hp)
      left_inv := fun ⟨b, π₀, π₁⟩ ↦ by
        have h0 : ∀ x, ((Equiv.sumCongr π₀ π₁) x).isLeft ↔ x.isLeft := by rintro (a | a) <;> simp
        cases b
        · dsimp only
          split_ifs with h
          · have hc : c.symm (c (Equiv.sumCongr π₀ π₁)) = Equiv.sumCongr π₀ π₁ :=
              c.symm_apply_apply _
            exact Prod.ext rfl (Prod.ext (permSumInl_eq_of_eq h hc) (permSumInr_eq_of_eq h hc))
          · exfalso; rw [c.symm_apply_apply] at h; exact h h0
        · have hn : ¬ ∀ x, ((sw * Equiv.sumCongr π₀ π₁) x).isLeft ↔ x.isLeft := fun h ↦ by
            have := ((hsw_swap _).mp h (Sum.inl ⟨0, by omega⟩)).mp (h0 _ |>.mpr rfl)
            exact this rfl
          dsimp only
          split_ifs with h
          · exfalso; rw [c.symm_apply_apply] at h; exact hn h
          · have hmul : sw * c.symm (c (sw * Equiv.sumCongr π₀ π₁)) = Equiv.sumCongr π₀ π₁ := by
              rw [c.symm_apply_apply, ← mul_assoc, hsw_sq, one_mul]
            exact Prod.ext rfl
              (Prod.ext (permSumInl_eq_of_eq (by rw [hmul]; exact h0) hmul)
                (permSumInr_eq_of_eq (by rw [hmul]; exact h0) hmul))
      right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| by
        dsimp only
        split_ifs with h
        · dsimp only; rw [sumCongr_permSum, c.apply_symm_apply]
        · dsimp only; rw [sumCongr_permSum, ← mul_assoc, hsw_sq, one_mul, c.apply_symm_apply] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin k)), Fintype.card_perm,
    Fintype.card_fin]
  ring

/-- Asymptotic count of unlabeled graphs with a cospectral mate through `GM_{2k}`-switching
(`2 ≤ k`). -/
theorem qMateCount_qGM_eq_card_div {k : ℕ} (hk : 2 ≤ k) :
    (fun n ↦ (qMateCount (qGM k) n : ℝ)) ~[atTop]
      fun n ↦ ((Nat.card (switchingGraphs (qGM k)) : ℝ) / ((2 * k).factorial : ℝ)) *
        ((4 : ℝ) + ∑ i ∈ Finset.Ico 1 k, (k.choose i : ℝ) ^ 2) ^ (n - 2 * k) *
        (SimpleGraph.unlabeledGraphCount (n - 2 * k) : ℝ) := by
  classical
  have hQ := qGM_isQSwitchingMatrix hk
  have hasym := qMateCount_asymptotic_of_stabQ_matrixSymm hQ
    (fun Γ _ ↦ (distinguishing_qGM hk Γ).1)
    (fun Γ hΓ ↦ (exists_mate_iff_isSwitchingDistinguishing hQ hΓ).mpr
      (distinguishing_qGM hk Γ).2)
    (fun σ _ ↦ ⟨σ, qGM_stabQ_matrixSymm k σ⟩)
  rw [card_respectingVecsStab_qGM hk, card_respectingVecs_qGM (by omega)] at hasym
  simpa [Nat.cast_add, Nat.cast_sum, Nat.cast_pow] using hasym

/-- Asymptotic count of unlabeled graphs with a cospectral mate through `WQH_{2k}`-switching
(`3 ≤ k`). -/
theorem qMateCount_qWQH_eq_card_div {k : ℕ} (hk : 3 ≤ k) :
    (fun n ↦ (qMateCount (qWQH k) n : ℝ)) ~[atTop]
      fun n ↦ ((Nat.card (switchingGraphs (qWQH k)) : ℝ) / (2 * (k.factorial : ℝ) ^ 2)) *
        ((4 : ℝ) + ∑ i ∈ Finset.Ico 1 k, (k.choose i : ℝ) ^ 2) ^ (n - 2 * k) *
        (SimpleGraph.unlabeledGraphCount (n - 2 * k) : ℝ) := by
  classical
  have hQ : IsQSwitchingMatrix (qWQH k) := qWQH_isQSwitchingMatrix (by omega)
  have hasym := qMateCount_asymptotic_of_stabQ_matrixSymm hQ
    (fun Γ _ ↦ (distinguishing_qWQH (by omega) Γ).1)
    (fun Γ hΓ ↦ (exists_mate_iff_isSwitchingDistinguishing hQ hΓ).mpr
      (distinguishing_qWQH (by omega) Γ).2)
    (fun σ hσ ↦ ⟨σ, qWQH_stabQ_matrixSymm hk hσ⟩)
  rw [card_respectingVecsStab_qWQH hk, card_respectingVecs_qWQH (by omega)] at hasym
  simpa [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul] using hasym

/-! ### 4. Half-Complementation Bijection `|ℬ_{WQH_{2k}}| = |ℬ_{GM_{2k}}|` and Regular Counts -/

/-- Half-complement of `Γ : SimpleGraph (Fin (2 * k))`: complements edges inside
`{0, ..., k - 1}` and inside `{k, ..., 2k - 1}`, while preserving cross-half edges. -/
def halfCompl {k : ℕ} (Γ : SimpleGraph (Fin (2 * k))) : SimpleGraph (Fin (2 * k)) where
  Adj i j := i ≠ j ∧ if (i.1 < k ↔ j.1 < k) then ¬ Γ.Adj i j else Γ.Adj i j
  symm := ⟨fun i j ⟨hne, h⟩ ↦ ⟨hne.symm, by
    by_cases hhalf : (i.1 < k ↔ j.1 < k)
    · have hhalf' : (j.1 < k ↔ i.1 < k) := hhalf.symm
      simp only [hhalf, ↓reduceIte] at h
      simp only [hhalf', ↓reduceIte]
      exact fun hji ↦ h (Γ.adj_symm hji)
    · have hhalf' : ¬ (j.1 < k ↔ i.1 < k) := fun hji ↦ hhalf hji.symm
      simp only [hhalf, ↓reduceIte] at h
      simp only [hhalf', ↓reduceIte]
      exact Γ.adj_symm h⟩⟩
  loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem halfCompl_adj {k : ℕ} (Γ : SimpleGraph (Fin (2 * k))) (i j : Fin (2 * k)) :
    (halfCompl Γ).Adj i j ↔
      i ≠ j ∧ if (i.1 < k ↔ j.1 < k) then ¬ Γ.Adj i j else Γ.Adj i j := by
  rfl

@[simp]
theorem halfCompl_halfCompl {k : ℕ} (Γ : SimpleGraph (Fin (2 * k))) :
    halfCompl (halfCompl Γ) = Γ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hhalf : (i.1 < k ↔ j.1 < k) <;> simp [hij, hhalf]

private lemma card_half_filter {k : ℕ} (i : Fin (2 * k)) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ↔ i.1 < k).card = k := by
  have hlt : (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k).card = k := by
    have himg : (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k) = Finset.univ.map
        ⟨fun j : Fin k ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.ext_iff]; exact ⟨fun h ↦ ⟨⟨j, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  by_cases hi : i.1 < k
  · simpa [hi] using hlt
  · have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (p := fun j : Fin (2 * k) ↦ j.1 < k)
    rw [hlt, Finset.card_univ, Fintype.card_fin] at hc
    simpa [hi] using show (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k).card = k by omega

private lemma halfCompl_degree_int {k : ℕ} (hk : 1 ≤ k) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] [DecidableRel (halfCompl Γ).Adj] (i : Fin (2 * k)) :
    ((halfCompl Γ).degree i : ℤ) = ((k : ℤ) - 1) +
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ (j.1 < k ↔ i.1 < k) ∧ Γ.Adj i j).card : ℤ) -
      (Finset.univ.filter fun j : Fin (2 * k) ↦ (j.1 < k ↔ i.1 < k) ∧ Γ.Adj i j).card := by
  let S_same := (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ↔ i.1 < k).erase i
  have hi_mem : i ∈ Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ↔ i.1 < k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Iff.rfl⟩
  have hS_card : S_same.card = k - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, card_half_filter i]
  have hsame_eq : (Finset.univ.filter fun j : Fin (2 * k) ↦ (j.1 < k ↔ i.1 < k) ∧ Γ.Adj i j) =
      S_same.filter (Γ.Adj i) := by
    ext j; simp only [S_same, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hh, ha⟩ ↦ ⟨⟨(Γ.ne_of_adj ha).symm, hh⟩, ha⟩, fun ⟨⟨_, hh⟩, ha⟩ ↦ ⟨hh, ha⟩⟩
  have hsame_hc : (Finset.univ.filter fun j : Fin (2 * k) ↦
      (j.1 < k ↔ i.1 < k) ∧ (halfCompl Γ).Adj i j) = S_same.filter (fun j ↦ ¬ Γ.Adj i j) := by
    ext j; simp only [S_same, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
      halfCompl_adj]
    refine ⟨fun ⟨hh, hne, hadj⟩ ↦ ⟨⟨hne.symm, hh⟩, by simpa [hh.symm] using hadj⟩,
      fun ⟨⟨hne, hh⟩, hadj⟩ ↦ ⟨hh, hne.symm, by simpa [hh.symm] using hadj⟩⟩
  have hsame_sum : (Finset.univ.filter fun j : Fin (2 * k) ↦
      (j.1 < k ↔ i.1 < k) ∧ (halfCompl Γ).Adj i j).card +
      (Finset.univ.filter fun j : Fin (2 * k) ↦ (j.1 < k ↔ i.1 < k) ∧ Γ.Adj i j).card = k - 1 := by
    rw [hsame_hc, hsame_eq, add_comm, Finset.card_filter_add_card_filter_not, hS_card]
  have hcross_eq : (Finset.univ.filter fun j : Fin (2 * k) ↦
      ¬ (j.1 < k ↔ i.1 < k) ∧ (halfCompl Γ).Adj i j) =
      Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ (j.1 < k ↔ i.1 < k) ∧ Γ.Adj i j := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, halfCompl_adj]
    refine ⟨fun ⟨hn, _, ha⟩ ↦ ⟨hn, by simpa [show ¬ (i.1 < k ↔ j.1 < k) from fun h ↦ hn h.symm]
      using ha⟩, fun ⟨hn, ha⟩ ↦ ⟨hn, Γ.ne_of_adj ha, by
        simpa [show ¬ (i.1 < k ↔ j.1 < k) from fun h ↦ hn h.symm] using ha⟩⟩
  have hnf : (halfCompl Γ).neighborFinset i = Finset.univ.filter ((halfCompl Γ).Adj i) := by
    ext j; simp [SimpleGraph.mem_neighborFinset]
  have hdeg : (halfCompl Γ).degree i =
      (Finset.univ.filter fun j : Fin (2 * k) ↦
        (j.1 < k ↔ i.1 < k) ∧ (halfCompl Γ).Adj i j).card +
      (Finset.univ.filter fun j : Fin (2 * k) ↦
        ¬ (j.1 < k ↔ i.1 < k) ∧ (halfCompl Γ).Adj i j).card := by
    rw [SimpleGraph.degree, hnf]
    exact (Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun j : Fin (2 * k) ↦ (halfCompl Γ).Adj i j))
      (p := fun j : Fin (2 * k) ↦ j.1 < k ↔ i.1 < k)).symm.trans (by
        simp_rw [Finset.filter_filter, and_comm])
  rw [hdeg, hcross_eq]
  have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk
  omega

/-- `halfCompl Γ ∈ switchingGraphs (qGM k)` iff `Γ ∈ switchingGraphs (qWQH k)`. -/
theorem halfCompl_mem_switchingGraphs_qGM_iff {k : ℕ} (hk : 1 ≤ k)
    (Γ : SimpleGraph (Fin (2 * k))) :
    halfCompl Γ ∈ switchingGraphs (qGM k) ↔ Γ ∈ switchingGraphs (qWQH k) := by
  classical
  rw [isSwitchingGraph_qGM_iff hk, isSwitchingGraph_qWQH_iff hk]
  have hdiff : ∀ i : Fin (2 * k),
      (if i.1 < k then
        ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card : ℤ) -
          (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card
       else
        ((Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card : ℤ) -
          (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card) =
      ((halfCompl Γ).degree i : ℤ) - ((k : ℤ) - 1) := fun i ↦ by
    rw [halfCompl_degree_int hk Γ i]
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceIte, iff_true]; ring
    · simp only [hi, ↓reduceIte, iff_false, not_not]; ring
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨(d : ℤ) - ((k : ℤ) - 1), fun i ↦ ?_⟩
    have := hdiff i; rw [hd i] at this
    by_cases hi : i.1 < k <;> simpa [hi] using this
  · rintro ⟨d, hd⟩
    refine ⟨(halfCompl Γ).degree ⟨0, by omega⟩, fun i ↦ ?_⟩
    have hi := hdiff i
    have h0 := hdiff ⟨0, by omega⟩
    have hdi : ((halfCompl Γ).degree i : ℤ) - ((k : ℤ) - 1) = d := by
      have h1 := hd i; by_cases hik : i.1 < k <;> simp only [hik, ↓reduceIte] at hi h1 <;> linarith
    have hd0 : ((halfCompl Γ).degree ⟨0, by omega⟩ : ℤ) - ((k : ℤ) - 1) = d := by
      have h1 := hd ⟨0, by omega⟩
      have h0k : (⟨0, by omega⟩ : Fin (2 * k)).1 < k := by simp; omega
      simp only [h0k, ↓reduceIte] at h0 h1; linarith
    exact Nat.cast_injective (by linarith :
      ((halfCompl Γ).degree i : ℤ) = ((halfCompl Γ).degree ⟨0, by omega⟩ : ℤ))

/-- Exact cardinality bijection `|ℬ_{WQH_{2k}}| = |ℬ_{GM_{2k}}|` for `1 ≤ k`. -/
theorem card_switchingGraphs_qWQH_eq_qGM {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (switchingGraphs (qWQH k)) = Nat.card (switchingGraphs (qGM k)) := by
  let e : switchingGraphs (qWQH k) ≃ switchingGraphs (qGM k) :=
    { toFun := fun ⟨Γ, hΓ⟩ ↦ ⟨halfCompl Γ, (halfCompl_mem_switchingGraphs_qGM_iff hk Γ).mpr hΓ⟩
      invFun := fun ⟨Γ, hΓ⟩ ↦
        ⟨halfCompl Γ, (halfCompl_mem_switchingGraphs_qGM_iff hk (halfCompl Γ)).mp
          (by simpa using hΓ)⟩
      left_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (halfCompl_halfCompl Γ)
      right_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (halfCompl_halfCompl Γ) }
  exact Nat.card_congr e

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    {inst₁ inst₂ : ∀ v, Fintype (G.neighborSet v)} {d : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree V G inst₁ d) :
    @SimpleGraph.IsRegularOfDegree V G inst₂ d := by
  rwa [Subsingleton.elim inst₂ inst₁]

/-- Decidability-independent predicate asserting that `Γ : SimpleGraph (Fin n)` is `d`-regular. -/
def IsRegularGraph {n : ℕ} (d : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  ∀ [DecidableRel Γ.Adj], Γ.IsRegularOfDegree d

/-- Equivalence between `IsRegularGraph d Γ` and `Γ.IsRegularOfDegree d` under any
`DecidableRel Γ.Adj`. -/
theorem isRegularGraph_iff {n d : ℕ} {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj] :
    IsRegularGraph d Γ ↔ Γ.IsRegularOfDegree d :=
  ⟨fun h ↦ h, fun h _ ↦ isRegularOfDegree_congr h⟩

/-- Complement symmetry for regular graphs on `Fin n`: `Γ ↦ Γᶜ` pairs `(n - 1 - d)`-regular
graphs with `d`-regular graphs whenever `d ≤ n - 1`. -/
theorem card_regular_compl_symm (n d : ℕ) (hd : d ≤ n - 1) :
    Nat.card {Γ : SimpleGraph (Fin n) // IsRegularGraph (n - 1 - d) Γ} =
      Nat.card {Γ : SimpleGraph (Fin n) // IsRegularGraph d Γ} := by
  classical
  let e : {Γ : SimpleGraph (Fin n) // IsRegularGraph (n - 1 - d) Γ} ≃
      {Γ : SimpleGraph (Fin n) // IsRegularGraph d Γ} :=
    { toFun := fun ⟨Γ, hΓ⟩ ↦ ⟨Γᶜ, isRegularGraph_iff.mpr <| isRegularOfDegree_congr <| by
        have hc := SimpleGraph.IsRegularOfDegree.compl (isRegularGraph_iff.mp hΓ)
        rwa [Fintype.card_fin, show n - 1 - (n - 1 - d) = d by omega] at hc⟩
      invFun := fun ⟨Γ, hΓ⟩ ↦ ⟨Γᶜ, isRegularGraph_iff.mpr <| isRegularOfDegree_congr <| by
        simpa [Fintype.card_fin] using
          SimpleGraph.IsRegularOfDegree.compl (isRegularGraph_iff.mp hΓ)⟩
      left_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (compl_compl Γ)
      right_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (compl_compl Γ) }
  exact Nat.card_congr e

/-- Exact reduction of `|ℬ_{GM_{2k}}|` to twice the sum of `d`-regular graph counts for
`0 ≤ d < k` (`1 ≤ k`). -/
theorem card_switchingGraphs_qGM_eq_sum (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (switchingGraphs (qGM k)) =
      2 * ∑ d ∈ Finset.range k,
        Nat.card {Γ : SimpleGraph (Fin (2 * k)) // IsRegularGraph d Γ} := by
  classical
  have hmem : ∀ Γ : SimpleGraph (Fin (2 * k)),
      Γ ∈ switchingGraphs (qGM k) ↔ ∃ d : Fin (2 * k), IsRegularGraph d.1 Γ := by
    intro Γ
    rw [isSwitchingGraph_qGM_iff hk]
    refine ⟨fun ⟨d, hd⟩ ↦ ⟨⟨d, ?_⟩, isRegularGraph_iff.mpr (isRegularOfDegree_congr hd)⟩,
      fun ⟨d, hd⟩ ↦ ⟨d.1, isRegularGraph_iff.mp hd⟩⟩
    have h0 := hd ⟨0, by omega⟩
    have hlt := Γ.degree_lt_card_verts ⟨0, by omega⟩
    rw [Fintype.card_fin] at hlt
    omega
  let e : switchingGraphs (qGM k) ≃
      Σ d : Fin (2 * k), {Γ : SimpleGraph (Fin (2 * k)) // IsRegularGraph d.1 Γ} :=
    { toFun := fun ⟨Γ, hΓ⟩ ↦
        have h := (hmem Γ).mp hΓ
        ⟨h.choose, ⟨Γ, h.choose_spec⟩⟩
      invFun := fun ⟨d, ⟨Γ, hΓ⟩⟩ ↦ ⟨Γ, (hmem Γ).mpr ⟨d, hΓ⟩⟩
      left_inv := fun ⟨Γ, _⟩ ↦ rfl
      right_inv := fun ⟨d, ⟨Γ, hΓ⟩⟩ ↦ by
        have h := (hmem Γ).mp ((hmem Γ).mpr ⟨d, hΓ⟩)
        have hdeq : h.choose = d := Fin.ext <| by
          have := (isRegularGraph_iff.mp h.choose_spec).degree_eq ⟨0, by omega⟩
          have := (isRegularGraph_iff.mp hΓ).degree_eq ⟨0, by omega⟩
          omega
        subst hdeq; rfl }
  have h2k : Finset.range (2 * k) = Finset.range (k + k) := by rw [two_mul]
  rw [Nat.card_congr e, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun d ↦ Nat.card {Γ : SimpleGraph (Fin (2 * k)) //
      IsRegularGraph d Γ}) (2 * k),
    h2k, Finset.sum_range_add]
  have hsym : (∑ x ∈ Finset.range k,
      Nat.card {Γ : SimpleGraph (Fin (2 * k)) // IsRegularGraph (k + x) Γ}) =
      ∑ d ∈ Finset.range k,
        Nat.card {Γ : SimpleGraph (Fin (2 * k)) // IsRegularGraph d Γ} := by
    rw [← Finset.sum_range_reflect (fun x ↦
      Nat.card {Γ : SimpleGraph (Fin (2 * k)) // IsRegularGraph (k + x) Γ}) k]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : d < k := Finset.mem_range.mp hd
    rw [show k + (k - 1 - d) = 2 * k - 1 - d by omega]
    exact card_regular_compl_symm (2 * k) d (by omega)
  rw [hsym]
  exact (two_mul _).symm

/-- There is a unique `0`-regular simple graph on `Fin n`. -/
theorem card_regular_zero (n : ℕ) :
    Nat.card {Γ : SimpleGraph (Fin n) // IsRegularGraph 0 Γ} = 1 := by
  classical
  have hu : Unique {Γ : SimpleGraph (Fin n) // IsRegularGraph 0 Γ} :=
    { default :=
        ⟨⊥, isRegularGraph_iff.mpr (isRegularOfDegree_congr SimpleGraph.IsRegularOfDegree.bot)⟩
      uniq := fun ⟨Γ, hΓ⟩ ↦ Subtype.ext <| by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro huv
        have hcard : (Γ.neighborFinset u).card = 0 := (isRegularGraph_iff.mp hΓ).degree_eq u
        have hm : v ∈ Γ.neighborFinset u := (Γ.mem_neighborFinset u v).mpr huv
        rw [Finset.card_eq_zero.mp hcard] at hm
        simp at hm }
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ (hu.uniq a).trans (hu.uniq b).symm⟩, ⟨hu.default⟩⟩

private noncomputable def restFinEquiv {m : ℕ} (j : {j : Fin (2 * m + 2) // j ≠ 0}) :
    {x : Fin (2 * m + 2) // x ≠ 0 ∧ x ≠ j.1} ≃ Fin (2 * m) :=
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype, Fintype.card_fin,
      show (Finset.univ.filter fun x : Fin (2 * m + 2) ↦ x ≠ 0 ∧ x ≠ j.1) =
        (Finset.univ.erase (0 : Fin (2 * m + 2))).erase j.1 by
      ext x; simp [Finset.mem_erase, and_comm],
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

private noncomputable def restFinEmb {m : ℕ} (j : {j : Fin (2 * m + 2) // j ≠ 0}) :
    Fin (2 * m) ↪ Fin (2 * m + 2) :=
  ⟨fun u ↦ ((restFinEquiv j).symm u).1, fun _ _ h ↦
    (restFinEquiv j).symm.injective (Subtype.ext h)⟩

private lemma restFinEmb_restFinEquiv {m : ℕ} (j : {j : Fin (2 * m + 2) // j ≠ 0})
    (u : Fin (2 * m + 2)) (hu : u ≠ 0 ∧ u ≠ j.1) :
    restFinEmb j (restFinEquiv j ⟨u, hu⟩) = u :=
  congrArg Subtype.val ((restFinEquiv j).symm_apply_apply ⟨u, hu⟩)

private lemma restFinEquiv_restFinEmb {m : ℕ} (j : {j : Fin (2 * m + 2) // j ≠ 0})
    (u : Fin (2 * m)) (hu : restFinEmb j u ≠ 0 ∧ restFinEmb j u ≠ j.1) :
    restFinEquiv j ⟨restFinEmb j u, hu⟩ = u :=
  (restFinEquiv j).apply_symm_apply u

private lemma adj_unique_of_deg_one {n : ℕ} {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj]
    (hΓ : Γ.IsRegularOfDegree 1) (u : Fin n) : ∃! v : Fin n, Γ.Adj u v := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hΓ.degree_eq u)
  refine ⟨v, (Γ.mem_neighborFinset u v).mp (hv ▸ Finset.mem_singleton_self v), fun w hw ↦ ?_⟩
  have hm := (Γ.mem_neighborFinset u w).mpr hw
  rw [hv, Finset.mem_singleton] at hm
  exact hm

private noncomputable def mkMatchGraph {m : ℕ} (j : {j : Fin (2 * m + 2) // j ≠ 0})
    (Γ' : SimpleGraph (Fin (2 * m))) : SimpleGraph (Fin (2 * m + 2)) where
  Adj u v := (u = 0 ∧ v = j.1) ∨ (u = j.1 ∧ v = 0) ∨
    ∃ (hu : u ≠ 0 ∧ u ≠ j.1) (hv : v ≠ 0 ∧ v ≠ j.1),
      Γ'.Adj (restFinEquiv j ⟨u, hu⟩) (restFinEquiv j ⟨v, hv⟩)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv, hadj⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨hv, hu, Γ'.adj_symm hadj⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, hj⟩ | ⟨hj, h0⟩ | ⟨_, _, hadj⟩
    · exact j.2 (hj.symm.trans h0)
    · exact j.2 (hj.symm.trans h0)
    · exact Γ'.loopless.irrefl _ hadj⟩

private lemma mkMatchGraph_isRegular {m : ℕ} (j : {j : Fin (2 * m + 2) // j ≠ 0})
    {Γ' : SimpleGraph (Fin (2 * m))} (hΓ' : IsRegularGraph 1 Γ') :
    IsRegularGraph 1 (mkMatchGraph j Γ') := by
  classical
  refine isRegularGraph_iff.mpr fun u ↦ ?_
  have hΓ'' : Γ'.IsRegularOfDegree 1 := isRegularGraph_iff.mp hΓ'
  have hnf : ∀ G : SimpleGraph (Fin (2 * m + 2)), [DecidableRel G.Adj] → ∀ x,
      G.neighborFinset x = Finset.univ.filter (G.Adj x) := fun G _ x ↦ by
    ext y; simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, hnf]
  by_cases hu0 : u = 0
  · subst hu0
    have hflt : Finset.univ.filter ((mkMatchGraph j Γ').Adj 0) = {j.1} := by
      ext v; simp [mkMatchGraph, j.2.symm]
    rw [hflt, Finset.card_singleton]
  · by_cases huj : u = j.1
    · subst huj
      have hflt : Finset.univ.filter ((mkMatchGraph j Γ').Adj j.1) = {0} := by
        ext v; simp [mkMatchGraph, j.2]
      rw [hflt, Finset.card_singleton]
    · obtain ⟨v₀, hv₀, hv₀_uniq⟩ := adj_unique_of_deg_one hΓ'' (restFinEquiv j ⟨u, hu0, huj⟩)
      let w₀ : Fin (2 * m + 2) := ((restFinEquiv j).symm v₀).1
      have hw₀_ne : w₀ ≠ 0 ∧ w₀ ≠ j.1 := ((restFinEquiv j).symm v₀).2
      have hflt : Finset.univ.filter ((mkMatchGraph j Γ').Adj u) = {w₀} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          mkMatchGraph, hu0, huj, false_and, false_or]
        constructor
        · rintro ⟨_, _, hadj⟩
          exact congrArg Subtype.val ((restFinEquiv j).injective
            ((hv₀_uniq _ hadj).trans ((restFinEquiv j).apply_symm_apply v₀).symm))
        · rintro rfl; refine ⟨⟨hu0, huj⟩, hw₀_ne, ?_⟩; simpa [w₀] using hv₀
      rw [hflt, Finset.card_singleton]

private lemma comap_restFinEmb_isRegular {m : ℕ} {Γ : SimpleGraph (Fin (2 * m + 2))}
    [DecidableRel Γ.Adj] (hΓ : Γ.IsRegularOfDegree 1)
    {j₀ : {j : Fin (2 * m + 2) // j ≠ 0}} (hj₀ : Γ.Adj 0 j₀.1) :
    IsRegularGraph 1 (Γ.comap (restFinEmb j₀)) := by
  classical
  refine isRegularGraph_iff.mpr fun u ↦ ?_
  let x := restFinEmb j₀ u
  have hx_ne : x ≠ 0 ∧ x ≠ j₀.1 := ((restFinEquiv j₀).symm u).2
  obtain ⟨y, hy, hy_uniq⟩ := adj_unique_of_deg_one hΓ x
  have hj₀_uniq : ∀ v, Γ.Adj 0 v → v = j₀.1 := fun _ hv ↦
    (adj_unique_of_deg_one hΓ 0).unique hv hj₀
  have hj₁_uniq : ∀ v, Γ.Adj j₀.1 v → v = 0 := fun _ hv ↦
    (adj_unique_of_deg_one hΓ j₀.1).unique hv (Γ.adj_symm hj₀)
  have hy0 : y ≠ 0 := fun h0 ↦ hx_ne.2 (hj₀_uniq x (h0 ▸ Γ.adj_symm hy))
  have hyj : y ≠ j₀.1 := fun hj ↦ hx_ne.1 (hj₁_uniq x (hj ▸ Γ.adj_symm hy))
  let v₀ := restFinEquiv j₀ ⟨y, hy0, hyj⟩
  have hflt : (Γ.comap (restFinEmb j₀)).neighborFinset u = {v₀} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Finset.mem_singleton]
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (restFinEquiv j₀).symm v = ⟨y, hy0, hyj⟩ :=
        Subtype.ext (hy_uniq (restFinEmb j₀ v) hadj)
      exact (restFinEquiv j₀).symm_apply_eq.mp h1
    · subst h
      change Γ.Adj (restFinEmb j₀ u) (restFinEmb j₀ (restFinEquiv j₀ ⟨y, hy0, hyj⟩))
      rw [restFinEmb_restFinEquiv]
      exact hy
  rw [SimpleGraph.degree, hflt, Finset.card_singleton]

/-- Number of `1`-regular simple graphs (perfect matchings) on `Fin (2 * m)` is `(2m - 1)!!`. -/
theorem card_regular_one_even (m : ℕ) :
    Nat.card {Γ : SimpleGraph (Fin (2 * m)) // IsRegularGraph 1 Γ} =
      ∏ i ∈ Finset.range m, (2 * i + 1) := by
  classical
  induction m with
  | zero =>
    have hu : Unique {Γ : SimpleGraph (Fin 0) // IsRegularGraph 1 Γ} :=
      { default := ⟨⊥, isRegularGraph_iff.mpr SimpleGraph.IsRegularOfDegree.of_isEmpty⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (by ext u; exact u.elim0) }
    rw [Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (hu.uniq a).trans (hu.uniq b).symm⟩,
      ⟨hu.default⟩⟩, Finset.prod_range_zero]
  | succ m ih =>
    let partner : ∀ Γ : SimpleGraph (Fin (2 * m + 2)), IsRegularGraph 1 Γ →
        {j : Fin (2 * m + 2) // j ≠ 0 ∧ Γ.Adj 0 j} := fun Γ hΓ ↦
      have hex : ∃ j : Fin (2 * m + 2), Γ.Adj 0 j := by
        obtain ⟨j, hj, _⟩ := adj_unique_of_deg_one (isRegularGraph_iff.mp hΓ) 0; exact ⟨j, hj⟩
      ⟨hex.choose, (Γ.ne_of_adj hex.choose_spec).symm, hex.choose_spec⟩
    let e : {Γ : SimpleGraph (Fin (2 * m + 2)) // IsRegularGraph 1 Γ} ≃
        Σ j : {j : Fin (2 * m + 2) // j ≠ 0},
          {Γ' : SimpleGraph (Fin (2 * m)) // IsRegularGraph 1 Γ'} :=
      { toFun := fun ⟨Γ, hΓ⟩ ↦
          let p := partner Γ hΓ
          ⟨⟨p.1, p.2.1⟩, ⟨Γ.comap (restFinEmb ⟨p.1, p.2.1⟩),
            comap_restFinEmb_isRegular (isRegularGraph_iff.mp hΓ) p.2.2⟩⟩
        invFun := fun ⟨j, ⟨Γ', hΓ'⟩⟩ ↦ ⟨mkMatchGraph j Γ', mkMatchGraph_isRegular j hΓ'⟩
        left_inv := fun ⟨Γ, hΓ⟩ ↦ Subtype.ext <| by
          dsimp only
          let p := partner Γ hΓ
          let j₀ : {j : Fin (2 * m + 2) // j ≠ 0} := ⟨p.1, p.2.1⟩
          have hΓ' := isRegularGraph_iff.mp hΓ
          have hj₀_uniq : ∀ v, Γ.Adj 0 v ↔ v = j₀.1 := fun v ↦
            ⟨fun hv ↦ (adj_unique_of_deg_one hΓ' 0).unique hv p.2.2, fun hv ↦ hv ▸ p.2.2⟩
          have hj₁_uniq : ∀ v, Γ.Adj j₀.1 v ↔ v = 0 := fun v ↦
            ⟨fun hv ↦ (adj_unique_of_deg_one hΓ' j₀.1).unique hv (Γ.adj_symm p.2.2),
             fun hv ↦ by subst hv; exact Γ.adj_symm p.2.2⟩
          ext u v
          change (mkMatchGraph j₀ (Γ.comap (restFinEmb j₀))).Adj u v ↔ Γ.Adj u v
          by_cases hu0 : u = 0
          · subst hu0; rw [hj₀_uniq v]; dsimp only [mkMatchGraph]
            refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
            rcases h with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
            · exact h
            · exact absurd h0 j₀.2.symm
            · exact absurd rfl h0.1
          · by_cases huj : u = j₀.1
            · subst huj; rw [hj₁_uniq v]; dsimp only [mkMatchGraph]
              refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩)⟩
              rcases h with ⟨h0, _⟩ | ⟨_, h⟩ | ⟨h0, _⟩
              · exact absurd h0 j₀.2
              · exact h
              · exact absurd rfl h0.2
            · by_cases hv0 : v = 0
              · subst hv0; rw [Γ.adj_comm, hj₀_uniq u]; dsimp only [mkMatchGraph]
                refine ⟨fun h ↦ ?_, fun h ↦ absurd h huj⟩
                rcases h with ⟨h0, _⟩ | ⟨h, _⟩ | ⟨_, h0, _⟩
                · exact absurd h0 hu0
                · exact h
                · exact absurd rfl h0.1
              · by_cases hvj : v = j₀.1
                · subst hvj; rw [Γ.adj_comm, hj₁_uniq u]; dsimp only [mkMatchGraph]
                  refine ⟨fun h ↦ ?_, fun h ↦ absurd h hu0⟩
                  rcases h with ⟨h, _⟩ | ⟨_, h0⟩ | ⟨_, h0, _⟩
                  · exact h
                  · exact absurd h0 j₀.2
                  · exact absurd rfl h0.2
                · dsimp only [mkMatchGraph]
                  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨⟨hu0, huj⟩, ⟨hv0, hvj⟩, ?_⟩)⟩
                  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hadj⟩
                    · exact absurd h0 hu0
                    · exact absurd h0 huj
                    · rw [SimpleGraph.comap_adj, restFinEmb_restFinEquiv,
                        restFinEmb_restFinEquiv] at hadj
                      exact hadj
                  · rw [SimpleGraph.comap_adj, restFinEmb_restFinEquiv, restFinEmb_restFinEquiv]
                    exact h
        right_inv := fun ⟨j, ⟨Γ', hΓ'⟩⟩ ↦ by
          dsimp only
          let p := partner (mkMatchGraph j Γ') (mkMatchGraph_isRegular j hΓ')
          let j₀ : {j' : Fin (2 * m + 2) // j' ≠ 0} := ⟨p.1, p.2.1⟩
          have hj_eq : j₀ = j := by
            rcases p.2.2 with ⟨_, hpj⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
            · exact Subtype.ext hpj
            · exact absurd h0 j.2.symm
            · exact absurd rfl h0.1
          have hSnd : (⟨(mkMatchGraph j Γ').comap (restFinEmb j₀),
              comap_restFinEmb_isRegular (isRegularGraph_iff.mp (mkMatchGraph_isRegular j hΓ'))
                p.2.2⟩ : {G : SimpleGraph (Fin (2 * m)) // IsRegularGraph 1 G}) =
              ⟨Γ', hΓ'⟩ := by
            apply Subtype.ext
            ext u v
            change (mkMatchGraph j Γ').Adj (restFinEmb j₀ u) (restFinEmb j₀ v) ↔ Γ'.Adj u v
            rw [hj_eq]
            have hu_ne : restFinEmb j u ≠ 0 ∧ restFinEmb j u ≠ j.1 := ((restFinEquiv j).symm u).2
            have hv_ne : restFinEmb j v ≠ 0 ∧ restFinEmb j v ≠ j.1 := ((restFinEquiv j).symm v).2
            dsimp only [mkMatchGraph]
            refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨hu_ne, hv_ne, ?_⟩)⟩
            · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hadj⟩
              · exact absurd h0 hu_ne.1
              · exact absurd h0 hu_ne.2
              · rwa [restFinEquiv_restFinEmb, restFinEquiv_restFinEmb] at hadj
            · rwa [restFinEquiv_restFinEmb, restFinEquiv_restFinEmb]
          exact Sigma.ext hj_eq (heq_of_eq hSnd) }
    have hcard_nz : Nat.card {j : Fin (2 * m + 2) // j ≠ 0} = 2 * m + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.card_congr e, Nat.card_sigma]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card,
      hcard_nz, ih, Finset.prod_range_succ, mul_comm]

end Papers.arxiv_2503_08627

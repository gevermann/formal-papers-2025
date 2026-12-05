module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina-Beatrice Haas, Yuji Nakatsukasa,
   "Sharp error bounds for approximate eigenvalues and singular values from subspace methods",
   arXiv:2506.01207 (v2), https://arxiv.org/abs/2506.01207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PencilVariation
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Papers.arxiv_2506_01207.SubspaceReductions

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Error Bounds for Clustered Ritz Values

Quadratic residual perturbation bounds for clusters of Ritz values of Hermitian matrices over
`[RCLike 𝕜]`, formalizing Section 3.2 and the clustered Ritz paragraph of Section 5.1 of
`main.tex` (`arXiv:2506.01207v2`):

1. **Cluster extraction & spectral norms**: `Papers.«arxiv-2506.01207».clusterSubmatrix`,
   `Papers.«arxiv-2506.01207».clusterColsPerturb`, `Papers.«arxiv-2506.01207».complColsPerturb`,
   `Papers.«arxiv-2506.01207».clusterInterval`, Euclidean operator norm identities
   (`‖clusterColsPerturb E ℐ‖ = ‖clusterSubmatrix E ℐ‖`,
   `‖blockDilation (clusterColsPerturb E ℐ)ᴴ‖ = ‖clusterSubmatrix E ℐ‖`,
   `‖clusterSubmatrix E {i}‖ = ‖WithLp.toLp 2 (E.col i)‖`, `‖clusterSubmatrix E ℐ‖ ≤ ‖E‖`), and the
   unit-vector Rayleigh bound `2 * ‖clusterSubmatrix E ℐ‖ * ‖y‖`.
2. **Multiplicity-preserving `t = 0` embedding & tail bounds**: decoupled basis eigenvectors of
   `H₀_ℐ` for `i : ℐ`, eigenspace multiplicity bounds handling repeated Ritz values, existence of
   `σ : ℐ ↪ Fin (Fintype.card (k ⊕ m))` with `hH₀_ℐ.eigenvalues₀ (σ i) = θ i.1`, off-cluster
   coordinate bounds (`j ∉ ℐ`), and the linear-in-`t` tail bound `‖y‖ ≤ t * d_ℐ * ‖E_ℐ‖`.
3. **Clustered Ritz bounds & specializations**: Dini variation along `H_ℐ(t)` giving the path-gap
   bound, general Weyl-gap bound (allowing `IsEmpty m` and arbitrary multiplicities), `[Nonempty m]`
   `Finset.inf'` specialization, contiguous `Fin k` interval specialization, singleton `ℐ = {i}`
   (`Δ = 0`) reduction, and end-to-end Rayleigh–Ritz subspace cluster bound on `A : Matrix n n 𝕜`.
4. **Separation witnesses (`Fin 2` and `Fin 3`)**: concrete Hermitian block matrices where pairwise
   separation `0 < |θ 0 - θ 1| - ‖E_0‖` fails strictly while the clustered bound holds sharply.

## Main declarations

- `Papers.«arxiv-2506.01207».clusterSubmatrix`, `Papers.«arxiv-2506.01207».clusterSubmatrix_def`,
  `Papers.«arxiv-2506.01207».clusterSubmatrix_apply`,
  `Papers.«arxiv-2506.01207».clusterSubmatrix_col`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_def`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_apply`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_apply_of_mem`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_apply_of_notMem`,
  `Papers.«arxiv-2506.01207».complColsPerturb`,
  `Papers.«arxiv-2506.01207».complColsPerturb_def`,
  `Papers.«arxiv-2506.01207».complColsPerturb_apply`,
  `Papers.«arxiv-2506.01207».complColsPerturb_apply_of_mem`,
  `Papers.«arxiv-2506.01207».complColsPerturb_apply_of_notMem`,
  `Papers.«arxiv-2506.01207».complColsPerturb_add_clusterColsPerturb`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_add_complColsPerturb`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_empty`,
  `Papers.«arxiv-2506.01207».complColsPerturb_empty`,
  `Papers.«arxiv-2506.01207».clusterColsPerturb_univ`,
  `Papers.«arxiv-2506.01207».complColsPerturb_univ`,
  `Papers.«arxiv-2506.01207».rayleighRitz_fromBlocks_eq_add_blockDilation`,
  `Papers.«arxiv-2506.01207».clusterInterval`, `Papers.«arxiv-2506.01207».clusterInterval_def`,
  `Papers.«arxiv-2506.01207».mem_clusterInterval`, `Papers.«arxiv-2506.01207».card_clusterInterval`.
- `Papers.«arxiv-2506.01207».toEuclideanLin_clusterColsPerturb`,
  `Papers.«arxiv-2506.01207».l2_opNorm_clusterSubmatrix_singleton`,
  `Papers.«arxiv-2506.01207».l2_opNorm_clusterColsPerturb`,
  `Papers.«arxiv-2506.01207».l2_opNorm_clusterSubmatrix_le`,
  `Papers.«arxiv-2506.01207».l2_opNorm_blockDilation_conjTranspose_clusterColsPerturb`,
  `Papers.«arxiv-2506.01207».re_inner_blockDilation_conjTranspose_toEuclideanLin`,
  `Papers.«arxiv-2506.01207».abs_re_inner_blockDilation_clusterColsPerturb_le`.
- `Papers.«arxiv-2506.01207».cluster_gap_pos_of_denom_pos`,
  `Papers.«arxiv-2506.01207».toEuclideanLin_fromBlocks_complColsPerturb_single_inl`,
  `Papers.«arxiv-2506.01207».ncard_cluster_eq_le_finrank_eigenspace_fromBlocks_complColsPerturb`,
  `Papers.«arxiv-2506.01207».exists_embedding_eigenvalues₀_fromBlocks_complColsPerturb`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_norm_clusterSubmatrix`,
  `Papers.«arxiv-2506.01207».norm_eigenvector_compl_coord_le`,
  `Papers.«arxiv-2506.01207».norm_eigenvector_tail_le_of_cluster_gap`.
- `Papers.«arxiv-2506.01207».abs_eigenvalues₀_sub_le_of_cluster_path_gap`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_weyl_gap`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_mem_Icc`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_inf'`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_clusterInterval`,
  `Papers.«arxiv-2506.01207».exists_eigenvalues₀_abs_sub_le_of_singleton_cluster`,
  `Papers.«arxiv-2506.01207».exists_embedding_rayleighRitz_cluster_error_le`,
  `Papers.«arxiv-2506.01207».exists_clustered_ritz_separation_failure_fin_two`,
  `Papers.«arxiv-2506.01207».exists_proper_cluster_pos_compl_penalty_fin_three`.

## Source correspondence

`main.tex` (`arXiv:2506.01207v2`):
- Section 3.2: `Papers.«arxiv-2506.01207».clusterSubmatrix` through
  `Papers.«arxiv-2506.01207».abs_re_inner_blockDilation_clusterColsPerturb_le`, plus Section 4
  witnesses.
- Section 3.2, Eqs. (26)–(27):
  `Papers.«arxiv-2506.01207».cluster_gap_pos_of_denom_pos` through
  `Papers.«arxiv-2506.01207».norm_eigenvector_tail_le_of_cluster_gap`.
- Section 3.2, Theorem 2 & Eq. (25):
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_sub_le_of_cluster_path_gap` through
  `Papers.«arxiv-2506.01207».exists_embedding_rayleighRitz_cluster_error_le`.
- Section 5.1, clustered Ritz paragraph:
  `Papers.«arxiv-2506.01207».exists_eigenvalues₀_abs_sub_le_of_singleton_cluster`,
  `Papers.«arxiv-2506.01207».exists_clustered_ritz_separation_failure_fin_two`,
  `Papers.«arxiv-2506.01207».exists_proper_cluster_pos_compl_penalty_fin_three`.

## Formalization notes

None (all theorem statements hold unconditionally; note two harmless proof-exposition typos in
`main.tex`, Section 3.2: the proof writes $A + \widetilde{E} + t F$ for $A_0 +
\widetilde{E} + t F$, and writes $\int_0^1 t \|y(t)\|_2\,dt$ before the next line immediately
uses the true integral $\int_0^1 t d_{\mathcal{I}} \|E_{\mathcal{I}}\|_2\,dt$).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_01207

open Matrix
open scoped InnerProductSpace Matrix

section PrivateHelpers

private lemma exists_embedding_of_ncard_fiber_le {α β γ : Type*} [Finite α] [Finite β]
    (f : α → γ) (g : β → γ) (hcard : ∀ c : γ, {a : α | f a = c}.ncard ≤ {b : β | g b = c}.ncard) :
    ∃ σ : α ↪ β, ∀ a : α, g (σ a) = f a := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  have hφ : ∀ c : γ, ∃ φ : {a : α // f a = c} ↪ {b : β // g b = c}, True := fun c ↦ by
    have ha : Fintype.card {a : α // f a = c} = {a : α | f a = c}.ncard :=
      Nat.card_eq_fintype_card.symm.trans (Set.ncard_def {a : α | f a = c}).symm
    have hb : Fintype.card {b : β // g b = c} = {b : β | g b = c}.ncard :=
      Nat.card_eq_fintype_card.symm.trans (Set.ncard_def {b : β | g b = c}).symm
    have hc := ha.trans_le ((hcard c).trans_eq hb.symm)
    exact ⟨(Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb hc).trans (Fintype.equivFin _).symm.toEmbedding), trivial⟩
  choose φ _ using hφ
  let σFun : α → β := fun a ↦ (φ (f a) ⟨a, rfl⟩).1
  have haux : ∀ (a : α) (c : γ) (h : f a = c), (φ c ⟨a, h⟩).1 = σFun a := by
    intro a c h; subst h; rfl
  have hg : ∀ a : α, g (σFun a) = f a := fun a ↦ (φ (f a) ⟨a, rfl⟩).2
  refine ⟨⟨σFun, fun a₁ a₂ hσ ↦ ?_⟩, hg⟩
  have hf : f a₁ = f a₂ := (hg a₁).symm.trans ((congrArg g hσ).trans (hg a₂))
  exact congrArg Subtype.val ((φ (f a₂)).injective (Subtype.ext ((haux a₁ (f a₂) hf).trans hσ)))

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma eigenvalues₀_congr {p : Type*} [Fintype p] [DecidableEq p] {M₁ M₂ : Matrix p p 𝕜}
    (h : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (r : Fin (Fintype.card p)) :
    h₁.eigenvalues₀ r = h₂.eigenvalues₀ r := by subst h; rfl

private lemma norm_inl_le_norm {k m : Type*} [Fintype k] [Fintype m]
    (u : EuclideanSpace 𝕜 (k ⊕ m)) :
    ‖(WithLp.toLp 2 (u.ofLp ∘ Sum.inl) : EuclideanSpace 𝕜 k)‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_cluster_coord_le_norm {k m : Type*} [Fintype k] [Fintype m]
    (ℐ : Finset k) (u : EuclideanSpace 𝕜 (k ⊕ m)) :
    ‖(WithLp.toLp 2 (fun i : ℐ ↦ u.ofLp (Sum.inl i.1)) : EuclideanSpace 𝕜 ℐ)‖ ≤ ‖u‖ := by
  classical
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_).trans (norm_inl_le_norm u)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ i : ℐ, ‖u.ofLp (Sum.inl i.1)‖ ^ 2) ≤ ∑ j : k, ‖u.ofLp (Sum.inl j)‖ ^ 2
  rw [Finset.sum_coe_sort ℐ (fun j ↦ ‖u.ofLp (Sum.inl j)‖ ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma norm_zero_ext_cluster {k : Type*} [Fintype k] [DecidableEq k] (ℐ : Finset k)
    (v : EuclideanSpace 𝕜 ℐ) :
    ‖(WithLp.toLp 2 (fun j : k ↦ if hj : j ∈ ℐ then v.ofLp ⟨j, hj⟩ else 0) :
        EuclideanSpace 𝕜 k)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ j : k, ‖if hj : j ∈ ℐ then v.ofLp ⟨j, hj⟩ else 0‖ ^ 2) = ∑ i : ℐ, ‖v.ofLp i‖ ^ 2
  rw [← Finset.sum_subset (Finset.subset_univ ℐ) fun j _ hj ↦ by simp [hj],
    ← Finset.sum_coe_sort ℐ]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
end PrivateHelpers

/-! ### 1. Cluster Submatrix Extraction, Padded Perturbations, and Spectral Norms -/
section ClusterExtraction
variable {R m k : Type*}

/-- The `m × ℐ` column submatrix `E_ℐ` extracted from `E : Matrix m k R` on `ℐ : Finset k`. -/
@[expose] def clusterSubmatrix (E : Matrix m k R) (ℐ : Finset k) : Matrix m ℐ R :=
  E.submatrix id Subtype.val
/-- Definitional expansion of `Papers.«arxiv-2506.01207».clusterSubmatrix`. -/
theorem clusterSubmatrix_def (E : Matrix m k R) (ℐ : Finset k) :
    clusterSubmatrix E ℐ = E.submatrix id Subtype.val := rfl
@[simp, grind =] theorem clusterSubmatrix_apply (E : Matrix m k R) (ℐ : Finset k) (r : m) (j : ℐ) :
    clusterSubmatrix E ℐ r j = E r j.1 := rfl
/-- Column `j : ℐ` of `clusterSubmatrix E ℐ` is `E.col j.1`. -/
theorem clusterSubmatrix_col (E : Matrix m k R) (ℐ : Finset k) (j : ℐ) :
    (clusterSubmatrix E ℐ).col j = E.col j.1 := rfl

section PaddedPerturb
variable [Zero R] [DecidableEq k]

/-- The `m × k` cluster-column matrix `F_ℐ` retaining columns `j ∈ ℐ` and zeroing `j ∉ ℐ`. -/
@[expose] def clusterColsPerturb (E : Matrix m k R) (ℐ : Finset k) : Matrix m k R :=
  Matrix.of fun r j ↦ if j ∈ ℐ then E r j else 0
/-- Definitional expansion of `Papers.«arxiv-2506.01207».clusterColsPerturb`. -/
theorem clusterColsPerturb_def (E : Matrix m k R) (ℐ : Finset k) :
    clusterColsPerturb E ℐ = Matrix.of fun r j ↦ if j ∈ ℐ then E r j else 0 := rfl
@[simp, grind =] theorem clusterColsPerturb_apply (E : Matrix m k R) (ℐ : Finset k) (r : m)
    (j : k) : clusterColsPerturb E ℐ r j = if j ∈ ℐ then E r j else 0 := rfl
/-- For `j ∈ ℐ`, `clusterColsPerturb E ℐ r j = E r j`. -/
theorem clusterColsPerturb_apply_of_mem (E : Matrix m k R) {ℐ : Finset k} (r : m) {j : k}
    (hj : j ∈ ℐ) : clusterColsPerturb E ℐ r j = E r j := by simp [hj]
/-- For `j ∉ ℐ`, `clusterColsPerturb E ℐ r j = 0`. -/
theorem clusterColsPerturb_apply_of_notMem (E : Matrix m k R) {ℐ : Finset k} (r : m) {j : k}
    (hj : j ∉ ℐ) : clusterColsPerturb E ℐ r j = 0 := by simp [hj]

/-- The `m × k` complement-column matrix retaining columns `j ∉ ℐ` and zeroing `j ∈ ℐ`. -/
@[expose] def complColsPerturb (E : Matrix m k R) (ℐ : Finset k) : Matrix m k R :=
  Matrix.of fun r j ↦ if j ∈ ℐ then 0 else E r j
/-- Definitional expansion of `Papers.«arxiv-2506.01207».complColsPerturb`. -/
theorem complColsPerturb_def (E : Matrix m k R) (ℐ : Finset k) :
    complColsPerturb E ℐ = Matrix.of fun r j ↦ if j ∈ ℐ then 0 else E r j := rfl
@[simp, grind =] theorem complColsPerturb_apply (E : Matrix m k R) (ℐ : Finset k) (r : m) (j : k) :
    complColsPerturb E ℐ r j = if j ∈ ℐ then 0 else E r j := rfl
/-- For `j ∈ ℐ`, `complColsPerturb E ℐ r j = 0`. -/
theorem complColsPerturb_apply_of_mem (E : Matrix m k R) {ℐ : Finset k} (r : m) {j : k}
    (hj : j ∈ ℐ) : complColsPerturb E ℐ r j = 0 := by simp [hj]
/-- For `j ∉ ℐ`, `complColsPerturb E ℐ r j = E r j`. -/
theorem complColsPerturb_apply_of_notMem (E : Matrix m k R) {ℐ : Finset k} (r : m) {j : k}
    (hj : j ∉ ℐ) : complColsPerturb E ℐ r j = E r j := by simp [hj]

@[simp] theorem clusterColsPerturb_empty (E : Matrix m k R) :
    clusterColsPerturb E (∅ : Finset k) = 0 := by ext; simp
@[simp] theorem complColsPerturb_empty (E : Matrix m k R) :
    complColsPerturb E (∅ : Finset k) = E := by ext; simp
@[simp] theorem clusterColsPerturb_univ [Fintype k] (E : Matrix m k R) :
    clusterColsPerturb E Finset.univ = E := by ext; simp
@[simp] theorem complColsPerturb_univ [Fintype k] (E : Matrix m k R) :
    complColsPerturb E Finset.univ = 0 := by ext; simp
end PaddedPerturb

section PaddedAdd
variable [DecidableEq k]

/-- Summing the complement-column and cluster-column matrices recovers `E`. -/
@[simp] theorem complColsPerturb_add_clusterColsPerturb [AddZeroClass R] (E : Matrix m k R)
    (ℐ : Finset k) : complColsPerturb E ℐ + clusterColsPerturb E ℐ = E := by
  ext r j; by_cases hj : j ∈ ℐ <;> simp [hj]

/-- Summing the cluster-column and complement-column matrices recovers `E`. -/
@[simp] theorem clusterColsPerturb_add_complColsPerturb [AddZeroClass R] (E : Matrix m k R)
    (ℐ : Finset k) : clusterColsPerturb E ℐ + complColsPerturb E ℐ = E := by
  ext r j; by_cases hj : j ∈ ℐ <;> simp [hj]

/-- Splitting of the Rayleigh–Ritz block matrix into `H₀_ℐ` plus `blockDilation`. -/
theorem rayleighRitz_fromBlocks_eq_add_blockDilation {𝕜 : Type*} [RCLike 𝕜]
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) (A₂ : Matrix m m 𝕜) :
    fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂ =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂ +
      blockDilation (clusterColsPerturb E ℐ)ᴴ := by
  rw [blockDilation_def, conjTranspose_conjTranspose, fromBlocks_add, add_zero, add_zero,
    ← conjTranspose_add, complColsPerturb_add_clusterColsPerturb]
end PaddedAdd

/-- Contiguous cluster `{r : Fin k | i₀ ≤ r.1 ∧ r.1 < i₀ + ℓ}` of length `ℓ` starting at `i₀`. -/
@[expose] def clusterInterval (k i₀ ℓ : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun r : Fin k ↦ i₀ ≤ r.1 ∧ r.1 < i₀ + ℓ
/-- Definitional expansion of `Papers.«arxiv-2506.01207».clusterInterval`. -/
theorem clusterInterval_def (k i₀ ℓ : ℕ) :
    clusterInterval k i₀ ℓ = Finset.univ.filter fun r : Fin k ↦ i₀ ≤ r.1 ∧ r.1 < i₀ + ℓ := rfl
@[simp, grind =] theorem mem_clusterInterval {k i₀ ℓ : ℕ} (r : Fin k) :
    r ∈ clusterInterval k i₀ ℓ ↔ i₀ ≤ r.1 ∧ r.1 < i₀ + ℓ := by simp [clusterInterval_def]

/-- When `i₀ + ℓ ≤ k`, `clusterInterval k i₀ ℓ` has cardinality `ℓ`. -/
theorem card_clusterInterval {k i₀ ℓ : ℕ} (hiℓ : i₀ + ℓ ≤ k) :
    (clusterInterval k i₀ ℓ).card = ℓ := by
  conv_rhs => rw [← Finset.card_fin ℓ]
  refine (Finset.card_bij (s := Finset.univ) (fun (j : Fin ℓ) _ ↦ (⟨i₀ + j.1, by omega⟩ : Fin k))
    (fun j _ ↦ mem_clusterInterval _ |>.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 i₀⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))) fun r hr ↦ ?_).symm
  rw [mem_clusterInterval] at hr
  exact ⟨⟨r.1 - i₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
end ClusterExtraction

section ClusterSpectralNorms
open scoped Matrix.Norms.L2Operator
variable {𝕜 m k : Type*} [RCLike 𝕜]

/-- Applying `(clusterColsPerturb E ℐ).toEuclideanLin` restricts `x` to `ℐ`. -/
theorem toEuclideanLin_clusterColsPerturb [Fintype k] [DecidableEq k] (E : Matrix m k 𝕜)
    (ℐ : Finset k) (x : EuclideanSpace 𝕜 k) :
    (clusterColsPerturb E ℐ).toEuclideanLin x =
      (clusterSubmatrix E ℐ).toEuclideanLin (WithLp.toLp 2 fun j : ℐ ↦ x.ofLp j.1) := by
  ext r
  simp only [toLpLin_apply, mulVec, dotProduct, clusterColsPerturb_apply, clusterSubmatrix_apply,
    ite_mul, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ℐ) fun j _ hj ↦ by simp [hj],
    ← Finset.sum_coe_sort ℐ]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

/-- For `{i}`, `‖clusterSubmatrix E {i}‖` equals the Euclidean `L²` norm of `E.col i`. -/
@[simp] theorem l2_opNorm_clusterSubmatrix_singleton [Fintype m] [DecidableEq k]
    (E : Matrix m k 𝕜) (i : k) : ‖clusterSubmatrix E {i}‖ = ‖WithLp.toLp 2 (E.col i)‖ := by
  let idx : ({i} : Finset k) := ⟨i, Finset.mem_singleton_self i⟩
  have hact : ∀ v : EuclideanSpace 𝕜 ({i} : Finset k),
      (clusterSubmatrix E {i}).toEuclideanLin v = v.ofLp idx • WithLp.toLp 2 (E.col i) := fun v ↦ by
    ext r; simp only [toLpLin_apply, mulVec, dotProduct, Finset.univ_unique,
      show (default : ({i} : Finset k)) = idx from Subsingleton.elim _ _, Finset.sum_singleton,
      clusterSubmatrix_apply, PiLp.smul_apply, smul_eq_mul, col_apply, idx, mul_comm]
  have hnorm_v : ∀ v : EuclideanSpace 𝕜 ({i} : Finset k), ‖v‖ = ‖v.ofLp idx‖ := fun v ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique,
        show (default : ({i} : Finset k)) = idx from Subsingleton.elim _ _, Finset.sum_singleton]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖(clusterSubmatrix E {i}).toEuclideanLin v‖ ≤ ‖WithLp.toLp 2 (E.col i)‖ * ‖v‖
    rw [hact v, norm_smul, hnorm_v v, mul_comm]
  · let e : EuclideanSpace 𝕜 ({i} : Finset k) := WithLp.toLp 2 fun _ ↦ (1 : 𝕜)
    have he : ‖e‖ = 1 := by simp [e, hnorm_v]
    have hle : ‖(clusterSubmatrix E {i}).toEuclideanLin e‖ ≤
        ‖clusterSubmatrix E {i}‖ * ‖e‖ := (clusterSubmatrix E {i}).l2_opNorm_mulVec e
    simpa only [e, hact, one_smul, he, mul_one] using hle

section FiniteCols
variable [Fintype m] [Fintype k] [DecidableEq k]

/-- Padding `clusterSubmatrix E ℐ` with zero columns outside `ℐ` preserves the spectral norm. -/
@[simp] theorem l2_opNorm_clusterColsPerturb (E : Matrix m k 𝕜) (ℐ : Finset k) :
    ‖clusterColsPerturb E ℐ‖ = ‖clusterSubmatrix E ℐ‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖(clusterColsPerturb E ℐ).toEuclideanLin x‖ ≤ ‖clusterSubmatrix E ℐ‖ * ‖x‖
    let xI : EuclideanSpace 𝕜 ℐ := WithLp.toLp 2 fun j : ℐ ↦ x.ofLp j.1
    have hxI : ‖xI‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change (∑ j : ℐ, ‖x.ofLp j.1‖ ^ 2) ≤ ∑ j : k, ‖x.ofLp j‖ ^ 2
      rw [Finset.sum_coe_sort ℐ (fun j ↦ ‖x.ofLp j‖ ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [toEuclideanLin_clusterColsPerturb E ℐ x]
    exact ((clusterSubmatrix E ℐ).l2_opNorm_mulVec xI).trans
      (mul_le_mul_of_nonneg_left hxI (norm_nonneg _))
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖(clusterSubmatrix E ℐ).toEuclideanLin v‖ ≤ ‖clusterColsPerturb E ℐ‖ * ‖v‖
    let x : EuclideanSpace 𝕜 k := WithLp.toLp 2 fun j : k ↦ if hj : j ∈ ℐ then v.ofLp ⟨j, hj⟩ else 0
    have hact : (clusterColsPerturb E ℐ).toEuclideanLin x =
        (clusterSubmatrix E ℐ).toEuclideanLin v := by
      rw [toEuclideanLin_clusterColsPerturb]; congr 1; ext j; simp [x, j.2]
    rw [← hact, ← norm_zero_ext_cluster ℐ v]; exact (clusterColsPerturb E ℐ).l2_opNorm_mulVec x

/-- Every cluster column submatrix `clusterSubmatrix E ℐ` has spectral norm at most `‖E‖`. -/
theorem l2_opNorm_clusterSubmatrix_le (E : Matrix m k 𝕜) (ℐ : Finset k) :
    ‖clusterSubmatrix E ℐ‖ ≤ ‖E‖ := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E) fun v ↦ ?_
  change ‖(clusterSubmatrix E ℐ).toEuclideanLin v‖ ≤ ‖E‖ * ‖v‖
  let x : EuclideanSpace 𝕜 k := WithLp.toLp 2 fun j : k ↦ if hj : j ∈ ℐ then v.ofLp ⟨j, hj⟩ else 0
  have hact : E.toEuclideanLin x = (clusterSubmatrix E ℐ).toEuclideanLin v := by
    ext r
    simp only [x, toLpLin_apply, mulVec, dotProduct, clusterSubmatrix_apply, mul_dite, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ℐ) fun j _ hj ↦ by simp [hj],
      ← Finset.sum_coe_sort ℐ]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [← hact, ← norm_zero_ext_cluster ℐ v]; exact E.l2_opNorm_mulVec x

section DecidableRows
variable [DecidableEq m]

/-- The dilation `blockDilation (clusterColsPerturb E ℐ)ᴴ` has norm `‖clusterSubmatrix E ℐ‖`. -/
theorem l2_opNorm_blockDilation_conjTranspose_clusterColsPerturb (E : Matrix m k 𝕜) (ℐ : Finset k) :
    ‖blockDilation (clusterColsPerturb E ℐ)ᴴ‖ = ‖clusterSubmatrix E ℐ‖ := by
  rw [l2_opNorm_blockDilation, l2_opNorm_conjTranspose, l2_opNorm_clusterColsPerturb]

/-- Real Rayleigh quotient expansion for `blockDilation Xᴴ` on `u : EuclideanSpace 𝕜 (k ⊕ m)`. -/
theorem re_inner_blockDilation_conjTranspose_toEuclideanLin (X : Matrix m k 𝕜)
    (u : EuclideanSpace 𝕜 (k ⊕ m)) :
    RCLike.re ⟪u, (blockDilation Xᴴ).toEuclideanLin u⟫_𝕜 =
      2 * RCLike.re ⟪WithLp.toLp 2 (u.ofLp ∘ Sum.inr),
        X.toEuclideanLin (WithLp.toLp 2 (u.ofLp ∘ Sum.inl))⟫_𝕜 := by
  let x₁ : EuclideanSpace 𝕜 k := WithLp.toLp 2 (u.ofLp ∘ Sum.inl)
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
  have hinl : ∀ j : k,
      ((blockDilation Xᴴ).toEuclideanLin u).ofLp (Sum.inl j) = (Xᴴ.toEuclideanLin y).ofLp j :=
    fun j ↦ by simp [y, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  have hinr : ∀ r : m,
      ((blockDilation Xᴴ).toEuclideanLin u).ofLp (Sum.inr r) = (X.toEuclideanLin x₁).ofLp r :=
    fun r ↦ by simp [x₁, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  have hsum : ⟪u, (blockDilation Xᴴ).toEuclideanLin u⟫_𝕜 =
      ⟪x₁, Xᴴ.toEuclideanLin y⟫_𝕜 + ⟪y, X.toEuclideanLin x₁⟫_𝕜 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [x₁, hinl j])
      (Finset.sum_congr rfl fun r _ ↦ by simp [y, hinr r])
  have hadj : ⟪x₁, Xᴴ.toEuclideanLin y⟫_𝕜 = star ⟪y, X.toEuclideanLin x₁⟫_𝕜 := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← inner_conj_symm, RCLike.star_def]
  rw [hsum, hadj, map_add, RCLike.star_def, RCLike.conj_re, two_mul]

/-- Unit-vector quadratic form bound for `blockDilation (clusterColsPerturb E ℐ)ᴴ`. -/
theorem abs_re_inner_blockDilation_clusterColsPerturb_le (E : Matrix m k 𝕜) (ℐ : Finset k)
    {u : EuclideanSpace 𝕜 (k ⊕ m)} (hu : ‖u‖ = 1) :
    |RCLike.re ⟪u, (blockDilation (clusterColsPerturb E ℐ)ᴴ).toEuclideanLin u⟫_𝕜| ≤
      2 * ‖clusterSubmatrix E ℐ‖ * ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ := by
  let x₁ : EuclideanSpace 𝕜 k := WithLp.toLp 2 (u.ofLp ∘ Sum.inl)
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
  have hx₁ : ‖x₁‖ ≤ 1 := (norm_inl_le_norm u).trans_eq hu
  rw [re_inner_blockDilation_conjTranspose_toEuclideanLin, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * |RCLike.re ⟪y, (clusterColsPerturb E ℐ).toEuclideanLin x₁⟫_𝕜|
      ≤ 2 * ‖⟪y, (clusterColsPerturb E ℐ).toEuclideanLin x₁⟫_𝕜‖ :=
        mul_le_mul_of_nonneg_left (RCLike.abs_re_le_norm _) (by positivity)
    _ ≤ 2 * (‖y‖ * ‖(clusterColsPerturb E ℐ).toEuclideanLin x₁‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
    _ ≤ 2 * (‖y‖ * (‖clusterColsPerturb E ℐ‖ * ‖x₁‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((clusterColsPerturb E ℐ).l2_opNorm_mulVec x₁) (norm_nonneg y)) (by positivity)
    _ ≤ 2 * (‖y‖ * (‖clusterColsPerturb E ℐ‖ * 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx₁ (norm_nonneg _)) (norm_nonneg y)) (by positivity)
    _ = 2 * ‖clusterSubmatrix E ℐ‖ * ‖y‖ := by rw [l2_opNorm_clusterColsPerturb]; ring
end DecidableRows
end FiniteCols
end ClusterSpectralNorms

/-! ### 2. Multiplicity-Preserving `t = 0` Embedding and Cluster Eigenvector Tail Bounds -/
section DenomPos
variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [DecidableEq k]

/-- Positivity of the effective cluster denominator implies `0 < δI` when `0 < δJ j` outside `ℐ`. -/
theorem cluster_gap_pos_of_denom_pos {ℐ : Finset k} {δI : ℝ} {δJ : k → ℝ} (E : Matrix m k 𝕜)
    (hδJ : ∀ j : k, j ∉ ℐ → 0 < δJ j)
    (hdenom : 0 < δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) :
    0 < δI := by
  have hsum : 0 ≤ ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j :=
    Finset.sum_nonneg fun j hj ↦ div_nonneg (sq_nonneg _) (hδJ j (Finset.mem_sdiff.mp hj).2).le
  linarith
end DenomPos

section MultiplicityAndTailBounds
open scoped Matrix.Norms.L2Operator
variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Standard basis vector `EuclideanSpace.single (Sum.inl i.1) 1` (`i : ℐ`) is an exact eigenvector
of the `t = 0` complement block matrix at eigenvalue `(θ i.1 : 𝕜)`. -/
theorem toEuclideanLin_fromBlocks_complColsPerturb_single_inl (θ : k → ℝ) (E : Matrix m k 𝕜)
    (ℐ : Finset k) (A₂ : Matrix m m 𝕜) (i : ℐ) :
    (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
      (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂).toEuclideanLin
      (EuclideanSpace.single (Sum.inl i.1) 1) =
      (θ i.1 : 𝕜) • EuclideanSpace.single (Sum.inl i.1) 1 := by
  ext (j | r)
  · simp only [toLpLin_apply, mulVec, dotProduct, fromBlocks_apply₁₁, EuclideanSpace.single,
      PiLp.single_apply, Sum.inl.injEq, mul_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, PiLp.smul_apply, smul_eq_mul]
    by_cases hij : j = i.1
    · subst hij; simp
    · simp [hij]
  · simp [toLpLin_apply, EuclideanSpace.single, i.2]

/-- Multiplicity lower bound in the `(μ : 𝕜)`-eigenspace of the `t = 0` complement block matrix. -/
theorem ncard_cluster_eq_le_finrank_eigenspace_fromBlocks_complColsPerturb
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) (A₂ : Matrix m m 𝕜) (μ : ℝ) :
    {i : ℐ | θ i.1 = μ}.ncard ≤
      Module.finrank 𝕜 (Module.End.eigenspace (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂).toEuclideanLin (μ : 𝕜)) := by
  classical
  let H₀ := fromBlocks (diagonal (RCLike.ofReal ∘ θ))
    (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂
  let v : {i : ℐ // θ i.1 = μ} → Module.End.eigenspace H₀.toEuclideanLin (μ : 𝕜) :=
    fun x ↦ ⟨EuclideanSpace.single (Sum.inl x.1.1) 1, Module.End.mem_eigenspace_iff.mpr <| by
      rw [toEuclideanLin_fromBlocks_complColsPerturb_single_inl θ E ℐ A₂ x.1, x.2]⟩
  have hv : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]; intro g hg x₀
    have hval := congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inl x₀.1.1))
      (congrArg Subtype.val hg)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, v,
      PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Sum.inl.injEq] at hval
    have hite : ∀ x : {i : ℐ // θ i.1 = μ},
        g x * (if x₀.1.1 = x.1.1 then (1 : 𝕜) else 0) = if x = x₀ then g x else 0 := fun x ↦ by
      have hiff : x₀.1.1 = x.1.1 ↔ x = x₀ :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext h.symm), fun h ↦ congrArg (fun z ↦ z.1.1) h.symm⟩
      by_cases hx : x = x₀ <;> simp [hiff, hx]
    simpa only [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hval
  rw [(Set.ncard_def {i : ℐ | θ i.1 = μ}).trans Nat.card_eq_fintype_card]
  exact hv.fintype_card_le_finrank

/-- **Multiplicity-preserving cluster embedding at `t = 0`**: for any `ℐ : Finset k`, there exists
`σ : ℐ ↪ Fin (Fintype.card (k ⊕ m))` matching `θ i.1` in `hH₀_ℐ.eigenvalues₀`. -/
theorem exists_embedding_eigenvalues₀_fromBlocks_complColsPerturb
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) :
    ∃ σ : ℐ ↪ Fin (Fintype.card (k ⊕ m)), ∀ i : ℐ,
      (isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂).eigenvalues₀ (σ i) =
        θ i.1 := by
  let hH₀ := isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂
  have hSymm := isSymmetric_toEuclideanLin_iff.mpr hH₀
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 (k ⊕ m)) = Fintype.card (k ⊕ m) :=
    finrank_euclideanSpace
  refine exists_embedding_of_ncard_fiber_le (fun i : ℐ ↦ θ i.1) hH₀.eigenvalues₀ fun μ ↦ ?_
  have hset : {r : Fin (Fintype.card (k ⊕ m)) | hH₀.eigenvalues₀ r = μ} =
      ↑(Finset.univ.filter fun r : Fin (Fintype.card (k ⊕ m)) ↦
        (hSymm.eigenvalues hd r : 𝕜) = (μ : 𝕜)) := by
    ext r; simp [IsHermitian.eigenvalues₀]
  rw [hset, Set.ncard_coe_finset, hSymm.card_filter_eigenvalues_eq hd (μ : 𝕜)]
  exact ncard_cluster_eq_le_finrank_eigenspace_fromBlocks_complColsPerturb θ E ℐ A₂ μ

/-- **Unconditional first-order Weyl bound for a Ritz cluster** bounded by
`‖clusterSubmatrix E ℐ‖`. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_norm_clusterSubmatrix
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    ∃ σ : ℐ ↪ Fin (Fintype.card (k ⊕ m)), ∀ i : ℐ,
      |hA.eigenvalues₀ (σ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ := by
  intro hA
  let hH₀ := isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂
  obtain ⟨σ, hσ⟩ := exists_embedding_eigenvalues₀_fromBlocks_complColsPerturb θ E ℐ hA₂
  refine ⟨σ, fun i ↦ (hσ i ▸ hA.abs_eigenvalues₀_sub_le_norm hH₀ (σ i)).trans_eq ?_⟩
  rw [rayleighRitz_fromBlocks_eq_add_blockDilation θ E ℐ A₂, add_sub_cancel_left,
    l2_opNorm_blockDilation_conjTranspose_clusterColsPerturb]

private lemma pencil_eigenvector_compl_eq (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k)
    (A₂ : Matrix m m 𝕜) (t μ : ℝ) {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂ +
      (t : 𝕜) • blockDilation (clusterColsPerturb E ℐ)ᴴ).toEuclideanLin u = (μ : 𝕜) • u)
    {j : k} (hj : j ∉ ℐ) :
    ((μ - θ j : ℝ) : 𝕜) * u.ofLp (Sum.inl j) =
      ⟪WithLp.toLp 2 (E.col j), WithLp.toLp 2 (u.ofLp ∘ Sum.inr)⟫_𝕜 := by
  have hrow := congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inl j)) heig
  simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    blockDilation_apply_inl_inl, blockDilation_apply_inl_inr, conjTranspose_apply,
    complColsPerturb_apply, clusterColsPerturb_apply, hj, ite_false, star_zero, mul_zero,
    add_zero, PiLp.smul_apply] at hrow
  have hdiag : (∑ l : k, diagonal (RCLike.ofReal ∘ θ) j l * u.ofLp (Sum.inl l)) =
      (θ j : 𝕜) * u.ofLp (Sum.inl j) := by
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [diagonal_apply_ne _ hlj.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  have hinner : ⟪WithLp.toLp 2 (E.col j), WithLp.toLp 2 (u.ofLp ∘ Sum.inr)⟫_𝕜 =
      ∑ r : m, star (E r j) * u.ofLp (Sum.inr r) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by
      simp [RCLike.star_def, col_apply, mul_comm]
  rw [hdiag] at hrow; rw [hinner, RCLike.ofReal_sub]; linear_combination -hrow

/-- **Off-cluster eigenvector coordinate bound**: for any eigenvector `u` at `μ : ℝ` and `j ∉ ℐ`
with `0 < |μ - θ j|`, `‖u.ofLp (Sum.inl j)‖ ≤ ‖WithLp.toLp 2 (E.col j)‖ * ‖y‖ / |μ - θ j|`. -/
theorem norm_eigenvector_compl_coord_le (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k)
    (A₂ : Matrix m m 𝕜) (t μ : ℝ) {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂ +
      (t : 𝕜) • blockDilation (clusterColsPerturb E ℐ)ᴴ).toEuclideanLin u = (μ : 𝕜) • u)
    {j : k} (hj : j ∉ ℐ) (hgap : 0 < |μ - θ j|) :
    ‖u.ofLp (Sum.inl j)‖ ≤
      ‖WithLp.toLp 2 (E.col j)‖ * ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ / |μ - θ j| := by
  have heq := congrArg norm (pencil_eigenvector_compl_eq θ E ℐ A₂ t μ heig hj)
  rw [norm_mul, RCLike.norm_ofReal, mul_comm] at heq
  exact (le_div_iff₀ hgap).mpr (heq.trans_le (norm_inner_le_norm _ _))

private lemma pencil_eigenvector_tail_eq (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k)
    (A₂ : Matrix m m 𝕜) (t μ : ℝ) {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂ +
      (t : 𝕜) • blockDilation (clusterColsPerturb E ℐ)ᴴ).toEuclideanLin u = (μ : 𝕜) • u) :
    let xI : EuclideanSpace 𝕜 ℐ := WithLp.toLp 2 fun i : ℐ ↦ u.ofLp (Sum.inl i.1)
    let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
    (μ : 𝕜) • y - A₂.toEuclideanLin y =
      (t : 𝕜) • (clusterSubmatrix E ℐ).toEuclideanLin xI +
        ∑ j ∈ Finset.univ \ ℐ, u.ofLp (Sum.inl j) • WithLp.toLp 2 (E.col j) := by
  intro xI y; ext r
  have hrow := congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inr r)) heig
  simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    blockDilation_apply_inr_inl, blockDilation_apply_inr_inr, conjTranspose_apply, star_star,
    mul_zero, add_zero, PiLp.smul_apply] at hrow
  have hsplit : (∑ j : k, (complColsPerturb E ℐ r j + (t : 𝕜) * clusterColsPerturb E ℐ r j) *
      u.ofLp (Sum.inl j)) =
      (t : 𝕜) * ((clusterSubmatrix E ℐ).toEuclideanLin xI).ofLp r +
        ∑ j ∈ Finset.univ \ ℐ, u.ofLp (Sum.inl j) * E r j := by
    have h1 : (∑ j : k, (complColsPerturb E ℐ r j + (t : 𝕜) * clusterColsPerturb E ℐ r j) *
        u.ofLp (Sum.inl j)) =
        (∑ j : k, (t : 𝕜) * (clusterColsPerturb E ℐ r j * u.ofLp (Sum.inl j))) +
          ∑ j : k, complColsPerturb E ℐ r j * u.ofLp (Sum.inl j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← Finset.mul_sum]; congr 1
    · exact congrArg ((t : 𝕜) * ·) (congrArg (fun w : EuclideanSpace 𝕜 m ↦ w.ofLp r)
        (toEuclideanLin_clusterColsPerturb E ℐ (WithLp.toLp 2 (u.ofLp ∘ Sum.inl))))
    · simp only [complColsPerturb_apply, ite_mul, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ ℐ)) fun j _ hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hj; simp [hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2, mul_comm]
  rw [hsplit] at hrow
  have hy_mul : (A₂.toEuclideanLin y).ofLp r = ∑ s : m, A₂ r s * u.ofLp (Sum.inr s) := by
    simp [y, toLpLin_apply, mulVec, dotProduct]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    hy_mul, y, Function.comp_apply, col_apply, smul_eq_mul]
  linear_combination -hrow

/-- **Cluster eigenvector tail bound**: for `0 ≤ t`, any unit eigenvector `u` of `H_ℐ(t)` at `μ`
with `A₂`-gap `δI`, off-cluster gaps `δJ j`, and positive denominator satisfies
`‖y‖ ≤ t * dI * ‖clusterSubmatrix E ℐ‖`. -/
theorem norm_eigenvector_tail_le_of_cluster_gap {θ : k → ℝ} {E : Matrix m k 𝕜} {ℐ : Finset k}
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {t μ δI : ℝ} {δJ : k → ℝ} (ht : 0 ≤ t)
    {u : EuclideanSpace 𝕜 (k ⊕ m)} (hu : ‖u‖ = 1)
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (complColsPerturb E ℐ)ᴴ (complColsPerturb E ℐ) A₂ +
      (t : 𝕜) • blockDilation (clusterColsPerturb E ℐ)ᴴ).toEuclideanLin u = (μ : 𝕜) • u)
    (hgap₂ : ∀ l : m, δI ≤ |μ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ∉ ℐ → 0 < δJ j ∧ δJ j ≤ |μ - θ j|)
    (hdenom : 0 < δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) :
    ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ≤
      t * (δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j)⁻¹ *
        ‖clusterSubmatrix E ℐ‖ := by
  let xI : EuclideanSpace 𝕜 ℐ := WithLp.toLp 2 fun i : ℐ ↦ u.ofLp (Sum.inl i.1)
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
  have hxI : ‖xI‖ ≤ 1 := (norm_cluster_coord_le_norm ℐ u).trans_eq hu
  have hres : δI * ‖y‖ ≤ ‖(μ : 𝕜) • y - A₂.toEuclideanLin y‖ := by
    rw [norm_sub_rev]; exact hA₂.mul_norm_le_norm_toEuclideanLin_sub_smul hgap₂ y
  have htail := congrArg norm (pencil_eigenvector_tail_eq θ E ℐ A₂ t μ heig); dsimp only at htail
  have hcl_norm : ‖(t : 𝕜) • (clusterSubmatrix E ℐ).toEuclideanLin xI‖ ≤
      t * ‖clusterSubmatrix E ℐ‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht]
    calc t * ‖(clusterSubmatrix E ℐ).toEuclideanLin xI‖
        ≤ t * (‖clusterSubmatrix E ℐ‖ * ‖xI‖) :=
          mul_le_mul_of_nonneg_left ((clusterSubmatrix E ℐ).l2_opNorm_mulVec xI) ht
      _ ≤ t * (‖clusterSubmatrix E ℐ‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxI (norm_nonneg _)) ht
      _ = t * ‖clusterSubmatrix E ℐ‖ := by ring
  have hsum_norm : ‖∑ j ∈ Finset.univ \ ℐ, u.ofLp (Sum.inl j) • WithLp.toLp 2 (E.col j)‖ ≤
      (∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) * ‖y‖ := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_not : j ∉ ℐ := (Finset.mem_sdiff.mp hj).2
    obtain ⟨hδ_pos, hδ_le⟩ := hgap₁ j hj_not
    have hcoord := (norm_eigenvector_compl_coord_le θ E ℐ A₂ t μ heig hj_not
      (hδ_pos.trans_le hδ_le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hδ_pos hδ_le)
    rw [norm_smul]
    calc ‖u.ofLp (Sum.inl j)‖ * ‖WithLp.toLp 2 (E.col j)‖
        ≤ (‖WithLp.toLp 2 (E.col j)‖ * ‖y‖ / δJ j) * ‖WithLp.toLp 2 (E.col j)‖ :=
          mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j * ‖y‖ := by ring
  set denom := δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j
  have hcomb : denom * ‖y‖ ≤ t * ‖clusterSubmatrix E ℐ‖ := by
    have htri := (hres.trans_eq htail).trans
      ((norm_add_le _ _).trans (add_le_add hcl_norm hsum_norm))
    linarith
  calc ‖y‖ = denom⁻¹ * (denom * ‖y‖) := by rw [inv_mul_cancel_left₀ hdenom.ne']
    _ ≤ denom⁻¹ * (t * ‖clusterSubmatrix E ℐ‖) :=
      mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hdenom.le)
    _ = t * denom⁻¹ * ‖clusterSubmatrix E ℐ‖ := by ring
end MultiplicityAndTailBounds

/-! ### 3. Clustered Ritz Value Error Bounds and Specializations -/
section ClusterErrorBounds
open scoped Matrix.Norms.L2Operator
variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **Path-gap quadratic error bound for a Ritz cluster**: under uniform path gaps `δI` and `δJ j`
along `t ∈ Set.Icc (0 : ℝ) 1` with positive denominator, every `i : ℐ` satisfies both the quadratic
error bound `dI * ‖clusterSubmatrix E ℐ‖ ^ 2` and the Weyl bound `‖clusterSubmatrix E ℐ‖`. -/
theorem abs_eigenvalues₀_sub_le_of_cluster_path_gap (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {σ : ℐ ↪ Fin (Fintype.card (k ⊕ m))}
    (hσ₀ : ∀ i : ℐ,
      (isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂).eigenvalues₀ (σ i) =
        θ i.1)
    {δI : ℝ} {δJ : k → ℝ}
    (hgap₂ : ∀ i : ℐ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l : m,
      δI ≤ |((isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂).add_real_smul
        (isHermitian_blockDilation (clusterColsPerturb E ℐ)ᴴ) t).eigenvalues₀ (σ i) -
        hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ∉ ℐ → 0 < δJ j ∧ ∀ i : ℐ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δJ j ≤ |((isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂).add_real_smul
        (isHermitian_blockDilation (clusterColsPerturb E ℐ)ᴴ) t).eigenvalues₀ (σ i) - θ j|)
    (hdenom : 0 < δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let dI := (δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j)⁻¹
    ∀ i : ℐ,
      |hA.eigenvalues₀ (σ i) - θ i.1| ≤ dI * ‖clusterSubmatrix E ℐ‖ ^ 2 ∧
        |hA.eigenvalues₀ (σ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ := by
  intro hA dI i
  let hH₀ := isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂
  let hF := isHermitian_blockDilation (clusterColsPerturb E ℐ)ᴴ
  have hsum_eq := rayleighRitz_fromBlocks_eq_add_blockDilation θ E ℐ A₂
  refine ⟨?_, ?_⟩
  · rw [eigenvalues₀_congr hsum_eq hA (hH₀.add hF) (σ i), ← hσ₀ i]
    refine hH₀.abs_eigenvalues₀_pencil_one_sub_zero_le_of_linear_bound hF (σ i)
      (C := dI * ‖clusterSubmatrix E ℐ‖ ^ 2) fun t ht u hu heig ↦ ?_
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have htail := norm_eigenvector_tail_le_of_cluster_gap hA₂ ht.1 hu heig
      (hgap₂ i t ht_Icc) (fun j hj ↦ ⟨(hgap₁ j hj).1, (hgap₁ j hj).2 i t ht_Icc⟩) hdenom
    calc |RCLike.re ⟪u, (blockDilation (clusterColsPerturb E ℐ)ᴴ).toEuclideanLin u⟫_𝕜|
        ≤ 2 * ‖clusterSubmatrix E ℐ‖ * ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ :=
          abs_re_inner_blockDilation_clusterColsPerturb_le E ℐ hu
      _ ≤ 2 * ‖clusterSubmatrix E ℐ‖ * (t * dI * ‖clusterSubmatrix E ℐ‖) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 * (dI * ‖clusterSubmatrix E ℐ‖ ^ 2) * t := by ring
  · rw [← hσ₀ i]; refine (hA.abs_eigenvalues₀_sub_le_norm hH₀ (σ i)).trans_eq ?_
    rw [hsum_eq, add_sub_cancel_left, l2_opNorm_blockDilation_conjTranspose_clusterColsPerturb]

/-- **Weyl-gap quadratic error bound for a Ritz cluster**: under cluster radius `Δ` around `μ₀`,
Weyl-deflated gaps `δI` and `δJ j` (`j ∉ ℐ`), and positive denominator, there exists an injective
embedding `σ : ℐ ↪ Fin (Fintype.card (k ⊕ m))` satisfying both `dI * ‖clusterSubmatrix E ℐ‖ ^ 2`
and `‖clusterSubmatrix E ℐ‖` error bounds simultaneously for all `i : ℐ`. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_weyl_gap
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {μ₀ Δ δI : ℝ} {δJ : k → ℝ} (hclust : ∀ i ∈ ℐ, |θ i - μ₀| ≤ Δ)
    (hgap₂ : ∀ l : m, δI + Δ + ‖clusterSubmatrix E ℐ‖ ≤ |μ₀ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ∉ ℐ → 0 < δJ j ∧ δJ j + Δ + ‖clusterSubmatrix E ℐ‖ ≤ |θ j - μ₀|)
    (hdenom : 0 < δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let dI := (δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j)⁻¹
    ∃ σ : ℐ ↪ Fin (Fintype.card (k ⊕ m)), ∀ i : ℐ,
      |hA.eigenvalues₀ (σ i) - θ i.1| ≤ dI * ‖clusterSubmatrix E ℐ‖ ^ 2 ∧
        |hA.eigenvalues₀ (σ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ := by
  let hH₀ := isHermitian_rayleighRitz_fromBlocks θ (complColsPerturb E ℐ) hA₂
  let hF := isHermitian_blockDilation (clusterColsPerturb E ℐ)ᴴ
  obtain ⟨σ, hσ₀⟩ := exists_embedding_eigenvalues₀_fromBlocks_complColsPerturb θ E ℐ hA₂
  have hdrift : ∀ i : ℐ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(hH₀.add_real_smul hF t).eigenvalues₀ (σ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ := by
    intro i t ht; rw [← hσ₀ i]
    refine ((hH₀.add_real_smul hF t).abs_eigenvalues₀_sub_le_norm hH₀ (σ i)).trans ?_
    rw [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.1,
      l2_opNorm_blockDilation_conjTranspose_clusterColsPerturb]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨σ, abs_eigenvalues₀_sub_le_of_cluster_path_gap θ E ℐ hA₂ hσ₀
    (fun i t ht l ↦ ?_) (fun j hj ↦ ⟨(hgap₁ j hj).1, fun i t ht ↦ ?_⟩) hdenom⟩
  · have htri₁ := abs_sub_le μ₀ (θ i.1) (hA₂.eigenvalues l)
    have htri₂ := abs_sub_le (θ i.1) ((hH₀.add_real_smul hF t).eigenvalues₀ (σ i))
      (hA₂.eigenvalues l)
    rw [abs_sub_comm μ₀ (θ i.1)] at htri₁
    rw [abs_sub_comm (θ i.1) ((hH₀.add_real_smul hF t).eigenvalues₀ (σ i))] at htri₂
    linarith [hgap₂ l, hclust i.1 i.2, hdrift i t ht]
  · have htri₁ := abs_sub_le (θ j) ((hH₀.add_real_smul hF t).eigenvalues₀ (σ i)) μ₀
    have htri₂ := abs_sub_le ((hH₀.add_real_smul hF t).eigenvalues₀ (σ i)) (θ i.1) μ₀
    rw [abs_sub_comm (θ j) ((hH₀.add_real_smul hF t).eigenvalues₀ (σ i))] at htri₁
    linarith [(hgap₁ j hj).2, hclust i.1 i.2, hdrift i t ht]

/-- Interval-membership (`θ i ∈ Set.Icc (μ₀ - Δ) (μ₀ + Δ)`) cluster error bound. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_mem_Icc
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {μ₀ Δ δI : ℝ} {δJ : k → ℝ} (hclust : ∀ i ∈ ℐ, θ i ∈ Set.Icc (μ₀ - Δ) (μ₀ + Δ))
    (hgap₂ : ∀ l : m, δI + Δ + ‖clusterSubmatrix E ℐ‖ ≤ |μ₀ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ∉ ℐ → 0 < δJ j ∧ δJ j + Δ + ‖clusterSubmatrix E ℐ‖ ≤ |θ j - μ₀|)
    (hdenom : 0 < δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let dI := (δI - ∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j)⁻¹
    ∃ σ : ℐ ↪ Fin (Fintype.card (k ⊕ m)), ∀ i : ℐ,
      |hA.eigenvalues₀ (σ i) - θ i.1| ≤ dI * ‖clusterSubmatrix E ℐ‖ ^ 2 ∧
        |hA.eigenvalues₀ (σ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ :=
  exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_weyl_gap θ E ℐ hA₂
    (fun i hi ↦ abs_sub_le_iff.mpr ⟨by linarith [(hclust i hi).2], by linarith [(hclust i hi).1]⟩)
    hgap₂ hgap₁ hdenom

/-- **`[Nonempty m]` concrete `Finset.inf'` cluster bound** instantiating the minimum `A₂`-gap. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_inf' [Nonempty m]
    (θ : k → ℝ) (E : Matrix m k 𝕜) (ℐ : Finset k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {μ₀ Δ : ℝ} (hclust : ∀ i ∈ ℐ, θ i ∈ Set.Icc (μ₀ - Δ) (μ₀ + Δ))
    (hδJ : ∀ j : k, j ∉ ℐ → 0 < |θ j - μ₀| - Δ - ‖clusterSubmatrix E ℐ‖)
    (hdenom : 0 < (Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |μ₀ - hA₂.eigenvalues l|) -
        Δ - ‖clusterSubmatrix E ℐ‖) -
      ∑ j ∈ Finset.univ \ ℐ,
        ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ j - μ₀| - Δ - ‖clusterSubmatrix E ℐ‖)) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let δI := Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |μ₀ - hA₂.eigenvalues l|) -
      Δ - ‖clusterSubmatrix E ℐ‖
    let dI := (δI - ∑ j ∈ Finset.univ \ ℐ,
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ j - μ₀| - Δ - ‖clusterSubmatrix E ℐ‖))⁻¹
    ∃ σ : ℐ ↪ Fin (Fintype.card (k ⊕ m)), ∀ i : ℐ,
      |hA.eigenvalues₀ (σ i) - θ i.1| ≤ dI * ‖clusterSubmatrix E ℐ‖ ^ 2 ∧
        |hA.eigenvalues₀ (σ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ :=
  exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_mem_Icc θ E ℐ hA₂ hclust
    (fun l ↦ by
      linarith [Finset.inf'_le (fun l' : m ↦ |μ₀ - hA₂.eigenvalues l'|) (Finset.mem_univ l)])
    (fun j hj ↦ ⟨hδJ j hj, by linarith⟩) hdenom

/-- **Contiguous `Fin n_k` interval specialization**: for `i₀ + ℓ ≤ n_k`, yields `ℓ` distinct
eigenvalue indices `τ : Fin ℓ ↪ Fin (Fintype.card (Fin n_k ⊕ m))` bounding the cluster errors. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_of_clusterInterval {n_k : ℕ}
    (θ : Fin n_k → ℝ) (E : Matrix m (Fin n_k) 𝕜) {i₀ ℓ : ℕ} (hiℓ : i₀ + ℓ ≤ n_k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {μ₀ Δ δI : ℝ} {δJ : Fin n_k → ℝ}
    (hclust : ∀ j : Fin ℓ,
      θ ⟨i₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 i₀) hiℓ⟩ ∈
        Set.Icc (μ₀ - Δ) (μ₀ + Δ))
    (hgap₂ : ∀ l : m,
      δI + Δ + ‖clusterSubmatrix E (clusterInterval n_k i₀ ℓ)‖ ≤ |μ₀ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ r : Fin n_k, r ∉ clusterInterval n_k i₀ ℓ →
      0 < δJ r ∧ δJ r + Δ + ‖clusterSubmatrix E (clusterInterval n_k i₀ ℓ)‖ ≤ |θ r - μ₀|)
    (hdenom : 0 < δI - ∑ r ∈ Finset.univ \ clusterInterval n_k i₀ ℓ,
      ‖WithLp.toLp 2 (E.col r)‖ ^ 2 / δJ r) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let dI := (δI - ∑ r ∈ Finset.univ \ clusterInterval n_k i₀ ℓ,
      ‖WithLp.toLp 2 (E.col r)‖ ^ 2 / δJ r)⁻¹
    ∃ τ : Fin ℓ ↪ Fin (Fintype.card (Fin n_k ⊕ m)), ∀ j : Fin ℓ,
      let idx : Fin n_k := ⟨i₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 i₀) hiℓ⟩
      |hA.eigenvalues₀ (τ j) - θ idx| ≤ dI * ‖clusterSubmatrix E (clusterInterval n_k i₀ ℓ)‖ ^ 2 ∧
        |hA.eigenvalues₀ (τ j) - θ idx| ≤ ‖clusterSubmatrix E (clusterInterval n_k i₀ ℓ)‖ := by
  have hclust' : ∀ r ∈ clusterInterval n_k i₀ ℓ, θ r ∈ Set.Icc (μ₀ - Δ) (μ₀ + Δ) := fun r hr ↦ by
    rw [mem_clusterInterval] at hr
    let j : Fin ℓ := ⟨r.1 - i₀, by omega⟩
    have hr_eq : r = ⟨i₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 i₀) hiℓ⟩ :=
      Fin.ext (by dsimp only [j]; omega)
    rw [hr_eq]; exact hclust j
  obtain ⟨σ, hσ⟩ := exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_mem_Icc
    θ E (clusterInterval n_k i₀ ℓ) hA₂ hclust' hgap₂ hgap₁ hdenom
  let ι : Fin ℓ ↪ clusterInterval n_k i₀ ℓ :=
    ⟨fun j ↦ ⟨⟨i₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 i₀) hiℓ⟩,
        mem_clusterInterval _ |>.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 i₀⟩⟩,
      fun j₁ j₂ h ↦ Fin.ext (Nat.add_left_cancel (congrArg (fun x ↦ x.1.1) h))⟩
  exact ⟨ι.trans σ, fun j ↦ hσ (ι j)⟩

/-- **Singleton reduction (`ℐ = {i}`, `μ₀ = θ i`, `Δ = 0`)** recovering the single-value bound. -/
theorem exists_eigenvalues₀_abs_sub_le_of_singleton_cluster
    (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {δi : ℝ} {δij : k → ℝ}
    (hgap₂ : ∀ l : m, δi + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let di := (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)⁻¹
    ∃ r : Fin (Fintype.card (k ⊕ m)),
      |hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
        |hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ := by
  have hsdiff : Finset.univ \ ({i} : Finset k) = Finset.univ.erase i := by ext j; simp [and_comm]
  obtain ⟨σ, hσ⟩ := exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_weyl_gap
    θ E {i} hA₂ (μ₀ := θ i) (Δ := 0) (δI := δi) (δJ := δij)
    (fun j hj ↦ by rw [Finset.mem_singleton.mp hj, sub_self, abs_zero])
    (fun l ↦ by simpa only [add_zero, l2_opNorm_clusterSubmatrix_singleton] using hgap₂ l)
    (fun j hj ↦ by
      simpa only [add_zero, l2_opNorm_clusterSubmatrix_singleton] using
        hgap₁ j (Finset.notMem_singleton.mp hj))
    (by simpa only [hsdiff] using hdenom)
  refine ⟨σ ⟨i, Finset.mem_singleton_self i⟩, ?_⟩
  simpa only [hsdiff, l2_opNorm_clusterSubmatrix_singleton] using
    hσ ⟨i, Finset.mem_singleton_self i⟩

/-- **End-to-end Rayleigh–Ritz cluster bound** on `A : Matrix n n 𝕜` via `‖A x̂_j - θ_j x̂_j‖`. -/
theorem exists_embedding_rayleighRitz_cluster_error_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Q₁ : Matrix n k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1)
    {Y : Matrix k k 𝕜} (hY : Y ∈ unitaryGroup k 𝕜) {θ : k → ℝ}
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ)
    {X_perp : Matrix n m 𝕜} (hX_perp : X_perpᴴ * X_perp = 1)
    (horth : (ritzVectors Q₁ Y)ᴴ * X_perp = 0)
    (hsum : ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1)
    (ℐ : Finset k) {μ₀ Δ δI : ℝ} {δJ : k → ℝ} (hclust : ∀ i ∈ ℐ, |θ i - μ₀| ≤ Δ)
    (hgap₂ : ∀ l : m,
      let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
        simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
      δI + Δ + ‖clusterSubmatrix (X_perpᴴ * A * ritzVectors Q₁ Y) ℐ‖ ≤ |μ₀ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ∉ ℐ → 0 < δJ j ∧
      δJ j + Δ + ‖clusterSubmatrix (X_perpᴴ * A * ritzVectors Q₁ Y) ℐ‖ ≤ |θ j - μ₀|)
    (hdenom : 0 < δI - ∑ j ∈ Finset.univ \ ℐ,
      ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)) -
        (θ j : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)‖ ^ 2 / δJ j) :
    let E := X_perpᴴ * A * ritzVectors Q₁ Y
    let dI := (δI - ∑ j ∈ Finset.univ \ ℐ,
      ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)) -
        (θ j : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)‖ ^ 2 / δJ j)⁻¹
    ∃ τ : ℐ ↪ Fin (Fintype.card n), ∀ i : ℐ,
      |hA.eigenvalues₀ (τ i) - θ i.1| ≤ dI * ‖clusterSubmatrix E ℐ‖ ^ 2 ∧
        |hA.eigenvalues₀ (τ i) - θ i.1| ≤ ‖clusterSubmatrix E ℐ‖ := by
  intro E dI
  let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hres_sum : (∑ j ∈ Finset.univ \ ℐ, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δJ j) =
      ∑ j ∈ Finset.univ \ ℐ,
        ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)) -
          (θ j : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)‖ ^ 2 / δJ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_rayleighRitz_residual_col A hQ₁ hY hRR horth hsum j]
  obtain ⟨σ, hσ⟩ := exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_weyl_gap
    θ E ℐ hA₂ hclust hgap₂ hgap₁ (by rwa [hres_sum])
  have hcard := card_sum_eq_of_orthonormal_partition
    (conjTranspose_ritzVectors_mul_self hQ₁ hY) hX_perp horth hsum
  refine ⟨σ.trans (finCongr hcard).toEmbedding, fun i ↦ ?_⟩
  have heig := eigenvalues₀_rayleighRitz_fromBlocks hA hQ₁ hY hRR hX_perp horth hsum (σ i)
  dsimp only at heig
  simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, finCongr_apply,
    ← heig, hres_sum] using hσ i
end ClusterErrorBounds

/-! ### 4. Clustered Separation Failure and Non-Vacuity Witnesses (`Fin 2` and `Fin 3`) -/
section ClusterWitnesses
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma eigenvalues_fin_one_const {c : ℝ} {M : Matrix (Fin 1) (Fin 1) 𝕜}
    (hM_val : M 0 0 = (c : 𝕜)) (hM : M.IsHermitian) (l : Fin 1) : hM.eigenvalues l = c := by
  let U : Matrix (Fin 1) (Fin 1) 𝕜 := hM.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have htr : M.trace = (diagonal (RCLike.ofReal ∘ hM.eigenvalues)).trace :=
    calc M.trace = (U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ).trace :=
          congrArg trace hM.spectral_theorem
      _ = (Uᴴ * (U * diagonal (RCLike.ofReal ∘ hM.eigenvalues))).trace := trace_mul_comm _ _
      _ = ((Uᴴ * U) * diagonal (RCLike.ofReal ∘ hM.eigenvalues)).trace := by rw [Matrix.mul_assoc]
      _ = (diagonal (RCLike.ofReal ∘ hM.eigenvalues)).trace := by rw [hU, Matrix.one_mul]
  simp only [trace, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, diag_apply,
    hM_val, diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_inj] at htr
  simpa only [Subsingleton.elim l 0] using htr.symm

private lemma norm_col_fin_one {k : Type*} (E : Matrix (Fin 1) k 𝕜) (j : k) :
    ‖WithLp.toLp 2 (E.col j)‖ = ‖E 0 j‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rfl

private lemma norm_clusterSubmatrix_fin_one_unit {k : Type*} [DecidableEq k]
    (E : Matrix (Fin 1) k 𝕜) (ℐ : Finset k) (idx0 : ℐ) (h0 : E 0 idx0.1 = 1)
    (hother : ∀ b : ℐ, b ≠ idx0 → E 0 b.1 = 0) : ‖clusterSubmatrix E ℐ‖ = 1 := by
  have hact : ∀ v : EuclideanSpace 𝕜 ℐ,
      ((clusterSubmatrix E ℐ).toEuclideanLin v).ofLp 0 = v.ofLp idx0 := fun v ↦ by
    simp only [toLpLin_apply, mulVec, dotProduct, clusterSubmatrix_apply]
    rw [Finset.sum_eq_single idx0 (fun b _ hb ↦ by rw [hother b hb, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ idx0) h), h0, one_mul]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(clusterSubmatrix E ℐ).toEuclideanLin v‖ ≤ 1 * ‖v‖
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hact v, one_mul, EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun b : ℐ ↦ ‖v.ofLp b‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx0)
  · let e0 : EuclideanSpace 𝕜 ℐ := PiLp.single 2 idx0 (1 : 𝕜)
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hact0 : ‖(clusterSubmatrix E ℐ).toEuclideanLin e0‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hact e0]; simp [e0]
    have hle : ‖(clusterSubmatrix E ℐ).toEuclideanLin e0‖ ≤
        ‖clusterSubmatrix E ℐ‖ * ‖e0‖ := (clusterSubmatrix E ℐ).l2_opNorm_mulVec e0
    simpa only [hact0, he0, mul_one] using hle

/-- **Concrete `k = Fin 2, m = Fin 1` clustered separation witness**: pairwise separation
`0 < |θ 0 - θ 1| - ‖E_0‖` fails strictly (`-1 < 0`) while the full-cluster bound gives `≤ 1 / 9`. -/
theorem exists_clustered_ritz_separation_failure_fin_two :
    ∃ (θ : Fin 2 → ℝ) (E : Matrix (Fin 1) (Fin 2) 𝕜) (A₂ : Matrix (Fin 1) (Fin 1) 𝕜)
      (hA₂ : A₂.IsHermitian),
      E ≠ 0 ∧ |θ 0 - θ 1| - ‖WithLp.toLp 2 (E.col 0)‖ < 0 ∧
      ‖clusterSubmatrix E Finset.univ‖ = 1 ∧
      ∃ σ : (Finset.univ : Finset (Fin 2)) ↪ Fin (Fintype.card (Fin 2 ⊕ Fin 1)),
        ∀ i : (Finset.univ : Finset (Fin 2)),
          |(isHermitian_rayleighRitz_fromBlocks θ E hA₂).eigenvalues₀ (σ i) - θ i.1| ≤ 1 / 9 := by
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  let E : Matrix (Fin 1) (Fin 2) 𝕜 := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let A₂ : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ ((10 : ℝ) : 𝕜)
  have hA₂ : A₂.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A₂]
  have hE_ne : E ≠ 0 :=
    fun h ↦ one_ne_zero (α := 𝕜) (by simpa [E] using congrFun (congrFun h 0) 0)
  have hcol0 : ‖WithLp.toLp 2 (E.col 0)‖ = 1 := by rw [norm_col_fin_one]; simp [E]
  have hnormE : ‖clusterSubmatrix E Finset.univ‖ = 1 :=
    norm_clusterSubmatrix_fin_one_unit E Finset.univ ⟨0, Finset.mem_univ 0⟩ (by simp [E])
      fun ⟨b, _⟩ hb ↦ by fin_cases b <;> simp_all [E]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 1 ↦ |(0 : ℝ) - hA₂.eigenvalues l|)
      = 10 := by simp [Finset.univ_unique, eigenvalues_fin_one_const (c := 10) rfl hA₂]
  obtain ⟨σ, hσ⟩ := exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_inf'
    θ E Finset.univ hA₂ (μ₀ := 0) (Δ := 0) (fun i _ ↦ by simp [θ])
    (fun j hj ↦ absurd (Finset.mem_univ j) hj)
    (by rw [hinf, hnormE, Finset.sdiff_self, Finset.sum_empty]; norm_num)
  refine ⟨θ, E, A₂, hA₂, hE_ne, by rw [hcol0]; norm_num [θ], hnormE, σ, fun i ↦ ?_⟩
  have hbound := (hσ i).1
  rw [hinf, hnormE, Finset.sdiff_self, Finset.sum_empty] at hbound; linarith

/-- **Concrete `k = Fin 3, m = Fin 1` proper-cluster witness**: both `‖clusterSubmatrix E {0, 1}‖`
and the complement penalty `1 / 4` are positive, pairwise separation inside `{0, 1}` fails strictly,
and two distinct eigenvalues satisfy `|λ - 0| ≤ 4 / 35`. -/
theorem exists_proper_cluster_pos_compl_penalty_fin_three :
    ∃ (θ : Fin 3 → ℝ) (E : Matrix (Fin 1) (Fin 3) 𝕜) (ℐ : Finset (Fin 3))
      (A₂ : Matrix (Fin 1) (Fin 1) 𝕜) (hA₂ : A₂.IsHermitian),
      ℐ = {0, 1} ∧ |θ 0 - θ 1| - ‖WithLp.toLp 2 (E.col 0)‖ < 0 ∧ ‖clusterSubmatrix E ℐ‖ = 1 ∧
      0 < ∑ j ∈ Finset.univ \ ℐ,
        ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ j - 0| - 0 - ‖clusterSubmatrix E ℐ‖) ∧
      ∃ σ : ℐ ↪ Fin (Fintype.card (Fin 3 ⊕ Fin 1)), ∀ i : ℐ,
        |(isHermitian_rayleighRitz_fromBlocks θ E hA₂).eigenvalues₀ (σ i) - θ i.1| ≤ 4 / 35 := by
  let θ : Fin 3 → ℝ := fun j ↦ if j = 2 then 5 else 0
  let E : Matrix (Fin 1) (Fin 3) 𝕜 := Matrix.of fun _ j ↦ if j = 1 then 0 else 1
  let ℐ : Finset (Fin 3) := {0, 1}
  let A₂ : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ ((10 : ℝ) : 𝕜)
  have hA₂ : A₂.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A₂]
  have hcol0 : ‖WithLp.toLp 2 (E.col 0)‖ = 1 := by rw [norm_col_fin_one]; simp [E]
  have hcol2 : ‖WithLp.toLp 2 (E.col 2)‖ = 1 := by rw [norm_col_fin_one]; simp [E]
  have hnormE : ‖clusterSubmatrix E ℐ‖ = 1 :=
    norm_clusterSubmatrix_fin_one_unit E ℐ ⟨0, by simp [ℐ]⟩ (by simp [E]) fun b hb ↦ by
      rcases b with ⟨b, hb_mem⟩; fin_cases b
      · exact absurd rfl hb
      · simp [E]
      · simp [ℐ] at hb_mem
  have hsdiff : Finset.univ \ ℐ = ({2} : Finset (Fin 3)) := by ext j; fin_cases j <;> simp [ℐ]
  have hsum_val : (∑ j ∈ Finset.univ \ ℐ,
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ j - 0| - 0 - ‖clusterSubmatrix E ℐ‖)) = 1 / 4 := by
    rw [hsdiff, Finset.sum_singleton, hcol2, hnormE]; norm_num [θ]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 1 ↦ |(0 : ℝ) - hA₂.eigenvalues l|)
      = 10 := by simp [Finset.univ_unique, eigenvalues_fin_one_const (c := 10) rfl hA₂]
  obtain ⟨σ, hσ⟩ := exists_embedding_abs_eigenvalues₀_sub_le_of_cluster_inf'
    θ E ℐ hA₂ (μ₀ := 0) (Δ := 0) (fun i hi ↦ by fin_cases i <;> simp [ℐ, θ] at hi ⊢)
    (fun j hj ↦ by
      have hj2 : j = 2 := by fin_cases j <;> simp [ℐ] at hj ⊢
      rw [hj2, hnormE]; norm_num [θ])
    (by rw [hinf, hsum_val, hnormE]; norm_num)
  refine ⟨θ, E, ℐ, A₂, hA₂, rfl, by rw [hcol0]; norm_num [θ], hnormE, by rw [hsum_val]; positivity,
    σ, fun i ↦ ?_⟩
  have hbound := (hσ i).1; rw [hinf, hsum_val, hnormE] at hbound; linarith
end ClusterWitnesses

end Papers.arxiv_2506_01207

end

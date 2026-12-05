module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2507_12729.SymmetryAdapted
public import Papers.arxiv_2507_12729.TensorProduct

import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Group Equivariance of the $\star_M$-Product and the Equivariant Tube Subspace

Formalization of group equivariance for the $\star_M$-product under standard Lean axioms: the
mode-3 group action on order-3 tensors, commutation characterizations of tubal and full-tensor
$\rho$-equivariance, cyclic equivariance of the discrete Fourier $t$-product, necessary and
sufficient diagonalizability conditions for full equivariance, nonabelian non-equivariance for
faithful representations, the equivariant tube subspace $W_\rho$ associated to a symmetry-adapted
decomposition, and the complete $S_3$ permutation representation example.

## Main declarations

* **Mode-3 Group Action & Equivariance**: `repMode3Action`, `IsRepEquivariant`,
  `isRepEquivariant_starMProd_of_tube`, `isRepEquivariant_tubeStarM_iff_commute`.
* **Cyclic $t$-Product Equivariance**: `cyclicDownshiftRep`,
  `isRepEquivariant_dftMatrix_tubeStarM`, `isRepEquivariant_dftMatrix_starMProd`.
* **Full Equivariance & Nonabelian Obstruction**: `isRepEquivariant_tubeStarM_iff_diagonal_commute`,
  `forall_isRepEquivariant_tubeStarM_iff_isDiag`, `isRepEquivariant_starMProd_of_diag`,
  `exists_not_isRepEquivariant_tubeStarM_of_nonabelian`.
* **Equivariant Tube Subspace $W_\rho$**: `equivariantTubeSubspace`,
  `mem_equivariantTubeSubspace_iff`, `mem_equivariantTubeSubspace_iff_exists_bdiag`,
  `isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace`,
  `isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace_isAlgClosed`,
  `isRepEquivariant_tubeStarM_iff_exists_mulVec`,
  `exists_tubalRep_mem_equivariantTubeSubspace_of_commute_of_pairwise`.
* **Symmetric Group $S_3$ Example**: `symGroupPermRep`, `sym3M`, `sym3MInv`, `sym3ChangeMatrix`,
  `sym3Dim`, `sym3V1`, `sym3V2`, `isSymmetryAdaptedMatrix_sym3ChangeMatrix`,
  `isIrreducible_sym3V1`, `isIrreducible_sym3V2`, `sym3EquivariantSubspace_eq_span`,
  `sym3ZMatrix`, `tubeStarM_sym3_a1`, `tubeStarM_sym3_a2`, `isRepEquivariant_sym3_iff`,
  `isRepEquivariant_sym3_a1`, `isRepEquivariant_sym3_a2`.

## Source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section
  `\label{sec:MProdEquivariance}`):
  * Mode-3 action and equivariance: `repMode3Action`, `IsRepEquivariant`,
    `isRepEquivariant_starMProd_of_tube`, `isRepEquivariant_tubeStarM_iff_commute`.
  * Cyclic equivariance of the $t$-product (`\label{ex:t_prod_equivariant}`):
    `cyclicDownshiftRep`, `isRepEquivariant_dftMatrix_tubeStarM`,
    `isRepEquivariant_dftMatrix_starMProd`.
  * Full $\star_M$-equivariance (`\label{thm:Equivariance}`):
    `forall_isRepEquivariant_tubeStarM_iff_isDiag`, `isRepEquivariant_starMProd_of_diag`.
  * Nonabelian non-equivariance (`\label{cor:Nonabelian_Nonequivariant}`):
    `exists_not_isRepEquivariant_tubeStarM_of_nonabelian`.
  * Equivariant tube subspace (`\label{thm:EquivariantSubspace}`,
    `\label{eq:EquivariantSubspace}`): `equivariantTubeSubspace`,
    `mem_equivariantTubeSubspace_iff_exists_bdiag`,
    `isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace`,
    `isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace_isAlgClosed`,
    `isRepEquivariant_tubeStarM_iff_exists_mulVec`,
    `exists_tubalRep_mem_equivariantTubeSubspace_of_commute_of_pairwise`.
  * Symmetric group $S_3$ (`\label{ex:symmetric_group}`, `\label{eq:Ta1}`, `\label{eq:Ta2}`):
    `symGroupPermRep`, `sym3ChangeMatrix`, `isSymmetryAdaptedMatrix_sym3ChangeMatrix`,
    `isIrreducible_sym3V1`, `isIrreducible_sym3V2`, `sym3EquivariantSubspace_eq_span`,
    `tubeStarM_sym3_a1`, `tubeStarM_sym3_a2`, `isRepEquivariant_sym3_iff`.
-/

public section

namespace Papers.arxiv_2507_12729

open scoped Matrix

/-! ### 1. Mode-3 Group Action and $\star_M$-Equivariance -/

section MProdEquivariance

/-- The left action $g \cdot \mathcal{A} = \mathcal{A} \times_3 \rho(g)$ of a group $G$ on
order-3 tensors $\mathbb{k}^{n_1 \times n_2 \times n_3}$ induced by a matrix representation
$\rho : G \to \mathrm{GL}_{n_3}(\mathbb{k})$. -/
def repMode3Action {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜 :=
  mode3Prod A (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜)

theorem repMode3Action_def {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    repMode3Action ρ g A = mode3Prod A (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) := (rfl)

@[simp, grind =]
theorem repMode3Action_apply {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    repMode3Action ρ g A i j k = ((ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ fun s ↦ A i j s) k := by
  simp [repMode3Action_def]

@[simp]
theorem repMode3Action_one {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : repMode3Action ρ 1 A = A := by
  simp [repMode3Action_def]

/-- Multiplicativity of the mode-3 group action on order-3 tensors. -/
theorem repMode3Action_mul {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g h : G)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    repMode3Action ρ (g * h) A = repMode3Action ρ g (repMode3Action ρ h A) := by
  simp [repMode3Action_def, mode3Prod_mode3Prod]

@[simp]
theorem repMode3Action_tubeOf {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (i : Fin n₁) (j : Fin n₂) :
    tubeOf (repMode3Action ρ g A) i j = repMode3Action ρ g (tubeOf A i j) := by
  ext a b k
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [repMode3Action_apply]

@[simp]
theorem repMode3Action_tube {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G) (x : Fin n₃ → 𝕜) :
    repMode3Action ρ g (tube x) = tube ((ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ x) := by
  rw [repMode3Action_def, mode3Prod_tube]

@[simp]
theorem vec_repMode3Action {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (g : G)
    (x : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    vec (repMode3Action ρ g x) = (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec x := by
  rw [repMode3Action_def, vec_mode3Prod]

/-- A map $f$ on order-3 tensors is *$\rho$-equivariant* if it commutes with the mode-3 group
action: $f(g \cdot \mathcal{B}) = g \cdot f(\mathcal{B})$ for all $g \in G$ and all $\mathcal{B}$.
-/
def IsRepEquivariant {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ p₁ p₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (f : (Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) → Fin p₁ → Fin p₂ → Fin n₃ → 𝕜) : Prop :=
  ∀ (g : G) (B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜),
    f (repMode3Action ρ g B) = repMode3Action ρ g (f B)

theorem isRepEquivariant_def {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ p₁ p₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (f : (Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) → Fin p₁ → Fin p₂ → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ f = (∀ (g : G) (B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜),
      f (repMode3Action ρ g B) = repMode3Action ρ g (f B)) := (rfl)

@[simp, grind =]
theorem isRepEquivariant_iff {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n₁ n₂ p₁ p₂ n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (f : (Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) → Fin p₁ → Fin p₂ → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ f ↔ ∀ (g : G) (B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜),
      f (repMode3Action ρ g B) = repMode3Action ρ g (f B) := Iff.rfl

/-- Tensor lift: if tubal multiplication by every tube of $\mathcal{A}$ is $\rho$-equivariant,
then left $\star_M$-multiplication by $\mathcal{A}$ is $\rho$-equivariant on tensors of arbitrary
size. -/
theorem isRepEquivariant_starMProd_of_tube {𝕜 G : Type*} [CommRing 𝕜] [Monoid G]
    {n₁ m n₂ n₃ : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin m → Fin n₃ → 𝕜)
    (h : ∀ i l, IsRepEquivariant ρ (tubeStarM M (tubeOf A i l))) :
    IsRepEquivariant ρ (starMProd M A : (Fin m → Fin n₂ → Fin n₃ → 𝕜) → _) := by
  intro g B; ext i j k
  simp only [starMProd_apply_tube]
  have hrow (l : Fin m) : tubeStarM M (tubeOf A i l) (tubeOf (repMode3Action ρ g B) l j) =
      repMode3Action ρ g (tubeStarM M (tubeOf A i l) (tubeOf B l j)) := by
    rw [repMode3Action_tubeOf, h i l g (tubeOf B l j)]
  simp_rw [hrow, repMode3Action_apply, ← Finset.sum_apply, ← Matrix.mulVec_sum]
  rfl

/-- Tubal multiplication $T_{\mathbf{a}}$ is $\rho$-equivariant iff
$\mathrm{tubalRep}_M(\mathbf{a})$ commutes with $\rho(g)$ for every $g \in G$. -/
theorem isRepEquivariant_tubeStarM_iff_commute {𝕜 G : Type*} [CommRing 𝕜] [Monoid G]
    {n₃ : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ (tubeStarM M a) ↔
      ∀ g : G, tubalRep M a * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) =
        (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * tubalRep M a := by
  constructor
  · intro h g; ext i j
    simpa [tubeStarM_eq_tube_tubalRep_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Pi.single_apply] using congrArg (fun t ↦ vec t i) (h g (tube (Pi.single j 1)))
  · intro h g b
    simp only [tubeStarM_eq_tube_tubalRep_mulVec, vec_repMode3Action, repMode3Action_tube]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h g]

/-! ### 2. Cyclic Equivariance of the $t$-Product -/

private def downshiftUnit (n₃ : ℕ) [NeZero n₃] : Matrix.GeneralLinearGroup (Fin n₃) ℂ :=
  ⟨downshiftMatrix ℂ n₃, downshiftMatrix ℂ n₃ ^ (n₃ - 1),
    by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n₃), downshiftMatrix_pow_self],
    by rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n₃), downshiftMatrix_pow_self]⟩

private lemma downshiftUnit_pow_self (n₃ : ℕ) [NeZero n₃] : downshiftUnit n₃ ^ n₃ = 1 := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  change (downshiftMatrix ℂ n₃ ^ n₃) i j = (1 : Matrix (Fin n₃) (Fin n₃) ℂ) i j
  rw [downshiftMatrix_pow_self ℂ n₃]

/-- Representation of the cyclic group $C_{n_3} \cong \mathrm{Multiplicative}(\mathbb{Z}/n_3)$
sending the generator to the circulant downshift matrix $Z \in \mathrm{GL}_{n_3}(\mathbb{C})$. -/
def cyclicDownshiftRep (n₃ : ℕ) [NeZero n₃] :
    Multiplicative (ZMod n₃) →* Matrix.GeneralLinearGroup (Fin n₃) ℂ where
  toFun g := downshiftUnit n₃ ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul, ZMod.val_add]
    rw [← pow_eq_pow_mod _ (downshiftUnit_pow_self n₃), pow_add]

@[simp, grind =]
theorem cyclicDownshiftRep_coe (n₃ : ℕ) [NeZero n₃] (g : Multiplicative (ZMod n₃)) :
    (cyclicDownshiftRep n₃ g : Matrix (Fin n₃) (Fin n₃) ℂ) =
      downshiftMatrix ℂ n₃ ^ (Multiplicative.toAdd g).val := by
  change ((downshiftUnit n₃ ^ (Multiplicative.toAdd g).val :
    Matrix.GeneralLinearGroup (Fin n₃) ℂ) : Matrix (Fin n₃) (Fin n₃) ℂ) = _
  simp [downshiftUnit]

/-- **Cyclic equivariance of the $t$-product**: for every tube
$\mathbf{a} \in \mathbb{C}^{1 \times 1 \times n_3}$, tubal $t$-product multiplication is
equivariant under `cyclicDownshiftRep n₃`. -/
theorem isRepEquivariant_dftMatrix_tubeStarM (n₃ : ℕ) [NeZero n₃]
    (a : Fin 1 → Fin 1 → Fin n₃ → ℂ) :
    IsRepEquivariant (cyclicDownshiftRep n₃) (tubeStarM (dftMatrix n₃) a) := by
  rw [isRepEquivariant_tubeStarM_iff_commute]; intro g
  rw [tubalRep_dftMatrix, circulant_eq_sum_downshiftMatrix, cyclicDownshiftRep_coe,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul,
    (Commute.pow_pow (Commute.refl (downshiftMatrix ℂ n₃)) _ _).eq]

/-- Tensor-product cyclic equivariance of the $t$-product across arbitrary lateral dimensions. -/
theorem isRepEquivariant_dftMatrix_starMProd (n₁ m n₂ n₃ : ℕ) [NeZero n₃]
    (A : Fin n₁ → Fin m → Fin n₃ → ℂ) :
    IsRepEquivariant (cyclicDownshiftRep n₃)
      (starMProd (dftMatrix n₃) A : (Fin m → Fin n₂ → Fin n₃ → ℂ) → _) :=
  isRepEquivariant_starMProd_of_tube (dftMatrix n₃) A fun i l ↦
    isRepEquivariant_dftMatrix_tubeStarM n₃ (tubeOf A i l)

/-! ### 3. Full Equivariance and Nonabelian Obstruction -/

/-- Conjugating the commutation condition by $M$: $T_{\mathbf{a}}$ is $\rho$-equivariant iff
$\mathrm{diag}(M\,\mathrm{vec}(\mathbf{a}))$ commutes with $M\rho(g)M^{-1}$ for all $g \in G$. -/
theorem isRepEquivariant_tubeStarM_iff_diagonal_commute {𝕜 G : Type*} [CommRing 𝕜] [Monoid G]
    {n₃ : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ (tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a) ↔
      ∀ g : G,
        Matrix.diagonal ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a) *
            ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
              (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹) =
          ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
              (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹) *
            Matrix.diagonal ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a) := by
  let Mmat : Matrix (Fin n₃) (Fin n₃) 𝕜 := M
  rw [isRepEquivariant_tubeStarM_iff_commute]
  refine forall_congr' fun g ↦ ?_
  rw [← gl_conj_eq_iff M, ← gl_conj_mul M, ← gl_conj_mul M, tubalRep_def]
  have hun : Mmat * (Mmat⁻¹ * Matrix.diagonal (Mmat *ᵥ vec a) * Mmat) * Mmat⁻¹ =
      Matrix.diagonal (Mmat *ᵥ vec a) := by
    calc Mmat * (Mmat⁻¹ * Matrix.diagonal (Mmat *ᵥ vec a) * Mmat) * Mmat⁻¹
        = (Mmat * Mmat⁻¹) * Matrix.diagonal (Mmat *ᵥ vec a) * (Mmat * Mmat⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (Mmat *ᵥ vec a) := by
          rw [gl_mul_inv M, Matrix.one_mul, Matrix.mul_one]
  rw [hun]

/-- **Characterization of full $\star_M$-equivariance**: $T_{\mathbf{a}}$ is $\rho$-equivariant
for every tube $\mathbf{a}$ iff $M\rho(g)M^{-1}$ is diagonal for every $g \in G$. -/
theorem forall_isRepEquivariant_tubeStarM_iff_isDiag {𝕜 G : Type*} [CommRing 𝕜] [Monoid G]
    {n₃ : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    (∀ a : Fin 1 → Fin 1 → Fin n₃ → 𝕜,
        IsRepEquivariant ρ (tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a)) ↔
      ∀ g : G, ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
        (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹).IsDiag := by
  constructor
  · intro h g ℓ j hne
    let a := tube ((M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ *ᵥ Pi.single ℓ (1 : 𝕜))
    have hcom := (isRepEquivariant_tubeStarM_iff_diagonal_commute ρ M a).mp (h a) g
    have hvec : (M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a = Pi.single ℓ (1 : 𝕜) := by
      rw [show vec a = (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ *ᵥ Pi.single ℓ (1 : 𝕜) from vec_tube _]
      rw [Matrix.mulVec_mulVec, gl_mul_inv M, Matrix.one_mulVec]
    rw [hvec] at hcom
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.single_apply, hne.symm] using
      congrFun (congrFun hcom ℓ) j
  · intro hdiag a
    rw [isRepEquivariant_tubeStarM_iff_diagonal_commute]
    intro g; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hdiag g hij]

/-- Tensor-product equivariance lift: if $M\rho(g)M^{-1}$ is diagonal for every $g \in G$, then
left $\star_M$-multiplication on tensors of arbitrary size is $\rho$-equivariant. -/
theorem isRepEquivariant_starMProd_of_diag {𝕜 G : Type*} [CommRing 𝕜] [Monoid G]
    {n₁ m n₂ n₃ : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (hdiag : ∀ g : G, ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹).IsDiag)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ (starMProd (M : Matrix (Fin n₃) (Fin n₃) 𝕜) A :
      (Fin m → Fin n₂ → Fin n₃ → 𝕜) → _) :=
  isRepEquivariant_starMProd_of_tube (M : Matrix (Fin n₃) (Fin n₃) 𝕜) A fun i l ↦
    (forall_isRepEquivariant_tubeStarM_iff_isDiag ρ M).mpr hdiag (tubeOf A i l)

private lemma isDiag_comm {𝕜 n : Type*} [CommRing 𝕜] [Fintype n]
    {C D : Matrix n n 𝕜} (hC : C.IsDiag) (hD : D.IsDiag) : C * D = D * C := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    by_cases hij : i = j
    · subst hij; exact mul_comm _ _
    · rw [hC hij, hD hij, mul_zero, mul_zero]
  · rw [hC hik, hD hik, zero_mul, zero_mul]

/-- **Nonabelian non-equivariance**: for any nonabelian group $G$, faithful representation
$\rho : G \to \mathrm{GL}_{n_3}(\mathbb{k})$, and any invertible
$M \in \mathrm{GL}_{n_3}(\mathbb{k})$, there exists a tube $\mathbf{a}$ for which $T_{\mathbf{a}}$
is not $\rho$-equivariant. -/
theorem exists_not_isRepEquivariant_tubeStarM_of_nonabelian {𝕜 G : Type*} [CommRing 𝕜]
    [Group G] {n₃ : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hnonab : ∃ g h : G, g * h ≠ h * g) (hfaith : Function.Injective ρ)
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    ∃ a : Fin 1 → Fin 1 → Fin n₃ → 𝕜,
      ¬ IsRepEquivariant ρ (tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a) := by
  by_contra h_all
  push Not at h_all
  have hdiag := (forall_isRepEquivariant_tubeStarM_iff_isDiag ρ M).mp h_all
  obtain ⟨g, h, hgh⟩ := hnonab
  have hCD := isDiag_comm (hdiag g) (hdiag h)
  rw [gl_conj_mul M, gl_conj_mul M, gl_conj_eq_iff M, ← Matrix.GeneralLinearGroup.coe_mul,
    ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, ← map_mul] at hCD
  exact hgh (hfaith (Units.ext hCD))

/-! ### 4. Equivariant Tube Subspace -/

/-- The equivariant tube subspace $W_\rho \subseteq \mathbb{k}^{1 \times 1 \times n_3}$
consisting of tubes $\mathbf{x}$ satisfying $M\,\mathrm{vec}(\mathbf{x}) = V c$ for some
$c \in \mathbb{k}^m$ (equivalently $\mathrm{diag}(M\,\mathrm{vec}(\mathbf{x})) =
\mathrm{bdiag}(c_1 I_{d_1}, \dots, c_m I_{d_m})$). -/
noncomputable def equivariantTubeSubspace (𝕜 : Type*) [CommRing 𝕜] {m n₃ : ℕ}
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    Submodule 𝕜 (Fin 1 → Fin 1 → Fin n₃ → 𝕜) :=
  (LinearMap.range (Matrix.mulVecLin (auxBlockOnesMatrix 𝕜 d hd))).comap
    (Matrix.mulVecLin (M : Matrix (Fin n₃) (Fin n₃) 𝕜) ∘ₗ
      (tubeLinearEquiv 𝕜 n₃).symm.toLinearMap)

@[simp, grind =]
theorem mem_equivariantTubeSubspace_iff {𝕜 : Type*} [CommRing 𝕜] {m n₃ : ℕ}
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {a : Fin 1 → Fin 1 → Fin n₃ → 𝕜} :
    a ∈ equivariantTubeSubspace 𝕜 d hd M ↔
      ∃ c : Fin m → 𝕜,
        (M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a = auxBlockOnesMatrix 𝕜 d hd *ᵥ c := by
  simp [equivariantTubeSubspace, eq_comm]

/-- Block-scalar characterization of the equivariant tube subspace: $\mathbf{a} \in W_\rho$ iff
$\mathrm{diag}(M\,\mathrm{vec}(\mathbf{a}))$ equals
$\mathrm{bdiag}(c_1 I_{d_1}, \dots, c_m I_{d_m})$ up to `blockEquiv`. -/
theorem mem_equivariantTubeSubspace_iff_exists_bdiag {𝕜 : Type*} [CommRing 𝕜] {m n₃ : ℕ}
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {a : Fin 1 → Fin 1 → Fin n₃ → 𝕜} :
    a ∈ equivariantTubeSubspace 𝕜 d hd M ↔
      ∃ c : Fin m → 𝕜,
        (Matrix.diagonal ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a)).submatrix
            (blockEquiv d hd) (blockEquiv d hd) =
          Matrix.blockDiagonal' fun j : Fin m ↦ c j • (1 : Matrix (Fin (d j)) (Fin (d j)) 𝕜) := by
  rw [mem_equivariantTubeSubspace_iff]
  refine exists_congr fun c ↦ ⟨fun h ↦ h ▸ diagonal_auxBlockOnesMatrix_mulVec_submatrix d hd c,
    fun h ↦ ?_⟩
  ext k; rw [auxBlockOnesMatrix_mulVec]
  rcases hpk : (blockEquiv d hd).symm k with ⟨j, r⟩
  have hk : blockEquiv d hd ⟨j, r⟩ = k := by
    rw [← hpk, Equiv.apply_symm_apply]
  have hkk := congrFun (congrFun h ⟨j, r⟩) ⟨j, r⟩
  simpa [hk, Matrix.blockDiagonal'_apply_eq] using hkk

private lemma adaptedBlockRep_commute_iff_smul_one {𝕜 G : Type*} [Field 𝕜] [Monoid G]
    {m n₃ : ℕ} {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {d : Fin m → ℕ}
    {hd : ∑ j : Fin m, d j = n₃} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hM : IsSymmetryAdaptedMatrix M d hd ρ) (j : Fin m)
    (B : Matrix (Fin (d j)) (Fin (d j)) 𝕜) :
    (∀ g : G, B * adaptedBlockMatrix M d hd ρ g j = adaptedBlockMatrix M d hd ρ g j * B) ↔
      ∃ c : 𝕜, B = c • (1 : Matrix (Fin (d j)) (Fin (d j)) 𝕜) := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨c, hc⟩ g ↦ by simp [hc]⟩
  let T : (adaptedBlockRep M d hd ρ hM.blockDiag j).endSubalgebra :=
    ⟨Matrix.mulVecLin B, Representation.mem_endSubalgebra_iff.mpr fun g ↦
      LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, adaptedBlockRep_apply, adaptedBlockRep_apply,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm g]⟩
  obtain ⟨c, hc⟩ := (hM.blockReal j).exists_smul_eq T
  refine ⟨c, Matrix.ext fun r s ↦ ?_⟩
  have hcs := congrFun (hc (Pi.single s 1)) r
  have hT : T.1 (Pi.single s 1) r = B r s := by simp [T]
  by_cases hrs : r = s
  · subst hrs; simpa [hT] using hcs
  · simpa [hT, Pi.single_eq_of_ne hrs, Matrix.one_apply_ne hrs] using hcs

/-- **Equivariant tube subspace theorem**: for any symmetry-adapted change-of-basis matrix
$M \in \mathrm{GL}_{n_3}(\mathbb{k})$ (including both $\mathbb{C}$ and totally real
representations over $\mathbb{R}$), $T_{\mathbf{a}}$ is $\rho$-equivariant iff
$\mathbf{a} \in W_\rho$. -/
theorem isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace {𝕜 G : Type*} [Field 𝕜]
    [Monoid G] {m n₃ : ℕ} {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hM : IsSymmetryAdaptedMatrix M d hd ρ) (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ (tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a) ↔
      a ∈ equivariantTubeSubspace 𝕜 d hd M := by
  let e := blockEquiv d hd
  let Rhat (g : G) : Matrix (Fin n₃) (Fin n₃) 𝕜 :=
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹
  let Dmat : Matrix (Fin n₃) (Fin n₃) 𝕜 :=
    Matrix.diagonal ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a)
  let Dblk (j : Fin m) : Matrix (Fin (d j)) (Fin (d j)) 𝕜 :=
    Matrix.diagonal fun r : Fin (d j) ↦ ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a) (e ⟨j, r⟩)
  have hD_sub : Dmat.submatrix e e = Matrix.blockDiagonal' Dblk := by
    rw [eq_submatrix_blockDiagonal'_of_isBlockDiagBy (isBlockDiagBy_diagonal d hd _)]
    congr 1; funext j; ext r₁ r₂
    dsimp only [e, Dmat, Dblk]
    simp [Matrix.diagonal_apply]
  have hR_sub (g : G) :
      (Rhat g).submatrix e e = Matrix.blockDiagonal' (adaptedBlockMatrix M d hd ρ g) := by
    rw [eq_submatrix_blockDiagonal'_of_isBlockDiagBy (hM.blockDiag g)]
    simp_rw [← adaptedBlockMatrix_def]
  rw [isRepEquivariant_tubeStarM_iff_diagonal_commute,
    mem_equivariantTubeSubspace_iff_exists_bdiag]
  have hstep1 :
      (∀ g : G, Dmat * Rhat g = Rhat g * Dmat) ↔
        ∀ (j : Fin m) (g : G),
          Dblk j * adaptedBlockMatrix M d hd ρ g j =
            adaptedBlockMatrix M d hd ρ g j * Dblk j := by
    calc (∀ g : G, Dmat * Rhat g = Rhat g * Dmat)
        ↔ ∀ g : G, (Dmat * Rhat g).submatrix e e = (Rhat g * Dmat).submatrix e e :=
          forall_congr' fun g ↦ ⟨fun h ↦ congrArg (fun X : Matrix _ _ _ ↦ X.submatrix e e) h,
            fun h ↦ submatrix_equiv_injective e e h⟩
      _ ↔ ∀ g : G,
            Matrix.blockDiagonal' (fun j ↦ Dblk j * adaptedBlockMatrix M d hd ρ g j) =
              Matrix.blockDiagonal' (fun j ↦ adaptedBlockMatrix M d hd ρ g j * Dblk j) :=
          forall_congr' fun g ↦ by
            rw [← Matrix.submatrix_mul_equiv Dmat (Rhat g) e e e,
              ← Matrix.submatrix_mul_equiv (Rhat g) Dmat e e e,
              hD_sub, hR_sub g, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
      _ ↔ ∀ g : G, ∀ j : Fin m,
            Dblk j * adaptedBlockMatrix M d hd ρ g j =
              adaptedBlockMatrix M d hd ρ g j * Dblk j :=
          forall_congr' fun g ↦ ⟨fun h j ↦ congrFun (Matrix.blockDiagonal'_injective h) j,
            fun h ↦ congrArg Matrix.blockDiagonal' (funext h)⟩
      _ ↔ ∀ (j : Fin m) (g : G), Dblk j * adaptedBlockMatrix M d hd ρ g j =
            adaptedBlockMatrix M d hd ρ g j * Dblk j := forall_comm
  rw [hstep1]
  simp_rw [adaptedBlockRep_commute_iff_smul_one hM, Classical.skolem]
  exact exists_congr fun c ↦
    ⟨fun hc ↦ hD_sub ▸ congrArg Matrix.blockDiagonal' (funext hc),
      fun hc j ↦ congrFun (Matrix.blockDiagonal'_injective (hD_sub ▸ hc)) j⟩

/-- Algebraically closed (`[IsAlgClosed 𝕜]`) specialization of the equivariant tube subspace
theorem. -/
theorem isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace_isAlgClosed {𝕜 G : Type*}
    [Field 𝕜] [IsAlgClosed 𝕜] [Monoid G] {m n₃ : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hblock : ∀ g : G, IsBlockDiagBy d hd ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹))
    (hirred : ∀ j : Fin m, (adaptedBlockRep M d hd ρ hblock j).IsIrreducible)
    (a : Fin 1 → Fin 1 → Fin n₃ → 𝕜) :
    IsRepEquivariant ρ (tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a) ↔
      a ∈ equivariantTubeSubspace 𝕜 d hd M :=
  isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace
    (IsSymmetryAdaptedMatrix.of_isAlgClosed hblock hirred) a

/-- Linear-system characterization of the equivariant tube subspace: for $x \in \mathbb{k}^{n_3}$,
$T_{\mathrm{tube}(x)}$ is $\rho$-equivariant iff $M x = V c$ for some $c \in \mathbb{k}^m$. -/
theorem isRepEquivariant_tubeStarM_iff_exists_mulVec {𝕜 G : Type*} [Field 𝕜] [Monoid G]
    {m n₃ : ℕ} {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {d : Fin m → ℕ}
    {hd : ∑ j : Fin m, d j = n₃} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hM : IsSymmetryAdaptedMatrix M d hd ρ) (x : Fin n₃ → 𝕜) :
    IsRepEquivariant ρ (tubeStarM (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (tube x)) ↔
      ∃ c : Fin m → 𝕜,
        (M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ x = auxBlockOnesMatrix 𝕜 d hd *ᵥ c := by
  rw [isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace hM,
    mem_equivariantTubeSubspace_iff, vec_tube]

/-- When all irreducible blocks in a symmetry-adapted decomposition are pairwise non-isomorphic
(multiplicity at most one), every matrix $A$ commuting with $\rho(g)$ for all $g \in G$ equals
$\mathrm{tubalRep}_M(\mathbf{a})$ for some $\mathbf{a} \in W_\rho$. -/
theorem exists_tubalRep_mem_equivariantTubeSubspace_of_commute_of_pairwise {𝕜 G : Type*} [Field 𝕜]
    [Monoid G] {m n₃ : ℕ} {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hM : IsSymmetryAdaptedMatrix M d hd ρ)
    (hpair : Pairwise fun j₁ j₂ : Fin m ↦
      IsEmpty ((adaptedBlockRep M d hd ρ hM.blockDiag j₁).Equiv
        (adaptedBlockRep M d hd ρ hM.blockDiag j₂)))
    {A : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hA : ∀ g : G, A * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) =
      (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * A) :
    ∃ a ∈ equivariantTubeSubspace 𝕜 d hd M,
      tubalRep (M : Matrix (Fin n₃) (Fin n₃) 𝕜) a = A := by
  let e := blockEquiv d hd
  let Mmat := (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
  let Ahat : Matrix (Fin n₃) (Fin n₃) 𝕜 := Mmat * A * Mmat⁻¹
  let Rhat (g : G) : Matrix (Fin n₃) (Fin n₃) 𝕜 :=
    Mmat * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * Mmat⁻¹
  have hcomm_hat (g : G) : Ahat * Rhat g = Rhat g * Ahat := by
    rw [gl_conj_mul M, gl_conj_mul M, hA g]
  let Bblk (j₁ j₂ : Fin m) : Matrix (Fin (d j₁)) (Fin (d j₂)) 𝕜 :=
    Ahat.submatrix (fun r ↦ e ⟨j₁, r⟩) (fun r ↦ e ⟨j₂, r⟩)
  have hB_comm (j₁ j₂ : Fin m) (g : G) :
      Bblk j₁ j₂ * adaptedBlockMatrix M d hd ρ g j₂ =
        adaptedBlockMatrix M d hd ρ g j₁ * Bblk j₁ j₂ := by
    ext r₁ r₂
    have hent := congrFun (congrFun (hcomm_hat g) (e ⟨j₁, r₁⟩)) (e ⟨j₂, r₂⟩)
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, ← e.sum_comp] at hent
    simp only [Fintype.sum_sigma] at hent
    have hL : (∑ j : Fin m, ∑ r : Fin (d j), Ahat (e ⟨j₁, r₁⟩) (e ⟨j, r⟩) *
        Rhat g (e ⟨j, r⟩) (e ⟨j₂, r₂⟩)) =
        (Bblk j₁ j₂ * adaptedBlockMatrix M d hd ρ g j₂) r₁ r₂ := by
      rw [Finset.sum_eq_single j₂]
      · simp [Bblk, adaptedBlockMatrix_def, Matrix.mul_apply]; rfl
      · intro j _ hj; exact Finset.sum_eq_zero fun r _ ↦ by
          rw [show Rhat g (e ⟨j, r⟩) (e ⟨j₂, r₂⟩) = 0 from
            (isBlockDiagBy_iff _ _ _).mp (hM.blockDiag g) j j₂ hj r r₂, mul_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₂))
    have hR : (∑ j : Fin m, ∑ r : Fin (d j), Rhat g (e ⟨j₁, r₁⟩) (e ⟨j, r⟩) *
        Ahat (e ⟨j, r⟩) (e ⟨j₂, r₂⟩)) =
        (adaptedBlockMatrix M d hd ρ g j₁ * Bblk j₁ j₂) r₁ r₂ := by
      rw [Finset.sum_eq_single j₁]
      · simp [Bblk, adaptedBlockMatrix_def, Matrix.mul_apply]; rfl
      · intro j _ hj; exact Finset.sum_eq_zero fun r _ ↦ by
          rw [show Rhat g (e ⟨j₁, r₁⟩) (e ⟨j, r⟩) = 0 from
            (isBlockDiagBy_iff _ _ _).mp (hM.blockDiag g) j₁ j hj.symm r₁ r, zero_mul]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₁))
    exact (hL.symm.trans hent).trans hR
  have hB_zero {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) : Bblk j₁ j₂ = 0 := by
    let T : (adaptedBlockRep M d hd ρ hM.blockDiag j₂).IntertwiningMap
        (adaptedBlockRep M d hd ρ hM.blockDiag j₁) :=
      { toLinearMap := Matrix.mulVecLin (Bblk j₁ j₂)
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
            Matrix.mulVecLin_apply, adaptedBlockRep_apply, adaptedBlockRep_apply,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB_comm j₁ j₂ g] }
    have : (adaptedBlockRep M d hd ρ hM.blockDiag j₂).IsIrreducible := hM.blockIrred j₂
    have : (adaptedBlockRep M d hd ρ hM.blockDiag j₁).IsIrreducible := hM.blockIrred j₁
    have h0 := schur_intertwining_eq_zero_of_nonIso (hpair hj.symm) T
    ext r s
    simpa [T] using congrFun (congrArg (fun f ↦ f (Pi.single s 1)) h0) r
  have hB_scalar (j : Fin m) : ∃ c : 𝕜, Bblk j j = c • 1 :=
    (adaptedBlockRep_commute_iff_smul_one hM j (Bblk j j)).mp (hB_comm j j)
  choose c hc using hB_scalar
  have hAhat_eq : Ahat = Matrix.diagonal (auxBlockOnesMatrix 𝕜 d hd *ᵥ c) := by
    apply submatrix_equiv_injective e e
    dsimp only [e]; rw [diagonal_auxBlockOnesMatrix_mulVec_submatrix]
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    by_cases hj : j₁ = j₂
    · subst hj; simpa [Matrix.blockDiagonal'_apply_eq, Bblk] using
        congrFun (congrFun (hc j₁) r₁) r₂
    · simpa [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Bblk] using
        congrFun (congrFun (hB_zero hj) r₁) r₂
  let a := tube (Mmat⁻¹ *ᵥ (auxBlockOnesMatrix 𝕜 d hd *ᵥ c))
  have hvec : Mmat *ᵥ vec a = auxBlockOnesMatrix 𝕜 d hd *ᵥ c := by
    rw [show vec a = Mmat⁻¹ *ᵥ (auxBlockOnesMatrix 𝕜 d hd *ᵥ c) from vec_tube _]
    rw [Matrix.mulVec_mulVec, gl_mul_inv M, Matrix.one_mulVec]
  refine ⟨a, mem_equivariantTubeSubspace_iff.mpr ⟨c, hvec⟩, ?_⟩
  rw [tubalRep_def]; change Mmat⁻¹ * Matrix.diagonal (Mmat *ᵥ vec a) * Mmat = A
  rw [hvec, ← hAhat_eq]
  change Mmat⁻¹ * (Mmat * A * Mmat⁻¹) * Mmat = A
  calc Mmat⁻¹ * (Mmat * A * Mmat⁻¹) * Mmat
      = (Mmat⁻¹ * Mmat) * A * (Mmat⁻¹ * Mmat) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [gl_inv_mul M, Matrix.one_mul, Matrix.mul_one]

/-! ### 5. Symmetric Group $S_3$ Example -/

/-- The permutation matrix representation of $S_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$ on
$\mathbb{k}^n$. -/
def symGroupPermRep (𝕜 : Type*) [Ring 𝕜] (n : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) 𝕜 where
  toFun σ :=
    ⟨Matrix.permMatrixHom σ, Matrix.permMatrixHom σ⁻¹,
      by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' σ τ := by apply Units.ext; simp

theorem symGroupPermRep_def (𝕜 : Type*) [Ring 𝕜] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (symGroupPermRep 𝕜 n σ : Matrix (Fin n) (Fin n) 𝕜) = Matrix.permMatrixHom σ := (rfl)

@[simp, grind =]
theorem symGroupPermRep_mulVec {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → 𝕜) :
    (symGroupPermRep 𝕜 n σ : Matrix (Fin n) (Fin n) 𝕜) *ᵥ v = fun i ↦ v (σ⁻¹ i) := by
  rw [symGroupPermRep_def, Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec]; rfl

/-- Change-of-basis matrix $M$ for the $S_3$ permutation representation. -/
def sym3M (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 1 => -1 | 1, 2 => 0 | 2, 1 => 0 | 2, 2 => -1 | _, _ => 1

private def sym3MInvRaw (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, _ => 1 | 1, 1 => -2 | 2, 2 => -2 | _, _ => 1

/-- Explicit inverse $M^{-1}$ for `sym3M`. -/
def sym3MInv (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (3 : 𝕜)⁻¹ • sym3MInvRaw 𝕜

/-- Right-inverse identity `sym3M 𝕜 * sym3MInv 𝕜 = 1`. -/
theorem sym3M_mul_sym3MInv (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : sym3M 𝕜 * sym3MInv 𝕜 = 1 := by
  ext i j; rw [sym3MInv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hent : (sym3M 𝕜 * sym3MInvRaw 𝕜) i j = if i = j then (3 : 𝕜) else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [sym3M, sym3MInvRaw, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [hent]; split_ifs <;> simp

/-- Left-inverse identity `sym3MInv 𝕜 * sym3M 𝕜 = 1`. -/
theorem sym3MInv_mul_sym3M (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : sym3MInv 𝕜 * sym3M 𝕜 = 1 := by
  ext i j; rw [sym3MInv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hent : (sym3MInvRaw 𝕜 * sym3M 𝕜) i j = if i = j then (3 : 𝕜) else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [sym3M, sym3MInvRaw, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [hent]; split_ifs <;> simp

/-- Invertible $S_3$ symmetry-adapted matrix $M \in \mathrm{GL}_3(\mathbb{k})$. -/
def sym3ChangeMatrix (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    Matrix.GeneralLinearGroup (Fin 3) 𝕜 :=
  ⟨sym3M 𝕜, sym3MInv 𝕜, sym3M_mul_sym3MInv 𝕜, sym3MInv_mul_sym3M 𝕜⟩

@[simp]
theorem coe_sym3ChangeMatrix (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (sym3ChangeMatrix 𝕜 : Matrix (Fin 3) (Fin 3) 𝕜) = sym3M 𝕜 := (rfl)

@[simp]
theorem inv_sym3M (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : (sym3M 𝕜)⁻¹ = sym3MInv 𝕜 :=
  Matrix.inv_eq_right_inv (sym3M_mul_sym3MInv 𝕜)

/-- Block dimension tuple `(1, 2)` for the $S_3$ permutation representation. -/
abbrev sym3Dim : Fin 2 → ℕ := fun j ↦ match j.1 with | 0 => 1 | _ => 2

/-- The $S_3$ block dimensions `(1, 2)` sum to `3`. -/
theorem sym3Dim_sum : ∑ j : Fin 2, sym3Dim j = 3 := by decide

/-- The 1-dimensional trivial subrepresentation $V_1 = \mathrm{span}\{(1,1,1)\}$ of $S_3$ on
$\mathbb{k}^3$. -/
def sym3V1 (𝕜 : Type*) [CommRing 𝕜] :
    Subrepresentation (matrixGLRep (symGroupPermRep 𝕜 3)) where
  toSubmodule := Submodule.span 𝕜 {fun _ : Fin 3 ↦ (1 : 𝕜)}
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    exact ⟨c, by ext i; simp [matrixGLRep_apply]⟩

private lemma mem_sym3V2_span_iff {𝕜 : Type*} [CommRing 𝕜] (w : Fin 3 → 𝕜) :
    w ∈ Submodule.span 𝕜 ({![1, -1, 0], ![1, 0, -1]} : Set (Fin 3 → 𝕜)) ↔
      w 0 + w 1 + w 2 = 0 := by
  rw [Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hab⟩ ↦ by subst hab; simp,
    fun h ↦ ⟨-w 1, -w 2, by ext i; fin_cases i <;> simp; linear_combination -h⟩⟩

/-- The 2-dimensional standard subrepresentation $V_2 = \mathrm{span}\{(1,-1,0), (1,0,-1)\}$ of
$S_3$ on $\mathbb{k}^3$. -/
def sym3V2 (𝕜 : Type*) [CommRing 𝕜] :
    Subrepresentation (matrixGLRep (symGroupPermRep 𝕜 3)) where
  toSubmodule := Submodule.span 𝕜 ({![1, -1, 0], ![1, 0, -1]} : Set (Fin 3 → 𝕜))
  apply_mem_toSubmodule g v hv := by
    rw [mem_sym3V2_span_iff] at hv ⊢
    rw [matrixGLRep_apply, symGroupPermRep_mulVec]
    have htot : (∑ i : Fin 3, v (g⁻¹ i)) = v 0 + v 1 + v 2 := by
      rw [Equiv.sum_comp g⁻¹ v, Fin.sum_univ_three]
    simpa [Fin.sum_univ_three] using htot.trans hv

private lemma permMatrixHom_mul_apply {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    (Matrix.permMatrixHom (R := 𝕜) g * A) i j = A (g⁻¹ i) j := by
  have h := congrFun (Matrix.permMatrix_mulVec (R := 𝕜) (σ := g⁻¹) (v := fun r ↦ A r j)) i
  rw [← Matrix.permMatrixHom_apply] at h
  simp only [Matrix.mul_apply]
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply] using h

private lemma sym3M_conj_apply_0 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (g : Equiv.Perm (Fin 3)) :
    (∀ j : Fin 3, (sym3M 𝕜 * Matrix.permMatrixHom (R := 𝕜) g * sym3MInv 𝕜) 0 j =
        if j = 0 then 1 else 0) ∧
      (∀ i : Fin 3, (sym3M 𝕜 * Matrix.permMatrixHom (R := 𝕜) g * sym3MInv 𝕜) i 0 =
        if i = 0 then 1 else 0) := by
  have hrow : (sym3M 𝕜 * Matrix.permMatrixHom (R := 𝕜) g) 0 = sym3M 𝕜 0 := by
    ext k
    have h1 : (sym3M 𝕜 * Matrix.permMatrixHom (R := 𝕜) g) 0 k =
        ∑ a : Fin 3, (Matrix.permMatrixHom (R := 𝕜) g * (1 : Matrix (Fin 3) (Fin 3) 𝕜)) a k := by
      rw [Matrix.mul_one]
      simp [Matrix.mul_apply, sym3M]
    simp_rw [permMatrixHom_mul_apply] at h1
    rw [h1, Equiv.sum_comp g⁻¹ (fun a ↦ (1 : Matrix (Fin 3) (Fin 3) 𝕜) a k)]
    fin_cases k <;> simp [sym3M, Matrix.one_apply]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have h0j := congrFun (congrFun (sym3M_mul_sym3MInv 𝕜) 0) j
    have hmul : (sym3M 𝕜 * Matrix.permMatrixHom (R := 𝕜) g * sym3MInv 𝕜) 0 j =
        (sym3M 𝕜 * sym3MInv 𝕜) 0 j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hrow k]
    rw [hmul, h0j, Matrix.one_apply]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  · have hcol : ∀ k : Fin 3, sym3MInv 𝕜 k 0 = (3 : 𝕜)⁻¹ := fun k ↦ by
      fin_cases k <;> simp [sym3MInv, sym3MInvRaw]
    have hmul : ∀ a : Fin 3, (Matrix.permMatrixHom (R := 𝕜) g * sym3MInv 𝕜) a 0 = (3 : 𝕜)⁻¹ :=
      fun a ↦ by rw [permMatrixHom_mul_apply, hcol]
    rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [hmul]
    fin_cases i
    · simp [sym3M]
    · simp [sym3M, Fin.sum_univ_three]
    · simp [sym3M, Fin.sum_univ_three]

/-- `sym3ChangeMatrix` is a symmetry-adapted matrix for `symGroupPermRep 𝕜 3` with block
dimensions `(1, 2)` over any characteristic-zero field `𝕜` (in particular `ℝ` and `ℂ`). -/
theorem isSymmetryAdaptedMatrix_sym3ChangeMatrix (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    IsSymmetryAdaptedMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum (symGroupPermRep 𝕜 3) := by
  have hb0 : blockEquiv sym3Dim sym3Dim_sum ⟨0, 0⟩ = 0 := rfl
  have hb1 : ∀ r : Fin 2, blockEquiv sym3Dim sym3Dim_sum ⟨1, r⟩ = r.succ := fun r ↦ by
    fin_cases r <;> rfl
  have hblock : ∀ g : Equiv.Perm (Fin 3), IsBlockDiagBy sym3Dim sym3Dim_sum
      ((sym3ChangeMatrix 𝕜 : Matrix (Fin 3) (Fin 3) 𝕜) *
        (symGroupPermRep 𝕜 3 g : Matrix (Fin 3) (Fin 3) 𝕜) *
        (sym3ChangeMatrix 𝕜 : Matrix (Fin 3) (Fin 3) 𝕜)⁻¹) := by
    intro g; rw [isBlockDiagBy_iff]; intro j₁ j₂ hj r₁ r₂
    simp only [coe_sym3ChangeMatrix, inv_sym3M, symGroupPermRep_def]
    have h0 := sym3M_conj_apply_0 𝕜 g
    fin_cases j₁ <;> fin_cases j₂
    · exact False.elim (hj rfl)
    · dsimp only [Fin.zero_eta, Fin.mk_one] at r₁ r₂ hj ⊢
      rw [Fin.fin_one_eq_zero r₁, hb0, hb1 r₂, h0.1]; simp
    · dsimp only [Fin.zero_eta, Fin.mk_one] at r₁ r₂ hj ⊢
      rw [Fin.fin_one_eq_zero r₂, hb0, hb1 r₁, h0.2]; simp
    · exact False.elim (hj rfl)
  have h_real1 :
      (adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
          (symGroupPermRep 𝕜 3) hblock 1).IsOfRealType := by
    rw [Representation.isOfRealType_iff]
    refine ⟨inferInstance, fun T ↦ ?_⟩
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := LinearMap.toMatrix' T.1
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hA1 : adaptedBlockMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
        (symGroupPermRep 𝕜 3) σ₁ 1 =
        Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
          | 0, 0 => (-1 : 𝕜) | 0, 1 => 0 | 1, 0 => -1 | _, _ => 1 := by
      ext i j
      rw [adaptedBlockMatrix_def, Matrix.submatrix_apply, coe_sym3ChangeMatrix, inv_sym3M,
        symGroupPermRep_def, hb1 i, hb1 j, Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [permMatrixHom_mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [sym3M, sym3MInv, sym3MInvRaw, Fin.sum_univ_three, σ₁, Equiv.swap_apply_def] <;>
        norm_num
    have hA2 : adaptedBlockMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
        (symGroupPermRep 𝕜 3) σ₂ 1 =
        Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
          | 0, 1 => (1 : 𝕜) | 1, 0 => 1 | _, _ => 0 := by
      ext i j
      rw [adaptedBlockMatrix_def, Matrix.submatrix_apply, coe_sym3ChangeMatrix, inv_sym3M,
        symGroupPermRep_def, hb1 i, hb1 j, Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [permMatrixHom_mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [sym3M, sym3MInv, sym3MInvRaw, Fin.sum_univ_three, σ₂, Equiv.swap_apply_def] <;>
        norm_num
    have hcomm (g : Equiv.Perm (Fin 3)) :
        X * adaptedBlockMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
            (symGroupPermRep 𝕜 3) g 1 =
          adaptedBlockMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
            (symGroupPermRep 𝕜 3) g 1 * X := by
      apply LinearMap.toMatrix'.symm.injective
      apply LinearMap.ext; intro v; ext r
      have hTg := LinearMap.congr_fun ((Representation.mem_endSubalgebra_iff.mp T.2) g) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hTg
      have hL : (LinearMap.toMatrix'.symm
          (X * adaptedBlockMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
            (symGroupPermRep 𝕜 3) g 1)) v r =
          (T.1 (adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
            (symGroupPermRep 𝕜 3) hblock 1 g v)) r := by
        simp [X, adaptedBlockRep_apply]
      have hR : (LinearMap.toMatrix'.symm
          (adaptedBlockMatrix (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
            (symGroupPermRep 𝕜 3) g 1 * X)) v r =
          (adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
            (symGroupPermRep 𝕜 3) hblock 1 g (T.1 v)) r := by
        simp [X, adaptedBlockRep_apply]
      rw [hL, hR]
      exact congrFun hTg r
    have hc1 := hcomm σ₁; rw [hA1] at hc1
    have hc2 := hcomm σ₂; rw [hA2] at hc2
    have h00 : X 0 1 = X 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hc2 0) 0
    have h11 : X 1 1 = X 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hc2 1) 0
    have h01 : X 0 1 = 0 := by
      have hneg : X 0 1 = -X 0 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hc1 0) 1
      have h2 : (2 : 𝕜) * X 0 1 = 0 := by linear_combination hneg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    let c : 𝕜 := X 0 0
    refine ⟨c, Subtype.ext <| LinearMap.ext fun v ↦ funext fun r ↦ ?_⟩
    have hX : X = c • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [c, h01, ← h00, h11]
    have hv : T.1 v r = (X *ᵥ v) r := by simp [X]
    change c * v r = T.1 v r
    rw [hv, hX, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hfin0 : Module.finrank 𝕜 (Fin (sym3Dim 0) → 𝕜) = 1 :=
    Module.finrank_fin_fun (R := 𝕜) (n := 1)
  have hirred0 : (adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
      (symGroupPermRep 𝕜 3) hblock 0).IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one _ hfin0
  have hreal0 : (adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
      (symGroupPermRep 𝕜 3) hblock 0).IsOfRealType :=
    Representation.isOfRealType_of_finrank_eq_one _ hfin0
  have hirred1 : (adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
      (symGroupPermRep 𝕜 3) hblock 1).IsIrreducible := by
    have : NeZero (Nat.card (Equiv.Perm (Fin 3)) : 𝕜) :=
      ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
    let ρ₁ := adaptedBlockRep (sym3ChangeMatrix 𝕜) sym3Dim sym3Dim_sum
      (symGroupPermRep 𝕜 3) hblock 1
    have hfin : Module.finrank 𝕜 (ρ₁.IntertwiningMap ρ₁) = 1 := by
      rw [ρ₁.intertwiningLinearEquivEndSubalgebra.finrank_eq]
      exact (Representation.isOfRealType_iff_finrank_eq_one ρ₁).mp h_real1
    exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin
  refine ⟨hblock, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;>
    first | exact hirred0 | exact hirred1 | exact hreal0 | exact h_real1

/-- Irreducibility of the 1-dimensional $S_3$-subrepresentation
$V_1 = \mathrm{span}\{(1,1,1)\}$. -/
theorem isIrreducible_sym3V1 (𝕜 : Type*) [Field 𝕜] :
    (sym3V1 𝕜).toRepresentation.IsIrreducible := by
  have htop : (sym3V1 𝕜).toSubmodule = Submodule.span 𝕜 {fun _ : Fin 3 ↦ (1 : 𝕜)} := rfl
  have hne : (fun _ : Fin 3 ↦ (1 : 𝕜)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  exact Representation.isIrreducible_of_finrank_eq_one _ (htop ▸ finrank_span_singleton hne)

/-- Irreducibility of the 2-dimensional $S_3$-subrepresentation
$V_2 = \mathrm{span}\{(1,-1,0), (1,0,-1)\}$ over any characteristic-zero field `𝕜`. -/
theorem isIrreducible_sym3V2 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (sym3V2 𝕜).toRepresentation.IsIrreducible := by
  let e₁ : (sym3V2 𝕜).toSubmodule := ⟨![1, -1, 0], Submodule.subset_span (Set.mem_insert _ _)⟩
  let e₂ : (sym3V2 𝕜).toSubmodule := ⟨![1, 0, -1], Submodule.subset_span (by simp)⟩
  have hact (g : Equiv.Perm (Fin 3)) (w : (sym3V2 𝕜).toSubmodule) (i : Fin 3) :
      (((sym3V2 𝕜).toRepresentation g w : (sym3V2 𝕜).toSubmodule) : Fin 3 → 𝕜) i =
        w.1 (g⁻¹ i) := by
    rw [Subrepresentation.toRepresentation_apply]
    simp [matrixGLRep_apply, symGroupPermRep_mulVec]
  have _ : Nontrivial (sym3V2 𝕜).toSubmodule := ⟨⟨e₁, 0, fun h ↦ by
    simpa [e₁] using congrFun (congrArg Subtype.val h) 0⟩⟩
  refine ⟨fun U ↦ or_iff_not_imp_left.mpr fun hU ↦ ?_⟩
  obtain ⟨v, hvU, hv0⟩ := U.toSubmodule.ne_bot_iff.mp fun h ↦
    hU (Subrepresentation.toSubmodule_injective h)
  have he_swap : (e₁ ∈ U.toSubmodule → e₂ ∈ U.toSubmodule) ∧
      (e₂ ∈ U.toSubmodule → e₁ ∈ U.toSubmodule) := by
    constructor <;> intro h
    · have h1 : (sym3V2 𝕜).toRepresentation (Equiv.swap 1 2) e₁ = e₂ := Subtype.ext <| by
        ext i; fin_cases i <;> simp [hact, e₁, e₂, Equiv.swap_apply_def]
      exact h1 ▸ U.apply_mem_toSubmodule (Equiv.swap 1 2) h
    · have h2 : (sym3V2 𝕜).toRepresentation (Equiv.swap 1 2) e₂ = e₁ := Subtype.ext <| by
        ext i; fin_cases i <;> simp [hact, e₁, e₂, Equiv.swap_apply_def]
      exact h2 ▸ U.apply_mem_toSubmodule (Equiv.swap 1 2) h
  have hvsum : v.1 0 + v.1 1 + v.1 2 = 0 := (mem_sym3V2_span_iff _).mp v.2
  have hboth : e₁ ∈ U.toSubmodule ∧ e₂ ∈ U.toSubmodule := by
    by_cases h01 : v.1 0 = v.1 1
    · by_cases h02 : v.1 0 = v.1 2
      · exfalso; apply hv0; apply Subtype.ext
        have h0 : v.1 0 = 0 := by
          have h3 : (3 : 𝕜) * v.1 0 = 0 := by linear_combination hvsum + h01 + h02
          exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
        ext i; fin_cases i <;> simp [h0, ← h01, ← h02]
      · have hdiff : v - (sym3V2 𝕜).toRepresentation (Equiv.swap 0 2) v =
            (v.1 0 - v.1 2) • e₂ := Subtype.ext <| by
          ext i; fin_cases i <;> simp [hact, e₂, h01, Equiv.swap_apply_def]
        have he2 : e₂ ∈ U.toSubmodule := by
          have hs := U.toSubmodule.smul_mem (v.1 0 - v.1 2)⁻¹
            (hdiff ▸ U.toSubmodule.sub_mem hvU (U.apply_mem_toSubmodule _ hvU))
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h02), one_smul] at hs
        exact ⟨he_swap.2 he2, he2⟩
    · have hdiff : v - (sym3V2 𝕜).toRepresentation (Equiv.swap 0 1) v =
          (v.1 0 - v.1 1) • e₁ := Subtype.ext <| by
        ext i; fin_cases i <;> simp [hact, e₁, Equiv.swap_apply_def]
      have he1 : e₁ ∈ U.toSubmodule := by
        have hs := U.toSubmodule.smul_mem (v.1 0 - v.1 1)⁻¹
          (hdiff ▸ U.toSubmodule.sub_mem hvU (U.apply_mem_toSubmodule _ hvU))
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h01), one_smul] at hs
      exact ⟨he1, he_swap.1 he1⟩
  refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun w ↦ ?_)
  have hwsum : w.1 0 + w.1 1 + w.1 2 = 0 := (mem_sym3V2_span_iff _).mp w.2
  have hw : w = (-w.1 1) • e₁ + (-w.1 2) • e₂ := Subtype.ext <| by
    ext i; fin_cases i <;> simp [e₁, e₂]; linear_combination hwsum
  exact hw ▸ U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ hboth.1)
    (U.toSubmodule.smul_mem _ hboth.2)

/-- Explicit characterization of the $S_3$ equivariant subspace
$W_\rho = \mathrm{span}\{\mathrm{tube}(1,0,0), \mathrm{tube}(0,1,1)\}$. -/
theorem sym3EquivariantSubspace_eq_span (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    equivariantTubeSubspace 𝕜 sym3Dim sym3Dim_sum (sym3ChangeMatrix 𝕜) =
      Submodule.span 𝕜
        ({tube ![1, 0, 0], tube ![0, 1, 1]} : Set (Fin 1 → Fin 1 → Fin 3 → 𝕜)) := by
  ext a
  rw [mem_equivariantTubeSubspace_iff, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, hc⟩
    have hv1 : (auxBlockOnesMatrix 𝕜 sym3Dim sym3Dim_sum *ᵥ c) 1 = c 1 := by
      rw [auxBlockOnesMatrix_mulVec]; rfl
    have hv2 : (auxBlockOnesMatrix 𝕜 sym3Dim sym3Dim_sum *ᵥ c) 2 = c 1 := by
      rw [auxBlockOnesMatrix_mulVec]; rfl
    have hm1 : ((sym3ChangeMatrix 𝕜 : Matrix (Fin 3) (Fin 3) 𝕜) *ᵥ vec a) 1 =
        vec a 0 - vec a 1 := by
      simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have hm2 : ((sym3ChangeMatrix 𝕜 : Matrix (Fin 3) (Fin 3) 𝕜) *ᵥ vec a) 2 =
        vec a 0 - vec a 2 := by
      simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have heq : a 0 0 1 = a 0 0 2 := by
      have hsub : vec a 0 - vec a 1 = vec a 0 - vec a 2 := by
        rw [← hm1, ← hm2, congrFun hc 1, congrFun hc 2, hv1, hv2]
      exact sub_right_inj.mp hsub
    refine ⟨vec a 0, vec a 1, ?_⟩
    ext i j k; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; fin_cases k <;> simp [heq]
  · rintro ⟨r, s, rfl⟩
    refine ⟨![r + 2 * s, r - s], ?_⟩
    ext k; rw [auxBlockOnesMatrix_mulVec]
    fin_cases k
    · simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        show ((blockEquiv sym3Dim sym3Dim_sum).symm 0).1 = 0 by rfl]; ring
    · simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        show ((blockEquiv sym3Dim sym3Dim_sum).symm 1).1 = 1 by rfl]; ring
    · simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        show ((blockEquiv sym3Dim sym3Dim_sum).symm 2).1 = 1 by rfl]; ring

/-- The matrix $Z_3 = \mathbb{1}_3 \mathbb{1}_3^\top - I_3$ representing tubal multiplication by
$\mathbf{a}_2 = \mathrm{tube}(0,1,1)$ under `sym3M`. -/
def sym3ZMatrix (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  (Matrix.of fun _ _ ↦ (1 : 𝕜)) - 1

/-- Tubal multiplication identity $T_{\mathbf{a}_1}(\mathbf{b}) = \mathbf{b}$ for
$\mathbf{a}_1 = \mathrm{tube}(1,0,0)$. -/
theorem tubeStarM_sym3_a1 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (b : Fin 1 → Fin 1 → Fin 3 → 𝕜) :
    tubeStarM (sym3M 𝕜) (tube ![1, 0, 0]) b = b := by
  rw [tubeStarM_eq_tube_tubalRep_mulVec, tubalRep_def, inv_sym3M]
  have hv : sym3M 𝕜 *ᵥ vec (tube ![1, 0, 0]) = fun _ ↦ (1 : 𝕜) := by
    ext i; fin_cases i <;> simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hv, Matrix.diagonal_one, Matrix.mul_one, sym3MInv_mul_sym3M, Matrix.one_mulVec, tube_vec]

/-- Tubal multiplication identity $T_{\mathbf{a}_2}(\mathbf{b}) =
\mathrm{tube}(Z_3\,\mathrm{vec}(\mathbf{b}))$ with $Z_3 = \mathbb{1}_3 \mathbb{1}_3^\top - I_3$
for $\mathbf{a}_2 = \mathrm{tube}(0,1,1)$. -/
theorem tubeStarM_sym3_a2 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (b : Fin 1 → Fin 1 → Fin 3 → 𝕜) :
    tubeStarM (sym3M 𝕜) (tube ![0, 1, 1]) b = tube (sym3ZMatrix 𝕜 *ᵥ vec b) := by
  rw [tubeStarM_eq_tube_tubalRep_mulVec, tubalRep_def, inv_sym3M]
  have hdiag : Matrix.diagonal (sym3M 𝕜 *ᵥ vec (tube ![0, 1, 1])) =
      Matrix.diagonal ![3, 0, 0] - (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
    have hmul : sym3M 𝕜 *ᵥ vec (tube ![0, 1, 1]) = ![2, -1, -1] := by
      ext k; fin_cases k <;> simp [sym3M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    ext i j; rw [hmul]; fin_cases i <;> fin_cases j <;> simp; norm_num
  have h11 : sym3MInv 𝕜 * Matrix.diagonal ![3, 0, 0] * sym3M 𝕜 =
      Matrix.of fun _ _ ↦ (1 : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sym3M, sym3MInv, sym3MInvRaw, Matrix.mul_apply, Fin.sum_univ_three]
  have hrep : sym3MInv 𝕜 * Matrix.diagonal (sym3M 𝕜 *ᵥ vec (tube ![0, 1, 1])) * sym3M 𝕜 =
      sym3ZMatrix 𝕜 := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, h11, Matrix.mul_one, sym3MInv_mul_sym3M,
      sym3ZMatrix]
  rw [hrep]

/-- Exact characterization of $S_3$-equivariant tubes under `sym3M`: $T_{\mathbf{a}}$ is
$S_3$-equivariant iff $\mathbf{a} \in \mathrm{span}\{\mathrm{tube}(1,0,0), \mathrm{tube}(0,1,1)\}$.
-/
theorem isRepEquivariant_sym3_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (a : Fin 1 → Fin 1 → Fin 3 → 𝕜) :
    IsRepEquivariant (symGroupPermRep 𝕜 3) (tubeStarM (sym3M 𝕜) a) ↔
      a ∈ Submodule.span 𝕜
        ({tube ![1, 0, 0], tube ![0, 1, 1]} : Set (Fin 1 → Fin 1 → Fin 3 → 𝕜)) := by
  rw [← coe_sym3ChangeMatrix,
    isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace
      (isSymmetryAdaptedMatrix_sym3ChangeMatrix 𝕜),
    sym3EquivariantSubspace_eq_span]

/-- $S_3$-equivariance of tubal multiplication by $\mathbf{a}_1 = \mathrm{tube}(1,0,0)$. -/
theorem isRepEquivariant_sym3_a1 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    IsRepEquivariant (symGroupPermRep 𝕜 3) (tubeStarM (sym3M 𝕜) (tube ![1, 0, 0])) :=
  (isRepEquivariant_sym3_iff 𝕜 _).mpr (Submodule.subset_span (Set.mem_insert _ _))

/-- $S_3$-equivariance of tubal multiplication by $\mathbf{a}_2 = \mathrm{tube}(0,1,1)$. -/
theorem isRepEquivariant_sym3_a2 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    IsRepEquivariant (symGroupPermRep 𝕜 3) (tubeStarM (sym3M 𝕜) (tube ![0, 1, 1])) :=
  (isRepEquivariant_sym3_iff 𝕜 _).mpr (Submodule.subset_span (by simp))

end MProdEquivariance

end Papers.arxiv_2507_12729

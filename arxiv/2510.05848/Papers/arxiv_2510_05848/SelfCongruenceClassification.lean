module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2510_05848.BilinearRepresentation

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Self-Congruence Groups and Classification of $2$-Dimensional Skew-Symmetric Subspaces

This module develops the group-theoretic method of Section 3.3 of Civino–Fedele (`arXiv:2510.05848`
v1) for computing the self-congruence group $\mathrm{SC}(\mathcal{B}) \le \mathrm{GL}(m,
\mathbb{F}_2)$ and congruence orbit cardinality of $2$-dimensional subspaces $\mathcal{B} =
\langle B_1, B_2 \rangle \le \Lambda_m$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$:

1. **Self-congruence group and symplectic stabilizers (`selfCongruenceGroup`,
   `symplecticStabilizer`)**: For any subspace $\mathcal{B} \le \Lambda_m$,
   $\mathrm{SC}(\mathcal{B}) = \{A \in \mathrm{GL}(m, \mathbb{F}_2) \mid A \mathcal{B}
   A^{\mathsf{T}} = \mathcal{B}\}$ is the setwise stabilizer of $\mathcal{B}$ under congruence,
   while $\mathrm{Sp}(B) = \{X \in \mathrm{GL}(m, \mathbb{F}_2) \mid X B X^{\mathsf{T}} = B\}$
   stabilizes a single matrix $B \in \Lambda_m$. We prove $\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)
   \le \mathrm{Sp}(B_1 + B_2)$.
2. **Conjugacy of symplectic intersections under congruence
   (`conj_symplecticStabilizer_inf_eq_of_congr`,
   `areConjugate_symplecticStabilizer_inf_of_congr`)**:
   If $Z \in \mathrm{GL}(m, \mathbb{F}_2)$ satisfies $Z \langle C_1, C_2 \rangle Z^{\mathsf{T}} =
   \langle B_1, B_2 \rangle$, then $Z^{-1}(\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)) Z =
   \mathrm{Sp}(C_1) \cap \mathrm{Sp}(C_2)$.
3. **Normalizer reduction, right transversal generation, and orbit index
   (`selfCongruenceGroup_le_normalizer`, `selfCongruenceGroup_eq_closure_union_transversal`,
   `selfCongruenceGroup_index_eq_natCard_orbit`)**: Setting $G = \mathrm{Sp}(B_1) \cap
   \mathrm{Sp}(B_2)$ and $N = N_{\mathrm{GL}(m, \mathbb{F}_2)}(G)$, we prove:
   - $G \le \mathrm{SC}(\mathcal{B}) \le N$ and $\mathrm{SC}(\mathcal{B}) = \{A \in N \mid
     A \mathcal{B} A^{\mathsf{T}} = \mathcal{B}\}$;
   - for any right transversal $T$ of $G$ in $N$ and $S = \{t \in T \mid t \mathcal{B}
     t^{\mathsf{T}} = \mathcal{B}\}$, $\mathrm{SC}(\mathcal{B}) = \langle G \cup S \rangle$;
   - the subgroup index $[\mathrm{GL}(m, \mathbb{F}_2) : \mathrm{SC}(\mathcal{B})]$ equals the
     cardinality of the congruence orbit of $\mathcal{B}$ in $\Lambda_m$.
4. **$\Lambda_6$ $2$-dimensional subspace counts (`totalTwoDimSubspaces_altMatrixF2_six`,
   `nondegTwoDimOrbitSizes_sum_eq`, `degTwoDimOrbitSizes_sum_lt_deg_subspace_count`)**: The total
   number of $2$-dimensional subspaces of $\Lambda_6$ is $\binom{15}{2}_2 = 178{,}940{,}587$;
   the $8$ nondegenerate orbit cardinalities $C_1, \dots, C_8$ in Table `tab:nondeg` sum to
   $168{,}732{,}256 = \mathrm{nondegAltSubspaceCount}(6, 2)$ (yielding $6 \times 168{,}732{,}256
   + 3 \times 13{,}888 = 1{,}012{,}435{,}200$ binary alternating algebras on
   $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$), leaving $10{,}208{,}331$ degenerate subspaces,
   whereas the $6$ orbit sizes in Table `tab:deg` sum only to $6{,}867{,}381 < 10{,}208{,}331$.

## Main declarations

* `selfCongruenceGroup`, `mem_selfCongruenceGroup_iff`: self-congruence subgroup
  $\mathrm{SC}(\mathcal{B}) \le \mathrm{GL}(m, \mathbb{F}_2)$.
* `symplecticStabilizer`, `mem_symplecticStabilizer_iff`, `symplecticStabilizer_inf_le_add`,
  `symplecticStabilizer_inf_add_eq`: symplectic stabilizer $\mathrm{Sp}(B)$ and intersection
  invariance under $B_1 + B_2$.
* `conj_symplecticStabilizer_inf_eq_of_congr`,
  `areConjugate_symplecticStabilizer_inf_of_congr`: conjugacy of $\mathrm{Sp}(B_1) \cap
  \mathrm{Sp}(B_2)$ and $\mathrm{Sp}(C_1) \cap \mathrm{Sp}(C_2)$ under congruence.
* `symplecticStabilizer_inf_le_selfCongruenceGroup`, `selfCongruenceGroup_le_normalizer`,
  `mem_selfCongruenceGroup_iff_mem_normalizer`,
  `selfCongruenceGroup_eq_closure_union_transversal`,
  `selfCongruenceGroup_index_eq_natCard_orbit`: normalizer containment, transversal generation,
  and orbit-stabilizer index formula.
* `totalTwoDimSubspaces_altMatrixF2_six`, `nondegTwoDimOrbitSizes_sum_eq`,
  `degTwoDimOrbitSizes_sum_lt_deg_subspace_count`: exact $\Lambda_6$ plane count, Table
  `tab:nondeg` orbit sum identity, and refutation of the Table `tab:deg` degenerate orbit sum
  ($6{,}867{,}381 < 10{,}208{,}331$).

## Source correspondence

Corresponds to `SmallBibracesClassification.tex` (`arXiv:2510.05848`
v1):
* Section 3.3 (Binary alternating algebras with $2$-dimensional annihilator, lines 411–530):
  - Definition `\label{selfcongruence}` (lines 417–421): `selfCongruenceGroup`,
    `mem_selfCongruenceGroup_iff`.
  - Total $2$-dimensional subspace count and Tables `\label{tab:nondeg}`–`\label{tab:deg}`
    (lines 423–482): `totalTwoDimSubspaces_altMatrixF2_six`, `nondegTwoDimOrbitSizes_sum_eq`,
    `degTwoDimOrbitSizes_sum_lt_deg_subspace_count` (noting that line 424 writes
    $\frac{(2^{15}-1)(2^{15}-2)}{6} = 178{,}940{,}587$ and Table `tab:nondeg` sums to
    $168{,}732{,}256$, leaving $10{,}208{,}331$ degenerate subspaces, whereas the $6$ orbit
    sizes in Table `tab:deg` sum to $6{,}867{,}381 < 10{,}208{,}331$; see
    `README.md ## Formalization Notes`).
  - Symplectic stabilizer remark (lines 490–492): `symplecticStabilizer`,
    `symplecticStabilizer_inf_le_add`, `symplecticStabilizer_inf_add_eq`.
  - Proposition `\label{conjcongr}` and Remark (lines 494–512; line 495 prints
    $\mathrm{Sp}(C_2) \cap \mathrm{Sp}(C_2)$ for $\mathrm{Sp}(C_1) \cap \mathrm{Sp}(C_2)$ as in
    line 510): `conj_symplecticStabilizer_inf_eq_of_congr`,
    `areConjugate_symplecticStabilizer_inf_of_congr`.
  - Proposition `\label{classification}` (lines 514–527):
    `symplecticStabilizer_inf_le_selfCongruenceGroup`, `selfCongruenceGroup_le_normalizer`,
    `mem_selfCongruenceGroup_iff_mem_normalizer`,
    `selfCongruenceGroup_eq_closure_union_transversal`,
    `selfCongruenceGroup_index_eq_natCard_orbit`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. Self-Congruence Group $\mathrm{SC}(\mathcal{B})$ and Symplectic Stabilizers -/

section SelfCongruenceAndSymplectic

private lemma altMatrixCongrEquiv_one {m : ℕ} (B : AltMatrixF2 m) :
    altMatrixCongrEquiv (1 : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) B = B := by
  apply Subtype.ext
  simp

private lemma altMatrixCongrEquiv_mul {m : ℕ}
    (A₁ A₂ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (B : AltMatrixF2 m) :
    altMatrixCongrEquiv (A₁ * A₂) B = altMatrixCongrEquiv A₁ (altMatrixCongrEquiv A₂ B) := by
  apply Subtype.ext
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The **self-congruence group** $\mathrm{SC}(\mathcal{B}) = \{A \in \mathrm{GL}(m, \mathbb{F}_2)
\mid A \mathcal{B} A^{\mathsf{T}} = \mathcal{B}\}$ of a subspace $\mathcal{B} \le \Lambda_m$. -/
@[expose]
def selfCongruenceGroup {m : ℕ} (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) where
  carrier := {A | ℬ.map (altMatrixCongrEquiv A).toLinearMap = ℬ}
  mul_mem' {A₁ A₂} h₁ h₂ := by
    change ℬ.map (altMatrixCongrEquiv (A₁ * A₂)).toLinearMap = ℬ
    have hcomp :
        ℬ.map (altMatrixCongrEquiv (A₁ * A₂)).toLinearMap =
          (ℬ.map (altMatrixCongrEquiv A₂).toLinearMap).map
            (altMatrixCongrEquiv A₁).toLinearMap := by
      rw [← Submodule.map_comp]
      congr 1
      refine LinearMap.ext fun B ↦ altMatrixCongrEquiv_mul A₁ A₂ B
    rw [hcomp, h₂, h₁]
  one_mem' := by
    change ℬ.map (altMatrixCongrEquiv 1).toLinearMap = ℬ
    ext B
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, altMatrixCongrEquiv_one, exists_eq_right]
  inv_mem' {A} hA := by
    change ℬ.map (altMatrixCongrEquiv A⁻¹).toLinearMap = ℬ
    have hcomp :
        (ℬ.map (altMatrixCongrEquiv A).toLinearMap).map
            (altMatrixCongrEquiv A⁻¹).toLinearMap =
          ℬ.map (altMatrixCongrEquiv A⁻¹).toLinearMap := by
      rw [hA]
    rw [← Submodule.map_comp] at hcomp
    have hid :
        ℬ.map ((altMatrixCongrEquiv A⁻¹).toLinearMap.comp
          (altMatrixCongrEquiv A).toLinearMap) = ℬ := by
      ext B
      simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← altMatrixCongrEquiv_symm, LinearEquiv.symm_apply_apply, exists_eq_right]
    exact hcomp.symm.trans hid

@[simp, grind =]
theorem mem_selfCongruenceGroup_iff {m : ℕ} {ℬ : Submodule (ZMod 2) (AltMatrixF2 m)}
    {A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)} :
    A ∈ selfCongruenceGroup ℬ ↔ ℬ.map (altMatrixCongrEquiv A).toLinearMap = ℬ :=
  Iff.rfl

/-- The **symplectic stabilizer** $\mathrm{Sp}(B) = \{X \in \mathrm{GL}(m, \mathbb{F}_2) \mid
X B X^{\mathsf{T}} = B\}$ of a binary skew-symmetric matrix $B \in \Lambda_m$. -/
@[expose]
def symplecticStabilizer {m : ℕ} (B : AltMatrixF2 m) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) where
  carrier := {X | altMatrixCongrEquiv X B = B}
  mul_mem' {X₁ X₂} h₁ h₂ := by
    change altMatrixCongrEquiv (X₁ * X₂) B = B
    rw [altMatrixCongrEquiv_mul, h₂, h₁]
  one_mem' := by
    apply Subtype.ext
    simp
  inv_mem' {X} hX := by
    change altMatrixCongrEquiv X⁻¹ B = B
    rw [← altMatrixCongrEquiv_symm]
    exact (altMatrixCongrEquiv X).symm_apply_eq.mpr hX.symm

@[simp, grind =]
theorem mem_symplecticStabilizer_iff {m : ℕ} {B : AltMatrixF2 m}
    {X : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)} :
    X ∈ symplecticStabilizer B ↔ altMatrixCongrEquiv X B = B :=
  Iff.rfl

/-- Any $X \in \mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)$ also stabilizes $B_1 + B_2$:
$\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2) \le \mathrm{Sp}(B_1 + B_2)$. -/
theorem symplecticStabilizer_inf_le_add {m : ℕ} (B₁ B₂ : AltMatrixF2 m) :
    symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂ ≤ symplecticStabilizer (B₁ + B₂) := by
  intro X hX
  rw [Subgroup.mem_inf, mem_symplecticStabilizer_iff, mem_symplecticStabilizer_iff] at hX
  rw [mem_symplecticStabilizer_iff, map_add, hX.1, hX.2]

/-- Triple-intersection identity $\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2) \cap
\mathrm{Sp}(B_1 + B_2) = \mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)$. -/
theorem symplecticStabilizer_inf_add_eq {m : ℕ} (B₁ B₂ : AltMatrixF2 m) :
    symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂ ⊓ symplecticStabilizer (B₁ + B₂) =
      symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂ :=
  inf_of_le_left (symplecticStabilizer_inf_le_add B₁ B₂)

end SelfCongruenceAndSymplectic

/-! ### 2. Conjugacy of Symplectic Intersections and Normalizer Reduction -/

section NormalizerAndClassification

/-- **Conjugacy Remark (lines 508–512)**: if $Z \in \mathrm{GL}(m, \mathbb{F}_2)$ maps
$\langle C_1, C_2 \rangle$ onto $\langle B_1, B_2 \rangle$ by congruence
($Z \langle C_1, C_2 \rangle Z^{\mathsf{T}} = \langle B_1, B_2 \rangle$), then
$Z^{-1} (\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)) Z = \mathrm{Sp}(C_1) \cap \mathrm{Sp}(C_2)$. -/
theorem conj_symplecticStabilizer_inf_eq_of_congr {m : ℕ} (B₁ B₂ C₁ C₂ : AltMatrixF2 m)
    {Z : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)}
    (hZ : (Submodule.span (ZMod 2) ({C₁, C₂} : Set (AltMatrixF2 m))).map
        (altMatrixCongrEquiv Z).toLinearMap =
      Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m)))
    (X : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    X ∈ symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂ ↔
      Z⁻¹ * X * Z ∈ symplecticStabilizer C₁ ⊓ symplecticStabilizer C₂ := by
  have hfix_span : ∀ {M₁ M₂ : AltMatrixF2 m} {Y : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)},
      Y ∈ symplecticStabilizer M₁ ⊓ symplecticStabilizer M₂ →
      ∀ W ∈ Submodule.span (ZMod 2) ({M₁, M₂} : Set (AltMatrixF2 m)),
        altMatrixCongrEquiv Y W = W := by
    intro M₁ M₂ Y hY W hW
    rw [Subgroup.mem_inf, mem_symplecticStabilizer_iff, mem_symplecticStabilizer_iff] at hY
    refine Submodule.span_induction (fun U hU ↦ ?_) (map_zero _)
      (fun U V _ _ hU hV ↦ by rw [map_add, hU, hV])
      (fun c U _ hU ↦ by rw [map_smul, hU]) hW
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
    rcases hU with rfl | rfl
    · exact hY.1
    · exact hY.2
  have hZinv :
      (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))).map
          (altMatrixCongrEquiv Z⁻¹).toLinearMap =
        Submodule.span (ZMod 2) ({C₁, C₂} : Set (AltMatrixF2 m)) := by
    rw [← hZ, ← Submodule.map_comp]
    ext W
    simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← altMatrixCongrEquiv_symm, LinearEquiv.symm_apply_apply, exists_eq_right]
  refine ⟨fun hX ↦ ?_, fun hZXZ ↦ ?_⟩
  · rw [Subgroup.mem_inf, mem_symplecticStabilizer_iff, mem_symplecticStabilizer_iff]
    refine ⟨?_, ?_⟩
    · have hZC1 : altMatrixCongrEquiv Z C₁ ∈
          Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m)) := by
        rw [← hZ]
        exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
      rw [altMatrixCongrEquiv_mul, altMatrixCongrEquiv_mul, hfix_span hX _ hZC1,
        ← altMatrixCongrEquiv_symm, LinearEquiv.symm_apply_apply]
    · have hZC2 : altMatrixCongrEquiv Z C₂ ∈
          Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m)) := by
        rw [← hZ]
        exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
      rw [altMatrixCongrEquiv_mul, altMatrixCongrEquiv_mul, hfix_span hX _ hZC2,
        ← altMatrixCongrEquiv_symm, LinearEquiv.symm_apply_apply]
  · rw [Subgroup.mem_inf, mem_symplecticStabilizer_iff, mem_symplecticStabilizer_iff]
    refine ⟨?_, ?_⟩
    · have hZinvB1 : altMatrixCongrEquiv Z⁻¹ B₁ ∈
          Submodule.span (ZMod 2) ({C₁, C₂} : Set (AltMatrixF2 m)) := by
        rw [← hZinv]
        exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
      have h1 := hfix_span hZXZ _ hZinvB1
      rw [altMatrixCongrEquiv_mul, altMatrixCongrEquiv_mul] at h1
      have h2 := congrArg (altMatrixCongrEquiv Z) h1
      simpa [← altMatrixCongrEquiv_symm] using h2
    · have hZinvB2 : altMatrixCongrEquiv Z⁻¹ B₂ ∈
          Submodule.span (ZMod 2) ({C₁, C₂} : Set (AltMatrixF2 m)) := by
        rw [← hZinv]
        exact Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
      have h1 := hfix_span hZXZ _ hZinvB2
      rw [altMatrixCongrEquiv_mul, altMatrixCongrEquiv_mul] at h1
      have h2 := congrArg (altMatrixCongrEquiv Z) h1
      simpa [← altMatrixCongrEquiv_symm] using h2

/-- **Proposition `\label{conjcongr}`**: if two $2$-dimensional subspaces $\langle B_1, B_2
\rangle$ and $\langle C_1, C_2 \rangle$ of $\Lambda_m$ are congruent under $\mathrm{GL}(m,
\mathbb{F}_2)$, then $\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)$ and $\mathrm{Sp}(C_1) \cap
\mathrm{Sp}(C_2)$ are conjugate subgroups in $\mathrm{GL}(m, \mathbb{F}_2)$. -/
theorem areConjugate_symplecticStabilizer_inf_of_congr {m : ℕ} (B₁ B₂ C₁ C₂ : AltMatrixF2 m)
    (hcongr : AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m)))
      (Submodule.span (ZMod 2) ({C₁, C₂} : Set (AltMatrixF2 m)))) :
    ∃ Z : Matrix.GeneralLinearGroup (Fin m) (ZMod 2),
      ∀ X : Matrix.GeneralLinearGroup (Fin m) (ZMod 2),
        X ∈ symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂ ↔
          Z⁻¹ * X * Z ∈ symplecticStabilizer C₁ ⊓ symplecticStabilizer C₂ := by
  obtain ⟨Z, hZ⟩ := hcongr
  exact ⟨Z, conj_symplecticStabilizer_inf_eq_of_congr B₁ B₂ C₁ C₂ hZ⟩

/-- **Proposition `\label{classification}`, item 1 (lower containment)**:
$\mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2) \le \mathrm{SC}(\langle B_1, B_2 \rangle)$. -/
theorem symplecticStabilizer_inf_le_selfCongruenceGroup {m : ℕ} (B₁ B₂ : AltMatrixF2 m) :
    symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂ ≤
      selfCongruenceGroup (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))) := by
  intro X hX
  rw [Subgroup.mem_inf, mem_symplecticStabilizer_iff, mem_symplecticStabilizer_iff] at hX
  rw [mem_selfCongruenceGroup_iff]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro W hW
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with hW1 | hW2
    · rw [hW1, SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, hX.1]
      exact Submodule.subset_span (by simp)
    · rw [hW2, SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, hX.2]
      exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    intro W hW
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with hW1 | hW2
    · rw [hW1]; exact ⟨B₁, Submodule.subset_span (by simp), hX.1⟩
    · rw [hW2]; exact ⟨B₂, Submodule.subset_span (by simp), hX.2⟩

/-- **Proposition `\label{classification}`, item 1 (upper containment)**:
$\mathrm{SC}(\langle B_1, B_2 \rangle) \le N_{\mathrm{GL}(m, \mathbb{F}_2)}(\mathrm{Sp}(B_1) \cap
\mathrm{Sp}(B_2))$. -/
theorem selfCongruenceGroup_le_normalizer {m : ℕ} (B₁ B₂ : AltMatrixF2 m) :
    selfCongruenceGroup (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))) ≤
      Subgroup.normalizer (symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂) := by
  intro Z hZ
  rw [← Subgroup.coe_inf, Subgroup.mem_normalizer_iff]
  intro X
  have hZinv : Z⁻¹ ∈
      selfCongruenceGroup (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))) :=
    (selfCongruenceGroup _).inv_mem hZ
  have hiff := conj_symplecticStabilizer_inf_eq_of_congr B₁ B₂ B₁ B₂ hZinv X
  simpa [mul_assoc] using hiff

/-- **Proposition `\label{classification}`, item 1 (characterization inside normalizer)**:
$\mathrm{SC}(\mathcal{B}) = \{A \in N \mid A \mathcal{B} A^{\mathsf{T}} = \mathcal{B}\}$. -/
theorem mem_selfCongruenceGroup_iff_mem_normalizer {m : ℕ} (B₁ B₂ : AltMatrixF2 m)
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    A ∈ selfCongruenceGroup (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))) ↔
      A ∈ Subgroup.normalizer (symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂) ∧
        (Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))).map
            (altMatrixCongrEquiv A).toLinearMap =
          Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m)) :=
  ⟨fun hA ↦ ⟨selfCongruenceGroup_le_normalizer B₁ B₂ hA, hA⟩, fun hA ↦ hA.2⟩

/-- **Proposition `\label{classification}`, item 2 (right transversal generation)**: if $T$ is a
right transversal for $G = \mathrm{Sp}(B_1) \cap \mathrm{Sp}(B_2)$ in $N = N_{\mathrm{GL}(m,
\mathbb{F}_2)}(G)$, and $S = \{A \in T \mid A \mathcal{B} A^{\mathsf{T}} = \mathcal{B}\}$, then
$\mathrm{SC}(\mathcal{B}) = \langle G \cup S \rangle$. -/
theorem selfCongruenceGroup_eq_closure_union_transversal {m : ℕ} (B₁ B₂ : AltMatrixF2 m)
    (T : Set (Matrix.GeneralLinearGroup (Fin m) (ZMod 2)))
    (hT_coset : ∀ n ∈ Subgroup.normalizer (symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂),
      ∃ t ∈ T, ∃ g ∈ symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂, n = g * t) :
    let ℬ := Submodule.span (ZMod 2) ({B₁, B₂} : Set (AltMatrixF2 m))
    let G := symplecticStabilizer B₁ ⊓ symplecticStabilizer B₂
    let S := {A ∈ T | ℬ.map (altMatrixCongrEquiv A).toLinearMap = ℬ}
    selfCongruenceGroup ℬ = Subgroup.closure ((G : Set _) ∪ S) := by
  intro ℬ G S
  have hG_le : G ≤ selfCongruenceGroup ℬ :=
    symplecticStabilizer_inf_le_selfCongruenceGroup B₁ B₂
  apply le_antisymm
  · intro Z hZ
    have hZN : Z ∈ Subgroup.normalizer G := selfCongruenceGroup_le_normalizer B₁ B₂ hZ
    obtain ⟨t, htT, g, hgG, rfl⟩ := hT_coset Z hZN
    have hg_sc : g ∈ selfCongruenceGroup ℬ := hG_le hgG
    have ht_sc : t ∈ selfCongruenceGroup ℬ := by
      have hmul : g⁻¹ * (g * t) ∈ selfCongruenceGroup ℬ :=
        (selfCongruenceGroup ℬ).mul_mem ((selfCongruenceGroup ℬ).inv_mem hg_sc) hZ
      simpa [mul_assoc] using hmul
    have htS : t ∈ S := ⟨htT, ht_sc⟩
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl hgG)) (Subgroup.subset_closure (Or.inr htS))
  · rw [Subgroup.closure_le]
    rintro X (hXG | hXS)
    · exact hG_le hXG
    · exact hXS.2

/-- **Proposition `\label{classification}`, item 3 (orbit-stabilizer index formula)**: the
subgroup index $[\mathrm{GL}(m, \mathbb{F}_2) : \mathrm{SC}(\mathcal{B})]$ equals the number of
subspaces of $\Lambda_m$ congruent to $\mathcal{B}$. -/
theorem selfCongruenceGroup_index_eq_natCard_orbit {m : ℕ}
    (ℬ : Submodule (ZMod 2) (AltMatrixF2 m)) :
    (selfCongruenceGroup ℬ).index =
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 m) // AreCongruentAltSubspaces 𝒞 ℬ} := by
  rw [Subgroup.index_eq_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) ↦
        (⟨ℬ.map (altMatrixCongrEquiv A).toLinearMap, ⟨A, rfl⟩⟩ :
          {𝒞 : Submodule (ZMod 2) (AltMatrixF2 m) // AreCongruentAltSubspaces 𝒞 ℬ}))
      fun A₁ A₂ hrel ↦ by
        change (QuotientGroup.leftRel (selfCongruenceGroup ℬ)) A₁ A₂ at hrel
        rw [QuotientGroup.leftRel_apply, mem_selfCongruenceGroup_iff] at hrel
        apply Subtype.ext
        have hcomp :
            ℬ.map (altMatrixCongrEquiv (A₁⁻¹ * A₂)).toLinearMap =
              (ℬ.map (altMatrixCongrEquiv A₂).toLinearMap).map
                (altMatrixCongrEquiv A₁⁻¹).toLinearMap := by
          rw [← Submodule.map_comp]
          congr 1
          refine LinearMap.ext fun B ↦ altMatrixCongrEquiv_mul A₁⁻¹ A₂ B
        rw [hcomp] at hrel
        have happly := congrArg (Submodule.map (altMatrixCongrEquiv A₁).toLinearMap) hrel
        rw [← Submodule.map_comp] at happly
        have hid :
            (ℬ.map (altMatrixCongrEquiv A₂).toLinearMap).map
                ((altMatrixCongrEquiv A₁).toLinearMap.comp
                  (altMatrixCongrEquiv A₁⁻¹).toLinearMap) =
              ℬ.map (altMatrixCongrEquiv A₂).toLinearMap := by
          ext B
          simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
            ← altMatrixCongrEquiv_symm, LinearEquiv.apply_symm_apply, exists_eq_right]
        rw [hid] at happly
        exact happly.symm)
    ⟨?_, ?_⟩)
  · intro q₁ q₂
    refine Quotient.inductionOn₂' q₁ q₂ fun A₁ A₂ h ↦ ?_
    have hmap : ℬ.map (altMatrixCongrEquiv A₁).toLinearMap =
        ℬ.map (altMatrixCongrEquiv A₂).toLinearMap := congrArg Subtype.val h
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, mem_selfCongruenceGroup_iff]
    have hcomp :
        ℬ.map (altMatrixCongrEquiv (A₁⁻¹ * A₂)).toLinearMap =
          (ℬ.map (altMatrixCongrEquiv A₂).toLinearMap).map
            (altMatrixCongrEquiv A₁⁻¹).toLinearMap := by
      rw [← Submodule.map_comp]
      congr 1
      refine LinearMap.ext fun B ↦ altMatrixCongrEquiv_mul A₁⁻¹ A₂ B
    rw [hcomp, ← hmap, ← Submodule.map_comp]
    ext B
    simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← altMatrixCongrEquiv_symm, LinearEquiv.symm_apply_apply, exists_eq_right]
  · rintro ⟨𝒞, ⟨A, rfl⟩⟩
    exact ⟨QuotientGroup.mk A, rfl⟩

end NormalizerAndClassification

/-! ### 3. $\Lambda_6$ $2$-Dimensional Subspace Counts (Tables `tab:nondeg`–`tab:deg`) -/

section LambdaSixPlaneCounts

/-- The total number of $2$-dimensional subspaces of $\Lambda_6$ is
$\binom{15}{2}_2 = \frac{(2^{15} - 1)(2^{15} - 2)}{6} = 178{,}940{,}587$. -/
theorem totalTwoDimSubspaces_altMatrixF2_six :
    Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) // Module.finrank (ZMod 2) ℬ = 2} =
      178940587 := by
  rw [Submodule.natCard_finrank_eq (F := ZMod 2) (V := AltMatrixF2 6) 2,
    Nat.card_zmod, finrank_altMatrixF2]
  have h15 : Nat.choose 6 2 = 15 := rfl
  rw [h15]
  have hmul : qBinom 2 15 2 * ∏ i ∈ Finset.range 2, (2 ^ 2 - 2 ^ i) =
      ∏ i ∈ Finset.range 2, (2 ^ 15 - 2 ^ i) := by
    rw [← tCount_mul_prod_eq_prod 13 2, tCount_eq_qBinom]
  have hdiv : qBinom 2 15 2 =
      (∏ i ∈ Finset.range 2, (2 ^ 15 - 2 ^ i)) / (∏ i ∈ Finset.range 2, (2 ^ 2 - 2 ^ i)) := by
    rw [← hmul, Nat.mul_div_cancel _ (prod_two_pow_sub_two_pow_pos 2)]
  rw [hdiv]
  norm_num [Finset.prod_range_succ]

/-- The $8$ nondegenerate congruence orbit cardinalities $C_1, \dots, C_8$ in Table
`\label{tab:nondeg}` sum to $168{,}732{,}256 = \mathrm{nondegAltSubspaceCount}(6, 2)$. -/
theorem nondegTwoDimOrbitSizes_sum_eq :
    13332480 + 27998208 + 26248320 + 2187360 + 69995520 + 4666368 + 15554560 + 8749440 =
      nondegAltSubspaceCount 6 2 := by
  rw [nondegAltSubspaceCount_six_two]

/-- The degenerate $2$-dimensional subspaces of $\Lambda_6$ (those failing
`IsNondegenerateAltSubspace`) have cardinality $178{,}940{,}587 - 168{,}732{,}256 =
10{,}208{,}331$, whereas the $6$ degenerate orbit sizes listed in Table `\label{tab:deg}` sum
to $6{,}867{,}381 < 10{,}208{,}331$, refuting the partition sum claim in lines 423–425 and
Table `tab:deg`. -/
theorem degTwoDimOrbitSizes_sum_lt_deg_subspace_count :
    Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) //
        Module.finrank (ZMod 2) ℬ = 2 ∧ ¬ IsNondegenerateAltSubspace ℬ} = 10208331 ∧
      6562080 + 36456 + 73728 + 3072 + 182280 + 9765 = 6867381 ∧
      6867381 < Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) //
        Module.finrank (ZMod 2) ℬ = 2 ∧ ¬ IsNondegenerateAltSubspace ℬ} ∧
      (13332480 + 27998208 + 26248320 + 2187360 + 69995520 + 4666368 + 15554560 + 8749440) +
          (6562080 + 36456 + 73728 + 3072 + 182280 + 9765) ≠
        Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) //
          Module.finrank (ZMod 2) ℬ = 2} := by
  have hdeg_eq :
      Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) //
        Module.finrank (ZMod 2) ℬ = 2 ∧ ¬ IsNondegenerateAltSubspace ℬ} = 10208331 := by
    classical
    let s : Finset (Submodule (ZMod 2) (AltMatrixF2 6)) :=
      Finset.univ.filter fun ℬ ↦ Module.finrank (ZMod 2) ℬ = 2
    have hpart := Finset.card_filter_add_card_filter_not (s := s)
      (p := IsNondegenerateAltSubspace (m := 6))
    have hnondeg :
        nondegAltSubspaceCount 6 2 = (s.filter IsNondegenerateAltSubspace).card := by
      rw [nondegAltSubspaceCount_def]
      exact Nat.subtype_card _ fun ℬ ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdeg :
        Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) //
            Module.finrank (ZMod 2) ℬ = 2 ∧ ¬ IsNondegenerateAltSubspace ℬ} =
          (s.filter fun ℬ ↦ ¬ IsNondegenerateAltSubspace ℬ).card :=
      Nat.subtype_card _ fun ℬ ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have htot :
        Nat.card {ℬ : Submodule (ZMod 2) (AltMatrixF2 6) // Module.finrank (ZMod 2) ℬ = 2} =
          s.card :=
      Nat.subtype_card _ fun ℬ ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hnondeg, ← hdeg, ← htot, nondegAltSubspaceCount_six_two,
      totalTwoDimSubspaces_altMatrixF2_six] at hpart
    omega
  refine ⟨hdeg_eq, by norm_num, by omega, ?_⟩
  rw [totalTwoDimSubspaces_altMatrixF2_six]
  omega

end LambdaSixPlaneCounts

end Papers.arxiv_2510_05848

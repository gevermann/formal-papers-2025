module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad N. Nasser, "On extensions of the standard representation of the braid group to the Singular
Braid group", arXiv:2504.09256, https://arxiv.org/abs/2504.09256v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09256.Presentations
public import Papers.arxiv_2504_09256.Representations

/-!
# Local Singular Representations and `n = 2` Extensions of the Standard Representation

This module formalizes Definition 5 and Theorem 12 (`n = 2`) of Mohamad N. Nasser, *On extensions
of the standard representation of the braid group to the Singular Braid group*
(`arXiv:2504.09256v1`); see `SingularExtensionsThree` for the `n ≥ 3` classification (Theorem 13).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsLocalSingularBraidMonoidRep`, `IsHomogeneousSingularBraidMonoidRep`,
  `IsLocalSingularBraidRep`, and `IsHomogeneousSingularBraidRep`: local and homogeneous local
  matrix representations of `SingularBraidMonoid n` and `SingularBraidGroup n` (Definition 5).
* `singularStandardBlock`, `singularStandardGenMatrix`, and `singularStandardScaledGenMatrix`:
  the `2 × 2` singular crossing block `[[a, c * t], [c, a]]` and its local and outer-scaled
  `n × n` block embeddings.
* `singularStandardBraidRep` and `singularStandardScaledBraidRep`: explicit two-parameter and
  three-parameter families of representations `SingularBraidGroup n →* GL_n(R)` extending
  `standardBraidRep n t` whenever `a ^ 2 - t * c ^ 2` (and `u`) is a unit.
* `singularBraidExtension_two_eq` and `singularBraidExtensionLaurent_two_eq`: classification of
  representations `SB_2 →* GL_2(R)` extending `standardBraidRep 2 t` (Theorem 12).
-/

public section

open Matrix

namespace Papers.arxiv_2504_09256

/-! ### Local and Homogeneous Representations of `SM_n` and `SB_n` -/

/-- A monoid representation `ρ : SM_n →* M_m(R)` is *local* if each `σ_i` acts via
`I_i ⊕ M_i ⊕ I_{n - i - 2}` with `M_i ∈ GL_k(R)` and each `τ_i` acts via
`I_i ⊕ N_i ⊕ I_{n - i - 2}` with `N_i ∈ M_k(R)`, where `k = m - n + 2`. -/
def IsLocalSingularBraidMonoidRep {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : SingularBraidMonoid n →* Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ (k : ℕ) (hk : k = m - n + 2) (hn : n ≤ m + 1)
    (M : Fin (n - 1) → Matrix.GeneralLinearGroup (Fin k) R)
    (N : Fin (n - 1) → Matrix (Fin k) (Fin k) R),
    ∀ i : Fin (n - 1),
      ρ (SingularBraidMonoid.sigmaPos i) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (M i : Matrix (Fin k) (Fin k) R) ∧
      ρ (SingularBraidMonoid.tau i) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (N i)

/-- A monoid representation `ρ : SM_n →* M_m(R)` is *homogeneous* (local) if all `σ_i` act via
a single `M ∈ GL_k(R)` and all `τ_i` act via a single `N ∈ M_k(R)` (`k = m - n + 2`). -/
def IsHomogeneousSingularBraidMonoidRep {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : SingularBraidMonoid n →* Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ (k : ℕ) (hk : k = m - n + 2) (hn : n ≤ m + 1)
    (M : Matrix.GeneralLinearGroup (Fin k) R)
    (N : Matrix (Fin k) (Fin k) R),
    ∀ i : Fin (n - 1),
      ρ (SingularBraidMonoid.sigmaPos i) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (M : Matrix (Fin k) (Fin k) R) ∧
      ρ (SingularBraidMonoid.tau i) =
        generalLocalBlockMatrix m n k i hk i.isLt hn N

/-- Every homogeneous singular braid monoid representation is local. -/
theorem IsHomogeneousSingularBraidMonoidRep.isLocalSingularBraidMonoidRep
    {R : Type*} [CommRing R] {m n : ℕ}
    {ρ : SingularBraidMonoid n →* Matrix (Fin m) (Fin m) R}
    (h : IsHomogeneousSingularBraidMonoidRep ρ) : IsLocalSingularBraidMonoidRep ρ := by
  rcases h with ⟨k, hk, hn, M, N, hMN⟩
  exact ⟨k, hk, hn, fun _ ↦ M, fun _ ↦ N, hMN⟩

/-- A group representation `ρ : SB_n →* GL_m(R)` is *local* if each `σ_i` and `τ_i` act via
`I_i ⊕ M_i ⊕ I_{n - i - 2}` and `I_i ⊕ N_i ⊕ I_{n - i - 2}` for `M_i, N_i ∈ GL_k(R)` with
`k = m - n + 2`. -/
def IsLocalSingularBraidRep {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R) : Prop :=
  ∃ (k : ℕ) (hk : k = m - n + 2) (hn : n ≤ m + 1)
    (M N : Fin (n - 1) → Matrix.GeneralLinearGroup (Fin k) R),
    ∀ i : Fin (n - 1),
      (ρ (SingularBraidGroup.sigma i) : Matrix (Fin m) (Fin m) R) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (M i : Matrix (Fin k) (Fin k) R) ∧
      (ρ (SingularBraidGroup.tau i) : Matrix (Fin m) (Fin m) R) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (N i : Matrix (Fin k) (Fin k) R)

/-- Unfolding lemma for `IsLocalSingularBraidRep` across module boundaries. -/
theorem isLocalSingularBraidRep_iff {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R) :
    IsLocalSingularBraidRep ρ ↔
      ∃ (k : ℕ) (hk : k = m - n + 2) (hn : n ≤ m + 1)
        (M N : Fin (n - 1) → Matrix.GeneralLinearGroup (Fin k) R),
        ∀ i : Fin (n - 1),
          (ρ (SingularBraidGroup.sigma i) : Matrix (Fin m) (Fin m) R) =
            generalLocalBlockMatrix m n k i hk i.isLt hn (M i : Matrix (Fin k) (Fin k) R) ∧
          (ρ (SingularBraidGroup.tau i) : Matrix (Fin m) (Fin m) R) =
            generalLocalBlockMatrix m n k i hk i.isLt hn (N i : Matrix (Fin k) (Fin k) R) :=
  Iff.rfl

/-- A group representation `ρ : SB_n →* GL_m(R)` is *homogeneous* (local) if all `σ_i` act via
a single `M ∈ GL_k(R)` and all `τ_i` act via a single `N ∈ GL_k(R)` (`k = m - n + 2`). -/
def IsHomogeneousSingularBraidRep {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R) : Prop :=
  ∃ (k : ℕ) (hk : k = m - n + 2) (hn : n ≤ m + 1)
    (M N : Matrix.GeneralLinearGroup (Fin k) R),
    ∀ i : Fin (n - 1),
      (ρ (SingularBraidGroup.sigma i) : Matrix (Fin m) (Fin m) R) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (M : Matrix (Fin k) (Fin k) R) ∧
      (ρ (SingularBraidGroup.tau i) : Matrix (Fin m) (Fin m) R) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (N : Matrix (Fin k) (Fin k) R)

/-- Every homogeneous singular braid group representation is local. -/
theorem IsHomogeneousSingularBraidRep.isLocalSingularBraidRep
    {R : Type*} [CommRing R] {m n : ℕ}
    {ρ : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R}
    (h : IsHomogeneousSingularBraidRep ρ) : IsLocalSingularBraidRep ρ := by
  rcases h with ⟨k, hk, hn, M, N, hMN⟩
  exact ⟨k, hk, hn, fun _ ↦ M, fun _ ↦ N, hMN⟩

/-! ### Singular Standard Extensions -/

/-- The `2 × 2` singular crossing block `[[a, c * t], [c, a]]` commuting with
`standardBlock t`. -/
def singularStandardBlock {R : Type*} [Ring R] (t a c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r s ↦
    if r = 0 then (if s = 0 then a else c * t) else (if s = 0 then c else a)

@[simp] theorem singularStandardBlock_apply_zero_zero {R : Type*} [Ring R] (t a c : R) :
    singularStandardBlock t a c 0 0 = a := by rfl
@[simp] theorem singularStandardBlock_apply_zero_one {R : Type*} [Ring R] (t a c : R) :
    singularStandardBlock t a c 0 1 = c * t := by rfl
@[simp] theorem singularStandardBlock_apply_one_zero {R : Type*} [Ring R] (t a c : R) :
    singularStandardBlock t a c 1 0 = c := by rfl
@[simp] theorem singularStandardBlock_apply_one_one {R : Type*} [Ring R] (t a c : R) :
    singularStandardBlock t a c 1 1 = a := by rfl

/-- The `n × n` matrix placing `singularStandardBlock t a c` at `{i, i + 1}` and `1` on the
remaining diagonal entries. -/
def singularStandardGenMatrix {R : Type*} [Ring R] (n : ℕ) (t a c : R) (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R :=
  localBlockMatrix n i (by omega) (singularStandardBlock t a c)

theorem singularStandardGenMatrix_def {R : Type*} [Ring R] (n : ℕ) (t a c : R)
    (i : Fin (n - 1)) :
    singularStandardGenMatrix n t a c i =
      localBlockMatrix n i (by omega) (singularStandardBlock t a c) := by rfl

@[simp] theorem singularStandardGenMatrix_apply_self {R : Type*} [Ring R] (n : ℕ) (t a c : R)
    (i : Fin (n - 1)) :
    singularStandardGenMatrix n t a c i ⟨i, by omega⟩ ⟨i, by omega⟩ = a := by
  rw [singularStandardGenMatrix_def, localBlockMatrix_apply_self,
    singularStandardBlock_apply_zero_zero]
@[simp] theorem singularStandardGenMatrix_apply_self_succ {R : Type*} [Ring R] (n : ℕ)
    (t a c : R) (i : Fin (n - 1)) :
    singularStandardGenMatrix n t a c i ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = c * t := by
  rw [singularStandardGenMatrix_def, localBlockMatrix_apply_self_succ,
    singularStandardBlock_apply_zero_one]
@[simp] theorem singularStandardGenMatrix_apply_succ_self {R : Type*} [Ring R] (n : ℕ)
    (t a c : R) (i : Fin (n - 1)) :
    singularStandardGenMatrix n t a c i ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩ = c := by
  rw [singularStandardGenMatrix_def, localBlockMatrix_apply_succ_self,
    singularStandardBlock_apply_one_zero]
@[simp] theorem singularStandardGenMatrix_apply_succ_succ {R : Type*} [Ring R] (n : ℕ)
    (t a c : R) (i : Fin (n - 1)) :
    singularStandardGenMatrix n t a c i ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = a := by
  rw [singularStandardGenMatrix_def, localBlockMatrix_apply_succ_succ,
    singularStandardBlock_apply_one_one]

/-- The `n × n` matrix placing `singularStandardBlock t a c` at `{i, i + 1}` and `u` on the
remaining diagonal entries (`0` off-diagonal). -/
def singularStandardScaledGenMatrix {R : Type*} [Ring R] (n : ℕ) (t a c u : R)
    (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  let i₀ : Fin n := ⟨i, by omega⟩
  let i₁ : Fin n := ⟨(i : ℕ) + 1, by omega⟩
  Matrix.of fun r s ↦
    if r = i₀ then
      if s = i₀ then a else if s = i₁ then c * t else 0
    else if r = i₁ then
      if s = i₀ then c else if s = i₁ then a else 0
    else if r = s then u else 0

@[simp] theorem singularStandardScaledGenMatrix_apply_self {R : Type*} [Ring R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i ⟨i, by omega⟩ ⟨i, by omega⟩ = a := by
  simp [singularStandardScaledGenMatrix]
@[simp] theorem singularStandardScaledGenMatrix_apply_self_succ {R : Type*} [Ring R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ =
      c * t := by
  have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
  simp [singularStandardScaledGenMatrix, hne]
@[simp] theorem singularStandardScaledGenMatrix_apply_succ_self {R : Type*} [Ring R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩ = c := by
  have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
  simp [singularStandardScaledGenMatrix, hne]
@[simp] theorem singularStandardScaledGenMatrix_apply_succ_succ {R : Type*} [Ring R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i ⟨(i : ℕ) + 1, by omega⟩
      ⟨(i : ℕ) + 1, by omega⟩ = a := by
  have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
  simp [singularStandardScaledGenMatrix, hne]

@[simp] theorem singularStandardScaledGenMatrix_apply_of_not_mem {R : Type*} [Ring R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) {r : Fin n} (hr : (r : ℕ) ≠ i ∧ (r : ℕ) ≠ i + 1)
    (s : Fin n) :
    singularStandardScaledGenMatrix n t a c u i r s = if r = s then u else 0 := by
  have h0 : r ≠ ⟨i, by omega⟩ := fun h ↦ hr.1 (congrArg Fin.val h)
  have h1 : r ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h ↦ hr.2 (congrArg Fin.val h)
  simp [singularStandardScaledGenMatrix, h0, h1]

@[simp] theorem singularStandardScaledGenMatrix_apply_of_not_mem_right {R : Type*} [Ring R]
    (n : ℕ) (t a c u : R) (i : Fin (n - 1)) (r : Fin n) {s : Fin n}
    (hs : (s : ℕ) ≠ i ∧ (s : ℕ) ≠ i + 1) :
    singularStandardScaledGenMatrix n t a c u i r s = if r = s then u else 0 := by
  have h0 : s ≠ ⟨i, by omega⟩ := fun h ↦ hs.1 (congrArg Fin.val h)
  have h1 : s ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h ↦ hs.2 (congrArg Fin.val h)
  by_cases hr0 : r = ⟨i, by omega⟩
  · subst hr0; simp [singularStandardScaledGenMatrix, h0, h1, h0.symm]
  · by_cases hr1 : r = ⟨(i : ℕ) + 1, by omega⟩
    · subst hr1; simp [singularStandardScaledGenMatrix, h0, h1, h1.symm]
    · simp [singularStandardScaledGenMatrix, hr0, hr1]

private theorem localBlockMatrix_mulVec_single_eval {R : Type*} [Ring R] (n i : ℕ)
    (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) (k : Fin n) :
    localBlockMatrix n i hi M *ᵥ Pi.single k 1 =
      if (k : ℕ) = i then
        M 0 0 • Pi.single ⟨i, by omega⟩ 1 + M 1 0 • Pi.single ⟨i + 1, hi⟩ 1
      else if (k : ℕ) = i + 1 then
        M 0 1 • Pi.single ⟨i, by omega⟩ 1 + M 1 1 • Pi.single ⟨i + 1, hi⟩ 1
      else
        Pi.single k 1 := by
  ext r
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  · by_cases hk0 : (k : ℕ) = i
    · rw [show k = ⟨i, by omega⟩ from Fin.ext hk0]
      simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hr0 : r = ⟨i, by omega⟩
      · rw [hr0]; simp [Fin.ext_iff]
      · by_cases hr1 : r = ⟨i + 1, hi⟩
        · rw [hr1]; simp [Fin.ext_iff]
        · rw [localBlockMatrix_apply_of_not_mem n i hi _
            ⟨fun e ↦ hr0 (Fin.ext e), fun e ↦ hr1 (Fin.ext e)⟩]
          simp [hr0, hr1]
    · by_cases hk1 : (k : ℕ) = i + 1
      · rw [show k = ⟨i + 1, hi⟩ from Fin.ext hk1]
        simp only [↓reduceIte, Pi.single_apply]
        by_cases hr0 : r = ⟨i, by omega⟩
        · rw [hr0]; simp [Fin.ext_iff]
        · by_cases hr1 : r = ⟨i + 1, hi⟩
          · rw [hr1]; simp [Fin.ext_iff]
          · rw [localBlockMatrix_apply_of_not_mem n i hi _
              ⟨fun e ↦ hr0 (Fin.ext e), fun e ↦ hr1 (Fin.ext e)⟩]
            simp [hr0, hr1]
      · simp only [hk0, hk1, ↓reduceIte, Pi.single_apply]
        rw [localBlockMatrix_apply_of_not_mem_right n i hi _ r ⟨hk0, hk1⟩]
        simp
  · intro x _ hxk; simp [hxk]

private theorem entry_of_mulVec_single {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (b : Fin n) (v : Fin n → R)
    (hv : M *ᵥ Pi.single b 1 = v) (a : Fin n) : M a b = v a := by
  have h := congrFun hv a
  rw [congrFun (M.mulVec_single_one b) a, Matrix.col_apply] at h
  exact h

private theorem localBlockMatrix_apply_eq {R : Type*} [Ring R] (n i : ℕ)
    (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) (a b : Fin n) :
    localBlockMatrix n i hi M a b =
      if (b : ℕ) = i then
        if a = ⟨i, by omega⟩ then M 0 0 else if a = ⟨i + 1, hi⟩ then M 1 0 else 0
      else if (b : ℕ) = i + 1 then
        if a = ⟨i, by omega⟩ then M 0 1 else if a = ⟨i + 1, hi⟩ then M 1 1 else 0
      else if a = b then 1 else 0 := by
  rw [entry_of_mulVec_single _ b _ (localBlockMatrix_mulVec_single_eval n i hi M b)]
  by_cases hb0 : (b : ℕ) = i
  · by_cases ha0 : a = ⟨i, by omega⟩
    · simp [hb0, ha0]
    · by_cases ha1 : a = ⟨i + 1, hi⟩ <;> simp [hb0, ha0, ha1]
  · by_cases hb1 : (b : ℕ) = i + 1
    · by_cases ha0 : a = ⟨i, by omega⟩
      · simp [hb1, ha0]
      · by_cases ha1 : a = ⟨i + 1, hi⟩ <;> simp [hb1, ha0, ha1]
    · by_cases hab : a = b <;> simp [hb0, hb1, hab]

private theorem singularStandardScaledGenMatrix_eq_smul_add_localBlock {R : Type*} [Ring R]
    (n : ℕ) (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i =
      u • (1 : Matrix (Fin n) (Fin n) R) +
        localBlockMatrix n i (by omega) (singularStandardBlock t (a - u + 1) c) - 1 := by
  ext r s
  simp only [singularStandardScaledGenMatrix, Matrix.of_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    localBlockMatrix_apply_eq]
  split_ifs <;> simp_all [Fin.ext_iff] <;> abel

private theorem singularStandardScaledGenMatrix_eq_noncomm_form {R : Type*} [Ring R]
    (n : ℕ) (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i =
      u • (1 : Matrix (Fin n) (Fin n) R) +
        localBlockMatrix n i (by omega) (singularStandardBlock t (a + (-1 • u + 1)) c) - 1 := by
  rw [singularStandardScaledGenMatrix_eq_smul_add_localBlock]
  congr 3
  simp [sub_eq_add_neg, add_assoc]

@[simp] theorem singularStandardScaledGenMatrix_one {R : Type*} [Ring R] (n : ℕ) (t a c : R)
    (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c 1 i = singularStandardGenMatrix n t a c i := by
  rw [singularStandardScaledGenMatrix_eq_smul_add_localBlock, singularStandardGenMatrix_def]
  simp

private theorem singularStandardScaledGenMatrix_mul_inv {R : Type*} [CommRing R] (n : ℕ)
    (t a c : R) (u : Rˣ) (hdet : IsUnit (a ^ 2 - t * c ^ 2)) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c (u : R) i *
      singularStandardScaledGenMatrix n t (((hdet.unit⁻¹ : Rˣ) : R) * a)
        (-(((hdet.unit⁻¹ : Rˣ) : R) * c)) ((u⁻¹ : Rˣ) : R) i = 1 := by
  let dInv : R := ((hdet.unit⁻¹ : Rˣ) : R)
  have hd : (a ^ 2 - t * c ^ 2) * dInv = 1 := by
    rw [← hdet.unit_spec]
    exact Units.mul_inv hdet.unit
  let M₁ : Matrix (Fin 2) (Fin 2) R := singularStandardBlock t (a - (u : R) + 1) c
  let M₂ : Matrix (Fin 2) (Fin 2) R :=
    singularStandardBlock t (dInv * a - ((u⁻¹ : Rˣ) : R) + 1) (-(dInv * c))
  have h2x2 :
      ((u : R) - 1) • M₂ + (((u⁻¹ : Rˣ) : R) - 1) • M₁ + M₁ * M₂ =
        ((u : R) + ((u⁻¹ : Rˣ) : R) - (u : R) * ((u⁻¹ : Rˣ) : R)) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp only [M₁, M₂, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, singularStandardBlock_apply_zero_zero,
        singularStandardBlock_apply_zero_one, singularStandardBlock_apply_one_zero,
        singularStandardBlock_apply_one_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · linear_combination (norm := ring) hd
    · ring
    · ring
    · linear_combination (norm := ring) hd
  rw [singularStandardScaledGenMatrix_eq_smul_add_localBlock,
    singularStandardScaledGenMatrix_eq_smul_add_localBlock]
  have hrew :
      ((u : R) • (1 : Matrix (Fin n) (Fin n) R) + localBlockMatrix n i (by omega) M₁ - 1) *
        (((u⁻¹ : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R) +
          localBlockMatrix n i (by omega) M₂ - 1) =
      ((u : R) * ((u⁻¹ : Rˣ) : R) - (u : R) - ((u⁻¹ : Rˣ) : R) + 1) •
          (1 : Matrix (Fin n) (Fin n) R) +
        (((u : R) - 1) • localBlockMatrix n i (by omega) M₂ +
          (((u⁻¹ : Rˣ) : R) - 1) • localBlockMatrix n i (by omega) M₁ +
          localBlockMatrix n i (by omega) (M₁ * M₂)) := by
    rw [← localBlockMatrix_mul]
    noncomm_ring
    simp only [smul_smul, smul_neg, add_smul, smul_add, one_smul, neg_smul,
      show ((u⁻¹ : Rˣ) : R) * (u : R) = 1 from by exact_mod_cast u.inv_mul,
      show (u : R) * ((u⁻¹ : Rˣ) : R) = 1 from by exact_mod_cast u.mul_inv]
    abel_nf
  rw [hrew]
  have h00 := congrFun₂ h2x2 0 0
  have h01 := congrFun₂ h2x2 0 1
  have h10 := congrFun₂ h2x2 1 0
  have h11 := congrFun₂ h2x2 1 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    zero_ne_one, one_ne_zero, ↓reduceIte] at h00 h01 h10 h11
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    localBlockMatrix_apply_eq]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> try omega
  all_goals
    try simp only [h00, h01, h10, h11]
    rw [show (u : R) * ((u⁻¹ : Rˣ) : R) = 1 from by exact_mod_cast u.mul_inv]
    ring

private noncomputable def singularStandardScaledGenGL {R : Type*} [CommRing R] (n : ℕ)
    (t a c : R) (u : Rˣ) (hdet : IsUnit (a ^ 2 - t * c ^ 2)) (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := singularStandardScaledGenMatrix n t a c (u : R) i
  inv := singularStandardScaledGenMatrix n t (((hdet.unit⁻¹ : Rˣ) : R) * a)
    (-(((hdet.unit⁻¹ : Rˣ) : R) * c)) ((u⁻¹ : Rˣ) : R) i
  val_inv := singularStandardScaledGenMatrix_mul_inv n t a c u hdet i
  inv_val := mul_eq_one_comm.mp (singularStandardScaledGenMatrix_mul_inv n t a c u hdet i)

private theorem singularStandardScaledGenMatrix_tau_comm {R : Type*} [CommRing R] (n : ℕ)
    (t a c u : R) {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    singularStandardScaledGenMatrix n t a c u i *
      singularStandardScaledGenMatrix n t a c u j =
    singularStandardScaledGenMatrix n t a c u j *
      singularStandardScaledGenMatrix n t a c u i := by
  rw [singularStandardScaledGenMatrix_eq_noncomm_form,
    singularStandardScaledGenMatrix_eq_noncomm_form]
  have hcomm := localBlockMatrix_mul_comm n (i : ℕ) (j : ℕ) (by omega) (by omega) (Or.inl h)
    (singularStandardBlock t (a + (-1 • u + 1)) c)
    (singularStandardBlock t (a + (-1 • u + 1)) c)
  noncomm_ring
  rw [hcomm]
  simp only [smul_add]
  abel

private theorem singularStandardScaledGenMatrix_tau_sigma_comm {R : Type*} [CommRing R] (n : ℕ)
    (t a c u : R) {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    singularStandardScaledGenMatrix n t a c u i * standardGenMatrix n t j =
      standardGenMatrix n t j * singularStandardScaledGenMatrix n t a c u i := by
  rw [singularStandardScaledGenMatrix_eq_noncomm_form, standardGenMatrix_def]
  have hcomm := localBlockMatrix_mul_comm n (i : ℕ) (j : ℕ) (by omega) (by omega) h
    (singularStandardBlock t (a + (-1 • u + 1)) c) (standardBlock t)
  noncomm_ring
  rw [hcomm]
  abel

private theorem singularStandardScaledGenMatrix_tau_sigma_self {R : Type*} [CommRing R] (n : ℕ)
    (t a c u : R) (i : Fin (n - 1)) :
    singularStandardScaledGenMatrix n t a c u i * standardGenMatrix n t i =
      standardGenMatrix n t i * singularStandardScaledGenMatrix n t a c u i := by
  have h2x2 :
      singularStandardBlock t (a - u + 1) c * standardBlock t =
        standardBlock t * singularStandardBlock t (a - u + 1) c := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [singularStandardScaledGenMatrix_eq_smul_add_localBlock, standardGenMatrix_def]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  congr 1; congr 1
  rw [localBlockMatrix_mul, localBlockMatrix_mul, h2x2]

private theorem mul_localBlockMatrix_apply {R : Type*} [Semiring R] (n i : ℕ)
    (hi : i + 1 < n) (A : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin 2) (Fin 2) R)
    (r s : Fin n) :
    (A * localBlockMatrix n i hi M) r s =
      if (s : ℕ) = i then
        A r ⟨i, Nat.lt_of_succ_lt hi⟩ * M 0 0 + A r ⟨i + 1, hi⟩ * M 1 0
      else if (s : ℕ) = i + 1 then
        A r ⟨i, Nat.lt_of_succ_lt hi⟩ * M 0 1 + A r ⟨i + 1, hi⟩ * M 1 1
      else A r s := by
  rw [Matrix.mul_apply]
  by_cases hs0 : (s : ℕ) = i
  · simp only [hs0, ↓reduceIte]
    have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ hne.symm]
    · have hs_eq : s = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hs0
      subst hs_eq; simp
    · intro x _ hx
      have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
        ⟨fun e ↦ hx.1 (Fin.ext e), fun e ↦ hx.2 (Fin.ext e)⟩
      rw [localBlockMatrix_apply_of_not_mem n i hi M hx_not s]
      have hxs : x ≠ s := fun e ↦ hx_not.1 (e.symm ▸ hs0)
      simp [hxs]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hs0, ↓reduceIte]
    by_cases hs1 : (s : ℕ) = i + 1
    · simp only [hs1, ↓reduceIte]
      have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_add ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ hne.symm]
      · have hs_eq : s = ⟨i + 1, hi⟩ := Fin.ext hs1
        subst hs_eq; simp
      · intro x _ hx
        have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
          ⟨fun e ↦ hx.1 (Fin.ext e), fun e ↦ hx.2 (Fin.ext e)⟩
        rw [localBlockMatrix_apply_of_not_mem n i hi M hx_not s]
        have hxs : x ≠ s := fun e ↦ hx_not.2 (e.symm ▸ hs1)
        simp [hxs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hs1, ↓reduceIte]
      rw [Finset.sum_eq_single s]
      · rw [localBlockMatrix_apply_of_not_mem_right n i hi M s ⟨hs0, hs1⟩]; simp
      · intro x _ hxs
        rw [localBlockMatrix_apply_of_not_mem_right n i hi M x ⟨hs0, hs1⟩]
        simp [hxs]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem localBlockMatrix_mul_apply {R : Type*} [Semiring R] (n i : ℕ)
    (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) (A : Matrix (Fin n) (Fin n) R)
    (r s : Fin n) :
    (localBlockMatrix n i hi M * A) r s =
      if (r : ℕ) = i then
        M 0 0 * A ⟨i, Nat.lt_of_succ_lt hi⟩ s + M 0 1 * A ⟨i + 1, hi⟩ s
      else if (r : ℕ) = i + 1 then
        M 1 0 * A ⟨i, Nat.lt_of_succ_lt hi⟩ s + M 1 1 * A ⟨i + 1, hi⟩ s
      else A r s := by
  rw [Matrix.mul_apply]
  by_cases hr0 : (r : ℕ) = i
  · simp only [hr0, ↓reduceIte]
    have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ hne.symm]
    · have hr_eq : r = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hr0
      subst hr_eq; simp
    · intro x _ hx
      have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
        ⟨fun e ↦ hx.1 (Fin.ext e), fun e ↦ hx.2 (Fin.ext e)⟩
      rw [localBlockMatrix_apply_of_not_mem_right n i hi M r hx_not]
      have hrx : r ≠ x := fun e ↦ hx_not.1 (e ▸ hr0)
      simp [hrx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hr0, ↓reduceIte]
    by_cases hr1 : (r : ℕ) = i + 1
    · simp only [hr1, ↓reduceIte]
      have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_add ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ hne.symm]
      · have hr_eq : r = ⟨i + 1, hi⟩ := Fin.ext hr1
        subst hr_eq; simp
      · intro x _ hx
        have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
          ⟨fun e ↦ hx.1 (Fin.ext e), fun e ↦ hx.2 (Fin.ext e)⟩
        rw [localBlockMatrix_apply_of_not_mem_right n i hi M r hx_not]
        have hrx : r ≠ x := fun e ↦ hx_not.2 (e ▸ hr1)
        simp [hrx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · rw [localBlockMatrix_apply_of_not_mem n i hi M ⟨hr0, hr1⟩ r]; simp
      · intro x _ hxr
        rw [localBlockMatrix_apply_of_not_mem n i hi M ⟨hr0, hr1⟩ x]
        simp [Ne.symm hxr]
      · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem standardGenMatrix_adj_mul_apply {R : Type*} [Ring R] (n : ℕ) (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) (r s : Fin n) :
    (standardGenMatrix n t i * standardGenMatrix n t j) r s =
      if (r : ℕ) = i then
        if (s : ℕ) = i + 2 then t ^ 2 else 0
      else if (r : ℕ) = i + 1 then
        if (s : ℕ) = i then 1 else 0
      else if (r : ℕ) = i + 2 then
        if (s : ℕ) = i + 1 then 1 else 0
      else if r = s then 1 else 0 := by
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  rw [standardGenMatrix_def, standardGenMatrix_def, mul_localBlockMatrix_apply]
  simp only [hj_eq, localBlockMatrix_apply_eq, standardBlock_apply_zero_zero,
    standardBlock_apply_zero_one, standardBlock_apply_one_zero, standardBlock_apply_one_one,
    Fin.ext_iff]
  split_ifs <;> first | omega | noncomm_ring

private theorem standardGenMatrix_adj_mul_rev_apply {R : Type*} [Ring R] (n : ℕ) (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) (r s : Fin n) :
    (standardGenMatrix n t j * standardGenMatrix n t i) r s =
      if (r : ℕ) = i then
        if (s : ℕ) = i + 1 then t else 0
      else if (r : ℕ) = i + 1 then
        if (s : ℕ) = i + 2 then t else 0
      else if (r : ℕ) = i + 2 then
        if (s : ℕ) = i then 1 else 0
      else if r = s then 1 else 0 := by
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  rw [standardGenMatrix_def, standardGenMatrix_def, mul_localBlockMatrix_apply]
  simp only [hj_eq, localBlockMatrix_apply_eq, standardBlock_apply_zero_zero,
    standardBlock_apply_zero_one, standardBlock_apply_one_zero, standardBlock_apply_one_one,
    Fin.ext_iff]
  split_ifs <;> first | omega | noncomm_ring

private theorem singularStandardScaledGenMatrix_braid_tau_left {R : Type*} [CommRing R] (n : ℕ)
    (t a c u : R) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    standardGenMatrix n t i * standardGenMatrix n t j *
      singularStandardScaledGenMatrix n t a c u i =
    singularStandardScaledGenMatrix n t a c u j *
      standardGenMatrix n t i * standardGenMatrix n t j := by
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  rw [singularStandardScaledGenMatrix_eq_smul_add_localBlock,
    singularStandardScaledGenMatrix_eq_smul_add_localBlock]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  congr 1; congr 1
  set M := singularStandardBlock t (a - u + 1) c
  rw [Matrix.mul_assoc (localBlockMatrix _ _ _ M)]
  ext r s
  rw [mul_localBlockMatrix_apply, localBlockMatrix_mul_apply,
    standardGenMatrix_adj_mul_apply n t h, standardGenMatrix_adj_mul_apply n t h,
    standardGenMatrix_adj_mul_apply n t h, standardGenMatrix_adj_mul_apply n t h,
    standardGenMatrix_adj_mul_apply n t h]
  simp only [hj_eq, Fin.ext_iff]
  by_cases hr0 : (r : ℕ) = i <;> by_cases hr1 : (r : ℕ) = i + 1 <;>
    by_cases hr2 : (r : ℕ) = i + 2 <;> by_cases hs0 : (s : ℕ) = i <;>
    by_cases hs1 : (s : ℕ) = i + 1 <;> by_cases hs2 : (s : ℕ) = i + 2 <;>
    by_cases hrs : (r : ℕ) = (s : ℕ)
  all_goals try (exfalso; omega)
  all_goals split_ifs <;> first | (exfalso; omega) | ring

private theorem singularStandardScaledGenMatrix_braid_tau_right {R : Type*} [CommRing R] (n : ℕ)
    (t a c u : R) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    standardGenMatrix n t j * standardGenMatrix n t i *
      singularStandardScaledGenMatrix n t a c u j =
    singularStandardScaledGenMatrix n t a c u i *
      standardGenMatrix n t j * standardGenMatrix n t i := by
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  rw [singularStandardScaledGenMatrix_eq_smul_add_localBlock,
    singularStandardScaledGenMatrix_eq_smul_add_localBlock]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  congr 1; congr 1
  set M := singularStandardBlock t (a - u + 1) c
  rw [Matrix.mul_assoc (localBlockMatrix _ _ _ M)]
  ext r s
  rw [mul_localBlockMatrix_apply, localBlockMatrix_mul_apply,
    standardGenMatrix_adj_mul_rev_apply n t h, standardGenMatrix_adj_mul_rev_apply n t h,
    standardGenMatrix_adj_mul_rev_apply n t h, standardGenMatrix_adj_mul_rev_apply n t h,
    standardGenMatrix_adj_mul_rev_apply n t h]
  simp only [hj_eq, Fin.ext_iff]
  by_cases hr0 : (r : ℕ) = i <;> by_cases hr1 : (r : ℕ) = i + 1 <;>
    by_cases hr2 : (r : ℕ) = i + 2 <;> by_cases hs0 : (s : ℕ) = i <;>
    by_cases hs1 : (s : ℕ) = i + 1 <;> by_cases hs2 : (s : ℕ) = i + 2 <;>
    by_cases hrs : (r : ℕ) = (s : ℕ)
  all_goals try (exfalso; omega)
  all_goals split_ifs <;> first | (exfalso; omega) | ring

/-- The three-parameter family of representations `SB_n →* GL_n(R)` extending
`standardBraidRep n t`, acting on `τ_i` via `singularStandardScaledGenMatrix n t a c u i`. -/
noncomputable def singularStandardScaledBraidRep {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ)
    (a c : R) (u : Rˣ) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  SingularBraidGroup.lift
    (fun i ↦ standardBraidRep n t (TauCeti.BraidGroup.sigma i))
    (singularStandardScaledGenGL n (t : R) a c u hdet)
    (fun h ↦ by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
        TauCeti.BraidGroup.sigma_braid (Or.inl h)])
    (fun h ↦ by
      rw [← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl h)])
    (fun h ↦ Units.ext (singularStandardScaledGenMatrix_tau_comm n (t : R) a c (u : R) h))
    (fun h ↦ Units.ext (by
      simpa [singularStandardScaledGenGL] using
        singularStandardScaledGenMatrix_tau_sigma_comm n (t : R) a c (u : R) h))
    (fun i ↦ Units.ext (by
      simpa [singularStandardScaledGenGL] using
        singularStandardScaledGenMatrix_tau_sigma_self n (t : R) a c (u : R) i))
    (fun h ↦ Units.ext (by
      simpa [singularStandardScaledGenGL] using
        singularStandardScaledGenMatrix_braid_tau_left n (t : R) a c (u : R) h))
    (fun h ↦ Units.ext (by
      simpa [singularStandardScaledGenGL] using
        singularStandardScaledGenMatrix_braid_tau_right n (t : R) a c (u : R) h))

/-- The two-parameter local family of representations `SB_n →* GL_n(R)` extending
`standardBraidRep n t`, acting on `τ_i` via `singularStandardGenMatrix n t a c i`. -/
noncomputable def singularStandardBraidRep {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) (a c : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  singularStandardScaledBraidRep n t a c 1 hdet

/-- Unfolding lemma for `singularStandardBraidRep` across module boundaries. -/
theorem singularStandardBraidRep_def {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) (a c : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    singularStandardBraidRep n t a c hdet = singularStandardScaledBraidRep n t a c 1 hdet := by
  rfl

@[simp] theorem coe_singularStandardScaledBraidRep_sigma {R : Type*} [CommRing R] (n : ℕ)
    (t : Rˣ) (a c : R) (u : Rˣ) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (i : Fin (n - 1)) :
    (singularStandardScaledBraidRep n t a c u hdet (SingularBraidGroup.sigma i) :
      Matrix (Fin n) (Fin n) R) = standardGenMatrix n (t : R) i := by
  rw [singularStandardScaledBraidRep, SingularBraidGroup.lift_sigma, coe_standardBraidRep_sigma]

@[simp] theorem coe_singularStandardScaledBraidRep_tau {R : Type*} [CommRing R] (n : ℕ)
    (t : Rˣ) (a c : R) (u : Rˣ) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (i : Fin (n - 1)) :
    (singularStandardScaledBraidRep n t a c u hdet (SingularBraidGroup.tau i) :
      Matrix (Fin n) (Fin n) R) = singularStandardScaledGenMatrix n (t : R) a c (u : R) i := by
  rw [singularStandardScaledBraidRep, SingularBraidGroup.lift_tau]; rfl

@[simp] theorem coe_singularStandardBraidRep_sigma {R : Type*} [CommRing R] (n : ℕ)
    (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (i : Fin (n - 1)) :
    (singularStandardBraidRep n t a c hdet (SingularBraidGroup.sigma i) :
      Matrix (Fin n) (Fin n) R) = standardGenMatrix n (t : R) i := by
  rw [singularStandardBraidRep, coe_singularStandardScaledBraidRep_sigma]

@[simp] theorem coe_singularStandardBraidRep_tau {R : Type*} [CommRing R] (n : ℕ)
    (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (i : Fin (n - 1)) :
    (singularStandardBraidRep n t a c hdet (SingularBraidGroup.tau i) :
      Matrix (Fin n) (Fin n) R) = singularStandardGenMatrix n (t : R) a c i := by
  rw [singularStandardBraidRep, coe_singularStandardScaledBraidRep_tau, Units.val_one,
    singularStandardScaledGenMatrix_one]

/-- Every `singularStandardScaledBraidRep` extends `standardBraidRep n t`. -/
theorem isSingularBraidExtension_singularStandardScaledBraidRep {R : Type*} [CommRing R]
    (n : ℕ) (t : Rˣ) (a c : R) (u : Rˣ) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsSingularBraidExtension (standardBraidRep n t)
      (singularStandardScaledBraidRep n t a c u hdet) := by
  rw [isSingularBraidExtension_iff_sigma]; intro i
  rw [singularStandardScaledBraidRep, SingularBraidGroup.lift_sigma]

/-- Every `singularStandardBraidRep` extends `standardBraidRep n t`. -/
theorem isSingularBraidExtension_singularStandardBraidRep {R : Type*} [CommRing R]
    (n : ℕ) (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsSingularBraidExtension (standardBraidRep n t) (singularStandardBraidRep n t a c hdet) :=
  isSingularBraidExtension_singularStandardScaledBraidRep n t a c 1 hdet

/-- Every unscaled `singularStandardBraidRep` is homogeneous local. -/
theorem isHomogeneousSingularBraidRep_singularStandardBraidRep {R : Type*} [CommRing R]
    (n : ℕ) (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsHomogeneousSingularBraidRep (singularStandardBraidRep n t a c hdet) := by
  let M : Matrix.GeneralLinearGroup (Fin 2) R :=
    standardBraidRep 2 t (TauCeti.BraidGroup.sigma ⟨0, Nat.zero_lt_one⟩)
  let N : Matrix.GeneralLinearGroup (Fin 2) R :=
    singularStandardBraidRep 2 t a c hdet (SingularBraidGroup.tau ⟨0, Nat.zero_lt_one⟩)
  refine ⟨2, by omega, by omega, M, N, fun i ↦ ?_⟩
  have hM : (M : Matrix (Fin 2) (Fin 2) R) = standardBlock (t : R) := by
    rw [coe_standardBraidRep_sigma, standardGenMatrix_def]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [localBlockMatrix_apply_eq]
  have hN : (N : Matrix (Fin 2) (Fin 2) R) = singularStandardBlock (t : R) a c := by
    rw [coe_singularStandardBraidRep_tau, singularStandardGenMatrix_def]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [localBlockMatrix_apply_eq]
  rw [coe_singularStandardBraidRep_sigma, coe_singularStandardBraidRep_tau,
    generalLocalBlockMatrix_two_eq_localBlockMatrix,
    generalLocalBlockMatrix_two_eq_localBlockMatrix, hM, hN, standardGenMatrix_def,
    singularStandardGenMatrix_def]
  exact ⟨rfl, rfl⟩

/-! ### Classification for `n = 2` (Theorem 12) -/

private theorem standardGenMatrix_apply_eq {R : Type*} [Ring R] (n : ℕ) (t : R)
    (k : Fin (n - 1)) (a b : Fin n) :
    standardGenMatrix n t k a b =
      if (b : ℕ) = k then if a = ⟨(k : ℕ) + 1, by omega⟩ then 1 else 0
      else if (b : ℕ) = k + 1 then if a = ⟨k, by omega⟩ then t else 0
      else if a = b then 1 else 0 := by
  rw [standardGenMatrix_def, localBlockMatrix_apply_eq]
  simp only [standardBlock_apply_zero_zero, standardBlock_apply_zero_one,
    standardBlock_apply_one_zero, standardBlock_apply_one_one, Fin.ext_iff]
  split_ifs <;> first | omega | rfl

/-- **Theorem 12 (`n = 2`)**: Any representation `ρ' : SB_2 →* GL_2(R)` extending
`standardBraidRep 2 t` agrees with `standardBraidRep 2 t` on `σ_0` and maps `τ_0` to
`singularStandardBlock t a c` for some `a, c ∈ R`. -/
theorem singularBraidExtension_two_eq {R : Type*} [CommRing R] (t : Rˣ)
    {ρ' : SingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R}
    (hext : IsSingularBraidExtension (standardBraidRep 2 t) ρ') :
    ρ' (SingularBraidGroup.sigma 0) = standardBraidRep 2 t (TauCeti.BraidGroup.sigma 0) ∧
      ∃ a c : R,
        (ρ' (SingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R) =
          singularStandardBlock (t : R) a c := by
  refine ⟨hext.apply_sigma 0, ?_⟩
  let T : Matrix (Fin 2) (Fin 2) R :=
    (ρ' (SingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R)
  have hcomm : T * standardGenMatrix 2 (t : R) 0 = standardGenMatrix 2 (t : R) 0 * T := by
    have hrel := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) R ↦
      (g : Matrix (Fin 2) (Fin 2) R))
      (congrArg ρ' (SingularBraidGroup.tau_mul_sigma_self (0 : Fin 1)))
    simpa only [map_mul, Units.val_mul, hext.apply_sigma 0, coe_standardBraidRep_sigma] using hrel
  refine ⟨T 0 0, T 1 0, ?_⟩
  have h00 := congrFun₂ hcomm 0 0
  have h10 := congrFun₂ hcomm 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, standardGenMatrix_apply_eq] at h00 h10
  ext r s
  fin_cases r <;> fin_cases s <;> simp [T, h00, h10, mul_comm]

/-- Specialization of Theorem 12 (`n = 2`) to `R = ℤ[t^{± 1}]` (`LaurentPolynomial ℤ`). -/
theorem singularBraidExtensionLaurent_two_eq
    {ρ' : SingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ)}
    (hext : IsSingularBraidExtension (standardBraidRepLaurent 2) ρ') :
    ρ' (SingularBraidGroup.sigma 0) =
      standardBraidRepLaurent 2 (TauCeti.BraidGroup.sigma 0) ∧
      ∃ a c : LaurentPolynomial ℤ,
        (ρ' (SingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
          singularStandardBlock (laurentTUnit : LaurentPolynomial ℤ) a c := by
  rw [standardBraidRepLaurent_def] at hext ⊢
  exact singularBraidExtension_two_eq laurentTUnit hext


end Papers.arxiv_2504_09256

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Symmetry
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical Mesh-Pattern, Record-Stirling, and Conjecture Bridge (`arXiv:2506.23148`)

Paper-local bridge inside `namespace Papers.arxiv_2506_23148` connecting the canonical
`Combinatorics.MeshPattern` and `Equiv.Perm` record statistics carriers from `PaperLib` and
`Nat.stirlingFirst` from `Mathlib` to the shading-indexed `(123, 132)` joint-distribution API,
`ℕ`-valued bivariate generating polynomials `jointDistPoly`, Stirling record counts and
Chu–Vandermonde convolution, and the four Section 7 open-conjecture predicates of Lv and Zhang
(`arXiv:2506.23148`).
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### `Finset (ℕ × ℕ)` mesh-pattern constructor and shading transpose -/

/-- Construct a canonical `Combinatorics.MeshPattern` `(τ, R)` from a finite set of `ℕ × ℕ` grid
box coordinates, retaining those in `{0, ..., τ.size}²`. -/
@[expose] def ofBoxSet (τ : PatternPerm) (R : Finset (ℕ × ℕ)) : MeshPattern where
  pattern := τ
  shaded := Finset.univ.filter fun b ↦ (b.1.val, b.2.val) ∈ R

@[simp] theorem pattern_ofBoxSet (τ : PatternPerm) (R : Finset (ℕ × ℕ)) :
    (ofBoxSet τ R).pattern = τ := rfl

@[simp] theorem mem_shaded_ofBoxSet {τ : PatternPerm} {R : Finset (ℕ × ℕ)}
    {b : Fin (τ.size + 1) × Fin (τ.size + 1)} :
    b ∈ (ofBoxSet τ R).shaded ↔ (b.1.val, b.2.val) ∈ R := by
  change b ∈ Finset.univ.filter (fun c : Fin (τ.size + 1) × Fin (τ.size + 1) ↦
    (c.1.val, c.2.val) ∈ R) ↔ _
  simp

/-- Transpose `{(y, x) | (x, y) ∈ R}` of a finite box-shading set `R ⊆ ℕ × ℕ`. -/
@[expose] def transposeShading (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  R.image Prod.swap

@[simp] theorem mem_transposeShading {R : Finset (ℕ × ℕ)} {b : ℕ × ℕ} :
    b ∈ transposeShading R ↔ (b.2, b.1) ∈ R := by
  simp only [transposeShading, Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a, c, hac, rfl⟩; exact hac
  · intro hb; exact ⟨b.2, b.1, hb, Prod.mk.eta⟩

@[simp] theorem transposeShading_transposeShading (R : Finset (ℕ × ℕ)) :
    transposeShading (transposeShading R) = R := by
  ext ⟨x, y⟩; simp

/-- Group-theoretic inverse of `(τ, R)` is `(τ⁻¹, transposeShading R)`. -/
theorem inv_ofBoxSet (τ : PatternPerm) (R : Finset (ℕ × ℕ)) :
    (ofBoxSet τ R).inv = ofBoxSet τ.inv (transposeShading R) := by
  let S : Finset (Fin (τ.size + 1) × Fin (τ.size + 1)) :=
    Finset.univ.filter fun c ↦ (c.1.val, c.2.val) ∈ R
  have hsh : S.map (invBoxEquiv τ.size).toEmbedding =
      Finset.univ.filter fun c : Fin (τ.size + 1) × Fin (τ.size + 1) ↦
        (c.1.val, c.2.val) ∈ transposeShading R := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_transposeShading, Prod.exists, invBoxEquiv_apply, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hab, h1, h2⟩ ↦ h1 ▸ h2 ▸ hab, fun hxy ↦ ⟨y, x, hxy, rfl, rfl⟩⟩
  exact MeshPattern.mk_eq_mk_iff.mpr hsh

/-- Group-theoretic inverse of `(123, R)` is `(123, transposeShading R)`. -/
theorem inv_ofBoxSet_perm123 (R : Finset (ℕ × ℕ)) :
    (ofBoxSet perm123 R).inv = ofBoxSet perm123 (transposeShading R) := by
  rw [inv_ofBoxSet, PatternPerm.inv_perm123]

/-- Group-theoretic inverse of `(132, R)` is `(132, transposeShading R)`. -/
theorem inv_ofBoxSet_perm132 (R : Finset (ℕ × ℕ)) :
    (ofBoxSet perm132 R).inv = ofBoxSet perm132 (transposeShading R) := by
  rw [inv_ofBoxSet, PatternPerm.inv_perm132]

/-! ### Dihedral count helpers and `ℕ`-valued joint generating polynomial -/

theorem meshCount_mul_revPerm {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : MeshPattern) :
    (ω * Fin.revPerm).meshCount p = ω.meshCount p.reverse := by
  simpa [MeshPattern.reverse_reverse] using
    Equiv.Perm.meshCount_reverse (ω := ω) (p := p.reverse)

theorem meshCount_revPerm_mul {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : MeshPattern) :
    (Fin.revPerm * ω).meshCount p = ω.meshCount p.complement := by
  simpa [MeshPattern.complement_complement] using
    Equiv.Perm.meshCount_complement (ω := ω) (p := p.complement)

theorem meshCount_inv_apply {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : MeshPattern) :
    ω⁻¹.meshCount p = ω.meshCount p.inv := by
  simpa [MeshPattern.inv_inv] using
    Equiv.Perm.meshCount_inv (ω := ω) (p := p.inv)

theorem jointMeshCount_zero (q₁ q₂ : MeshPattern) (k ℓ : ℕ) :
    jointMeshCount 0 q₁ q₂ k ℓ = if k = 0 ∧ ℓ = 0 then 1 else 0 := by
  simp only [jointMeshCount_def, Equiv.Perm.meshCount_zero]
  split_ifs with h
  · have hfilt : Finset.univ.filter
        (fun _ : Equiv.Perm (Fin 0) ↦ (0 : ℕ) = k ∧ (0 : ℕ) = ℓ) = Finset.univ := by
      ext ω; simp [h.1, h.2]
    rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]
  · have hfilt : Finset.univ.filter
        (fun _ : Equiv.Perm (Fin 0) ↦ (0 : ℕ) = k ∧ (0 : ℕ) = ℓ) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun heq ↦ h ⟨heq.1.symm, heq.2.symm⟩
    rw [hfilt, Finset.card_empty]

theorem jointMeshCount_reverse (n : ℕ) (q₁ q₂ : MeshPattern) (k ℓ : ℕ) :
    jointMeshCount n q₁.reverse q₂.reverse k ℓ = jointMeshCount n q₁ q₂ k ℓ :=
  ((sameJointDist_def _ _ _ _).mp (sameJointDist_reverse q₁ q₂) n k ℓ).symm

theorem jointMeshCount_complement (n : ℕ) (q₁ q₂ : MeshPattern) (k ℓ : ℕ) :
    jointMeshCount n q₁.complement q₂.complement k ℓ = jointMeshCount n q₁ q₂ k ℓ :=
  ((sameJointDist_def _ _ _ _).mp (sameJointDist_complement q₁ q₂) n k ℓ).symm

theorem jointMeshCount_inv (n : ℕ) (q₁ q₂ : MeshPattern) (k ℓ : ℕ) :
    jointMeshCount n q₁.inv q₂.inv k ℓ = jointMeshCount n q₁ q₂ k ℓ :=
  ((sameJointDist_def _ _ _ _).mp (sameJointDist_inv q₁ q₂) n k ℓ).symm

/-- Bivariate joint-distribution generating polynomial in `MvPolynomial (Fin 2) ℕ`:
`∑_{ω ∈ Sₙ} X₀^(occ(q₁, ω)) * X₁^(occ(q₂, ω))`. -/
noncomputable def jointDistPoly (n : ℕ) (q₁ q₂ : MeshPattern) : MvPolynomial (Fin 2) ℕ :=
  ∑ ω : Equiv.Perm (Fin n),
    MvPolynomial.X (0 : Fin 2) ^ ω.meshCount q₁ *
      MvPolynomial.X (1 : Fin 2) ^ ω.meshCount q₂

theorem jointDistPoly_def (n : ℕ) (q₁ q₂ : MeshPattern) :
    jointDistPoly n q₁ q₂ =
      ∑ ω : Equiv.Perm (Fin n),
        MvPolynomial.X (0 : Fin 2) ^ ω.meshCount q₁ *
          MvPolynomial.X (1 : Fin 2) ^ ω.meshCount q₂ := by rfl

private lemma monomial_eq_X_pow_mul_X_pow (k ℓ : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) (1 : ℕ) =
      (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ ℓ :
        MvPolynomial (Fin 2) ℕ) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma coeff_X_pow_mul_X_pow (a b k ℓ : ℕ) :
    (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b :
        MvPolynomial (Fin 2) ℕ).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
      if a = k ∧ b = ℓ then 1 else 0 := by
  rw [← monomial_eq_X_pow_mul_X_pow a b, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ ↔ a = k ∧ b = ℓ := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp [hiff]

@[simp] theorem coeff_jointDistPoly (n : ℕ) (q₁ q₂ : MeshPattern) (k ℓ : ℕ) :
    (jointDistPoly n q₁ q₂).coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ) =
      jointMeshCount n q₁ q₂ k ℓ := by
  rw [jointDistPoly_def, MvPolynomial.coeff_sum, jointMeshCount_def,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ coeff_X_pow_mul_X_pow _ _ _ _

theorem jointDistPoly_eq_sum_bounds (n : ℕ) (q₁ q₂ : MeshPattern) (K L : ℕ)
    (hK : ∀ ω : Equiv.Perm (Fin n), ω.meshCount q₁ ≤ K)
    (hL : ∀ ω : Equiv.Perm (Fin n), ω.meshCount q₂ ≤ L) :
    jointDistPoly n q₁ q₂ =
      ∑ k ∈ Finset.range (K + 1), ∑ ℓ ∈ Finset.range (L + 1),
        (jointMeshCount n q₁ q₂ k ℓ : MvPolynomial (Fin 2) ℕ) *
          MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ ℓ := by
  rw [jointDistPoly_def]
  have hpart :
      (Finset.univ : Finset (Equiv.Perm (Fin n))) =
        (Finset.range (K + 1) ×ˢ Finset.range (L + 1)).biUnion fun kl ↦
          Finset.univ.filter
            (fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount q₁ = kl.1 ∧ ω.meshCount q₂ = kl.2) := by
    ext ω
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter, true_and, true_iff]
    exact ⟨⟨ω.meshCount q₁, ω.meshCount q₂⟩,
      ⟨Nat.lt_succ_of_le (hK ω), Nat.lt_succ_of_le (hL ω)⟩, rfl, rfl⟩
  have hsum :
      ∑ ω ∈ (Finset.range (K + 1) ×ˢ Finset.range (L + 1)).biUnion (fun kl ↦
          Finset.univ.filter
            (fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount q₁ = kl.1 ∧ ω.meshCount q₂ = kl.2)),
          (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount q₁ *
            MvPolynomial.X (1 : Fin 2) ^ ω.meshCount q₂ : MvPolynomial (Fin 2) ℕ) =
        ∑ kl ∈ Finset.range (K + 1) ×ˢ Finset.range (L + 1),
          ∑ ω ∈ Finset.univ.filter
              (fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount q₁ = kl.1 ∧ ω.meshCount q₂ = kl.2),
            (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount q₁ *
              MvPolynomial.X (1 : Fin 2) ^ ω.meshCount q₂ : MvPolynomial (Fin 2) ℕ) := by
    refine Finset.sum_biUnion fun x _ y _ hxy s hxs hys ω hω ↦ ?_
    have hx := (Finset.mem_filter.mp (hxs hω)).2
    have hy := (Finset.mem_filter.mp (hys hω)).2
    exact absurd (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2)) hxy
  rw [hpart, hsum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hcongr :
      ∑ ω ∈ Finset.univ.filter
          (fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount q₁ = k ∧ ω.meshCount q₂ = ℓ),
          (MvPolynomial.X (0 : Fin 2) ^ ω.meshCount q₁ *
            MvPolynomial.X (1 : Fin 2) ^ ω.meshCount q₂ : MvPolynomial (Fin 2) ℕ) =
        ∑ _ω ∈ Finset.univ.filter
            (fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount q₁ = k ∧ ω.meshCount q₂ = ℓ),
          (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ ℓ :
            MvPolynomial (Fin 2) ℕ) := by
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hw := (Finset.mem_filter.mp hω).2
    rw [hw.1, hw.2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, jointMeshCount_def, mul_assoc]

theorem sameJointDist_iff_jointDistPoly_eq (p₁ p₂ q₁ q₂ : MeshPattern) :
    SameJointDist p₁ p₂ q₁ q₂ ↔ ∀ n : ℕ, jointDistPoly n p₁ p₂ = jointDistPoly n q₁ q₂ := by
  rw [sameJointDist_def]
  constructor
  · intro h n
    have hK : ∀ ω : Equiv.Perm (Fin n),
        ω.meshCount p₁ ≤ max (n.choose p₁.pattern.size) (n.choose q₁.pattern.size) :=
      fun ω ↦ (ω.meshCount_le_choose p₁).trans (le_max_left _ _)
    have hK' : ∀ ω : Equiv.Perm (Fin n),
        ω.meshCount q₁ ≤ max (n.choose p₁.pattern.size) (n.choose q₁.pattern.size) :=
      fun ω ↦ (ω.meshCount_le_choose q₁).trans (le_max_right _ _)
    have hL : ∀ ω : Equiv.Perm (Fin n),
        ω.meshCount p₂ ≤ max (n.choose p₂.pattern.size) (n.choose q₂.pattern.size) :=
      fun ω ↦ (ω.meshCount_le_choose p₂).trans (le_max_left _ _)
    have hL' : ∀ ω : Equiv.Perm (Fin n),
        ω.meshCount q₂ ≤ max (n.choose p₂.pattern.size) (n.choose q₂.pattern.size) :=
      fun ω ↦ (ω.meshCount_le_choose q₂).trans (le_max_right _ _)
    rw [jointDistPoly_eq_sum_bounds n p₁ p₂ _ _ hK hL,
      jointDistPoly_eq_sum_bounds n q₁ q₂ _ _ hK' hL']
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [h n k ℓ]
  · intro h n k ℓ
    have hcoef := congrArg
      (fun P : MvPolynomial (Fin 2) ℕ ↦
        P.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 ℓ)) (h n)
    simpa [coeff_jointDistPoly] using hcoef

/-! ### Shading-indexed `(123, 132)` joint-equidistribution relations and transpose duality -/

/-- Joint equidistribution of `(123, R)` and `(132, R)` with common shading `R`. -/
def IsJointlyEquidistributed123And132 (R : Finset (ℕ × ℕ)) : Prop :=
  IsJointEquidistributed (ofBoxSet perm123 R) (ofBoxSet perm132 R)

theorem isJointlyEquidistributed123And132_iff (R : Finset (ℕ × ℕ)) :
    IsJointlyEquidistributed123And132 R ↔
      IsJointEquidistributed (ofBoxSet perm123 R) (ofBoxSet perm132 R) :=
  Iff.rfl

/-- Shared joint distribution between the `(123, 132)` mesh-pattern pairs shaded by `R` and `S`. -/
def SameJointDistribution123And132 (R S : Finset (ℕ × ℕ)) : Prop :=
  SameJointDist
    (ofBoxSet perm123 R) (ofBoxSet perm132 R)
    (ofBoxSet perm123 S) (ofBoxSet perm132 S)

theorem sameJointDistribution123And132_iff (R S : Finset (ℕ × ℕ)) :
    SameJointDistribution123And132 R S ↔
      SameJointDist
        (ofBoxSet perm123 R) (ofBoxSet perm132 R)
        (ofBoxSet perm123 S) (ofBoxSet perm132 S) :=
  Iff.rfl

/-- `(123, R)` and `(132, R)` share the same joint distribution as
`(123, transposeShading R)` and `(132, transposeShading R)`. -/
theorem sameJointDistribution123And132_transposeShading {R : Finset (ℕ × ℕ)} :
    SameJointDistribution123And132 R (transposeShading R) := by
  rw [sameJointDistribution123And132_iff, ← inv_ofBoxSet_perm123, ← inv_ofBoxSet_perm132]
  exact sameJointDist_inv _ _

/-- `(123, transposeShading R)` and `(132, transposeShading R)` are jointly equidistributed iff
`(123, R)` and `(132, R)` are jointly equidistributed. -/
theorem isJointlyEquidistributed123And132_transposeShading_iff {R : Finset (ℕ × ℕ)} :
    IsJointlyEquidistributed123And132 (transposeShading R) ↔
      IsJointlyEquidistributed123And132 R := by
  rw [isJointlyEquidistributed123And132_iff, isJointlyEquidistributed123And132_iff,
    ← inv_ofBoxSet_perm123, ← inv_ofBoxSet_perm132, isJointEquidistributed_inv_iff]

/-! ### Stirling Chu–Vandermonde identity and record enumeration on `Equiv.Perm` -/

private lemma stirlingFirst_succ_eq_zero_or_rec (n m : ℕ) :
    Nat.stirlingFirst (n + 1) m =
      n * Nat.stirlingFirst n m + (if m = 0 then 0 else Nat.stirlingFirst n (m - 1)) := by
  cases m with
  | zero => cases n <;> simp
  | succ m => simp [Nat.stirlingFirst_succ_succ]

private lemma sum_choose_mul_stirlingFirst_step (n k l : ℕ) :
    ∑ i ∈ Finset.range (n + 2),
        (n + 1).choose i * i.stirlingFirst l * (n + 1 - i).stirlingFirst k =
      n * ∑ i ∈ Finset.range (n + 1),
          n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k +
        (if l = 0 then 0 else
          ∑ i ∈ Finset.range (n + 1),
            n.choose i * i.stirlingFirst (l - 1) * (n - i).stirlingFirst k) +
        (if k = 0 then 0 else
          ∑ i ∈ Finset.range (n + 1),
            n.choose i * i.stirlingFirst l * (n - i).stirlingFirst (k - 1)) := by
  have hsplit :
      ∑ i ∈ Finset.range (n + 2),
          (n + 1).choose i * i.stirlingFirst l * (n + 1 - i).stirlingFirst k =
        ∑ i ∈ Finset.range (n + 1),
            n.choose i * i.stirlingFirst l * (n + 1 - i).stirlingFirst k +
          ∑ i ∈ Finset.range (n + 1),
            n.choose i * (i + 1).stirlingFirst l * (n - i).stirlingFirst k := by
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.sub_self, add_assoc]
    have hmid :
        ∑ i ∈ Finset.range n,
            (n + 1).choose (i + 1) * (i + 1).stirlingFirst l *
              (n + 1 - (i + 1)).stirlingFirst k =
          ∑ i ∈ Finset.range n,
              n.choose (i + 1) * (i + 1).stirlingFirst l * (n - i).stirlingFirst k +
            ∑ i ∈ Finset.range n,
              n.choose i * (i + 1).stirlingFirst l * (n - i).stirlingFirst k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      ring
    rw [hmid, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, one_mul, Nat.choose_self, Nat.sub_zero, Nat.sub_self]
    simp_rw [Nat.succ_sub_succ]
    ring
  rw [hsplit]
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
          n.choose i * i.stirlingFirst l * (n + 1 - i).stirlingFirst k =
        ∑ i ∈ Finset.range (n + 1),
            (n - i) * (n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k) +
          (if k = 0 then 0 else
            ∑ i ∈ Finset.range (n + 1),
              n.choose i * i.stirlingFirst l * (n - i).stirlingFirst (k - 1)) := by
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 - i = (n - i) + 1 by omega, Nat.stirlingFirst_succ_zero, mul_zero]
      cases hni : n - i with
      | zero => simp
      | succ m => simp [Nat.stirlingFirst_succ_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 - i = (n - i) + 1 by omega, stirlingFirst_succ_eq_zero_or_rec (n - i) k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      ring
  have h2 :
      ∑ i ∈ Finset.range (n + 1),
          n.choose i * (i + 1).stirlingFirst l * (n - i).stirlingFirst k =
        ∑ i ∈ Finset.range (n + 1),
            i * (n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k) +
          (if l = 0 then 0 else
            ∑ i ∈ Finset.range (n + 1),
              n.choose i * i.stirlingFirst (l - 1) * (n - i).stirlingFirst k) := by
    by_cases hl : l = 0
    · subst hl
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.stirlingFirst_succ_zero, mul_zero, zero_mul]
      cases i with
      | zero => simp
      | succ m => simp [Nat.stirlingFirst_succ_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stirlingFirst_succ_eq_zero_or_rec i l, ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      ring
  have hcomb :
      ∑ i ∈ Finset.range (n + 1),
          (n - i) * (n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k) +
        ∑ i ∈ Finset.range (n + 1),
          i * (n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k) =
        n * ∑ i ∈ Finset.range (n + 1),
          n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← add_mul, Nat.sub_add_cancel hi']
  rw [h1, h2]
  linarith

/-- Chu–Vandermonde convolution identity for unsigned Stirling numbers of the first kind. -/
theorem sum_choose_mul_stirlingFirst (n k l : ℕ) :
    ∑ i ∈ Finset.range (n + 1), n.choose i * i.stirlingFirst l * (n - i).stirlingFirst k =
      (k + l).choose k * n.stirlingFirst (k + l) := by
  induction n generalizing k l with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, one_mul,
      Nat.sub_zero]
    cases k with
    | zero => cases l <;> simp
    | succ k =>
      cases l with
      | zero => simp
      | succ l =>
        rw [Nat.stirlingFirst_zero_succ, Nat.stirlingFirst_zero_succ, mul_zero,
          Nat.stirlingFirst_eq_zero_of_lt (by omega : 0 < k + 1 + (l + 1)), mul_zero]
  | succ n ih =>
    rw [sum_choose_mul_stirlingFirst_step, ih k l]
    cases k with
    | zero =>
      cases l with
      | zero => cases n <;> simp
      | succ l =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          zero_add, ih 0 l, Nat.choose_zero_right, one_mul, add_zero, Nat.stirlingFirst_succ_succ]
    | succ k =>
      cases l with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          add_zero, ih k 0, Nat.choose_self, one_mul, Nat.stirlingFirst_succ_succ]
      | succ l =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          ih (k + 1) l, ih k (l + 1)]
        have hkl : k + 1 + l = k + (l + 1) := by omega
        have hkl' : k + 1 + (l + 1) = (k + (l + 1)) + 1 := by omega
        have hch : (k + 1 + (l + 1)).choose (k + 1) =
            (k + 1 + l).choose (k + 1) + (k + (l + 1)).choose k := by
          rw [hkl', ← hkl, Nat.choose_succ_succ, add_comm]
        rw [hkl', Nat.stirlingFirst_succ_succ, ← hkl', hch, hkl]
        ring

/-- Symmetric form of the Chu–Vandermonde identity for unsigned Stirling numbers of the first
kind. -/
theorem sum_choose_mul_stirlingFirst_symm (n k l : ℕ) :
    ∑ i ∈ Finset.range (n + 1), n.choose i * i.stirlingFirst k * (n - i).stirlingFirst l =
      (k + l).choose k * n.stirlingFirst (k + l) := by
  rw [sum_choose_mul_stirlingFirst, add_comm l k, Nat.choose_symm_add]

private def insertZeroPerm {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr σ).trans (finSuccEquiv n).symm)

private lemma insertZeroPerm_apply_self {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertZeroPerm p σ p = 0 := by
  simp [insertZeroPerm, finSuccEquiv'_at]

private lemma insertZeroPerm_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (j : Fin n) :
    insertZeroPerm p σ (p.succAbove j) = (σ j).succ := by
  simp [insertZeroPerm, finSuccEquiv'_succAbove]

private lemma insertZeroPerm_bijective (n : ℕ) :
    Function.Bijective
      (fun x : Fin (n + 1) × Equiv.Perm (Fin n) ↦ insertZeroPerm x.1 x.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, σ₁⟩ ⟨p₂, σ₂⟩ h
    dsimp only at h
    have hp : p₁ = p₂ := by
      have h0 : insertZeroPerm p₁ σ₁ p₁ = insertZeroPerm p₂ σ₂ p₂ := by
        rw [insertZeroPerm_apply_self, insertZeroPerm_apply_self]
      rw [h] at h0
      exact (insertZeroPerm p₂ σ₂).injective h0
    subst hp
    refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    have hj := congrFun (congrArg DFunLike.coe h) (p₁.succAbove j)
    rw [insertZeroPerm_apply_succAbove, insertZeroPerm_apply_succAbove] at hj
    exact Fin.succ_injective _ hj
  · intro ω
    let p : Fin (n + 1) := ω.symm 0
    let τ : Equiv.Perm (Option (Fin n)) :=
      (finSuccEquiv' p).symm.trans (ω.trans (finSuccEquiv n))
    have hnone : τ none = none := by
      change finSuccEquiv n (ω ((finSuccEquiv' p).symm none)) = none
      rw [finSuccEquiv'_symm_none]
      simp [p]
    let σ : Equiv.Perm (Fin n) := (Equiv.Perm.decomposeOption τ).2
    have hτ : τ = Equiv.optionCongr σ := by
      have hd := Equiv.Perm.decomposeOption.symm_apply_apply τ
      have h1 : (Equiv.Perm.decomposeOption τ).1 = none := by
        change τ none = none; exact hnone
      rw [← hd, Equiv.Perm.decomposeOption_symm_apply]
      dsimp only [σ]
      rw [h1, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
    refine ⟨⟨p, σ⟩, Equiv.ext fun x ↦ ?_⟩
    change (finSuccEquiv n).symm (Equiv.optionCongr σ (finSuccEquiv' p x)) = ω x
    rw [← hτ]
    simp [τ]

private lemma isRightToLeftMaxAt_insertZeroPerm_succAbove {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (insertZeroPerm p σ).IsRightToLeftMaxAt (p.succAbove j) ↔ σ.IsRightToLeftMaxAt j := by
  simp only [Equiv.Perm.isRightToLeftMaxAt_def]
  constructor
  · intro h k hk
    have hlt := h (p.succAbove k) (p.succAbove_lt_succAbove_iff.mpr hk)
    rw [insertZeroPerm_apply_succAbove, insertZeroPerm_apply_succAbove, Fin.succ_lt_succ_iff] at hlt
    exact hlt
  · intro h y hy
    by_cases hyp : y = p
    · subst hyp
      rw [insertZeroPerm_apply_self, insertZeroPerm_apply_succAbove]
      exact Fin.succ_pos _
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hyp
      rw [insertZeroPerm_apply_succAbove, insertZeroPerm_apply_succAbove, Fin.succ_lt_succ_iff]
      exact h k (p.succAbove_lt_succAbove_iff.mp hy)

private lemma isRightToLeftMaxAt_insertZeroPerm_self_iff {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    (insertZeroPerm p σ).IsRightToLeftMaxAt p ↔ p = Fin.last n := by
  constructor
  · intro h
    by_contra hne
    have hlt : p < Fin.last n := lt_of_le_of_ne (Fin.le_last p) hne
    have h0 := h (Fin.last n) hlt
    rw [insertZeroPerm_apply_self] at h0
    exact Fin.not_lt_zero _ h0
  · rintro rfl
    rw [Equiv.Perm.isRightToLeftMaxAt_def]
    intro j hj
    exact absurd hj (not_lt.mpr (Fin.le_last j))

private lemma rmax_insertZeroPerm {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (insertZeroPerm p σ).rmax = σ.rmax + if p = Fin.last n then 1 else 0 := by
  rw [Equiv.Perm.rmax_def, Equiv.Perm.rmaxSet_def, Equiv.Perm.rmax_def, Equiv.Perm.rmaxSet_def]
  let S := Finset.univ.filter (insertZeroPerm p σ).IsRightToLeftMaxAt
  have hpart : #S = #{y ∈ S | y = p} + #{y ∈ S | y ≠ p} :=
    (Finset.card_filter_add_card_filter_not (s := S) (· = p)).symm
  have hself : #{y ∈ S | y = p} = if p = Fin.last n then 1 else 0 := by
    by_cases hp : p = Fin.last n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have heq : S.filter (· = p) = {p} := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2,
          fun h ↦ ⟨h ▸ (isRightToLeftMaxAt_insertZeroPerm_self_iff p σ).mpr hp, h⟩⟩
      rw [heq, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro y hy hyeq
      have hpy : (insertZeroPerm p σ).IsRightToLeftMaxAt p :=
        hyeq ▸ (Finset.mem_filter.mp hy).2
      exact hp ((isRightToLeftMaxAt_insertZeroPerm_self_iff p σ).mp hpy)
  have hrest : #{y ∈ S | y ≠ p} = #{j : Fin n | σ.IsRightToLeftMaxAt j} := by
    symm
    refine Finset.card_bij (fun j _ ↦ p.succAbove j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) fun y hy ↦ ?_
    · rw [Finset.mem_filter] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isRightToLeftMaxAt_insertZeroPerm_succAbove p σ j).mpr hj.2⟩, p.succAbove_ne j⟩
    · rw [Finset.mem_filter] at hy
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy.2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isRightToLeftMaxAt_insertZeroPerm_succAbove p σ j).mp
          (Finset.mem_filter.mp hy.1).2⟩, rfl⟩
  change #S = _
  rw [hpart, hself, hrest, add_comm]

/-- Number of permutations in `Equiv.Perm (Fin n)` with `k` right-to-left maxima equals
`n.stirlingFirst k`. -/
theorem card_filter_rmax_eq (n k : ℕ) :
    #{ω : Equiv.Perm (Fin n) | ω.rmax = k} = n.stirlingFirst k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h : Finset.univ.filter (fun ω : Equiv.Perm (Fin 0) ↦ ω.rmax = 0) = Finset.univ := by
        ext ω; simp [Equiv.Perm.rmax_zero]
      rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero,
        Nat.stirlingFirst_zero]
    | succ k =>
      have h : Finset.univ.filter (fun ω : Equiv.Perm (Fin 0) ↦ ω.rmax = k + 1) = ∅ := by
        ext ω; simp [Equiv.Perm.rmax_zero]
      rw [h, Finset.card_empty, Nat.stirlingFirst_zero_succ]
  | succ n ih =>
    let e : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
      Equiv.ofBijective _ (insertZeroPerm_bijective n)
    have hcard :
        #{ω : Equiv.Perm (Fin (n + 1)) | ω.rmax = k} =
          #{x : Fin (n + 1) × Equiv.Perm (Fin n) |
            x.2.rmax + (if x.1 = Fin.last n then 1 else 0) = k} := by
      symm
      refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) fun ω hω ↦ ?_
      · rw [Finset.mem_filter] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (insertZeroPerm x.1 x.2).rmax = k
        rw [rmax_insertZeroPerm]
        exact hx.2
      · refine ⟨e.symm ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply ω⟩
        have hEq : insertZeroPerm (e.symm ω).1 (e.symm ω).2 = ω := e.apply_symm_apply ω
        rw [← rmax_insertZeroPerm, hEq]
        exact (Finset.mem_filter.mp hω).2
    rw [hcard]
    let T := Finset.univ.filter fun x : Fin (n + 1) × Equiv.Perm (Fin n) ↦
      x.2.rmax + (if x.1 = Fin.last n then 1 else 0) = k
    have hsplit : #T = #{x ∈ T | x.1 = Fin.last n} + #{x ∈ T | x.1 ≠ Fin.last n} :=
      (Finset.card_filter_add_card_filter_not (s := T) (fun x ↦ x.1 = Fin.last n)).symm
    have hlast : #{x ∈ T | x.1 = Fin.last n} =
        #{σ : Equiv.Perm (Fin n) | σ.rmax + 1 = k} := by
      refine Finset.card_bij (fun x _ ↦ x.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h2 ↦ ?_)
        fun σ hσ ↦ ?_
      · rw [Finset.mem_filter] at hx
        have h1 : x.1 = Fin.last n := hx.2
        have h2 := (Finset.mem_filter.mp hx.1).2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · exact Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) h2
      · refine ⟨(Fin.last n, σ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
        simpa using (Finset.mem_filter.mp hσ).2
    have hnonlast : #{x ∈ T | x.1 ≠ Fin.last n} =
        n * #{σ : Equiv.Perm (Fin n) | σ.rmax = k} := by
      have hbij : #{x ∈ T | x.1 ≠ Fin.last n} =
          #((Finset.univ : Finset (Fin n)) ×ˢ
            Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.rmax = k)) := by
        symm
        refine Finset.card_bij (fun y _ ↦ (y.1.castSucc, y.2)) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦
            Prod.ext (Fin.castSucc_injective n (Prod.mk.inj h).1) (Prod.mk.inj h).2)
          fun x hx ↦ ?_
        · rw [Finset.mem_product] at hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.castSucc_ne_last y.1⟩
          simpa [Fin.castSucc_ne_last y.1] using (Finset.mem_filter.mp hy.2).2
        · rw [Finset.mem_filter] at hx
          obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hx.2
          have hx2 := (Finset.mem_filter.mp hx.1).2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.2, add_zero] at hx2
          exact ⟨(i, x.2), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩⟩, Prod.ext hi rfl⟩
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    change #T = _
    rw [hsplit, hlast, hnonlast, ih k]
    cases k with
    | zero =>
      have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.rmax + 1 = 0) = ∅ := by
        ext σ; simp
      rw [hemp, Finset.card_empty, zero_add]
      cases n <;> simp [Nat.stirlingFirst_succ_zero]
    | succ k' =>
      have hsucc : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.rmax + 1 = k' + 1) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.rmax = k') := by
        ext σ; simp
      rw [hsucc, ih k', Nat.stirlingFirst_succ_succ, add_comm]

/-- Number of permutations in `Equiv.Perm (Fin n)` with `k` right-to-left minima equals
`n.stirlingFirst k`. -/
theorem card_filter_rmin_eq (n k : ℕ) :
    #{ω : Equiv.Perm (Fin n) | ω.rmin = k} = n.stirlingFirst k := by
  have hbij : #{ω : Equiv.Perm (Fin n) | ω.rmin = k} =
      #{ω : Equiv.Perm (Fin n) | ω.rmax = k} :=
    Finset.card_bij (fun ω _ ↦ Fin.revPerm * ω)
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.Perm.rmax_revPerm_mul]
        exact (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      fun ω hω ↦ ⟨Fin.revPerm * ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.Perm.rmin_revPerm_mul]
        exact (Finset.mem_filter.mp hω).2⟩, by ext i; simp [Equiv.Perm.mul_apply]⟩
  rw [hbij, card_filter_rmax_eq]

/-! ### Section 7 conjectured shadings and open-conjecture `Prop` predicates -/

/-- Reference minus antipodal shading `X^(1)_5`. -/
@[expose] def lvZhangRefClassFiveShading : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)}

/-- Reference minus antipodal shading `X^(1)_9`. -/
@[expose] def lvZhangRefClassNineShading : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (3, 1), (3, 2)}

/-- Conjectured minus antipodal shading `X^(4)_7`. -/
@[expose] def lvZhangX4SevenShading : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (3, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 3)}

/-- Conjectured minus antipodal shading `X^(4)_8`. -/
@[expose] def lvZhangX4EightShading : Finset (ℕ × ℕ) :=
  {(0, 0), (2, 0), (2, 1), (2, 3), (3, 0), (0, 1), (3, 1), (3, 3)}

/-- Conjectured minus antipodal shading for Pair 117. -/
@[expose] def lvZhangPair117Shading : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (3, 2), (3, 3)}

/-- Conjectured minus antipodal shading for Pair 119. -/
@[expose] def lvZhangPair119Shading : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)}

/-- Conjectured minus antipodal shading for Pair 121. -/
@[expose] def lvZhangPair121Shading : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (3, 2), (3, 3)}

/-- Conjectured minus antipodal shading for Pair 123. -/
@[expose] def lvZhangPair123Shading : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 3), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 3)}

/-- Conjectured minus antipodal shading for Pair 125. -/
@[expose] def lvZhangPair125Shading : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)}

/-- Section 7 Conjecture 1 of Lv and Zhang (`arXiv:2506.23148`): joint equidistribution holds for
`X^(4)_7` and `Y^(4)_7`. -/
def LvZhangTypeFourSevenConjecture : Prop :=
  IsJointlyEquidistributed123And132 lvZhangX4SevenShading ∧
    IsJointlyEquidistributed123And132 (transposeShading lvZhangX4SevenShading)

theorem lvZhangTypeFourSevenConjecture_iff :
    LvZhangTypeFourSevenConjecture ↔
      IsJointlyEquidistributed123And132 lvZhangX4SevenShading ∧
        IsJointlyEquidistributed123And132 (transposeShading lvZhangX4SevenShading) :=
  Iff.rfl

/-- Section 7 Conjecture 2 of Lv and Zhang (`arXiv:2506.23148`): joint equidistribution holds for
`X^(4)_8` and `Y^(4)_8`. -/
def LvZhangTypeFourEightConjecture : Prop :=
  IsJointlyEquidistributed123And132 lvZhangX4EightShading ∧
    IsJointlyEquidistributed123And132 (transposeShading lvZhangX4EightShading)

theorem lvZhangTypeFourEightConjecture_iff :
    LvZhangTypeFourEightConjecture ↔
      IsJointlyEquidistributed123And132 lvZhangX4EightShading ∧
        IsJointlyEquidistributed123And132 (transposeShading lvZhangX4EightShading) :=
  Iff.rfl

/-- Section 7 Conjecture 3 of Lv and Zhang (`arXiv:2506.23148`): Pairs 117 and 118 are jointly
equidistributed and share the joint distribution of `X^(1)_5`. -/
def LvZhangPairs117And118Conjecture : Prop :=
  IsJointlyEquidistributed123And132 lvZhangPair117Shading ∧
    IsJointlyEquidistributed123And132 (transposeShading lvZhangPair117Shading) ∧
    SameJointDistribution123And132 lvZhangPair117Shading lvZhangRefClassFiveShading ∧
    SameJointDistribution123And132 (transposeShading lvZhangPair117Shading)
      lvZhangRefClassFiveShading

theorem lvZhangPairs117And118Conjecture_iff :
    LvZhangPairs117And118Conjecture ↔
      IsJointlyEquidistributed123And132 lvZhangPair117Shading ∧
        IsJointlyEquidistributed123And132 (transposeShading lvZhangPair117Shading) ∧
        SameJointDistribution123And132 lvZhangPair117Shading lvZhangRefClassFiveShading ∧
        SameJointDistribution123And132 (transposeShading lvZhangPair117Shading)
          lvZhangRefClassFiveShading :=
  Iff.rfl

/-- Section 7 Conjecture 4 of Lv and Zhang (`arXiv:2506.23148`): Pairs 119–126 are jointly
equidistributed and share the joint distribution of `X^(1)_9`. -/
def LvZhangPairs119To126Conjecture : Prop :=
  ∀ R ∈ ({lvZhangPair119Shading, transposeShading lvZhangPair119Shading,
      lvZhangPair121Shading, transposeShading lvZhangPair121Shading,
      lvZhangPair123Shading, transposeShading lvZhangPair123Shading,
      lvZhangPair125Shading, transposeShading lvZhangPair125Shading} : Finset (Finset (ℕ × ℕ))),
    IsJointlyEquidistributed123And132 R ∧
      SameJointDistribution123And132 R lvZhangRefClassNineShading

theorem lvZhangPairs119To126Conjecture_iff :
    LvZhangPairs119To126Conjecture ↔
      ∀ R ∈ ({lvZhangPair119Shading, transposeShading lvZhangPair119Shading,
          lvZhangPair121Shading, transposeShading lvZhangPair121Shading,
          lvZhangPair123Shading, transposeShading lvZhangPair123Shading,
          lvZhangPair125Shading, transposeShading lvZhangPair125Shading} :
            Finset (Finset (ℕ × ℕ))),
        IsJointlyEquidistributed123And132 R ∧
          SameJointDistribution123And132 R lvZhangRefClassNineShading :=
  Iff.rfl

end Papers.arxiv_2506_23148

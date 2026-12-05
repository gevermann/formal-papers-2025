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

public import Papers.arxiv_2506_23148.MeshBridge

/-!
# Definitions and Pattern Families for `arXiv:2506.23148`

Formalizes the shared border shadings, shifted inner length-2 shadings, bivariate generating
polynomial conventions, horizontal/vertical symmetry predicates for length-2 shadings, pair
Wilf-equivalence, and the complete catalogue of minus antipodal `(123, 132)` mesh-pattern
shadings studied by Lv and Zhang (`arXiv:2506.23148`).

All declarations reside in `namespace Papers.arxiv_2506_23148` and build directly on the
canonical `PatternPerm` and `Combinatorics.MeshPattern` carriers from `PaperLib`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern

/-! ### Base shadings, shifted inner shadings, and pattern constructors -/

/-- Border shading `{(0,0), (0,1), (0,2), (0,3)}` of type `X^(1)`. -/
@[expose] def baseX1 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (0, 3)}

/-- Border shading `{(0,0), (1,0), (2,0), (3,0)}` of type `Y^(1)`. -/
@[expose] def baseY1 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (2, 0), (3, 0)}

/-- Border shading `{(0,0), (0,1), (0,2), (3,0)}` of type `X^(2)`. -/
@[expose] def baseX2 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2), (3, 0)}

/-- Border shading `{(0,0), (1,0), (2,0), (0,3)}` of type `Y^(2)`. -/
@[expose] def baseY2 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (2, 0), (0, 3)}

/-- Corner-free border shading `{(0,0), (0,1), (0,2)}` from the Remark of Section 3 and Table 12. -/
@[expose] def baseX2NoCorner : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 2)}

/-- Corner-free border shading `{(0,0), (1,0), (2,0)}` from the Remark of Section 3 and Table 12. -/
@[expose] def baseY2NoCorner : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (2, 0)}

/-- Border shading `{(0,0), (0,1), (0,3), (2,0)}` of type `X^(3)`. -/
@[expose] def baseX3 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (0, 3), (2, 0)}

/-- Border shading `{(0,0), (1,0), (3,0), (0,2)}` of type `Y^(3)`. -/
@[expose] def baseY3 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (3, 0), (0, 2)}

/-- Border shading `{(0,0), (0,1), (2,0), (3,0)}` of type `X^(4)`. -/
@[expose] def baseX4 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (2, 0), (3, 0)}

/-- Border shading `{(0,0), (1,0), (0,2), (0,3)}` of type `Y^(4)`. -/
@[expose] def baseY4 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 2), (0, 3)}

theorem baseX1_def : baseX1 = {(0, 0), (0, 1), (0, 2), (0, 3)} := rfl
theorem baseY1_def : baseY1 = {(0, 0), (1, 0), (2, 0), (3, 0)} := rfl
theorem baseX2_def : baseX2 = {(0, 0), (0, 1), (0, 2), (3, 0)} := rfl
theorem baseY2_def : baseY2 = {(0, 0), (1, 0), (2, 0), (0, 3)} := rfl
theorem baseX2NoCorner_def : baseX2NoCorner = {(0, 0), (0, 1), (0, 2)} := rfl
theorem baseY2NoCorner_def : baseY2NoCorner = {(0, 0), (1, 0), (2, 0)} := rfl
theorem baseX3_def : baseX3 = {(0, 0), (0, 1), (0, 3), (2, 0)} := rfl
theorem baseY3_def : baseY3 = {(0, 0), (1, 0), (3, 0), (0, 2)} := rfl
theorem baseX4_def : baseX4 = {(0, 0), (0, 1), (2, 0), (3, 0)} := rfl
theorem baseY4_def : baseY4 = {(0, 0), (1, 0), (0, 2), (0, 3)} := rfl

@[simp] theorem transposeShading_baseX1 : transposeShading baseX1 = baseY1 := by
  ext ⟨x, y⟩; simp [baseX1_def, baseY1_def]; omega
@[simp] theorem transposeShading_baseY1 : transposeShading baseY1 = baseX1 := by
  ext ⟨x, y⟩; simp [baseX1_def, baseY1_def]; omega
@[simp] theorem transposeShading_baseX2 : transposeShading baseX2 = baseY2 := by
  ext ⟨x, y⟩; simp [baseX2_def, baseY2_def]; omega
@[simp] theorem transposeShading_baseY2 : transposeShading baseY2 = baseX2 := by
  ext ⟨x, y⟩; simp [baseX2_def, baseY2_def]; omega
@[simp] theorem transposeShading_baseX2NoCorner :
    transposeShading baseX2NoCorner = baseY2NoCorner := by
  ext ⟨x, y⟩; simp [baseX2NoCorner_def, baseY2NoCorner_def]; omega
@[simp] theorem transposeShading_baseY2NoCorner :
    transposeShading baseY2NoCorner = baseX2NoCorner := by
  ext ⟨x, y⟩; simp [baseX2NoCorner_def, baseY2NoCorner_def]; omega
@[simp] theorem transposeShading_baseX3 : transposeShading baseX3 = baseY3 := by
  ext ⟨x, y⟩; simp [baseX3_def, baseY3_def]; omega
@[simp] theorem transposeShading_baseY3 : transposeShading baseY3 = baseX3 := by
  ext ⟨x, y⟩; simp [baseX3_def, baseY3_def]; omega
@[simp] theorem transposeShading_baseX4 : transposeShading baseX4 = baseY4 := by
  ext ⟨x, y⟩; simp [baseX4_def, baseY4_def]; omega
@[simp] theorem transposeShading_baseY4 : transposeShading baseY4 = baseX4 := by
  ext ⟨x, y⟩; simp [baseX4_def, baseY4_def]; omega

/-- Inserts a length-2 shading `S ⊆ [0, 2]²` into `{1, 2, 3}²` alongside border shading `B`. -/
@[expose] def liftShading (B S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B ∪ S.image (fun b ↦ (b.1 + 1, b.2 + 1))

theorem liftShading_def (B S : Finset (ℕ × ℕ)) :
    liftShading B S = B ∪ S.image (fun b ↦ (b.1 + 1, b.2 + 1)) := rfl

@[simp] theorem mem_liftShading {B S : Finset (ℕ × ℕ)} {b : ℕ × ℕ} :
    b ∈ liftShading B S ↔
      b ∈ B ∨ (1 ≤ b.1 ∧ 1 ≤ b.2 ∧ (b.1 - 1, b.2 - 1) ∈ S) := by
  rcases b with ⟨x, y⟩
  simp only [liftShading, Finset.mem_union, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (hB | ⟨a, c, hac, rfl, rfl⟩)
    · exact Or.inl hB
    · exact Or.inr ⟨by omega, by omega, by simpa using hac⟩
  · rintro (hB | ⟨hx, hy, hS⟩)
    · exact Or.inl hB
    · exact Or.inr ⟨x - 1, y - 1, hS, by omega, by omega⟩

@[simp] theorem transposeShading_liftShading (B S : Finset (ℕ × ℕ)) :
    transposeShading (liftShading B S) =
      liftShading (transposeShading B) (transposeShading S) := by
  ext ⟨x, y⟩
  simp [and_left_comm]

theorem liftShading_le_three {B S : Finset (ℕ × ℕ)}
    (hB : ∀ b ∈ B, b.1 ≤ 3 ∧ b.2 ≤ 3) (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    ∀ b ∈ liftShading B S, b.1 ≤ 3 ∧ b.2 ≤ 3 := by
  rintro ⟨x, y⟩ hxy
  rw [mem_liftShading] at hxy
  rcases hxy with h | ⟨hx, _hy, hS'⟩
  · exact hB (x, y) h
  · have := hS (x - 1, y - 1) hS'
    omega

/-- Length-2 mesh pattern `(12, S)`. -/
@[expose] def pat12 (S : Finset (ℕ × ℕ)) : MeshPattern := ofBoxSet perm12 S

/-- Length-2 mesh pattern `(21, S)`. -/
@[expose] def pat21 (S : Finset (ℕ × ℕ)) : MeshPattern := ofBoxSet perm21 S

/-- Length-3 mesh pattern `(123, R)`. -/
@[expose] def pat123 (R : Finset (ℕ × ℕ)) : MeshPattern := ofBoxSet perm123 R

/-- Length-3 mesh pattern `(132, R)`. -/
@[expose] def pat132 (R : Finset (ℕ × ℕ)) : MeshPattern := ofBoxSet perm132 R

theorem pat12_def (S : Finset (ℕ × ℕ)) : pat12 S = ofBoxSet perm12 S := rfl
theorem pat21_def (S : Finset (ℕ × ℕ)) : pat21 S = ofBoxSet perm21 S := rfl
theorem pat123_def (R : Finset (ℕ × ℕ)) : pat123 R = ofBoxSet perm123 R := rfl
theorem pat132_def (R : Finset (ℕ × ℕ)) : pat132 R = ofBoxSet perm132 R := rfl

@[simp] theorem pattern_pat12 (S : Finset (ℕ × ℕ)) : (pat12 S).pattern = perm12 := rfl
@[simp] theorem pattern_pat21 (S : Finset (ℕ × ℕ)) : (pat21 S).pattern = perm21 := rfl
@[simp] theorem pattern_pat123 (R : Finset (ℕ × ℕ)) : (pat123 R).pattern = perm123 := rfl
@[simp] theorem pattern_pat132 (R : Finset (ℕ × ℕ)) : (pat132 R).pattern = perm132 := rfl

@[simp] theorem mem_shaded_pat12 {S : Finset (ℕ × ℕ)} {b : Fin 3 × Fin 3} :
    b ∈ (pat12 S).shaded ↔ (b.1.val, b.2.val) ∈ S :=
  mem_shaded_ofBoxSet

@[simp] theorem mem_shaded_pat21 {S : Finset (ℕ × ℕ)} {b : Fin 3 × Fin 3} :
    b ∈ (pat21 S).shaded ↔ (b.1.val, b.2.val) ∈ S :=
  mem_shaded_ofBoxSet

@[simp] theorem mem_shaded_pat123 {R : Finset (ℕ × ℕ)} {b : Fin 4 × Fin 4} :
    b ∈ (pat123 R).shaded ↔ (b.1.val, b.2.val) ∈ R :=
  mem_shaded_ofBoxSet

@[simp] theorem mem_shaded_pat132 {R : Finset (ℕ × ℕ)} {b : Fin 4 × Fin 4} :
    b ∈ (pat132 R).shaded ↔ (b.1.val, b.2.val) ∈ R :=
  mem_shaded_ofBoxSet

/-- Joint equidistribution of `(12, S)` and `(21, S)`. -/
def IsJointlyEquidistributed12And21 (S : Finset (ℕ × ℕ)) : Prop :=
  IsJointEquidistributed (pat12 S) (pat21 S)

theorem isJointlyEquidistributed12And21_iff (S : Finset (ℕ × ℕ)) :
    IsJointlyEquidistributed12And21 S ↔ IsJointEquidistributed (pat12 S) (pat21 S) := by
  rfl

/-- Shared joint distribution between `((12, S₁), (21, S₁))` and `((12, S₂), (21, S₂))`. -/
def SameJointDistribution12And21 (S₁ S₂ : Finset (ℕ × ℕ)) : Prop :=
  SameJointDist (pat12 S₁) (pat21 S₁) (pat12 S₂) (pat21 S₂)

theorem sameJointDistribution12And21_iff (S₁ S₂ : Finset (ℕ × ℕ)) :
    SameJointDistribution12And21 S₁ S₂ ↔
      SameJointDist (pat12 S₁) (pat21 S₁) (pat12 S₂) (pat21 S₂) := by
  rfl

theorem isJointlyEquidistributed_pat123_pat132_iff (R : Finset (ℕ × ℕ)) :
    IsJointEquidistributed (pat123 R) (pat132 R) ↔ IsJointlyEquidistributed123And132 R :=
  (isJointlyEquidistributed123And132_iff R).symm

theorem sameJointDistribution_pat123_pat132_iff (R₁ R₂ : Finset (ℕ × ℕ)) :
    SameJointDist (pat123 R₁) (pat132 R₁) (pat123 R₂) (pat132 R₂) ↔
      SameJointDistribution123And132 R₁ R₂ :=
  (sameJointDistribution123And132_iff R₁ R₂).symm

/-! ### Paper statistics `𝒯(n,k,ℓ)`, `T_{n,k,ℓ}`, `T_n(x,y)`, `ℋ(n,k,ℓ)`, `H_{n,k,ℓ}`, `H_n(x,y)` -/

/-- Set `𝒯(n, k, ℓ)` of `n`-permutations with `k` occurrences of `(123, R)` and `ℓ` occurrences
of `(132, R)` (Section 1). -/
def setT (n : ℕ) (R : Finset (ℕ × ℕ)) (k ℓ : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π ↦ π.meshCount (pat123 R) = k ∧ π.meshCount (pat132 R) = ℓ)

/-- Count `T_{n, k, ℓ} = |𝒯(n, k, ℓ)|` for `(123, R)` and `(132, R)`. -/
def cardT (n : ℕ) (R : Finset (ℕ × ℕ)) (k ℓ : ℕ) : ℕ :=
  jointMeshCount n (pat123 R) (pat132 R) k ℓ

/-- Bivariate generating polynomial `T_n(x, y)` of `(123, R)` and `(132, R)` over `ℕ[x, y]`. -/
noncomputable def polyT (n : ℕ) (R : Finset (ℕ × ℕ)) : MvPolynomial (Fin 2) ℕ :=
  jointDistPoly n (pat123 R) (pat132 R)

/-- Set `ℋ(n, k, ℓ)` of `n`-permutations with `k` occurrences of `(12, S)` and `ℓ` occurrences
of `(21, S)` (Section 1). -/
def setH (n : ℕ) (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π ↦ π.meshCount (pat12 S) = k ∧ π.meshCount (pat21 S) = ℓ)

/-- Count `H_{n, k, ℓ} = |ℋ(n, k, ℓ)|` for `(12, S)` and `(21, S)`. -/
def cardH (n : ℕ) (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) : ℕ :=
  jointMeshCount n (pat12 S) (pat21 S) k ℓ

/-- Bivariate generating polynomial `H_n(x, y)` of `(12, S)` and `(21, S)` over `ℕ[x, y]`. -/
noncomputable def polyH (n : ℕ) (S : Finset (ℕ × ℕ)) : MvPolynomial (Fin 2) ℕ :=
  jointDistPoly n (pat12 S) (pat21 S)

@[simp] theorem mem_setT {n : ℕ} {R : Finset (ℕ × ℕ)} {k ℓ : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ setT n R k ℓ ↔ π.meshCount (pat123 R) = k ∧ π.meshCount (pat132 R) = ℓ := by
  simp [setT]

@[simp] theorem card_setT (n : ℕ) (R : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    (setT n R k ℓ).card = cardT n R k ℓ := by
  simp [setT, cardT, jointMeshCount_def]

theorem cardT_def (n : ℕ) (R : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    cardT n R k ℓ = jointMeshCount n (pat123 R) (pat132 R) k ℓ := by
  rfl

theorem polyT_def (n : ℕ) (R : Finset (ℕ × ℕ)) :
    polyT n R = jointDistPoly n (pat123 R) (pat132 R) := by
  rfl

@[simp] theorem mem_setH {n : ℕ} {S : Finset (ℕ × ℕ)} {k ℓ : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ setH n S k ℓ ↔ π.meshCount (pat12 S) = k ∧ π.meshCount (pat21 S) = ℓ := by
  simp [setH]

@[simp] theorem card_setH (n : ℕ) (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    (setH n S k ℓ).card = cardH n S k ℓ := by
  simp [setH, cardH, jointMeshCount_def]

theorem cardH_def (n : ℕ) (S : Finset (ℕ × ℕ)) (k ℓ : ℕ) :
    cardH n S k ℓ = jointMeshCount n (pat12 S) (pat21 S) k ℓ := by
  rfl

theorem polyH_def (n : ℕ) (S : Finset (ℕ × ℕ)) :
    polyH n S = jointDistPoly n (pat12 S) (pat21 S) := by
  rfl

/-- Simultaneous avoidance set `S_n(q₁, q₂)` of a pair of mesh patterns. -/
def avoidsPairSet (n : ℕ) (q₁ q₂ : MeshPattern) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π ↦ π.AvoidsMesh q₁ ∧ π.AvoidsMesh q₂)

@[simp] theorem mem_avoidsPairSet {n : ℕ} {q₁ q₂ : MeshPattern} {π : Equiv.Perm (Fin n)} :
    π ∈ avoidsPairSet n q₁ q₂ ↔ π.AvoidsMesh q₁ ∧ π.AvoidsMesh q₂ := by
  simp [avoidsPairSet]

@[simp] theorem card_avoidsPairSet (n : ℕ) (q₁ q₂ : MeshPattern) :
    (avoidsPairSet n q₁ q₂).card = jointMeshCount n q₁ q₂ 0 0 := by
  simp [avoidsPairSet, jointMeshCount_def, Equiv.Perm.meshCount_eq_zero_iff]

/-- Pair Wilf-equivalence `|S_n(p₁, p₂)| = |S_n(q₁, q₂)|` for all `n` (Corollary 2.6). -/
def IsPairWilfEquivalent (p₁ p₂ q₁ q₂ : MeshPattern) : Prop :=
  ∀ n : ℕ, (avoidsPairSet n p₁ p₂).card = (avoidsPairSet n q₁ q₂).card

/-- Pair Wilf-equivalence for `(123, 132)` pairs shaded by `R₁` and `R₂`. -/
def IsPairWilfEquivalent123And132 (R₁ R₂ : Finset (ℕ × ℕ)) : Prop :=
  IsPairWilfEquivalent (pat123 R₁) (pat132 R₁) (pat123 R₂) (pat132 R₂)

theorem isPairWilfEquivalent123And132_iff (R₁ R₂ : Finset (ℕ × ℕ)) :
    IsPairWilfEquivalent123And132 R₁ R₂ ↔ ∀ n : ℕ, cardT n R₁ 0 0 = cardT n R₂ 0 0 := by
  simp [IsPairWilfEquivalent123And132, IsPairWilfEquivalent, cardT]

theorem IsPairWilfEquivalent123And132.of_sameJointDistribution {R₁ R₂ : Finset (ℕ × ℕ)}
    (h : SameJointDistribution123And132 R₁ R₂) : IsPairWilfEquivalent123And132 R₁ R₂ := by
  rw [isPairWilfEquivalent123And132_iff]
  rw [sameJointDistribution123And132_iff, sameJointDist_def] at h
  intro n
  exact h n 0 0

/-! ### Dihedral symmetries of length-2 shadings in `[0, 2]²` -/

/-- Horizontal reflection `(x, 2 - y)` of a length-2 shading `S ⊆ [0, 2]²`. -/
@[expose] def horizFlip2 (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (fun b ↦ (b.1, 2 - b.2))

/-- Vertical reflection `(2 - x, y)` of a length-2 shading `S ⊆ [0, 2]²`. -/
@[expose] def vertFlip2 (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (fun b ↦ (2 - b.1, b.2))

/-- Horizontal symmetry of a length-2 shading `S ⊆ [0, 2]²`: `(x, y) ∈ S ↔ (x, 2 - y) ∈ S`. -/
def IsHorizSymm2 (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
    ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ S ↔ (x, 2 - y) ∈ S)

/-- Vertical symmetry of a length-2 shading `S ⊆ [0, 2]²`: `(x, y) ∈ S ↔ (2 - x, y) ∈ S`. -/
def IsVertSymm2 (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
    ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ S ↔ (2 - x, y) ∈ S)

theorem isHorizSymm2_iff_fin (S : Finset (ℕ × ℕ)) :
    IsHorizSymm2 S ↔
      (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
        ∀ x y : Fin 3, ((x.val, y.val) ∈ S ↔ (x.val, 2 - y.val) ∈ S) := by
  simp only [IsHorizSymm2]
  refine and_congr_right' ⟨fun h x y ↦ h x.val y.val (by omega) (by omega), ?_⟩
  intro h x y hx hy
  exact h ⟨x, by omega⟩ ⟨y, by omega⟩

theorem isVertSymm2_iff_fin (S : Finset (ℕ × ℕ)) :
    IsVertSymm2 S ↔
      (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
        ∀ x y : Fin 3, ((x.val, y.val) ∈ S ↔ (2 - x.val, y.val) ∈ S) := by
  simp only [IsVertSymm2]
  refine and_congr_right' ⟨fun h x y ↦ h x.val y.val (by omega) (by omega), ?_⟩
  intro h x y hx hy
  exact h ⟨x, by omega⟩ ⟨y, by omega⟩

instance instDecidableIsHorizSymm2 (S : Finset (ℕ × ℕ)) : Decidable (IsHorizSymm2 S) :=
  decidable_of_iff _ (isHorizSymm2_iff_fin S).symm

instance instDecidableIsVertSymm2 (S : Finset (ℕ × ℕ)) : Decidable (IsVertSymm2 S) :=
  decidable_of_iff _ (isVertSymm2_iff_fin S).symm

private lemma shaded_complement_ofBoxSet_len2 {τ : PatternPerm} (hsz : τ.size = 2)
    {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    (ofBoxSet τ S).complement = ofBoxSet τ.complement (horizFlip2 S) := by
  let A : Finset (Fin (τ.size + 1) × Fin (τ.size + 1)) :=
    Finset.univ.filter fun c ↦ (c.1.val, c.2.val) ∈ S
  have hsh : A.map (complementBoxEquiv τ.size).toEmbedding =
      Finset.univ.filter fun c : Fin (τ.size + 1) × Fin (τ.size + 1) ↦
        (c.1.val, c.2.val) ∈ horizFlip2 S := by
    ext ⟨x, y⟩
    rw [Finset.mem_map, Finset.mem_filter]
    simp only [A, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      horizFlip2, Finset.mem_image, Prod.exists, complementBoxEquiv_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨a.val, b.val, hab, rfl, by simp [Fin.val_rev, hsz]⟩
    · rintro ⟨a, c, hac, hx, hy⟩
      have hc := hS (a, c) hac
      refine ⟨x, y.rev, ?_, rfl, by simp⟩
      have hval : τ.size - y.val = c := by
        have _hy' := y.isLt
        omega
      simpa [hx, hval] using hac
  exact MeshPattern.mk_eq_mk_iff.mpr hsh

private lemma shaded_reverse_ofBoxSet_len2 {τ : PatternPerm} (hsz : τ.size = 2)
    {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    (ofBoxSet τ S).reverse = ofBoxSet τ.reverse (vertFlip2 S) := by
  let A : Finset (Fin (τ.size + 1) × Fin (τ.size + 1)) :=
    Finset.univ.filter fun c ↦ (c.1.val, c.2.val) ∈ S
  have hsh : A.map (reverseBoxEquiv τ.size).toEmbedding =
      Finset.univ.filter fun c : Fin (τ.size + 1) × Fin (τ.size + 1) ↦
        (c.1.val, c.2.val) ∈ vertFlip2 S := by
    ext ⟨x, y⟩
    rw [Finset.mem_map, Finset.mem_filter]
    simp only [A, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      vertFlip2, Finset.mem_image, Prod.exists, reverseBoxEquiv_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨a.val, b.val, hab, by simp [Fin.val_rev, hsz], rfl⟩
    · rintro ⟨a, c, hac, hx, hy⟩
      have ha := hS (a, c) hac
      refine ⟨x.rev, y, ?_, by simp, rfl⟩
      have hval : τ.size - x.val = a := by
        have _hx' := x.isLt
        omega
      simpa [hy, hval] using hac
  exact MeshPattern.mk_eq_mk_iff.mpr hsh

theorem complement_pat12 {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    (pat12 S).complement = pat21 (horizFlip2 S) := by
  simpa [pat12, pat21, PatternPerm.complement_perm12] using
    shaded_complement_ofBoxSet_len2 (τ := perm12) rfl hS

theorem complement_pat21 {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    (pat21 S).complement = pat12 (horizFlip2 S) := by
  simpa [pat12, pat21, PatternPerm.complement_perm21] using
    shaded_complement_ofBoxSet_len2 (τ := perm21) rfl hS

theorem reverse_pat12 {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    (pat12 S).reverse = pat21 (vertFlip2 S) := by
  simpa [pat12, pat21, PatternPerm.reverse_perm12] using
    shaded_reverse_ofBoxSet_len2 (τ := perm12) rfl hS

theorem reverse_pat21 {S : Finset (ℕ × ℕ)} (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    (pat21 S).reverse = pat12 (vertFlip2 S) := by
  simpa [pat12, pat21, PatternPerm.reverse_perm21] using
    shaded_reverse_ofBoxSet_len2 (τ := perm21) rfl hS

theorem inv_pat12 {S : Finset (ℕ × ℕ)} :
    (pat12 S).inv = pat12 (transposeShading S) := by
  simpa [pat12, PatternPerm.inv_perm12] using inv_ofBoxSet perm12 S

theorem inv_pat21 {S : Finset (ℕ × ℕ)} :
    (pat21 S).inv = pat21 (transposeShading S) := by
  simpa [pat21, PatternPerm.inv_perm21] using inv_ofBoxSet perm21 S

/-- Any horizontally symmetric length-2 shading gives a jointly equidistributed `(12, 21)` pair
via global complementation. -/
theorem isJointlyEquidistributed12And21_of_isHorizSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsHorizSymm2 S) : IsJointlyEquidistributed12And21 S := by
  have hflip : horizFlip2 S = S := by
    ext ⟨x, y⟩
    simp only [horizFlip2, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, c, hac, rfl, rfl⟩
      have hc := hS.1 (a, c) hac
      exact (hS.2 a c hc.1 hc.2).mp hac
    · intro hxy
      have hc := hS.1 (x, y) hxy
      exact ⟨x, 2 - y, (hS.2 x y hc.1 hc.2).mp hxy, rfl, by omega⟩
  rw [isJointlyEquidistributed12And21_iff]
  refine isJointEquidistributed_of_equiv (fun n ↦ Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin n)))
    (fun n ω ↦ ?_) (fun n ω ↦ ?_)
  · simp [meshCount_revPerm_mul, complement_pat21 hS.1, hflip]
  · simp [meshCount_revPerm_mul, complement_pat12 hS.1, hflip]

/-- Any vertically symmetric length-2 shading gives a jointly equidistributed `(12, 21)` pair
via global reversal. -/
theorem isJointlyEquidistributed12And21_of_isVertSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsVertSymm2 S) : IsJointlyEquidistributed12And21 S := by
  have hflip : vertFlip2 S = S := by
    ext ⟨x, y⟩
    simp only [vertFlip2, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, c, hac, rfl, rfl⟩
      have hc := hS.1 (a, c) hac
      exact (hS.2 a c hc.1 hc.2).mp hac
    · intro hxy
      have hc := hS.1 (x, y) hxy
      exact ⟨2 - x, y, (hS.2 x y hc.1 hc.2).mp hxy, by omega, rfl⟩
  rw [isJointlyEquidistributed12And21_iff]
  refine isJointEquidistributed_of_equiv (fun n ↦ Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n)))
    (fun n ω ↦ ?_) (fun n ω ↦ ?_)
  · simp [meshCount_mul_revPerm, reverse_pat21 hS.1, hflip]
  · simp [meshCount_mul_revPerm, reverse_pat12 hS.1, hflip]

theorem sameJointDistribution12And21_inv {S : Finset (ℕ × ℕ)} :
    SameJointDistribution12And21 S (transposeShading S) := by
  rw [sameJointDistribution12And21_iff, ← inv_pat12, ← inv_pat21]
  exact sameJointDist_inv _ _

theorem sameJointDistribution12And21_revComplement {S : Finset (ℕ × ℕ)}
    (hS : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) :
    SameJointDistribution12And21 S (vertFlip2 (horizFlip2 S)) := by
  have hS' : ∀ b ∈ horizFlip2 S, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
    rintro ⟨x, y⟩ hxy
    simp only [horizFlip2, Finset.mem_image, Prod.exists, Prod.mk.injEq] at hxy
    rcases hxy with ⟨a, c, hac, rfl, rfl⟩
    have := hS (a, c) hac
    omega
  rw [sameJointDistribution12And21_iff, sameJointDist_def]
  intro n k ℓ
  rw [← jointMeshCount_complement, complement_pat12 hS, complement_pat21 hS,
    ← jointMeshCount_reverse, reverse_pat21 hS', reverse_pat12 hS']

/-! ### Inner length-2 shadings and full length-3 shadings of Sections 2–7 -/

/-- Inner length-2 shadings `S ⊆ [0, 2]²` for `X^(1)_1` through `X^(1)_22` (`1`-indexed). -/
@[expose] def innerX1 : ℕ → Finset (ℕ × ℕ)
  | 1 => {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)}
  | 2 => {(0, 1), (1, 1), (2, 0), (2, 1), (2, 2)}
  | 3 => {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)}
  | 4 => {(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 5 => {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)}
  | 6 => {(0, 1), (0, 2), (1, 1), (2, 1), (2, 2)}
  | 7 => {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)}
  | 8 => {(1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}
  | 9 => {(0, 0), (0, 1), (2, 0), (2, 1)}
  | 10 => {(0, 1), (0, 2), (2, 1), (2, 2)}
  | 11 => {(0, 0), (0, 2), (1, 0), (1, 2)}
  | 12 => {(1, 0), (1, 2), (2, 0), (2, 2)}
  | 13 => {(0, 0), (0, 1), (0, 2), (2, 1)}
  | 14 => {(0, 1), (2, 0), (2, 1), (2, 2)}
  | 15 => {(0, 0), (1, 0), (1, 2), (2, 0)}
  | 16 => {(0, 2), (1, 0), (1, 2), (2, 2)}
  | 17 => {(1, 0), (1, 1), (2, 0), (2, 1)}
  | 18 => {(0, 1), (0, 2), (1, 1), (1, 2)}
  | 19 => {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 20 => {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}
  | 21 => {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)}
  | 22 => {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)}
  | _ => ∅

/-- Inner length-2 shadings `S ⊆ [0, 2]²` for `X^(2)_1` through `X^(2)_17` (`1`-indexed). -/
@[expose] def innerX2 : ℕ → Finset (ℕ × ℕ)
  | 1 => {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)}
  | 2 => {(0, 1), (1, 1), (2, 0), (2, 1), (2, 2)}
  | 3 => {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)}
  | 4 => {(1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}
  | 5 => {(0, 0), (0, 2), (1, 0), (1, 2)}
  | 6 => {(1, 0), (1, 2), (2, 0), (2, 2)}
  | 7 => {(0, 0), (0, 1), (0, 2), (2, 1)}
  | 8 => {(0, 1), (2, 0), (2, 1), (2, 2)}
  | 9 => {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)}
  | 10 => {(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 11 => {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)}
  | 12 => {(0, 1), (0, 2), (1, 1), (2, 1), (2, 2)}
  | 13 => {(0, 1), (0, 2), (1, 1), (1, 2)}
  | 14 => {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 15 => {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}
  | 16 => {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)}
  | 17 => {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)}
  | _ => ∅

/-- Inner length-2 shadings `S ⊆ [0, 2]²` for `X^(3)_1` through `X^(3)_9` (`1`-indexed). -/
@[expose] def innerX3 : ℕ → Finset (ℕ × ℕ)
  | 1 => {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)}
  | 2 => {(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 3 => {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)}
  | 4 => {(0, 1), (0, 2), (1, 1), (2, 1), (2, 2)}
  | 5 => {(0, 0), (0, 1), (2, 0), (2, 1)}
  | 6 => {(0, 1), (0, 2), (2, 1), (2, 2)}
  | 7 => {(0, 0), (1, 0), (1, 2), (2, 0)}
  | 8 => {(0, 2), (1, 0), (1, 2), (2, 2)}
  | 9 => {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | _ => ∅

/-- Inner length-2 shadings `S ⊆ [0, 2]²` for `X^(4)_1` through `X^(4)_8` (`1`-indexed). -/
@[expose] def innerX4 : ℕ → Finset (ℕ × ℕ)
  | 1 => {(0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 2 => {(0, 1), (1, 1), (2, 0), (2, 1), (2, 2)}
  | 3 => {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)}
  | 4 => {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}
  | 5 => {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)}
  | 6 => {(1, 0), (1, 1), (2, 0), (2, 1)}
  | 7 => {(1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}
  | 8 => {(1, 0), (1, 2), (2, 0), (2, 2)}
  | _ => ∅

/-- Full length-3 shading of pair `X^(1)_j` (`1 ≤ j ≤ 22`). -/
@[expose] def shadingX1 (j : ℕ) : Finset (ℕ × ℕ) := liftShading baseX1 (innerX1 j)

/-- Full length-3 shading of pair `Y^(1)_j = (X^(1)_j)^i` (`1 ≤ j ≤ 22`). -/
@[expose] def shadingY1 (j : ℕ) : Finset (ℕ × ℕ) :=
  liftShading baseY1 (transposeShading (innerX1 j))

/-- Full length-3 shading of pair `X^(2)_j` (`1 ≤ j ≤ 17`). -/
@[expose] def shadingX2 (j : ℕ) : Finset (ℕ × ℕ) := liftShading baseX2 (innerX2 j)

/-- Full length-3 shading of pair `Y^(2)_j = (X^(2)_j)^i` (`1 ≤ j ≤ 17`; repaired `Y^(2)_5`). -/
@[expose] def shadingY2 (j : ℕ) : Finset (ℕ × ℕ) :=
  liftShading baseY2 (transposeShading (innerX2 j))

/-- Literal printed shading `{(0,0), (1,0), (1,1), (1,2), (2,0), (0,3), (3,2), (3,3)}` of `Y^(2)_5`
in Table 4 (`mesh_pattern_123_132-antipodal-r2.tex` line 743), which has `(3,3)` in place of
`(3,1)`. -/
@[expose] def shadingY2FivePrinted : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (0, 3), (3, 2), (3, 3)}

/-- Corner-free length-3 shading of type `X^(2)` without `(3, 0)` (Section 3 Remark). -/
@[expose] def shadingX2NoCorner (j : ℕ) : Finset (ℕ × ℕ) := liftShading baseX2NoCorner (innerX2 j)

/-- Corner-free length-3 shading of type `Y^(2)` without `(0, 3)` (Section 3 Remark). -/
@[expose] def shadingY2NoCorner (j : ℕ) : Finset (ℕ × ℕ) :=
  liftShading baseY2NoCorner (transposeShading (innerX2 j))

/-- Full length-3 shading of pair `X^(3)_j` (`1 ≤ j ≤ 9`). -/
@[expose] def shadingX3 (j : ℕ) : Finset (ℕ × ℕ) := liftShading baseX3 (innerX3 j)

/-- Full length-3 shading of pair `Y^(3)_j = (X^(3)_j)^i` (`1 ≤ j ≤ 9`). -/
@[expose] def shadingY3 (j : ℕ) : Finset (ℕ × ℕ) :=
  liftShading baseY3 (transposeShading (innerX3 j))

/-- Full length-3 shading of pair `X^(4)_j` (`1 ≤ j ≤ 8`). -/
@[expose] def shadingX4 (j : ℕ) : Finset (ℕ × ℕ) := liftShading baseX4 (innerX4 j)

/-- Full length-3 shading of pair `Y^(4)_j = (X^(4)_j)^i` (`1 ≤ j ≤ 8`). -/
@[expose] def shadingY4 (j : ℕ) : Finset (ℕ × ℕ) :=
  liftShading baseY4 (transposeShading (innerX4 j))

/-- Shading of Pair 113 (Section 6, Table 10). -/
@[expose] def shadingPair113 : Finset (ℕ × ℕ) :=
  {(0, 2), (0, 1), (3, 0), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (3, 3)}

/-- Shading of Pair 114 `= (Pair 113)^i` (Section 6, Table 10). -/
@[expose] def shadingPair114 : Finset (ℕ × ℕ) :=
  {(0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 3)}

/-- Shading of Pair 115 (Section 6, Table 10). -/
@[expose] def shadingPair115 : Finset (ℕ × ℕ) :=
  {(0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)}

/-- Shading of Pair 116 `= (Pair 115)^i` (Section 6, Table 10). -/
@[expose] def shadingPair116 : Finset (ℕ × ℕ) :=
  {(0, 3), (0, 1), (2, 0), (1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (3, 3)}

@[simp] theorem transposeShading_shadingX1 (j : ℕ) :
    transposeShading (shadingX1 j) = shadingY1 j := by
  simp [shadingX1, shadingY1]

@[simp] theorem transposeShading_shadingX2 (j : ℕ) :
    transposeShading (shadingX2 j) = shadingY2 j := by
  simp [shadingX2, shadingY2]

@[simp] theorem transposeShading_shadingX2NoCorner (j : ℕ) :
    transposeShading (shadingX2NoCorner j) = shadingY2NoCorner j := by
  simp [shadingX2NoCorner, shadingY2NoCorner]

@[simp] theorem transposeShading_shadingX3 (j : ℕ) :
    transposeShading (shadingX3 j) = shadingY3 j := by
  simp [shadingX3, shadingY3]

@[simp] theorem transposeShading_shadingX4 (j : ℕ) :
    transposeShading (shadingX4 j) = shadingY4 j := by
  simp [shadingX4, shadingY4]

@[simp] theorem transposeShading_shadingPair113 :
    transposeShading shadingPair113 = shadingPair114 := by
  ext ⟨x, y⟩; simp [shadingPair113, shadingPair114]; omega

@[simp] theorem transposeShading_shadingPair115 :
    transposeShading shadingPair115 = shadingPair116 := by
  ext ⟨x, y⟩; simp [shadingPair115, shadingPair116]; omega

theorem innerX1_le_two (j : ℕ) : ∀ b ∈ innerX1 j, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 => decide
  | 0 | _ + 23 => simp [innerX1]

theorem innerX2_le_two (j : ℕ) : ∀ b ∈ innerX2 j, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => decide
  | 0 | _ + 18 => simp [innerX2]

theorem innerX3_le_two (j : ℕ) : ∀ b ∈ innerX3 j, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | 0 | _ + 10 => simp [innerX3]

theorem innerX4_le_two (j : ℕ) : ∀ b ∈ innerX4 j, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | 0 | _ + 9 => simp [innerX4]

theorem shadingX1_le_three (j : ℕ) : ∀ b ∈ shadingX1 j, b.1 ≤ 3 ∧ b.2 ≤ 3 :=
  liftShading_le_three (by decide) (innerX1_le_two j)

theorem shadingX2_le_three (j : ℕ) : ∀ b ∈ shadingX2 j, b.1 ≤ 3 ∧ b.2 ≤ 3 :=
  liftShading_le_three (by decide) (innerX2_le_two j)

theorem shadingX2NoCorner_le_three (j : ℕ) : ∀ b ∈ shadingX2NoCorner j, b.1 ≤ 3 ∧ b.2 ≤ 3 :=
  liftShading_le_three (by decide) (innerX2_le_two j)

theorem shadingX3_le_three (j : ℕ) : ∀ b ∈ shadingX3 j, b.1 ≤ 3 ∧ b.2 ≤ 3 :=
  liftShading_le_three (by decide) (innerX3_le_two j)

theorem shadingX4_le_three (j : ℕ) : ∀ b ∈ shadingX4 j, b.1 ≤ 3 ∧ b.2 ≤ 3 :=
  liftShading_le_three (by decide) (innerX4_le_two j)

end Papers.arxiv_2506_23148

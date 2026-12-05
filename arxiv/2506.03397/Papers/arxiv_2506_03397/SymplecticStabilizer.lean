module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2506_03397.AlgebraicGeometryCodes
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming

/-!
# Symplectic Phase Space, Pauli Stabilizer Codes, and the Ashikhmin–Knill Construction

This module formalizes $q$-ary symplectic and multi-qudit Pauli quantum stabilizer codes and proves
the Ashikhmin–Knill Hermitian and CSS Euclidean stabilizer constructions from V. Nourozi,
*"Reinforcement Learning Enhanced Greedy Decoding for Quantum Stabilizer Codes over
$\mathbb{F}_q$"* (`arXiv:2506.03397v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.03397».symplecticInner`, `Papers.«arxiv-2506.03397».symplecticTwistEquiv`,
  `Papers.«arxiv-2506.03397».symplecticOrthogonal`,
  `Papers.«arxiv-2506.03397».finrank_add_finrank_symplecticOrthogonal`,
  `Papers.«arxiv-2506.03397».symplecticWeight`.
- `Papers.«arxiv-2506.03397».SymplecticStabilizerCode`,
  `Papers.«arxiv-2506.03397».commute_quditPauli_of_mem_stabilizer`,
  `Papers.«arxiv-2506.03397».mem_normalizer_iff_forall_commute_quditPauli`.
- `Papers.«arxiv-2506.03397».basisPairEquiv`,
  `Papers.«arxiv-2506.03397».galoisInner_sub_map_eq_mul_symplecticInner`,
  `Papers.«arxiv-2506.03397».symplecticStabilizerCodeOfGaloisSelfOrthogonal`,
  `Papers.«arxiv-2506.03397».symplecticStabilizerCodeOfHermitian`,
  `Papers.«arxiv-2506.03397».exists_symplecticStabilizerCode_of_isHermitianSelfOrthogonal`,
  `exists_symplecticStabilizerCode_of_paperLib_isHermitianSelfOrthogonal` (on canonical
    `Submodule.IsHermitianSelfOrthogonal`),
  `Papers.«arxiv-2506.03397».symplecticStabilizerCodeOfEuclidean`,
  `Papers.«arxiv-2506.03397».exists_symplecticStabilizerCode_of_euclideanSelfOrthogonal`,
  `Papers.«arxiv-2506.03397».gf9TernaryStabilizerCodeFin3`.

## Source correspondence

- `new.tex` (`\label{sec:quantum}`, Section 4, `\label{4.1}`):
  `SymplecticStabilizerCode`, `commute_quditPauli_of_mem_stabilizer`,
  `symplecticStabilizerCodeOfGaloisSelfOrthogonal`, `symplecticStabilizerCodeOfHermitian`,
  `exists_symplecticStabilizerCode_of_isHermitianSelfOrthogonal`,
  `exists_symplecticStabilizerCode_of_paperLib_isHermitianSelfOrthogonal`,
  `symplecticStabilizerCodeOfEuclidean`,
  `exists_symplecticStabilizerCode_of_euclideanSelfOrthogonal`.

-/

public section

namespace Papers.arxiv_2506_03397

/-! ### 1. Symplectic phase space, orthogonal complements, and symplectic weight -/

section SymplecticPhaseSpace
variable {F₀ ι : Type*}

section SymplecticRing
variable [CommRing F₀] [Fintype ι]

/-- Standard symplectic form $\langle u, v \rangle_s = u_1 \cdot v_2 - v_1 \cdot u_2$. -/
def symplecticInner (u v : (ι → F₀) × (ι → F₀)) : F₀ := u.1 ⬝ᵥ v.2 - v.1 ⬝ᵥ u.2
/-- Definitional expansion of `symplecticInner`. -/
theorem symplecticInner_def (u v : (ι → F₀) × (ι → F₀)) :
    symplecticInner u v = u.1 ⬝ᵥ v.2 - v.1 ⬝ᵥ u.2 := by rfl
/-- `symplecticInner` vanishes when its left argument is zero. -/
@[simp, grind =] theorem symplecticInner_zero_left (v : (ι → F₀) × (ι → F₀)) :
    symplecticInner 0 v = 0 := by simp [symplecticInner_def]
/-- `symplecticInner` vanishes when its right argument is zero. -/
@[simp, grind =] theorem symplecticInner_zero_right (u : (ι → F₀) × (ι → F₀)) :
    symplecticInner u 0 = 0 := by simp [symplecticInner_def]
/-- Alternation of `symplecticInner`: every phase-space vector is isotropic. -/
@[simp, grind =] theorem symplecticInner_self (u : (ι → F₀) × (ι → F₀)) :
    symplecticInner u u = 0 := by simp [symplecticInner_def]
/-- Skew-symmetry of `symplecticInner`: $\langle u, v \rangle_s = -\langle v, u \rangle_s$. -/
theorem symplecticInner_skew (u v : (ι → F₀) × (ι → F₀)) :
    symplecticInner u v = -symplecticInner v u := by simp only [symplecticInner_def, neg_sub]
/-- Left additivity of `symplecticInner`. -/
@[simp, grind =] theorem symplecticInner_add_left (u₁ u₂ v : (ι → F₀) × (ι → F₀)) :
    symplecticInner (u₁ + u₂) v = symplecticInner u₁ v + symplecticInner u₂ v := by
  simp only [symplecticInner_def, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring
/-- Right additivity of `symplecticInner`. -/
@[simp, grind =] theorem symplecticInner_add_right (u v₁ v₂ : (ι → F₀) × (ι → F₀)) :
    symplecticInner u (v₁ + v₂) = symplecticInner u v₁ + symplecticInner u v₂ := by
  simp only [symplecticInner_def, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring
/-- Left scalar-multiplication linearity of `symplecticInner`. -/
@[simp, grind =] theorem symplecticInner_smul_left (c : F₀) (u v : (ι → F₀) × (ι → F₀)) :
    symplecticInner (c • u) v = c * symplecticInner u v := by
  simp only [symplecticInner_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]; ring
/-- Right scalar-multiplication linearity of `symplecticInner`. -/
@[simp, grind =] theorem symplecticInner_smul_right (c : F₀) (u v : (ι → F₀) × (ι → F₀)) :
    symplecticInner u (c • v) = c * symplecticInner u v := by
  simp only [symplecticInner_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]; ring
/-- Symmetry of symplectic orthogonality. -/
theorem symplecticInner_eq_zero_comm (u v : (ι → F₀) × (ι → F₀)) :
    symplecticInner u v = 0 ↔ symplecticInner v u = 0 := by rw [symplecticInner_skew, neg_eq_zero]

/-- Symplectic orthogonal complement $S^{\perp_s}$ of $S \subseteq F_0^\iota \times F_0^\iota$. -/
def symplecticOrthogonal (S : Submodule F₀ ((ι → F₀) × (ι → F₀))) :
    Submodule F₀ ((ι → F₀) × (ι → F₀)) where
  carrier := {v | ∀ u ∈ S, symplecticInner v u = 0}
  zero_mem' := by simp
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by simp [hv₁ u hu, hv₂ u hu]
  smul_mem' c {v} hv u hu := by simp [hv u hu]
/-- Membership characterization for `symplecticOrthogonal`. -/
@[simp, grind =] theorem mem_symplecticOrthogonal_iff {S : Submodule F₀ ((ι → F₀) × (ι → F₀))}
    {v : (ι → F₀) × (ι → F₀)} :
    v ∈ symplecticOrthogonal S ↔ ∀ u ∈ S, symplecticInner v u = 0 := by rfl
end SymplecticRing

/-- Symplectic twist linear equivalence $(a, b) \mapsto (b, -a)$ on $F_0^\iota \times F_0^\iota$. -/
def symplecticTwistEquiv [CommRing F₀] :
    ((ι → F₀) × (ι → F₀)) ≃ₗ[F₀] ((ι → F₀) × (ι → F₀)) where
  toFun u := (u.2, -u.1)
  map_add' _ _ := by ext <;> simp; abel
  map_smul' _ _ := by ext <;> simp
  invFun u := (-u.2, u.1)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
/-- Action of `symplecticTwistEquiv` on a pair $(a, b)$. -/
@[simp, grind =] theorem symplecticTwistEquiv_apply [CommRing F₀] (u : (ι → F₀) × (ι → F₀)) :
    symplecticTwistEquiv u = (u.2, -u.1) := by rfl

private def sumArrowEquivProd (F₀ ι : Type*) [CommRing F₀] :
    ((ι ⊕ ι) → F₀) ≃ₗ[F₀] ((ι → F₀) × (ι → F₀)) where
  toFun w := (w ∘ Sum.inl, w ∘ Sum.inr)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := Sum.elim u.1 u.2
  left_inv w := by ext (j | j) <;> rfl
  right_inv u := by ext <;> rfl

private lemma symplecticInner_eq_dotProduct_sumArrowEquivProd [CommRing F₀] [Fintype ι]
    (v u : (ι → F₀) × (ι → F₀)) :
    symplecticInner v u = (sumArrowEquivProd F₀ ι).symm (symplecticTwistEquiv u) ⬝ᵥ
      (sumArrowEquivProd F₀ ι).symm v := by
  simp only [symplecticInner_def, dotProduct, Fintype.sum_sum_type]
  change v.1 ⬝ᵥ u.2 - u.1 ⬝ᵥ v.2 = (∑ j : ι, u.2 j * v.1 j) + ∑ j : ι, (-u.1 j) * v.2 j
  simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, mul_comm]; ring

/-- Symplectic dimension duality $\dim_{F_0} S + \dim_{F_0} S^{\perp_s} = 2 |\iota|$. -/
theorem finrank_add_finrank_symplecticOrthogonal [Field F₀] [Fintype ι]
    (S : Submodule F₀ ((ι → F₀) × (ι → F₀))) :
    Module.finrank F₀ S + Module.finrank F₀ (symplecticOrthogonal S) = 2 * Fintype.card ι := by
  let e := sumArrowEquivProd F₀ ι
  let T := (S.map symplecticTwistEquiv.toLinearMap).map e.symm.toLinearMap
  have horth : symplecticOrthogonal S = (Submodule.euclideanDual T).map e.toLinearMap := by
    ext v; rw [mem_symplecticOrthogonal_iff, Submodule.mem_map]
    refine ⟨fun hv ↦ ⟨e.symm v, ?_, e.apply_symm_apply v⟩, ?_⟩
    · rw [Submodule.mem_euclideanDual]; rintro w ⟨w', ⟨u, hu, rfl⟩, rfl⟩
      simp only [LinearEquiv.coe_coe, e]
      rw [← symplecticInner_eq_dotProduct_sumArrowEquivProd]; exact hv u hu
    · rintro ⟨w, hw, rfl⟩ u hu
      have hmem : e.symm (symplecticTwistEquiv u) ∈ T :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hu)
      simp only [LinearEquiv.coe_coe, e]
      rw [symplecticInner_eq_dotProduct_sumArrowEquivProd,
        (sumArrowEquivProd F₀ ι).symm_apply_apply]
      exact Submodule.mem_euclideanDual.mp hw _ hmem
  have hT : Module.finrank F₀ T = Module.finrank F₀ S := by
    dsimp [T]; rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  have hO : Module.finrank F₀ (symplecticOrthogonal S) =
      Module.finrank F₀ (Submodule.euclideanDual T) := by rw [horth, LinearEquiv.finrank_map_eq]
  have hsum := Submodule.finrank_add_finrank_euclideanDual T
  rw [Fintype.card_sum] at hsum; omega

section SymplecticWeight
variable [Zero F₀] [DecidableEq F₀] [Fintype ι]

/-- Symplectic weight $\mathrm{wt}_s(x, z) = |\{j \in \iota \mid x_j \neq 0 \lor z_j \neq 0\}|$. -/
def symplecticWeight (v : (ι → F₀) × (ι → F₀)) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ v.1 j ≠ 0 ∨ v.2 j ≠ 0).card
/-- Definitional expansion of `symplecticWeight`. -/
theorem symplecticWeight_def (v : (ι → F₀) × (ι → F₀)) :
    symplecticWeight v = (Finset.univ.filter fun j : ι ↦ v.1 j ≠ 0 ∨ v.2 j ≠ 0).card := by rfl
/-- The zero phase-space vector has symplectic weight zero. -/
@[simp, grind =] theorem symplecticWeight_zero :
    symplecticWeight (0 : (ι → F₀) × (ι → F₀)) = 0 := by simp [symplecticWeight_def]
/-- `symplecticWeight v = 0` if and only if `v = 0`. -/
@[simp, grind =] theorem symplecticWeight_eq_zero_iff {v : (ι → F₀) × (ι → F₀)} :
    symplecticWeight v = 0 ↔ v = 0 := by
  rw [symplecticWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_), fun hv j _ ↦ ?_⟩
  · exact Decidable.of_not_not fun hne ↦ h (Finset.mem_univ j) (Or.inl hne)
  · exact Decidable.of_not_not fun hne ↦ h (Finset.mem_univ j) (Or.inr hne)
  · subst hv; rintro (h | h) <;> exact h rfl
/-- The Hamming weight of $v_1$ is at most `symplecticWeight v`. -/
theorem hammingNorm_fst_le_symplecticWeight (v : (ι → F₀) × (ι → F₀)) :
    hammingNorm v.1 ≤ symplecticWeight v := by
  rw [hammingNorm, symplecticWeight_def]; exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inl hj
/-- The Hamming weight of $v_2$ is at most `symplecticWeight v`. -/
theorem hammingNorm_snd_le_symplecticWeight (v : (ι → F₀) × (ι → F₀)) :
    hammingNorm v.2 ≤ symplecticWeight v := by
  rw [hammingNorm, symplecticWeight_def]; exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inr hj
/-- Symplectic weight of $(a, 0)$ equals `hammingNorm a`. -/
@[simp, grind =] theorem symplecticWeight_inl_eq_hammingNorm (a : ι → F₀) :
    symplecticWeight (a, 0) = hammingNorm a := by simp [symplecticWeight_def, hammingNorm]
/-- Symplectic weight of $(0, b)$ equals `hammingNorm b`. -/
@[simp, grind =] theorem symplecticWeight_inr_eq_hammingNorm (b : ι → F₀) :
    symplecticWeight (0, b) = hammingNorm b := by simp [symplecticWeight_def, hammingNorm]
end SymplecticWeight
end SymplecticPhaseSpace

/-! ### 2. Symplectic quantum stabilizer codes and multi-qudit Pauli commutativity -/

/-- A $q$-ary **symplectic quantum stabilizer code** on physical qudit coordinates $\iota$ over a
field $F_0$, given by an isotropic subspace $S \subseteq S^{\perp_s}$. -/
structure SymplecticStabilizerCode (F₀ ι : Type*) [Field F₀] [Fintype ι] where
  /-- Classical symplectic stabilizer subspace $S \subseteq F_0^\iota \times F_0^\iota$. -/
  stabilizer : Submodule F₀ ((ι → F₀) × (ι → F₀))
  /-- Symplectic self-orthogonality (isotropy) $S \subseteq S^{\perp_s}$. -/
  isotropic : stabilizer ≤ symplecticOrthogonal stabilizer

namespace SymplecticStabilizerCode
variable {F₀ ι : Type*} [Field F₀] [Fintype ι] (Q : SymplecticStabilizerCode F₀ ι)

/-- Symplectic normalizer $S^{\perp_s}$ of the stabilizer subspace. -/
def normalizer : Submodule F₀ ((ι → F₀) × (ι → F₀)) := symplecticOrthogonal Q.stabilizer
/-- Definitional expansion of `SymplecticStabilizerCode.normalizer`. -/
theorem normalizer_def : Q.normalizer = symplecticOrthogonal Q.stabilizer := by rfl
/-- Membership characterization for `SymplecticStabilizerCode.normalizer`. -/
@[simp, grind =] theorem mem_normalizer_iff {v : (ι → F₀) × (ι → F₀)} :
    v ∈ Q.normalizer ↔ ∀ u ∈ Q.stabilizer, symplecticInner v u = 0 := by rfl
/-- Number of physical qudits $n = |\iota|$. -/
def length (_Q : SymplecticStabilizerCode F₀ ι) : ℕ := Fintype.card ι
/-- Definitional expansion of `SymplecticStabilizerCode.length`. -/
@[simp, grind =] theorem length_def : Q.length = Fintype.card ι := by rfl
/-- $F_0$-dimension $r = \dim_{F_0} S$ of the stabilizer subspace. -/
noncomputable def stabilizerRank : ℕ := Module.finrank F₀ Q.stabilizer
/-- Definitional expansion of `SymplecticStabilizerCode.stabilizerRank`. -/
theorem stabilizerRank_def : Q.stabilizerRank = Module.finrank F₀ Q.stabilizer := by rfl
/-- An isotropic stabilizer subspace on $|\iota|$ qudits has $F_0$-rank at most $|\iota|$. -/
theorem stabilizerRank_le_length : Q.stabilizerRank ≤ Q.length := by
  have hmono := Submodule.finrank_mono Q.isotropic
  have hsum := finrank_add_finrank_symplecticOrthogonal Q.stabilizer
  rw [Q.stabilizerRank_def, Q.length_def]; omega
/-- Number of encoded logical qudits $k = |\iota| - \dim_{F_0} S$. -/
noncomputable def logicalDim : ℕ := Q.length - Q.stabilizerRank
/-- Definitional expansion of `SymplecticStabilizerCode.logicalDim`. -/
theorem logicalDim_def : Q.logicalDim = Q.length - Q.stabilizerRank := by rfl
private lemma finrank_normalizer :
    Module.finrank F₀ Q.normalizer = 2 * Q.length - Q.stabilizerRank := by
  have hsum := finrank_add_finrank_symplecticOrthogonal Q.stabilizer
  rw [← Q.normalizer_def, ← Q.stabilizerRank_def, ← Q.length_def] at hsum; omega
/-- The logical Pauli phase space $S^{\perp_s} / S$ has $F_0$-dimension $2 k$. -/
theorem finrank_normalizer_quotient :
    Module.finrank F₀ (Q.normalizer ⧸ Q.stabilizer.submoduleOf Q.normalizer) =
      2 * Q.logicalDim := by
  have hquot := Submodule.finrank_quotient_add_finrank (Q.stabilizer.submoduleOf Q.normalizer)
  have hsub : Module.finrank F₀ (Q.stabilizer.submoduleOf Q.normalizer) = Q.stabilizerRank :=
    (Submodule.submoduleOfEquivOfLe Q.isotropic).finrank_eq
  have hnorm := Q.finrank_normalizer; have hle := Q.stabilizerRank_le_length
  have hlog := Q.logicalDim_def; omega
/-- Pure minimum symplectic distance $d_{\mathrm{pure}}(Q)$. -/
noncomputable def pureDistance [DecidableEq F₀] : ℕ :=
  sInf (symplecticWeight '' ((Q.normalizer : Set ((ι → F₀) × (ι → F₀))) \ {0}))
/-- Definitional expansion of `SymplecticStabilizerCode.pureDistance`. -/
theorem pureDistance_def [DecidableEq F₀] : Q.pureDistance =
    sInf (symplecticWeight '' ((Q.normalizer : Set ((ι → F₀) × (ι → F₀))) \ {0})) := by rfl
/-- True quantum stabilizer minimum distance $d(Q)$ on $S^{\perp_s} \setminus S$. -/
noncomputable def quantumMinDist [DecidableEq F₀] : ℕ :=
  sInf (symplecticWeight ''
    ((Q.normalizer : Set ((ι → F₀) × (ι → F₀))) \ (Q.stabilizer : Set ((ι → F₀) × (ι → F₀)))))
/-- Definitional expansion of `SymplecticStabilizerCode.quantumMinDist`. -/
theorem quantumMinDist_def [DecidableEq F₀] : Q.quantumMinDist = sInf (symplecticWeight ''
    ((Q.normalizer : Set ((ι → F₀) × (ι → F₀))) \
      (Q.stabilizer : Set ((ι → F₀) × (ι → F₀))))) := by rfl
/-- When $0 < Q.\mathrm{logicalDim}$, $d_{\mathrm{pure}}(Q) \le d(Q)$. -/
theorem pureDistance_le_quantumMinDist [DecidableEq F₀] (hpos : 0 < Q.logicalDim) :
    Q.pureDistance ≤ Q.quantumMinDist := by
  rw [Q.pureDistance_def, Q.quantumMinDist_def]
  have hne : ((Q.normalizer : Set ((ι → F₀) × (ι → F₀))) \
      (Q.stabilizer : Set ((ι → F₀) × (ι → F₀)))).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have heq : Q.normalizer = Q.stabilizer := le_antisymm hemp Q.isotropic
    have hdim : Module.finrank F₀ Q.normalizer = Q.stabilizerRank := by
      rw [heq, Q.stabilizerRank_def]
    have hnorm := Q.finrank_normalizer; have hlog := Q.logicalDim_def; omega
  refine csInf_le_csInf (OrderBot.bddBelow _) (hne.image symplecticWeight) ?_
  exact Set.image_mono (Set.sdiff_subset_sdiff_right
    (Set.singleton_subset_iff.mpr Q.stabilizer.zero_mem))
end SymplecticStabilizerCode

section UnitaryPauliBridge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {F₀ I ι : Type*} [Field F₀] [Algebra (ZMod p) F₀] [Fintype ι]

private lemma quditSymplecticTrace_sub_eq_trace_symplecticInner (u v : (ι → F₀) × (ι → F₀)) :
    Matrix.quditSymplecticTrace p v.1 u.2 - Matrix.quditSymplecticTrace p u.1 v.2 =
      Algebra.trace (ZMod p) F₀ (symplecticInner v u) := by
  simp only [Matrix.quditSymplecticTrace_def, symplecticInner_def, dotProduct, map_sub, map_sum]

variable [Finite F₀] [Fintype I] [DecidableEq I] [DecidableEq ι]

private lemma commute_quditPauli_iff {α β : Module.Basis I (ZMod p) F₀}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (u v : (ι → F₀) × (ι → F₀)) :
    Commute (Matrix.quditPauli α β u.1 u.2) (Matrix.quditPauli α β v.1 v.2) ↔
      Algebra.trace (ZMod p) F₀ (symplecticInner v u) = 0 := by
  rw [Commute, SemiconjBy, Matrix.quditPauli_mul_comm hαβ u.1 u.2 v.1 v.2,
    quditSymplecticTrace_sub_eq_trace_symplecticInner]
  set M := Matrix.quditPauli α β v.1 v.2 * Matrix.quditPauli α β u.1 u.2
  set ω := WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) F₀ (symplecticInner v u))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hunit : M * Mᴴ = 1 := by
      dsimp [M]; rw [Matrix.conjTranspose_mul, ← mul_assoc,
        mul_assoc (Matrix.quditPauli α β v.1 v.2) (Matrix.quditPauli α β u.1 u.2),
        Matrix.quditPauli_mul_conjTranspose_self, mul_one,
        Matrix.quditPauli_mul_conjTranspose_self]
    have hscalar : ω • (1 : Matrix (ι → I → ZMod p) (ι → I → ZMod p) ℂ) = 1 := by
      rw [← hunit, ← Matrix.smul_mul ω M Mᴴ, h, hunit]
    have hω : ω = 1 := by simpa using congr_fun (congr_fun hscalar 0) 0
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hω
  · dsimp [ω]; rw [h, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- Multi-qudit Pauli operators attached to elements of `Q.stabilizer` commute pairwise. -/
theorem commute_quditPauli_of_mem_stabilizer {α β : Module.Basis I (ZMod p) F₀}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (Q : SymplecticStabilizerCode F₀ ι)
    {u v : (ι → F₀) × (ι → F₀)} (hu : u ∈ Q.stabilizer) (hv : v ∈ Q.stabilizer) :
    Commute (Matrix.quditPauli α β u.1 u.2) (Matrix.quditPauli α β v.1 v.2) := by
  rw [commute_quditPauli_iff hαβ, Q.isotropic hv u hu, map_zero]

/-- Centralizer theorem: `v ∈ Q.normalizer` iff its Pauli operator commutes with every stabilizer
Pauli operator. -/
theorem mem_normalizer_iff_forall_commute_quditPauli {α β : Module.Basis I (ZMod p) F₀}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (Q : SymplecticStabilizerCode F₀ ι)
    (v : (ι → F₀) × (ι → F₀)) :
    v ∈ Q.normalizer ↔ ∀ u ∈ Q.stabilizer,
      Commute (Matrix.quditPauli α β v.1 v.2) (Matrix.quditPauli α β u.1 u.2) := by
  have : Finite I := inferInstance
  rw [Q.mem_normalizer_iff]; refine ⟨fun hv u hu ↦ ?_, fun hcomm u hu ↦ ?_⟩
  · rw [commute_quditPauli_iff hαβ, (symplecticInner_eq_zero_comm u v).mpr (hv u hu), map_zero]
  · have hrepr : (FiniteField.traceDualBasis p α).repr (symplecticInner u v) = 0 := by
      ext i; rw [Finsupp.zero_apply, FiniteField.traceDualBasis_repr_apply]
      have hcu := (commute_quditPauli_iff hαβ v (α i • u)).mp
        (hcomm (α i • u) (Q.stabilizer.smul_mem (α i) hu))
      simpa [mul_comm] using hcu
    exact (symplecticInner_eq_zero_comm u v).mp
      ((FiniteField.traceDualBasis p α).repr.map_eq_zero_iff.mp hrepr)
end UnitaryPauliBridge

/-! ### 3. Ashikhmin–Knill Hermitian-to-symplectic quantum stabilizer construction -/

section AshikhminKnillHermitian
section BasisPair
variable {F₀ K ι : Type*} [CommRing F₀] [Ring K] [Module F₀ K]

/-- Coordinatewise $F_0$-linear isomorphism $(K^\iota) \simeq_{F_0} (F_0^\iota \times F_0^\iota)$
induced by a two-element $F_0$-basis $b$ of $K$. -/
noncomputable def basisPairEquiv (b : Module.Basis (Fin 2) F₀ K) :
    (ι → K) ≃ₗ[F₀] ((ι → F₀) × (ι → F₀)) where
  toFun u := (fun j ↦ b.repr (u j) 0, fun j ↦ b.repr (u j) 1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun xz j := xz.1 j • b 0 + xz.2 j • b 1
  left_inv u := by ext j; have h := b.sum_repr (u j); rwa [Fin.sum_univ_two] at h
  right_inv _ := by ext <;> simp [b.repr_self]
/-- First ($X$) component of `basisPairEquiv b u`. -/
@[simp, grind =] theorem basisPairEquiv_apply_fst (b : Module.Basis (Fin 2) F₀ K) (u : ι → K)
    (j : ι) : (basisPairEquiv b u).1 j = b.repr (u j) 0 := by rfl
/-- Second ($Z$) component of `basisPairEquiv b u`. -/
@[simp, grind =] theorem basisPairEquiv_apply_snd (b : Module.Basis (Fin 2) F₀ K) (u : ι → K)
    (j : ι) : (basisPairEquiv b u).2 j = b.repr (u j) 1 := by rfl
/-- Inverse formula for `basisPairEquiv b`. -/
@[simp, grind =] theorem basisPairEquiv_symm_apply (b : Module.Basis (Fin 2) F₀ K)
    (xz : (ι → F₀) × (ι → F₀)) (j : ι) :
    (basisPairEquiv b).symm xz j = xz.1 j • b 0 + xz.2 j • b 1 := by rfl
/-- `basisPairEquiv b` preserves weight: `symplecticWeight` equals `hammingNorm`. -/
theorem symplecticWeight_basisPairEquiv [Fintype ι] [DecidableEq F₀] [DecidableEq K]
    (b : Module.Basis (Fin 2) F₀ K) (u : ι → K) :
    symplecticWeight (basisPairEquiv b u) = hammingNorm u := by
  rw [symplecticWeight_def, hammingNorm]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [← not_iff_not]
  simp only [basisPairEquiv_apply_fst, basisPairEquiv_apply_snd, not_or, Decidable.not_not]
  rw [← b.repr.map_eq_zero_iff, Finsupp.ext_iff, Fin.forall_fin_two]; rfl
end BasisPair

/-- Skew-Hermitian identity relating the $\sigma$-sesquilinear inner product on $K^\iota$ to the
$F_0$-valued symplectic inner product under `basisPairEquiv b`. -/
theorem galoisInner_sub_map_eq_mul_symplecticInner {F₀ K ι : Type*} [CommRing F₀] [CommRing K]
    [Algebra F₀ K] [Fintype ι] (b : Module.Basis (Fin 2) F₀ K) (hb0 : b 0 = 1)
    (σ : K ≃ₐ[F₀] K) (hinv : Function.Involutive σ) (u v : ι → K) :
    (∑ j : ι, u j * σ (v j)) - σ (∑ j : ι, u j * σ (v j)) = (σ (b 1) - b 1) *
      algebraMap F₀ K (symplecticInner (basisPairEquiv b u) (basisPairEquiv b v)) := by
  rw [map_sum, ← Finset.sum_sub_distrib, symplecticInner_def, dotProduct, dotProduct, map_sub,
    map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu : u j = algebraMap F₀ K (b.repr (u j) 0) + algebraMap F₀ K (b.repr (u j) 1) * b 1 := by
    have h := (b.sum_repr (u j)).symm
    rwa [Fin.sum_univ_two, hb0, Algebra.smul_def, mul_one, Algebra.smul_def] at h
  have hv : v j = algebraMap F₀ K (b.repr (v j) 0) + algebraMap F₀ K (b.repr (v j) 1) * b 1 := by
    have h := (b.sum_repr (v j)).symm
    rwa [Fin.sum_univ_two, hb0, Algebra.smul_def, mul_one, Algebra.smul_def] at h
  simp only [basisPairEquiv_apply_fst, basisPairEquiv_apply_snd, map_mul, hinv (v j)]
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_mul, σ.commutes]; ring

section GaloisConstruction
variable {F₀ K ι : Type*} [Field F₀] [Field K] [Algebra F₀ K]

/-- Image of a $K$-linear code $C \subseteq K^\iota$ in $F_0^\iota \times F_0^\iota$ under
`basisPairEquiv b`. -/
noncomputable def galoisToSymplecticSubmodule (b : Module.Basis (Fin 2) F₀ K)
    (C : Submodule K (ι → K)) : Submodule F₀ ((ι → F₀) × (ι → F₀)) :=
  (C.restrictScalars F₀).map (basisPairEquiv b).toLinearMap
/-- Definitional expansion of `galoisToSymplecticSubmodule`. -/
theorem galoisToSymplecticSubmodule_def (b : Module.Basis (Fin 2) F₀ K)
    (C : Submodule K (ι → K)) : galoisToSymplecticSubmodule b C =
      (C.restrictScalars F₀).map (basisPairEquiv b).toLinearMap := by rfl
/-- Membership characterization for `galoisToSymplecticSubmodule`. -/
@[simp, grind =] theorem mem_galoisToSymplecticSubmodule_iff (b : Module.Basis (Fin 2) F₀ K)
    (C : Submodule K (ι → K)) (w : (ι → F₀) × (ι → F₀)) :
    w ∈ galoisToSymplecticSubmodule b C ↔ (basisPairEquiv b).symm w ∈ C := by
  rw [galoisToSymplecticSubmodule_def, Submodule.mem_map]
  refine ⟨?_, fun hw ↦ ⟨(basisPairEquiv b).symm w, hw, (basisPairEquiv b).apply_symm_apply w⟩⟩
  rintro ⟨u, hu, rfl⟩; simpa using hu
/-- Exact $F_0$-dimension formula $\dim_{F_0} \Phi_b(C) = 2 \dim_K C$. -/
theorem finrank_galoisToSymplecticSubmodule (b : Module.Basis (Fin 2) F₀ K)
    (C : Submodule K (ι → K)) :
    Module.finrank F₀ (galoisToSymplecticSubmodule b C) = 2 * Module.finrank K C := by
  rw [galoisToSymplecticSubmodule_def, LinearEquiv.finrank_map_eq]
  change Module.finrank F₀ C = 2 * Module.finrank K C
  have hK : Module.finrank F₀ K = 2 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hmul := Module.finrank_mul_finrank F₀ K C; rw [hK] at hmul; exact hmul.symm

variable [Fintype ι]

/-- Exact duality compatibility: the symplectic orthogonal complement of
`galoisToSymplecticSubmodule b C` is the image of `RingEquiv.galoisDual σ.toRingEquiv C`. -/
theorem symplecticOrthogonal_galoisToSymplecticSubmodule (b : Module.Basis (Fin 2) F₀ K)
    (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K) (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) :
    symplecticOrthogonal (galoisToSymplecticSubmodule b C) =
      galoisToSymplecticSubmodule b (RingEquiv.galoisDual σ.toRingEquiv C) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro w hw u hu; rw [mem_galoisToSymplecticSubmodule_iff] at hw hu
    set v := (basisPairEquiv b).symm w; set x := (basisPairEquiv b).symm u
    have hgal : ∑ j : ι, x j * σ (v j) = 0 :=
      (RingEquiv.mem_galoisDual σ.toRingEquiv C v).mp hw x hu
    have hid := galoisInner_sub_map_eq_mul_symplecticInner b hb0 σ hinv x v
    rw [hgal, map_zero, sub_zero, (basisPairEquiv b).apply_symm_apply,
      (basisPairEquiv b).apply_symm_apply] at hid
    have hmul0 := (mul_eq_zero.mp hid.symm).resolve_left (sub_ne_zero.mpr hb1)
    exact (symplecticInner_eq_zero_comm u w).mp
      ((RingHom.injective (algebraMap F₀ K)) (hmul0.trans (map_zero _).symm))
  · have h1 := finrank_add_finrank_symplecticOrthogonal (galoisToSymplecticSubmodule b C)
    have h2 := finrank_galoisToSymplecticSubmodule b C
    have h3 := finrank_galoisToSymplecticSubmodule b (RingEquiv.galoisDual σ.toRingEquiv C)
    have h4 := RingEquiv.finrank_add_finrank_galoisDual σ.toRingEquiv C; omega

/-- Ashikhmin–Knill `SymplecticStabilizerCode` from a $\sigma$-Galois self-orthogonal $K$-linear
code $C \subseteq C^{\perp_\sigma}$ over a quadratic extension $K / F_0$. -/
noncomputable def symplecticStabilizerCodeOfGaloisSelfOrthogonal (b : Module.Basis (Fin 2) F₀ K)
    (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K) (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : C ≤ RingEquiv.galoisDual σ.toRingEquiv C) :
    SymplecticStabilizerCode F₀ ι where
  stabilizer := galoisToSymplecticSubmodule b C
  isotropic := by
    rw [symplecticOrthogonal_galoisToSymplecticSubmodule b hb0 σ hinv hb1 C]
    intro w hw; rw [mem_galoisToSymplecticSubmodule_iff] at hw ⊢; exact hC hw
/-- Normalizer of `symplecticStabilizerCodeOfGaloisSelfOrthogonal`. -/
theorem normalizer_symplecticStabilizerCodeOfGaloisSelfOrthogonal (b : Module.Basis (Fin 2) F₀ K)
    (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K) (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : C ≤ RingEquiv.galoisDual σ.toRingEquiv C) :
    (symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hC).normalizer =
      galoisToSymplecticSubmodule b (RingEquiv.galoisDual σ.toRingEquiv C) :=
  symplecticOrthogonal_galoisToSymplecticSubmodule b hb0 σ hinv hb1 C
/-- Stabilizer rank $2 \dim_K C$ of `symplecticStabilizerCodeOfGaloisSelfOrthogonal`. -/
@[simp, grind =] theorem stabilizerRank_symplecticStabilizerCodeOfGaloisSelfOrthogonal
    (b : Module.Basis (Fin 2) F₀ K) (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K)
    (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : C ≤ RingEquiv.galoisDual σ.toRingEquiv C) :
    (symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hC).stabilizerRank =
      2 * Module.finrank K C := finrank_galoisToSymplecticSubmodule b C
/-- Logical dimension $|\iota| - 2 \dim_K C$ of `symplecticStabilizerCodeOfGaloisSelfOrthogonal`. -/
@[simp, grind =] theorem logicalDim_symplecticStabilizerCodeOfGaloisSelfOrthogonal
    (b : Module.Basis (Fin 2) F₀ K) (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K)
    (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : C ≤ RingEquiv.galoisDual σ.toRingEquiv C) :
    (symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hC).logicalDim =
      Fintype.card ι - 2 * Module.finrank K C := by
  let Q := symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hC
  rw [Q.logicalDim_def, Q.length_def,
    stabilizerRank_symplecticStabilizerCodeOfGaloisSelfOrthogonal]

/-- Pure distance of `symplecticStabilizerCodeOfGaloisSelfOrthogonal` equals the minimum Hamming
distance of $C^{\perp_\sigma}$. -/
theorem pureDistance_symplecticStabilizerCodeOfGaloisSelfOrthogonal [DecidableEq F₀] [DecidableEq K]
    (b : Module.Basis (Fin 2) F₀ K) (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K)
    (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : C ≤ RingEquiv.galoisDual σ.toRingEquiv C) :
    (symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hC).pureDistance =
      Set.hammingMinDist (RingEquiv.galoisDual σ.toRingEquiv C : Set (ι → K)) := by
  let Q := symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hC
  let D := RingEquiv.galoisDual σ.toRingEquiv C
  rw [Q.pureDistance_def, normalizer_symplecticStabilizerCodeOfGaloisSelfOrthogonal]
  change sInf (symplecticWeight ''
      ((galoisToSymplecticSubmodule b D : Set ((ι → F₀) × (ι → F₀))) \ {0})) =
    Set.hammingMinDist (D.toAddSubgroup : Set (ι → K))
  rw [Set.hammingMinDist_eq_sInf_hammingNorm (E := D.toAddSubgroup)]; congr 1; ext d
  simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
    mem_galoisToSymplecticSubmodule_iff, Submodule.mem_toAddSubgroup]
  refine ⟨fun ⟨w, ⟨hw, hw0⟩, hd⟩ ↦ ⟨(basisPairEquiv b).symm w, hw, by simpa using hw0, ?_⟩,
    fun ⟨u, hu, hu0, hd⟩ ↦ ⟨basisPairEquiv b u, ⟨?_, by simpa using hu0⟩, ?_⟩⟩
  · rw [← hd]; simpa using (symplecticWeight_basisPairEquiv b ((basisPairEquiv b).symm w)).symm
  · rwa [(basisPairEquiv b).symm_apply_apply]
  · rw [← hd, symplecticWeight_basisPairEquiv]

/-- Ashikhmin–Knill `SymplecticStabilizerCode` from a $q$-power Hermitian self-orthogonal $K$-linear
code $C \subseteq C^{\perp H}$. -/
noncomputable def symplecticStabilizerCodeOfHermitian (b : Module.Basis (Fin 2) F₀ K)
    (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K) (q : ℕ) (hσ : ∀ x : K, σ x = x ^ q)
    (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : IsHermitianSelfOrthogonal q (C : Set (ι → K))) :
    SymplecticStabilizerCode F₀ ι :=
  symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C
    ((isHermitianSelfOrthogonal_iff_le_galoisDual σ.toRingEquiv q hσ hinv C).mp hC)
/-- Definitional expansion of `symplecticStabilizerCodeOfHermitian`. -/
theorem symplecticStabilizerCodeOfHermitian_def (b : Module.Basis (Fin 2) F₀ K)
    (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K) (q : ℕ) (hσ : ∀ x : K, σ x = x ^ q)
    (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    (C : Submodule K (ι → K)) (hC : IsHermitianSelfOrthogonal q (C : Set (ι → K))) :
    symplecticStabilizerCodeOfHermitian b hb0 σ q hσ hinv hb1 C hC =
      symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C
        ((isHermitianSelfOrthogonal_iff_le_galoisDual σ.toRingEquiv q hσ hinv C).mp hC) := by rfl

/-- Ashikhmin–Knill existence and parameter theorem: every $[n, k]$ Hermitian self-orthogonal code
$C \subseteq K^\iota$ yields an $[[n, n - 2k, d^{\perp H}]]$ symplectic stabilizer code over
$F_0$. -/
theorem exists_symplecticStabilizerCode_of_isHermitianSelfOrthogonal [DecidableEq F₀]
    [DecidableEq K] (b : Module.Basis (Fin 2) F₀ K) (hb0 : b 0 = 1) (σ : K ≃ₐ[F₀] K) (q : ℕ)
    (hσ : ∀ x : K, σ x = x ^ q) (hinv : Function.Involutive σ) (hb1 : σ (b 1) ≠ b 1)
    {C : Submodule K (ι → K)} (hC : IsHermitianSelfOrthogonal q (C : Set (ι → K))) :
    ∃ Q : SymplecticStabilizerCode F₀ ι,
      Q.length = Fintype.card ι ∧ Q.stabilizerRank = 2 * Module.finrank K C ∧
      Q.logicalDim = Fintype.card ι - 2 * Module.finrank K C ∧
      Q.pureDistance = Set.hammingMinDist (hermitianDualSet q (C : Set (ι → K))) ∧
      (2 * Module.finrank K C < Fintype.card ι →
        Set.hammingMinDist (hermitianDualSet q (C : Set (ι → K))) ≤ Q.quantumMinDist) := by
  have hgal := (isHermitianSelfOrthogonal_iff_le_galoisDual σ.toRingEquiv q hσ hinv C).mp hC
  let Q := symplecticStabilizerCodeOfGaloisSelfOrthogonal b hb0 σ hinv hb1 C hgal
  have hset : (RingEquiv.galoisDual σ.toRingEquiv C : Set (ι → K)) =
      hermitianDualSet q (C : Set (ι → K)) := by
    ext v; rw [← hermitianDualSubmodule_eq_galoisDual_of_involutive σ.toRingEquiv hinv C,
      SetLike.mem_coe, mem_hermitianDualSubmodule_iff_mem_hermitianDualSet σ.toRingEquiv q hσ C v]
  have hpure : Q.pureDistance = Set.hammingMinDist (hermitianDualSet q (C : Set (ι → K))) := by
    rw [pureDistance_symplecticStabilizerCodeOfGaloisSelfOrthogonal, hset]
  refine ⟨Q, rfl, stabilizerRank_symplecticStabilizerCodeOfGaloisSelfOrthogonal _ _ _ _ _ _ _,
    logicalDim_symplecticStabilizerCodeOfGaloisSelfOrthogonal _ _ _ _ _ _ _, hpure, fun hlt ↦ ?_⟩
  rw [← hpure]; refine Q.pureDistance_le_quantumMinDist ?_
  rw [logicalDim_symplecticStabilizerCodeOfGaloisSelfOrthogonal]; omega

private noncomputable def quadraticBasisOfMoved (hdim : Module.finrank F₀ K = 2) (σ : K ≃ₐ[F₀] K)
    {γ : K} (hγ : σ γ ≠ γ) : Module.Basis (Fin 2) F₀ K := by
  refine basisOfLinearIndependentOfCardEqFinrank (b := ![1, γ]) ?_ (by simp [hdim])
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hg
  have hσg : g 0 • (1 : K) + g 1 • σ γ = 0 := by
    simpa [map_add, map_smul, map_one] using congrArg σ hg
  have hsub : g 1 • (σ γ - γ) = 0 := by
    calc g 1 • (σ γ - γ)
        = (g 0 • (1 : K) + g 1 • σ γ) - (g 0 • (1 : K) + g 1 • γ) := by rw [smul_sub]; abel
      _ = 0 := by rw [hσg, hg, sub_self]
  have hg1 : g 1 = 0 := (smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hγ)
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg; exact hg.resolve_right one_ne_zero
  exact Fin.forall_fin_two.mpr ⟨hg0, hg1⟩

private lemma quadraticBasisOfMoved_zero (hdim : Module.finrank F₀ K = 2) (σ : K ≃ₐ[F₀] K)
    {γ : K} (hγ : σ γ ≠ γ) : quadraticBasisOfMoved hdim σ hγ 0 = 1 := by
  simp [quadraticBasisOfMoved]
private lemma quadraticBasisOfMoved_one (hdim : Module.finrank F₀ K = 2) (σ : K ≃ₐ[F₀] K)
    {γ : K} (hγ : σ γ ≠ γ) : quadraticBasisOfMoved hdim σ hγ 1 = γ := by
  simp [quadraticBasisOfMoved]

private lemma finiteField_frobenius_involutive [Fintype F₀] [Finite K]
    (hdim : Module.finrank F₀ K = 2) :
    Function.Involutive (FiniteField.frobeniusAlgEquivOfAlgebraic F₀ K) := fun x ↦ by
  have hord := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F₀ K; rw [hdim] at hord
  have hsq : (FiniteField.frobeniusAlgEquivOfAlgebraic F₀ K) ^ 2 = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one _
  exact DFunLike.congr_fun hsq x

private lemma finiteField_exists_frobenius_moved [Fintype F₀] [Finite K]
    (hdim : Module.finrank F₀ K = 2) :
    ∃ γ : K, FiniteField.frobeniusAlgEquivOfAlgebraic F₀ K γ ≠ γ := by
  by_contra! hfix
  have hone : FiniteField.frobeniusAlgEquivOfAlgebraic F₀ K = 1 := DFunLike.ext _ _ hfix
  have hord := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F₀ K
  rw [hone, orderOf_one, hdim] at hord; omega

/-- **Ashikhmin–Knill existence theorem on canonical `PaperLib` Hermitian self-orthogonal
codes**: for any quadratic finite-field extension $K / F_0$ with $|F_0| = q$, $|K| = q^2$, and any
linear code $C \le (\iota \to K)$ satisfying `Submodule.IsHermitianSelfOrthogonal q hq C`, there
exists a $q$-ary symplectic stabilizer code `Q : SymplecticStabilizerCode F₀ ι` with length
$n = |\iota|$, stabilizer rank $2k$, logical dimension $n - 2k$, pure distance
$d(\mathrm{Submodule.hermitianDual}\,q\,hq\,C)$, and quantum minimum distance at least
$d(\mathrm{Submodule.hermitianDual}\,q\,hq\,C)$ whenever $2k < n$. -/
theorem exists_symplecticStabilizerCode_of_paperLib_isHermitianSelfOrthogonal
    [Fintype F₀] [DecidableEq F₀] [Finite K] [DecidableEq K]
    (hdim : Module.finrank F₀ K = 2) {q : ℕ} (hF₀ : Fintype.card F₀ = q)
    (hq : Nat.card K = q ^ 2) {C : Submodule K (ι → K)}
    (hC : Submodule.IsHermitianSelfOrthogonal q hq C) :
    ∃ Q : SymplecticStabilizerCode F₀ ι,
      Q.length = Fintype.card ι ∧
      Q.stabilizerRank = 2 * Module.finrank K C ∧
      Q.logicalDim = Fintype.card ι - 2 * Module.finrank K C ∧
      Q.pureDistance = Set.hammingMinDist (Submodule.hermitianDual q hq C : Set (ι → K)) ∧
      (2 * Module.finrank K C < Fintype.card ι →
        Set.hammingMinDist (Submodule.hermitianDual q hq C : Set (ι → K)) ≤ Q.quantumMinDist) := by
  let σ : K ≃ₐ[F₀] K := FiniteField.frobeniusAlgEquivOfAlgebraic F₀ K
  have hσ : ∀ x : K, σ x = x ^ q := fun x ↦ by
    change (FiniteField.frobeniusAlgEquivOfAlgebraic F₀ K) x = x ^ q
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hF₀]
  have hinv : Function.Involutive σ := finiteField_frobenius_involutive hdim
  obtain ⟨γ, hγ⟩ := finiteField_exists_frobenius_moved hdim
  let b := quadraticBasisOfMoved hdim σ hγ
  have hC' : IsHermitianSelfOrthogonal q (C : Set (ι → K)) :=
    (isHermitianSelfOrthogonal_iff_paperLib hq C).mpr hC
  obtain ⟨Q, hlen, hrank, hlog, hpure, hqmin⟩ :=
    exists_symplecticStabilizerCode_of_isHermitianSelfOrthogonal b
      (quadraticBasisOfMoved_zero hdim σ hγ) σ q hσ hinv
      (by rwa [quadraticBasisOfMoved_one]) hC'
  have hdual_eq : hermitianDualSet q (C : Set (ι → K)) =
      (Submodule.hermitianDual q hq C : Set (ι → K)) := by
    ext v
    rw [← mem_hermitianDualSubmodule_iff_mem_hermitianDualSet
      (FiniteField.qFrobeniusEquiv K q hq) q (FiniteField.qFrobeniusEquiv_apply hq) C v,
      hermitianDualSubmodule_qFrobeniusEquiv_eq_hermitianDual hq C, SetLike.mem_coe]
  rw [hdual_eq] at hpure hqmin
  exact ⟨Q, hlen, hrank, hlog, hpure, hqmin⟩

end GaloisConstruction
end AshikhminKnillHermitian

/-! ### 4. CSS Euclidean-to-symplectic quantum stabilizer construction -/

section CSSEuclidean

/-- Symplectic orthogonal complement of $C_1 \times C_2$ equals $C_2^\perp \times C_1^\perp$. -/
@[simp, grind =] theorem symplecticOrthogonal_prod {F₀ ι : Type*} [CommRing F₀] [Fintype ι]
    (C₁ C₂ : Submodule F₀ (ι → F₀)) : symplecticOrthogonal (C₁.prod C₂) =
      (Submodule.euclideanDual C₂).prod (Submodule.euclideanDual C₁) := by
  ext ⟨v₁, v₂⟩
  simp only [mem_symplecticOrthogonal_iff, Submodule.mem_prod, Prod.forall, symplecticInner_def,
    Submodule.mem_euclideanDual']
  refine ⟨fun h ↦ ⟨fun u₂ hu₂ ↦ by simpa using h 0 u₂ ⟨C₁.zero_mem, hu₂⟩, fun u₁ hu₁ ↦ ?_⟩,
    fun ⟨hv₁, hv₂⟩ u₁ u₂ ⟨hu₁, hu₂⟩ ↦ ?_⟩
  · have h0 := h u₁ 0 ⟨hu₁, C₂.zero_mem⟩
    rw [dotProduct_zero, zero_sub, neg_eq_zero, dotProduct_comm] at h0; exact h0
  · rw [hv₁ u₂ hu₂, dotProduct_comm u₁ v₂, hv₂ u₁ hu₁, sub_self]

variable {F₀ ι : Type*} [Field F₀] [Fintype ι]

/-- Symmetric CSS `SymplecticStabilizerCode` from a Euclidean self-orthogonal code
$C \subseteq C^\perp$ over $F_0$. -/
def symplecticStabilizerCodeOfEuclidean (C : Submodule F₀ (ι → F₀))
    (hC : C ≤ Submodule.euclideanDual C) : SymplecticStabilizerCode F₀ ι where
  stabilizer := C.prod C
  isotropic := by rw [symplecticOrthogonal_prod]; exact Submodule.prod_mono hC hC
/-- Stabilizer subspace of `symplecticStabilizerCodeOfEuclidean` equals $C \times C$. -/
@[simp, grind =] theorem stabilizer_symplecticStabilizerCodeOfEuclidean (C : Submodule F₀ (ι → F₀))
    (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).stabilizer = C.prod C := by rfl
/-- Normalizer of `symplecticStabilizerCodeOfEuclidean` equals $C^\perp \times C^\perp$. -/
@[simp, grind =] theorem normalizer_symplecticStabilizerCodeOfEuclidean (C : Submodule F₀ (ι → F₀))
    (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).normalizer =
      (Submodule.euclideanDual C).prod (Submodule.euclideanDual C) := symplecticOrthogonal_prod C C
/-- Stabilizer rank $2 \dim_{F_0} C$ of `symplecticStabilizerCodeOfEuclidean`. -/
@[simp, grind =] theorem stabilizerRank_symplecticStabilizerCodeOfEuclidean
    (C : Submodule F₀ (ι → F₀)) (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).stabilizerRank = 2 * Module.finrank F₀ C := by
  rw [(symplecticStabilizerCodeOfEuclidean C hC).stabilizerRank_def]
  change Module.finrank F₀ ↥(C.prod C) = 2 * Module.finrank F₀ C
  rw [(Submodule.prodEquiv C C).finrank_eq, Module.finrank_prod]; omega
/-- Logical dimension $|\iota| - 2 \dim_{F_0} C$ of `symplecticStabilizerCodeOfEuclidean`. -/
@[simp, grind =] theorem logicalDim_symplecticStabilizerCodeOfEuclidean
    (C : Submodule F₀ (ι → F₀)) (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).logicalDim =
      Fintype.card ι - 2 * Module.finrank F₀ C := by
  let Q := symplecticStabilizerCodeOfEuclidean C hC
  rw [Q.logicalDim_def, Q.length_def, stabilizerRank_symplecticStabilizerCodeOfEuclidean]

/-- Pure distance of `symplecticStabilizerCodeOfEuclidean` equals the minimum Hamming distance of
$C^\perp$. -/
theorem pureDistance_symplecticStabilizerCodeOfEuclidean [DecidableEq F₀]
    (C : Submodule F₀ (ι → F₀)) (hC : C ≤ Submodule.euclideanDual C) :
    (symplecticStabilizerCodeOfEuclidean C hC).pureDistance =
      Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → F₀)) := by
  let Q := symplecticStabilizerCodeOfEuclidean C hC
  let D := Submodule.euclideanDual C
  rw [Q.pureDistance_def, normalizer_symplecticStabilizerCodeOfEuclidean]
  change sInf (symplecticWeight ''
      (((D.prod D : Submodule F₀ ((ι → F₀) × (ι → F₀))) : Set ((ι → F₀) × (ι → F₀))) \ {0})) =
    Set.hammingMinDist (D : Set (ι → F₀))
  rcases eq_or_ne D ⊥ with hbot | hD
  · rw [hbot]
    have hempty : (((⊥ : Submodule F₀ (ι → F₀)).prod (⊥ : Submodule F₀ (ι → F₀)) :
        Set ((ι → F₀) × (ι → F₀))) \ {0}) = ∅ := by ext ⟨x, y⟩; simp
    rw [hempty, Set.image_empty, Nat.sInf_empty]
    exact (Set.hammingMinDist_eq_zero_of_subsingleton (by simp)).symm
  · have hD' : D.toAddSubgroup ≠ ⊥ := fun hbot ↦ hD (by
      ext x; exact ⟨fun hx ↦ AddSubgroup.mem_bot.mp (hbot ▸ hx),
        fun hx ↦ (Submodule.mem_bot F₀).mp hx ▸ D.zero_mem⟩)
    obtain ⟨x, hxD, hx0, hnorm⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := D.toAddSubgroup) hD'
    have hw_mem : (x, (0 : ι → F₀)) ∈
        ((D.prod D : Submodule F₀ ((ι → F₀) × (ι → F₀))) : Set ((ι → F₀) × (ι → F₀))) \ {0} :=
      ⟨⟨hxD, D.zero_mem⟩, by simp [hx0]⟩
    refine le_antisymm ?_ ?_
    · calc sInf (symplecticWeight '' (((D.prod D : Submodule F₀ ((ι → F₀) × (ι → F₀))) :
              Set ((ι → F₀) × (ι → F₀))) \ {0}))
          ≤ symplecticWeight (x, (0 : ι → F₀)) :=
            Nat.sInf_le (Set.mem_image_of_mem symplecticWeight hw_mem)
        _ = Set.hammingMinDist (D : Set (ι → F₀)) := by
            rw [symplecticWeight_inl_eq_hammingNorm]; exact hnorm
    · refine le_csInf ⟨symplecticWeight (x, (0 : ι → F₀)),
          Set.mem_image_of_mem symplecticWeight hw_mem⟩ ?_
      rintro d ⟨w, ⟨⟨hw1, hw2⟩, hw0⟩, rfl⟩
      have hne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra h; push Not at h; exact hw0 (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · exact (Set.hammingMinDist_le_hammingNorm D.zero_mem hw1 h1).trans
          (hammingNorm_fst_le_symplecticWeight w)
      · exact (Set.hammingMinDist_le_hammingNorm D.zero_mem hw2 h2).trans
          (hammingNorm_snd_le_symplecticWeight w)

/-- CSS existence and parameter theorem: every $[n, k]$ Euclidean self-orthogonal code
$C \subseteq F_0^\iota$ yields an $[[n, n - 2k, d^\perp]]$ symplectic stabilizer code over $F_0$. -/
theorem exists_symplecticStabilizerCode_of_euclideanSelfOrthogonal [DecidableEq F₀]
    {C : Submodule F₀ (ι → F₀)} (hC : C ≤ Submodule.euclideanDual C) :
    ∃ Q : SymplecticStabilizerCode F₀ ι,
      Q.length = Fintype.card ι ∧ Q.stabilizerRank = 2 * Module.finrank F₀ C ∧
      Q.logicalDim = Fintype.card ι - 2 * Module.finrank F₀ C ∧
      Q.pureDistance = Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → F₀)) ∧
      (2 * Module.finrank F₀ C < Fintype.card ι →
        Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → F₀)) ≤ Q.quantumMinDist) := by
  let Q := symplecticStabilizerCodeOfEuclidean C hC
  have hpure := pureDistance_symplecticStabilizerCodeOfEuclidean C hC
  refine ⟨Q, rfl, stabilizerRank_symplecticStabilizerCodeOfEuclidean C hC,
    logicalDim_symplecticStabilizerCodeOfEuclidean C hC, hpure, fun hlt ↦ ?_⟩
  rw [← hpure]; refine Q.pureDistance_le_quantumMinDist ?_
  rw [logicalDim_symplecticStabilizerCodeOfEuclidean]; omega
end CSSEuclidean

/-! ### 5. Concrete ternary $[[3, 1, 2]]_3$ stabilizer code from $\mathrm{GF}(3^2)$ -/

section ConcreteGF9Witness
/-- The $3$-power Frobenius automorphism $x \mapsto x^3$ of $\mathrm{GF}(3^2)$ over
$\mathbb{F}_3$. -/
noncomputable def gf9Frobenius : GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 2)
/-- `gf9Frobenius` acts as $x \mapsto x^3$ on $\mathrm{GF}(3^2)$. -/
theorem gf9Frobenius_apply (x : GaloisField 3 2) : gf9Frobenius x = x ^ 3 := by
  change (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (GaloisField 3 2)) x = x ^ 3
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 3]
private lemma gf9_finrank : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
  GaloisField.finrank 3 (by decide)
private lemma gf9Frobenius_involutive : Function.Involutive gf9Frobenius :=
  finiteField_frobenius_involutive gf9_finrank
private lemma gf9_moved_spec :
    gf9Frobenius (Classical.choose (finiteField_exists_frobenius_moved gf9_finrank)) ≠
      Classical.choose (finiteField_exists_frobenius_moved gf9_finrank) :=
  Classical.choose_spec (finiteField_exists_frobenius_moved gf9_finrank)
/-- Explicit $\mathbb{F}_3$-basis $(1, \gamma)$ of $\mathrm{GF}(3^2)$ moved by `gf9Frobenius`. -/
noncomputable def gf9Basis : Module.Basis (Fin 2) (ZMod 3) (GaloisField 3 2) :=
  quadraticBasisOfMoved gf9_finrank gf9Frobenius gf9_moved_spec
/-- First vector of `gf9Basis` equals $1$. -/
@[simp] theorem gf9Basis_zero : gf9Basis 0 = 1 := by simp [gf9Basis, quadraticBasisOfMoved_zero]
/-- Second vector of `gf9Basis` is moved by `gf9Frobenius`. -/
theorem gf9Frobenius_gf9Basis_one_ne : gf9Frobenius (gf9Basis 1) ≠ gf9Basis 1 := by
  rw [gf9Basis, quadraticBasisOfMoved_one]; exact gf9_moved_spec
/-- `TauCeti.repetitionCode (GaloisField 3 2) (Fin 3)` is $3$-power Hermitian self-orthogonal. -/
theorem isHermitianSelfOrthogonal_repetitionCode_gf9_fin3 :
    IsHermitianSelfOrthogonal 3
      (TauCeti.repetitionCode (GaloisField 3 2) (Fin 3) : Set (Fin 3 → GaloisField 3 2)) := by
  rw [isHermitianSelfOrthogonal_iff]; intro a ha b hb
  rw [SetLike.mem_coe, TauCeti.mem_repetitionCode] at ha hb
  obtain ⟨ca, rfl⟩ := ha; obtain ⟨cb, rfl⟩ := hb; rw [hermitianInnerProduct_def]
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, CharP.cast_eq_zero (GaloisField 3 2) 3, zero_mul]
/-- Explicit ternary $[[3, 1, 2]]_3$ symplectic stabilizer code from $\mathrm{GF}(3^2)$. -/
noncomputable def gf9TernaryStabilizerCodeFin3 : SymplecticStabilizerCode (ZMod 3) (Fin 3) :=
  symplecticStabilizerCodeOfHermitian gf9Basis gf9Basis_zero gf9Frobenius 3 gf9Frobenius_apply
    gf9Frobenius_involutive gf9Frobenius_gf9Basis_one_ne
    (TauCeti.repetitionCode (GaloisField 3 2) (Fin 3))
    isHermitianSelfOrthogonal_repetitionCode_gf9_fin3
/-- Exact $[[3, 1, 2]]_3$ parameters of `gf9TernaryStabilizerCodeFin3`. -/
theorem gf9TernaryStabilizerCodeFin3_params :
    gf9TernaryStabilizerCodeFin3.length = 3 ∧ gf9TernaryStabilizerCodeFin3.stabilizerRank = 2 ∧
    gf9TernaryStabilizerCodeFin3.logicalDim = 1 ∧ gf9TernaryStabilizerCodeFin3.pureDistance = 2 ∧
    2 ≤ gf9TernaryStabilizerCodeFin3.quantumMinDist := by
  classical
  let C := TauCeti.repetitionCode (GaloisField 3 2) (Fin 3)
  have hdimC : Module.finrank (GaloisField 3 2) C = 1 := TauCeti.finrank_repetitionCode
  have hlen : gf9TernaryStabilizerCodeFin3.length = 3 := by simp
  have hrank : gf9TernaryStabilizerCodeFin3.stabilizerRank = 2 := by
    rw [gf9TernaryStabilizerCodeFin3, symplecticStabilizerCodeOfHermitian_def,
      stabilizerRank_symplecticStabilizerCodeOfGaloisSelfOrthogonal, hdimC]
  have hlog : gf9TernaryStabilizerCodeFin3.logicalDim = 1 := by
    rw [gf9TernaryStabilizerCodeFin3.logicalDim_def, hlen, hrank]
  have hdual : RingEquiv.galoisDual gf9Frobenius.toRingEquiv C =
      TauCeti.singleParityCheckCode (GaloisField 3 2) (Fin 3) := by
    ext v; rw [RingEquiv.mem_galoisDual, TauCeti.mem_singleParityCheckCode]
    refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · have hmem1 : Function.const (Fin 3) (1 : GaloisField 3 2) ∈ C := by
        rw [TauCeti.mem_repetitionCode]; exact ⟨1, rfl⟩
      have h1 := h _ hmem1; simp only [Function.const_apply, one_mul] at h1
      change ∑ i : Fin 3, gf9Frobenius (v i) = 0 at h1; rw [← map_sum] at h1
      exact (map_eq_zero_iff gf9Frobenius gf9Frobenius.injective).mp h1
    · rw [TauCeti.mem_repetitionCode] at hx; obtain ⟨c, rfl⟩ := hx
      simp only [Function.const_apply, ← Finset.mul_sum]
      change c * ∑ i : Fin 3, gf9Frobenius (v i) = 0; rw [← map_sum, h, map_zero, mul_zero]
  have hpure : gf9TernaryStabilizerCodeFin3.pureDistance = 2 := by
    rw [gf9TernaryStabilizerCodeFin3, symplecticStabilizerCodeOfHermitian_def,
      pureDistance_symplecticStabilizerCodeOfGaloisSelfOrthogonal, hdual]
    exact TauCeti.hammingMinDist_singleParityCheckCode (by decide)
  refine ⟨hlen, hrank, hlog, hpure, ?_⟩
  rw [← hpure]; exact gf9TernaryStabilizerCodeFin3.pureDistance_le_quantumMinDist (by omega)
end ConcreteGF9Witness

end Papers.arxiv_2506_03397

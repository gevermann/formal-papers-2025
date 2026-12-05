
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01708.EuclideanDualCyclic
public import Papers.arxiv_2501_01708.GrayMap
public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import PaperLib.InformationTheory.Coding.Hull

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi

/-!
# Quantum Error-Correcting Codes, Quantum Singleton Bound, and CSS Constructions

Formalization of the $q$-ary quantum error-correcting code preliminaries (Section 2, line 178)
and CSS quantum code constructions (Section 6.1, Theorems 6.7 and 6.8, lines 561–570; plus the
symmetric Gram-matrix CSS reduction for Section 6.1.1, Theorem 6.12) of Akanksha, Bhagat, and Sarma
(`arXiv:2501.01708v1`):

1. Genuine $q$-ary $n$-qudit Hilbert space `QuditSpace p I n`, Pauli weight `pauliWeight`,
   Knill–Laflamme error detection `DetectsPauliError`, minimum distance `quantumMinDist`,
   `[[n, k, d]]_q` code parameters `HasQuantumCodeParams`, and `IsQuantumMDS` /
   `IsQuantumAlmostMDS`.
2. Complete proof of the $q$-ary Quantum Singleton Bound (`quantum_singleton_bound_finrank`,
   `quantum_singleton_bound`) via Cerf–Cleve purification and von Neumann entropy subadditivity.
3. Explicit joint-stabilizer CSS subspace `cssCode` and Theorem 6.7 (`css_construction`,
   `css_selfDualContaining`), proving exact dimension $|F|^{k_1 + k_2 - n}$ and exact quantum
   minimum distance when $n < k_1 + k_2$ (plus unconditional error detection for $k_1 + k_2 \ge n$).
4. Theorem 6.8 (`quantum_code_from_prod_skewConstacyclic`, repaired for orthogonal Gray matrices
   $M_j M_j^T = \lambda I_l$ and CSS dimension $2\sum_{i=1}^l k_i - nl$), constructing
   $[[nl, 2\sum_{i=1}^l k_i - nl, \ge d_G]]_q$ quantum codes from $(\Theta, 0, \mathbf{a})$-cyclic
   codes over $\mathbb{F}_q^l$, and symmetric Gram-matrix CSS (`gram_css_construction`).
-/

public section

namespace Papers.arxiv_2501_01708

open TauCeti TauCeti.OreExtension
open scoped Matrix InnerProductSpace ComplexOrder Kronecker

/-! ### 1. $q$-ary Quantum Codes, Pauli Weight, and Knill–Laflamme Error Detection -/

section QuantumCodeDefs

/-- The $n$-qudit state space $(\mathbb{C}^q)^{\otimes n}$ modeled as `(Fin n → I → ZMod p) → ℂ`. -/
abbrev QuditSpace (p : ℕ) (I : Type*) (n : ℕ) : Type _ :=
  (Fin n → I → ZMod p) → ℂ

/-- Pauli weight of `(a, b) : (J → F) × (J → F)`, counting `j` where `a j ≠ 0 ∨ b j ≠ 0`. -/
def pauliWeight {J F : Type*} [Fintype J] [Zero F] [DecidableEq F] (a b : J → F) : ℕ :=
  (Finset.univ.filter fun j : J ↦ a j ≠ 0 ∨ b j ≠ 0).card

/-- Over a field `F`, `pauliWeight a b` coincides with `TauCeti.symplecticWeight (a, b)`. -/
theorem pauliWeight_eq_symplecticWeight {J F : Type*} [Fintype J] [Field F] [DecidableEq F]
    (a b : J → F) : pauliWeight a b = TauCeti.symplecticWeight (a, b) := by
  rw [pauliWeight, TauCeti.symplecticWeight_def, hammingNorm]
  congr 1; ext j; by_cases ha : a j = 0 <;> simp [Prod.ext_iff, ha]

theorem pauliWeight_zero_zero {J F : Type*} [Fintype J] [Zero F] [DecidableEq F] :
    pauliWeight (0 : J → F) (0 : J → F) = 0 := by simp [pauliWeight]

theorem pauliWeight_eq_zero_iff {J F : Type*} [Fintype J] [Zero F] [DecidableEq F]
    {a b : J → F} : pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  simp only [pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    not_or, Classical.not_not, true_imp_iff]
  exact ⟨fun h ↦ ⟨funext fun j ↦ (@h j).1, funext fun j ↦ (@h j).2⟩,
    fun ⟨ha, hb⟩ j ↦ ⟨congrFun ha j, congrFun hb j⟩⟩

theorem hammingNorm_left_le_pauliWeight {J F : Type*} [Fintype J] [Zero F] [DecidableEq F]
    (a b : J → F) : hammingNorm a ≤ pauliWeight a b :=
  Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inl hj

theorem hammingNorm_right_le_pauliWeight {J F : Type*} [Fintype J] [Zero F] [DecidableEq F]
    (a b : J → F) : hammingNorm b ≤ pauliWeight a b :=
  Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inr hj

@[simp]
theorem pauliWeight_zero_right {J F : Type*} [Fintype J] [Zero F] [DecidableEq F] (a : J → F) :
    pauliWeight a 0 = hammingNorm a := by simp [pauliWeight, hammingNorm]

@[simp]
theorem pauliWeight_zero_left {J F : Type*} [Fintype J] [Zero F] [DecidableEq F] (b : J → F) :
    pauliWeight 0 b = hammingNorm b := by simp [pauliWeight, hammingNorm]

theorem pauliWeight_le_card {J F : Type*} [Fintype J] [Zero F] [DecidableEq F] (a b : J → F) :
    pauliWeight a b ≤ Fintype.card J := Finset.card_filter_le _ _

/-- Knill–Laflamme Pauli error detection `P E_{a,b} P = c P` on `Q` with respect to
`star ψ ⬝ᵥ φ`. -/
def DetectsPauliError {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ ((J → I → ZMod p) → ℂ)) (a b : J → F) : Prop :=
  ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q,
    star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ = c * (star ψ ⬝ᵥ φ)

@[simp]
theorem detectsPauliError_zero_zero {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (Q : Submodule ℂ ((J → I → ZMod p) → ℂ)) :
    DetectsPauliError α β Q 0 0 := ⟨1, fun _ _ _ _ ↦ by simp⟩

/-- `Q` detects all Pauli errors of weight `< d` (`main.tex` line 178). -/
def IsQuantumCodeOfDist {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (Q : Submodule ℂ ((J → I → ZMod p) → ℂ)) (d : ℕ) : Prop :=
  ∀ a b : J → F, pauliWeight a b < d → DetectsPauliError α β Q a b

theorem IsQuantumCodeOfDist.anti {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} {Q : Submodule ℂ ((J → I → ZMod p) → ℂ)} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hQ : IsQuantumCodeOfDist α β Q d₂) : IsQuantumCodeOfDist α β Q d₁ :=
  fun a b hw ↦ hQ a b (lt_of_lt_of_le hw hd)

/-- Quantum minimum distance of `Q`: minimum Pauli weight of an undetectable Pauli error. -/
noncomputable def quantumMinDist {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (Q : Submodule ℂ ((J → I → ZMod p) → ℂ)) : ℕ :=
  sInf { w : ℕ | ∃ a b : J → F, pauliWeight a b = w ∧ ¬ DetectsPauliError α β Q a b }

/-- `Q` has $q$-ary `[[n, k, d]]_q` quantum code parameters (`main.tex` line 178). -/
@[expose] def HasQuantumCodeParams {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F)
    (Q : Submodule ℂ ((J → I → ZMod p) → ℂ)) (n k d : ℕ) : Prop :=
  Fintype.card J = n ∧ Module.finrank ℂ Q = Fintype.card F ^ k ∧
    1 ≤ d ∧ IsQuantumCodeOfDist α β Q d

theorem hasQuantumCodeParams_fin_iff {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    (α β : Module.Basis I (ZMod p) F) (Q : Submodule ℂ (QuditSpace p I n)) (k d : ℕ) :
    HasQuantumCodeParams α β Q n k d ↔
      Module.finrank ℂ Q = Fintype.card F ^ k ∧ 1 ≤ d ∧ IsQuantumCodeOfDist α β Q d := by
  simp [HasQuantumCodeParams]

/-- Quantum MDS condition `2 * d + k = n + 2` (`2d = n - k + 2` when `k ≤ n`, `main.tex` l. 178). -/
def IsQuantumMDS (n k d : ℕ) : Prop := 2 * d + k = n + 2

theorem isQuantumMDS_iff {n k d : ℕ} (hk : k ≤ n) : IsQuantumMDS n k d ↔ 2 * d = n - k + 2 := by
  rw [IsQuantumMDS]; omega

/-- Quantum almost MDS condition `n ≤ 2 * d + k` (`n - k ≤ 2 * d`, `main.tex` l. 178). -/
def IsQuantumAlmostMDS (n k d : ℕ) : Prop := n ≤ 2 * d + k

theorem isQuantumAlmostMDS_iff (n k d : ℕ) : IsQuantumAlmostMDS n k d ↔ n - k ≤ 2 * d := by
  rw [IsQuantumAlmostMDS]; omega

theorem IsQuantumMDS.isQuantumAlmostMDS {n k d : ℕ} (h : IsQuantumMDS n k d) :
    IsQuantumAlmostMDS n k d := by rw [IsQuantumMDS] at h; rw [IsQuantumAlmostMDS]; omega

end QuantumCodeDefs

/-! ### 2. Orthonormal Code Bases and Quantum Singleton Bound -/

section OrthonormalAndSingleton

private lemma euclideanSpace_inner_eq_star_dotProduct {X : Type*} [Fintype X]
    (u w : EuclideanSpace ℂ X) :
    ⟪u, w⟫_ℂ = star (EuclideanSpace.equiv X ℂ u) ⬝ᵥ (EuclideanSpace.equiv X ℂ w) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply', Pi.star_apply, RCLike.star_def]; rfl

private lemma star_dotProduct_self_eq_zero {X : Type*} [Fintype X] {ψ : X → ℂ} :
    star ψ ⬝ᵥ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  let u : EuclideanSpace ℂ X := (EuclideanSpace.equiv X ℂ).symm ψ
  have hu : ⟪u, u⟫_ℂ = 0 := by
    rw [euclideanSpace_inner_eq_star_dotProduct, (EuclideanSpace.equiv X ℂ).apply_symm_apply]
    exact h
  have happ := congrArg (EuclideanSpace.equiv X ℂ) (inner_self_eq_zero.mp hu)
  rwa [(EuclideanSpace.equiv X ℂ).apply_symm_apply, map_zero] at happ

private noncomputable def orthonormalFamilyOfSubmodule {X : Type*} [Fintype X]
    (Q : Submodule ℂ (X → ℂ)) : Fin (Module.finrank ℂ Q) → (X → ℂ) :=
  let eL := (EuclideanSpace.equiv X ℂ).symm.toLinearEquiv
  let QE : Submodule ℂ (EuclideanSpace ℂ X) := Q.map eL.toLinearMap
  let b := (stdOrthonormalBasis ℂ QE).reindex (finCongr (eL.finrank_map_eq Q))
  fun r ↦ EuclideanSpace.equiv X ℂ (b r : EuclideanSpace ℂ X)

private lemma orthonormalFamilyOfSubmodule_mem {X : Type*} [Fintype X]
    (Q : Submodule ℂ (X → ℂ)) (r : Fin (Module.finrank ℂ Q)) :
    orthonormalFamilyOfSubmodule Q r ∈ Q := by
  dsimp only [orthonormalFamilyOfSubmodule]
  set eL := (EuclideanSpace.equiv X ℂ).symm.toLinearEquiv
  set QE : Submodule ℂ (EuclideanSpace ℂ X) := Q.map eL.toLinearMap
  set b := (stdOrthonormalBasis ℂ QE).reindex (finCongr (eL.finrank_map_eq Q))
  obtain ⟨ψ, hψ, heq⟩ := Submodule.mem_map.mp (b r).2
  have hinv : EuclideanSpace.equiv X ℂ (b r : EuclideanSpace ℂ X) = ψ := by
    rw [← heq]; exact (EuclideanSpace.equiv X ℂ).apply_symm_apply ψ
  rwa [hinv]

private lemma orthonormalFamilyOfSubmodule_dotProduct {X : Type*} [Fintype X]
    (Q : Submodule ℂ (X → ℂ)) (r s : Fin (Module.finrank ℂ Q)) :
    star (orthonormalFamilyOfSubmodule Q r) ⬝ᵥ orthonormalFamilyOfSubmodule Q s =
      if r = s then 1 else 0 := by
  dsimp only [orthonormalFamilyOfSubmodule]
  rw [← euclideanSpace_inner_eq_star_dotProduct, ← Submodule.coe_inner]
  exact orthonormal_iff_ite.mp ((stdOrthonormalBasis ℂ _).reindex _).orthonormal r s

private lemma orthonormalFamilyOfSubmodule_sum_repr {X : Type*} [Fintype X]
    (Q : Submodule ℂ (X → ℂ)) {ψ : X → ℂ} (hψ : ψ ∈ Q) :
    ∑ r : Fin (Module.finrank ℂ Q),
        (star (orthonormalFamilyOfSubmodule Q r) ⬝ᵥ ψ) • orthonormalFamilyOfSubmodule Q r = ψ := by
  dsimp only [orthonormalFamilyOfSubmodule]
  set eL := (EuclideanSpace.equiv X ℂ).symm.toLinearEquiv
  set QE : Submodule ℂ (EuclideanSpace ℂ X) := Q.map eL.toLinearMap
  set b := (stdOrthonormalBasis ℂ QE).reindex (finCongr (eL.finrank_map_eq Q))
  let ψE : QE := ⟨(EuclideanSpace.equiv X ℂ).symm ψ, Submodule.mem_map_of_mem hψ⟩
  let f : QE →ₗ[ℂ] (X → ℂ) := (EuclideanSpace.equiv X ℂ).toLinearEquiv.toLinearMap.comp QE.subtype
  have hcoe := congrArg f (b.sum_repr' ψE)
  simp only [f, map_sum, map_smul, LinearMap.comp_apply, Submodule.coe_subtype] at hcoe
  change (∑ x : Fin (Module.finrank ℂ Q), ⟪b x, ψE⟫_ℂ •
      EuclideanSpace.equiv X ℂ (b x : EuclideanSpace ℂ X)) =
    EuclideanSpace.equiv X ℂ (ψE : EuclideanSpace ℂ X) at hcoe
  have hrhs : EuclideanSpace.equiv X ℂ (ψE : EuclideanSpace ℂ X) = ψ :=
    (EuclideanSpace.equiv X ℂ).apply_symm_apply ψ
  rw [hrhs] at hcoe
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hcoe
  rw [Submodule.coe_inner, euclideanSpace_inner_eq_star_dotProduct, hrhs]

/-- Every subspace `Q` of dimension `≥ 2` admits at least one undetectable Pauli operator. -/
theorem exists_not_detectsPauliError {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {Q : Submodule ℂ ((J → I → ZMod p) → ℂ)} (hK : 2 ≤ Module.finrank ℂ Q) :
    ∃ a b : J → F, ¬ DetectsPauliError α β Q a b := by
  classical
  let _ := Fintype.ofFinite F
  by_contra hall
  push Not at hall
  let v := orthonormalFamilyOfSubmodule Q
  let i₀ : Fin (Module.finrank ℂ Q) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℂ Q) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have horth00 : star (v i₀) ⬝ᵥ v i₀ = 1 := by
    simpa using orthonormalFamilyOfSubmodule_dotProduct Q i₀ i₀
  have horth01 : star (v i₀) ⬝ᵥ v i₁ = 0 := by
    simpa [hne] using orthonormalFamilyOfSubmodule_dotProduct Q i₀ i₁
  have hpauli0 : ∀ a b : J → F,
      star (v i₀) ⬝ᵥ (Matrix.quditPauli α β a b).mulVec (v i₁) = 0 := fun a b ↦ by
    obtain ⟨c, hc⟩ := hall a b
    rw [hc (v i₀) (orthonormalFamilyOfSubmodule_mem Q i₀)
        (v i₁) (orthonormalFamilyOfSubmodule_mem Q i₁), horth01, mul_zero]
  let M : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ :=
    Matrix.of fun x y ↦ v i₀ x * star (v i₁ y)
  let B := Matrix.quditPauliBasis hαβ J
  have hM_exp : M = ∑ ab : (J → F) × (J → F), B.repr M ab • Matrix.quditPauli α β ab.1 ab.2 := by
    simpa [B] using (B.sum_repr M).symm
  have hzero : star (v i₀) ⬝ᵥ M.mulVec (v i₁) = 0 := by
    rw [hM_exp, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, hpauli0 ab.1 ab.2, smul_zero]
  have hone : star (v i₀) ⬝ᵥ M.mulVec (v i₁) = 1 := by
    have hmv : M.mulVec (v i₁) = v i₀ := by
      ext x
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
      have h11 : ∑ y : J → I → ZMod p, star (v i₁ y) * v i₁ y = 1 := by
        simpa [dotProduct] using orthonormalFamilyOfSubmodule_dotProduct Q i₁ i₁
      rw [h11, mul_one]
    rw [hmv, horth00]
  exact one_ne_zero (hone.symm.trans hzero)

/-- For `2 ≤ dim_ℂ Q`, `d ≤ quantumMinDist α β Q` iff `IsQuantumCodeOfDist α β Q d`. -/
theorem le_quantumMinDist_iff {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {Q : Submodule ℂ ((J → I → ZMod p) → ℂ)} (hK : 2 ≤ Module.finrank ℂ Q) (d : ℕ) :
    d ≤ quantumMinDist α β Q ↔ IsQuantumCodeOfDist α β Q d := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_not_detectsPauliError hαβ hK
  have hne : { w : ℕ | ∃ a b : J → F, pauliWeight a b = w ∧
      ¬ DetectsPauliError α β Q a b }.Nonempty := ⟨pauliWeight a₀ b₀, a₀, b₀, rfl, hab₀⟩
  rw [quantumMinDist]
  constructor
  · intro hd a b hlt
    by_contra hnot
    exact not_le_of_gt hlt (hd.trans (Nat.sInf_le ⟨a, b, rfl, hnot⟩))
  · intro hQ
    refine le_csInf hne ?_
    rintro w ⟨a, b, rfl, hnot⟩
    by_contra hlt
    exact hnot (hQ a b (not_le.mp hlt))

theorem isQuantumCodeOfDist_quantumMinDist {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F]
    [Finite F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {Q : Submodule ℂ ((J → I → ZMod p) → ℂ)} (hK : 2 ≤ Module.finrank ℂ Q) :
    IsQuantumCodeOfDist α β Q (quantumMinDist α β Q) :=
  (le_quantumMinDist_iff hαβ hK _).mp le_rfl

theorem one_le_quantumMinDist {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {Q : Submodule ℂ ((J → I → ZMod p) → ℂ)} (hK : 2 ≤ Module.finrank ℂ Q) :
    1 ≤ quantumMinDist α β Q := by
  rw [le_quantumMinDist_iff hαβ hK]
  intro a b hw
  rcases pauliWeight_eq_zero_iff.mp (by omega : pauliWeight a b = 0) with ⟨rfl, rfl⟩
  exact detectsPauliError_zero_zero α β Q

private lemma eq_zero_of_forall_trace_quditPauli_mul_eq_zero
    {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {M : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ}
    (hM : ∀ a b : J → F, (Matrix.quditPauli α β a b * M).trace = 0) : M = 0 := by
  classical
  let _ := Fintype.ofFinite F
  let B := Matrix.quditPauliBasis hαβ J
  have hM_exp : M = ∑ xy : (J → F) × (J → F), B.repr M xy • Matrix.quditPauli α β xy.1 xy.2 := by
    simpa [B] using (B.sum_repr M).symm
  suffices hrepr : ∀ ab : (J → F) × (J → F), B.repr M ab = 0 by
    rw [hM_exp]; exact Finset.sum_eq_zero fun ab _ ↦ by rw [hrepr ab, zero_smul]
  rintro ⟨a, b⟩
  have htr0 : ((Matrix.quditPauli α β a b)ᴴ * M).trace = 0 := by
    rw [Matrix.quditPauli_conjTranspose hαβ, smul_mul_assoc, Matrix.trace_smul,
      hM (-a) (-b), smul_zero]
  rw [hM_exp, Finset.mul_sum, Matrix.trace_sum] at htr0
  simp only [mul_smul_comm, Matrix.trace_smul,
    Matrix.trace_conjTranspose_quditPauli_mul hαβ, smul_eq_mul] at htr0
  rw [Finset.sum_eq_single (a, b)] at htr0
  · simp only [and_self, ↓reduceIte] at htr0
    exact (mul_eq_zero.mp htr0).resolve_right
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero))
  · intro xy _ hne
    have hnot : ¬(a = xy.1 ∧ b = xy.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma vonNeumannEntropy_conjTranspose_mul_self {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : Matrix ι κ ℂ) :
    (Gᴴ * G).vonNeumannEntropy = (G * Gᴴ).vonNeumannEntropy := by
  have h1 := Matrix.isHermitian_conjTranspose_mul_self G
  have h2 := Matrix.isHermitian_mul_conjTranspose_self G
  rw [h1.vonNeumannEntropy_eq_sum_negMulLog, h2.vonNeumannEntropy_eq_sum_negMulLog]
  rcases le_total (Fintype.card ι) (Fintype.card κ) with hle | hle
  · rw [h1.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h2
      (Matrix.charpoly_mul_comm_of_le Gᴴ G hle), Real.negMulLog_zero, smul_zero, zero_add]
  · rw [h2.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h1
      (Matrix.charpoly_mul_comm_of_le G Gᴴ hle), Real.negMulLog_zero, smul_zero, zero_add]

private lemma vonNeumannEntropy_map_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H.map star).vonNeumannEntropy = H.vonNeumannEntropy := by
  have hmap : H.map star = Hᵀ := by
    ext i j
    calc H.map star i j = star (H i j) := by simp
      _ = star (Hᴴ i j) := by rw [hH.eq]
      _ = Hᵀ i j := by simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hmap, hH.transpose.vonNeumannEntropy_eq_sum_negMulLog, hH.vonNeumannEntropy_eq_sum_negMulLog]
  have hcp : Hᵀ.charpoly = Polynomial.X ^ 0 * H.charpoly := by simp [Matrix.charpoly_transpose]
  rw [hH.transpose.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hH hcp,
    Real.negMulLog_zero, zero_smul, zero_add]

private lemma vonNeumannEntropy_inv_card_one_kronecker {K : ℕ} [NeZero K] {M : Type*}
    [Fintype M] [DecidableEq M] {ρ : Matrix M M ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    (((K : ℝ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ)) ⊗ₖ ρ).vonNeumannEntropy =
      Real.log K + ρ.vonNeumannEntropy := by
  have hsmul : ((K : ℝ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ)) ⊗ₖ ρ =
      (K : ℝ)⁻¹ • ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ ρ) := by
    ext ⟨r, x⟩ ⟨s, y⟩; simp [Matrix.kroneckerMap_apply, RCLike.real_smul_eq_coe_mul, mul_assoc]
  have h1ρ : ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ ρ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hρ.eq]
  have h1ρ_ent : ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ ρ).vonNeumannEntropy =
      (K : ℝ) * ρ.vonNeumannEntropy := by
    rw [Matrix.vonNeumannEntropy_def, Matrix.cfc_one_kronecker, Matrix.trace_kronecker,
      Matrix.trace_one, Fintype.card_fin]
    have hcast : ((K : ℂ) * (cfc Real.negMulLog ρ).trace) =
        RCLike.ofReal (K : ℝ) * (cfc Real.negMulLog ρ).trace := by simp
    rw [hcast, RCLike.re_ofReal_mul, ← Matrix.vonNeumannEntropy_def]
  have h1ρ_tr : RCLike.re ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ ρ).trace = (K : ℝ) := by
    rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, htr, mul_one,
      RCLike.natCast_re]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [hsmul, h1ρ.vonNeumannEntropy_smul, h1ρ_ent, h1ρ_tr, Real.negMulLog, Real.log_inv]
  field_simp [hKne]; ring

/-- Core Cerf–Cleve decoupling identity: if every Pauli on `Fin m` lifts along a bipartition
`e : (Fin m → I → ZMod p) × MB ≃ (Fin n → I → ZMod p)` to a Pauli error detected by `Q`, then the
maximally mixed code state `ρAB` satisfies `log K + S(Tr_B ρAB) = S(Tr_A ρAB)`. -/
private lemma cerf_cleve_bipartite_entropy
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {n m K : ℕ} [NeZero K] {MB : Type*} [Fintype MB] [DecidableEq MB]
    {Q : Submodule ℂ (QuditSpace p I n)} (v : Fin K → QuditSpace p I n)
    (hv_mem : ∀ r, v r ∈ Q) (hv_orth : ∀ r s, star (v r) ⬝ᵥ v s = if r = s then 1 else 0)
    (e : (Fin m → I → ZMod p) × MB ≃ (Fin n → I → ZMod p))
    (hlift : ∀ aA bA : Fin m → F, ∃ a b : Fin n → F, DetectsPauliError α β Q a b ∧
      (Matrix.quditPauli α β a b).submatrix e e =
        Matrix.quditPauli α β aA bA ⊗ₖ (1 : Matrix MB MB ℂ)) :
    let V : Matrix ((Fin m → I → ZMod p) × MB) (Fin K) ℂ := Matrix.of fun q r ↦ v r (e q)
    let ρAB : Matrix ((Fin m → I → ZMod p) × MB) ((Fin m → I → ZMod p) × MB) ℂ :=
      (K : ℝ)⁻¹ • (V * Vᴴ)
    ρAB.PosSemidef ∧ ρAB.trace = 1 ∧
      Real.log K + ρAB.partialTraceRight.vonNeumannEntropy =
        ρAB.partialTraceLeft.vonNeumannEntropy := by
  intro V ρAB
  have hVV : Vᴴ * V = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V, Matrix.of_apply]
    have hsum : ∑ q : (Fin m → I → ZMod p) × MB, star (v r (e q)) * v s (e q) =
        star (v r) ⬝ᵥ v s := by simpa [dotProduct] using e.sum_comp fun x ↦ star (v r x) * v s x
    rw [hsum, hv_orth r s]
  have hKneC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hρ_psd : ρAB.PosSemidef :=
    (by simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same V :
      (V * Vᴴ).PosSemidef).smul (inv_nonneg.mpr hKpos.le)
  have hρ_tr : ρAB.trace = 1 := by
    dsimp only [ρAB]
    rw [Matrix.trace_smul, Matrix.trace_mul_comm, hVV, Matrix.trace_one, Fintype.card_fin,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast,
      inv_mul_cancel₀ hKneC]
  refine ⟨hρ_psd, hρ_tr, ?_⟩
  let blockB (s r : Fin K) : Matrix (Fin m → I → ZMod p) (Fin m → I → ZMod p) ℂ :=
    Matrix.of fun xA yA ↦ ∑ b : MB, v s (e (xA, b)) * star (v r (e (yA, b)))
  have htrace_block : ∀ aA bA : Fin m → F, ∃ c : ℂ, ∀ t u : Fin K,
      (Matrix.quditPauli α β aA bA * blockB u t).trace = c * (if t = u then 1 else 0) := by
    intro aA bA
    obtain ⟨a, b, ⟨c, hc⟩, hsub⟩ := hlift aA bA
    refine ⟨c, fun t u ↦ ?_⟩
    have htr_calc : (Matrix.quditPauli α β aA bA * blockB u t).trace =
        star (v t) ⬝ᵥ (Matrix.quditPauli α β a b).mulVec (v u) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockB, Matrix.of_apply]
      have hlhs : (∑ xA : Fin m → I → ZMod p, ∑ yA : Fin m → I → ZMod p,
            Matrix.quditPauli α β aA bA xA yA *
              ∑ xB : MB, v u (e (yA, xB)) * star (v t (e (xA, xB)))) =
          ∑ q : (Fin m → I → ZMod p) × MB, star (v t (e q)) *
            ((Matrix.quditPauli α β aA bA ⊗ₖ (1 : Matrix MB MB ℂ)).mulVec (v u ∘ e)) q := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xA _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xB _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Function.comp_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun yA _ ↦ ?_
        rw [Finset.sum_eq_single xB]
        · simp; ring
        · intro yB _ hne; simp [hne.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hlhs, ← hsub]
      have hre : (∑ q : (Fin m → I → ZMod p) × MB,
            star (v t (e q)) * (((Matrix.quditPauli α β a b).submatrix e e).mulVec (v u ∘ e)) q) =
          ∑ q : (Fin m → I → ZMod p) × MB,
            star (v t (e q)) * ((Matrix.quditPauli α β a b).mulVec (v u)) (e q) := by
        refine Finset.sum_congr rfl fun q _ ↦ congrArg (star (v t (e q)) * ·) ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
        exact e.sum_comp fun y ↦ Matrix.quditPauli α β a b (e q) y * v u y
      rw [hre]
      exact e.sum_comp fun x ↦ star (v t x) * ((Matrix.quditPauli α β a b).mulVec (v u)) x
    rw [htr_calc, hc (v t) (hv_mem t) (v u) (hv_mem u), hv_orth t u]
  have hblock_off : ∀ {u t : Fin K}, u ≠ t → blockB u t = 0 := fun {u t} hut ↦
    eq_zero_of_forall_trace_quditPauli_mul_eq_zero hαβ fun aA bA ↦ by
      obtain ⟨c, hc⟩ := htrace_block aA bA; simpa [hut.symm] using hc t u
  have hblock_diag : ∀ u : Fin K, blockB u u = blockB 0 0 := fun u ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_trace_quditPauli_mul_eq_zero hαβ fun aA bA ↦ by
      obtain ⟨c, hc⟩ := htrace_block aA bA
      rw [mul_sub, Matrix.trace_sub, hc u u, hc 0 0]; simp
  have hptrR : ρAB.partialTraceRight = blockB 0 0 := by
    ext xA yA
    simp only [ρAB, Matrix.partialTraceRight_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Matrix.of_apply]
    rw [← Finset.smul_sum, Finset.sum_comm]
    change (K : ℝ)⁻¹ • ∑ r : Fin K, blockB r r xA yA = blockB 0 0 xA yA
    simp_rw [hblock_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      RCLike.real_smul_eq_coe_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul,
      RCLike.ofReal_inv, RCLike.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hKneC, one_mul]
  let c : ℝ := (Real.sqrt K)⁻¹
  have hc_sq : (c : ℂ) * (c : ℂ) = RCLike.ofReal ((K : ℝ)⁻¹) := by
    have hre : c * c = (K : ℝ)⁻¹ := by dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt hKpos.le]
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hre
  let G₀ : Matrix (Fin K × (Fin m → I → ZMod p)) MB ℂ :=
    Matrix.of fun rx xB ↦ (c : ℂ) * star (v rx.1 (e (rx.2, xB)))
  have hG_left : G₀ᴴ * G₀ = ρAB.partialTraceLeft := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.partialTraceLeft_apply,
      ρAB, Matrix.smul_apply, G₀, V, Matrix.of_apply, Fintype.sum_prod_type]
    simp only [star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xA _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hc_sq]; ring
  have hG_right : (G₀ * G₀ᴴ).map star =
      ((K : ℝ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ)) ⊗ₖ ρAB.partialTraceRight := by
    rw [hptrR]; ext ⟨r, xA⟩ ⟨s, yA⟩
    have hlhs : (G₀ * G₀ᴴ).map star (r, xA) (s, yA) =
        RCLike.ofReal ((K : ℝ)⁻¹) * blockB r s xA yA := by
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        G₀, blockB, Matrix.of_apply]
      simp only [star_sum, star_mul', star_star]
      simp only [Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xB _ ↦ ?_
      rw [← hc_sq]; ring
    have hrhs :
        (((K : ℝ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ)) ⊗ₖ blockB 0 0) (r, xA) (s, yA) =
          RCLike.ofReal ((K : ℝ)⁻¹) * blockB r s xA yA := by
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_mul]
      by_cases hrs : r = s
      · subst hrs; simp [hblock_diag r]
      · simp [hrs, hblock_off hrs]
    exact hlhs.trans hrhs.symm
  calc Real.log K + ρAB.partialTraceRight.vonNeumannEntropy
      = (((K : ℝ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ)) ⊗ₖ
          ρAB.partialTraceRight).vonNeumannEntropy :=
        (vonNeumannEntropy_inv_card_one_kronecker hρ_psd.partialTraceRight.isHermitian
          ((Matrix.trace_partialTraceRight ρAB).trans hρ_tr)).symm
    _ = ((G₀ * G₀ᴴ).map star).vonNeumannEntropy := by rw [hG_right]
    _ = (G₀ * G₀ᴴ).vonNeumannEntropy :=
        vonNeumannEntropy_map_star (Matrix.isHermitian_mul_conjTranspose_self G₀)
    _ = (G₀ᴴ * G₀).vonNeumannEntropy := (vonNeumannEntropy_conjTranspose_mul_self G₀).symm
    _ = ρAB.partialTraceLeft.vonNeumannEntropy := by rw [hG_left]

private lemma liftPauli_submatrix_sum {p : ℕ} [Fact p.Prime] {F I R : Type*} [Field F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype R]
    (α β : Module.Basis I (ZMod p) F) {n m d : ℕ} {Q : Submodule ℂ (QuditSpace p I n)}
    (hQ : IsQuantumCodeOfDist α β Q d) (hm : m < d)
    (eIdx : Fin m ⊕ R ≃ Fin n) :
    let eFun : (Fin m → I → ZMod p) × (R → I → ZMod p) ≃ (Fin n → I → ZMod p) :=
      (Equiv.sumArrowEquivProdArrow (Fin m) R (I → ZMod p)).symm.trans
        (Equiv.arrowCongr eIdx (Equiv.refl _))
    ∀ aA bA : Fin m → F, ∃ a b : Fin n → F, DetectsPauliError α β Q a b ∧
      (Matrix.quditPauli α β a b).submatrix eFun eFun =
        Matrix.quditPauli α β aA bA ⊗ₖ (1 : Matrix (R → I → ZMod p) (R → I → ZMod p) ℂ) := by
  intro eFun aA bA
  let a : Fin n → F := fun j ↦ Sum.elim aA 0 (eIdx.symm j)
  let b : Fin n → F := fun j ↦ Sum.elim bA 0 (eIdx.symm j)
  have hwt : pauliWeight a b < d := by
    refine lt_of_le_of_lt ?_ hm
    rw [pauliWeight]
    calc (Finset.univ.filter fun j : Fin n ↦ a j ≠ 0 ∨ b j ≠ 0).card
        ≤ (Finset.univ.map ⟨fun i : Fin m ↦ eIdx (Sum.inl i),
            fun _ _ h ↦ Sum.inl_injective (eIdx.injective h)⟩).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases h : eIdx.symm j with i₁ | r
          · simp only [Finset.mem_map, Finset.mem_univ, true_and]
            exact ⟨i₁, eIdx.eq_symm_apply.mp h.symm⟩
          · simp [a, b, h] at hj
      _ = m := by simp
  refine ⟨a, b, hQ a b hwt, ?_⟩
  ext ⟨yA, yR⟩ ⟨xA, xR⟩
  simp only [Matrix.submatrix_apply, Matrix.quditPauli_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [← eIdx.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [a, b, eFun, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  · have hterm : ∀ r : R, Matrix.singleQuditPauli α β (a (eIdx (Sum.inr r)))
        (b (eIdx (Sum.inr r))) (eFun (yA, yR) (eIdx (Sum.inr r)))
        (eFun (xA, xR) (eIdx (Sum.inr r))) = if yR r = xR r then 1 else 0 := fun r ↦ by
      have ha0 : a (eIdx (Sum.inr r)) = 0 := by simp [a]
      have hb0 : b (eIdx (Sum.inr r)) = 0 := by simp [b]
      rw [ha0, hb0, Matrix.singleQuditPauli_zero_zero, Matrix.one_apply]
      simp [eFun, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
    simp_rw [hterm]
    by_cases hR : yR = xR
    · subst hR; simp
    · simp only [hR, ↓reduceIte]
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hR
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- General $q$-ary **Quantum Singleton Bound** (`main.tex` line 178) for arbitrary subspace
dimension `K = Module.finrank ℂ Q ≥ 2`: any $n$-qudit code `Q` detecting all Pauli errors of weight
`< d` (`1 ≤ d`) satisfies `2 * (d - 1) < n` and `log K ≤ (n - 2 * (d - 1)) * log |F|`. -/
theorem quantum_singleton_bound_finrank
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {n d : ℕ} {Q : Submodule ℂ (QuditSpace p I n)}
    (hd : 1 ≤ d) (hK : 2 ≤ Module.finrank ℂ Q) (hQ : IsQuantumCodeOfDist α β Q d) :
    2 * (d - 1) < n ∧
      Real.log (Module.finrank ℂ Q) ≤ ((n - 2 * (d - 1) : ℕ) : ℝ) * Real.log (Fintype.card F) := by
  let K := Module.finrank ℂ Q
  have : NeZero K := ⟨by omega⟩
  let X := I → ZMod p
  have hcardX : Fintype.card X = Fintype.card F := Fintype.card_congr α.equivFun.symm.toEquiv
  let m₁ : ℕ := min n (d - 1)
  let m₂ : ℕ := min (n - m₁) (d - 1)
  let m₃ : ℕ := n - m₁ - m₂
  have hm_sum : m₁ + (m₂ + m₃) = n := by omega
  let eIdx₁ : Fin m₁ ⊕ (Fin m₂ ⊕ Fin m₃) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin m₁)) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr hm_sum))
  let perm12 : Fin m₂ ⊕ (Fin m₁ ⊕ Fin m₃) ≃ Fin m₁ ⊕ (Fin m₂ ⊕ Fin m₃) :=
    { toFun := fun
        | Sum.inl i₂ => Sum.inr (Sum.inl i₂)
        | Sum.inr (Sum.inl i₁) => Sum.inl i₁
        | Sum.inr (Sum.inr i₃) => Sum.inr (Sum.inr i₃)
      invFun := fun
        | Sum.inl i₁ => Sum.inr (Sum.inl i₁)
        | Sum.inr (Sum.inl i₂) => Sum.inl i₂
        | Sum.inr (Sum.inr i₃) => Sum.inr (Sum.inr i₃)
      left_inv := by rintro (i₂ | i₁ | i₃) <;> rfl
      right_inv := by rintro (i₁ | i₂ | i₃) <;> rfl }
  let eIdx₂ : Fin m₂ ⊕ (Fin m₁ ⊕ Fin m₃) ≃ Fin n := perm12.trans eIdx₁
  let eFun₁ := (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂ ⊕ Fin m₃) X).symm.trans
    (Equiv.arrowCongr eIdx₁ (Equiv.refl X))
  let eFun₂ := (Equiv.sumArrowEquivProdArrow (Fin m₂) (Fin m₁ ⊕ Fin m₃) X).symm.trans
    (Equiv.arrowCongr eIdx₂ (Equiv.refl X))
  let eR₁ := (Equiv.sumArrowEquivProdArrow (Fin m₂) (Fin m₃) X).symm
  let eR₂ := (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₃) X).symm
  let v := orthonormalFamilyOfSubmodule Q
  have hv_mem := orthonormalFamilyOfSubmodule_mem Q
  have hv_orth := orthonormalFamilyOfSubmodule_dotProduct Q
  obtain ⟨hρ1_psd, hρ1_tr, hent1⟩ := cerf_cleve_bipartite_entropy hαβ v hv_mem hv_orth eFun₁
    (liftPauli_submatrix_sum α β hQ (by omega) eIdx₁)
  obtain ⟨hρ2_psd, hρ2_tr, hent2⟩ := cerf_cleve_bipartite_entropy hαβ v hv_mem hv_orth eFun₂
    (liftPauli_submatrix_sum α β hQ (by omega) eIdx₂)
  let V₁ : Matrix ((Fin m₁ → X) × (Fin m₂ ⊕ Fin m₃ → X)) (Fin K) ℂ :=
    Matrix.of fun q r ↦ v r (eFun₁ q)
  let V₂ : Matrix ((Fin m₂ → X) × (Fin m₁ ⊕ Fin m₃ → X)) (Fin K) ℂ :=
    Matrix.of fun q r ↦ v r (eFun₂ q)
  let ρ₁ : Matrix ((Fin m₁ → X) × (Fin m₂ ⊕ Fin m₃ → X))
    ((Fin m₁ → X) × (Fin m₂ ⊕ Fin m₃ → X)) ℂ := (K : ℝ)⁻¹ • (V₁ * V₁ᴴ)
  let ρ₂ : Matrix ((Fin m₂ → X) × (Fin m₁ ⊕ Fin m₃ → X))
    ((Fin m₂ → X) × (Fin m₁ ⊕ Fin m₃ → X)) ℂ := (K : ℝ)⁻¹ • (V₂ * V₂ᴴ)
  let σ₂₃ := ρ₁.partialTraceLeft.submatrix eR₁ eR₁
  let σ₁₃ := ρ₂.partialTraceLeft.submatrix eR₂ eR₂
  have heFun : ∀ x₁ : Fin m₁ → X, ∀ x₂ : Fin m₂ → X, ∀ x₃ : Fin m₃ → X,
      eFun₂ (x₂, eR₂ (x₁, x₃)) = eFun₁ (x₁, eR₁ (x₂, x₃)) := fun x₁ x₂ x₃ ↦ by
    funext j
    simp only [eFun₁, eFun₂, eIdx₂, eR₁, eR₂, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.refl_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk]
    rcases eIdx₁.symm j with i₁ | i₂ | i₃ <;> rfl
  have hm_eq2 : ρ₂.partialTraceRight = σ₂₃.partialTraceRight := by
    ext x₂ y₂
    simp only [σ₂₃, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.submatrix_apply]
    rw [← eR₂.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp only [ρ₁, ρ₂, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V₁, V₂, Matrix.of_apply, heFun]
  have hm_eq1 : σ₁₃.partialTraceRight = ρ₁.partialTraceRight := by
    ext x₁ y₁
    simp only [σ₁₃, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.submatrix_apply]
    symm; rw [← eR₁.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    simp only [ρ₁, ρ₂, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V₁, V₂, Matrix.of_apply, heFun]
  have hm_eq3 : σ₁₃.partialTraceLeft = σ₂₃.partialTraceLeft := by
    ext x₃ y₃
    simp only [σ₁₃, σ₂₃, Matrix.partialTraceLeft_apply, Matrix.submatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp only [ρ₁, ρ₂, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V₁, V₂, Matrix.of_apply, heFun]
  have hσ23_psd : σ₂₃.PosSemidef := hρ1_psd.partialTraceLeft.submatrix eR₁
  have hσ23_tr : σ₂₃.trace = 1 := by
    simp only [σ₂₃, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (eR₁.sum_comp _).trans ((Matrix.trace_partialTraceLeft ρ₁).trans hρ1_tr)
  have hσ13_psd : σ₁₃.PosSemidef := hρ2_psd.partialTraceLeft.submatrix eR₂
  have hσ13_tr : σ₁₃.trace = 1 := by
    simp only [σ₁₃, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (eR₂.sum_comp _).trans ((Matrix.trace_partialTraceLeft ρ₂).trans hρ2_tr)
  have hent1' : Real.log K + ρ₁.partialTraceRight.vonNeumannEntropy = σ₂₃.vonNeumannEntropy := by
    rw [hent1, ← Matrix.vonNeumannEntropy_submatrix_equiv eR₁]
  have hent2' : Real.log K + σ₂₃.partialTraceRight.vonNeumannEntropy = σ₁₃.vonNeumannEntropy := by
    rw [← hm_eq2, hent2, ← Matrix.vonNeumannEntropy_submatrix_equiv eR₂]
  have hsub1 := hσ23_psd.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hσ23_tr
  have hsub2 := hσ13_psd.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hσ13_tr
  rw [hm_eq1, hm_eq3] at hsub2
  have hlogK_le : Real.log K ≤ σ₂₃.partialTraceLeft.vonNeumannEntropy := by
    linarith [hent1', hent2', hsub1, hsub2]
  have hbound3 : σ₂₃.partialTraceLeft.vonNeumannEntropy ≤
      (m₃ : ℝ) * Real.log (Fintype.card F) := by
    calc σ₂₃.partialTraceLeft.vonNeumannEntropy
        ≤ Real.log (Fintype.card (Fin m₃ → X)) :=
          hσ23_psd.partialTraceLeft.vonNeumannEntropy_le_log_card
            ((Matrix.trace_partialTraceLeft σ₂₃).trans hσ23_tr)
      _ = Real.log ((Fintype.card F ^ m₃ : ℕ) : ℝ) := by
          rw [Fintype.card_fun, hcardX, Fintype.card_fin]
      _ = (m₃ : ℝ) * Real.log (Fintype.card F) := by rw [Nat.cast_pow, Real.log_pow]
  have hlog_final : Real.log K ≤ (m₃ : ℝ) * Real.log (Fintype.card F) := hlogK_le.trans hbound3
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hK))
  have hm3_pos : 0 < m₃ := by
    by_contra hm3
    rw [show m₃ = 0 by omega, Nat.cast_zero, zero_mul] at hlog_final; linarith
  have hn_gt : 2 * (d - 1) < n := by omega
  rw [show m₃ = n - 2 * (d - 1) by omega] at hlog_final
  exact ⟨hn_gt, hlog_final⟩

/-- **Quantum Singleton Bound** (`main.tex` line 178): any $q$-ary `[[n, k, d]]_q` quantum code
with `1 ≤ k` satisfies `2 * d + k ≤ n + 2` (equivalently `k ≤ n` and `2 * d ≤ n - k + 2`). -/
theorem quantum_singleton_bound
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {n k d : ℕ} {Q : Submodule ℂ (QuditSpace p I n)}
    (hk : 1 ≤ k) (hQ : HasQuantumCodeParams α β Q n k d) :
    2 * d + k ≤ n + 2 ∧ 2 * d ≤ n - k + 2 := by
  obtain ⟨_, hdim, hd, hdist⟩ := hQ
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hK2 : 2 ≤ Module.finrank ℂ Q := by
    rw [hdim]
    exact hq2.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) hk)
  obtain ⟨hn_gt, hlog⟩ := quantum_singleton_bound_finrank hαβ hd hK2 hdist
  rw [hdim, Nat.cast_pow, Real.log_pow] at hlog
  have hlogq : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hq2))
  have hk_le : k ≤ n - 2 * (d - 1) := Nat.cast_le.mp (le_of_mul_le_mul_right hlog hlogq)
  exact ⟨by omega, by omega⟩

end OrthonormalAndSingleton

/-! ### 3. CSS Quantum Code Construction (Theorem 6.7) -/

section CSSConstruction

/-- Joint $+1$-eigenspace CSS quantum code `cssCode α β C₁ C₂` stabilized by all $X$-operators
`quditPauli α β u 0` (`u ∈ C₂.euclideanDual`) and $Z$-operators `quditPauli α β 0 v`
(`v ∈ C₁.euclideanDual`). -/
noncomputable def cssCode {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {n : ℕ} (α β : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F (Fin n)) : Submodule ℂ (QuditSpace p I n) where
  carrier := { ψ |
    (∀ u ∈ C₂.euclideanDual, (Matrix.quditPauli α β u 0).mulVec ψ = ψ) ∧
    (∀ v ∈ C₁.euclideanDual, (Matrix.quditPauli α β 0 v).mulVec ψ = ψ) }
  zero_mem' := ⟨fun _ _ ↦ Matrix.mulVec_zero _, fun _ _ ↦ Matrix.mulVec_zero _⟩
  add_mem' hψ hφ :=
    ⟨fun u hu ↦ by rw [Matrix.mulVec_add, hψ.1 u hu, hφ.1 u hu],
     fun v hv ↦ by rw [Matrix.mulVec_add, hψ.2 v hv, hφ.2 v hv]⟩
  smul_mem' c ψ hψ :=
    ⟨fun u hu ↦ by rw [Matrix.mulVec_smul, hψ.1 u hu],
     fun v hv ↦ by rw [Matrix.mulVec_smul, hψ.2 v hv]⟩

theorem mem_cssCode {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {n : ℕ} (α β : Module.Basis I (ZMod p) F)
    (C₁ C₂ : LinearCode F (Fin n)) (ψ : QuditSpace p I n) :
    ψ ∈ cssCode α β C₁ C₂ ↔
      (∀ u ∈ C₂.euclideanDual, (Matrix.quditPauli α β u 0).mulVec ψ = ψ) ∧
      (∀ v ∈ C₁.euclideanDual, (Matrix.quditPauli α β 0 v).mulVec ψ = ψ) := Iff.rfl

/-- Set of nontrivial CSS logical representatives `(C₁ \ C₂⊥) ∪ (C₂ \ C₁⊥)` in Theorem 6.7. -/
def cssLogicalSet {F : Type*} [Field F] {n : ℕ} (C₁ C₂ : LinearCode F (Fin n)) :
    Set (Fin n → F) :=
  ((C₁ : Set (Fin n → F)) \ (C₂.euclideanDual : Set (Fin n → F))) ∪
    ((C₂ : Set (Fin n → F)) \ (C₁.euclideanDual : Set (Fin n → F)))

/-- CSS distance parameter `d = min { w_H(x) : x ∈ (C₁ \ C₂⊥) ∪ (C₂ \ C₁⊥) }` in Theorem 6.7. -/
noncomputable def cssDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) : ℕ :=
  sInf (hammingNorm '' cssLogicalSet C₁ C₂)

private lemma quditSymplecticTrace_eq_trace_dotProduct {p : ℕ} [Fact p.Prime] {F J : Type*}
    [Field F] [Algebra (ZMod p) F] [Fintype J] (a b : J → F) :
    Matrix.quditSymplecticTrace p a b = Algebra.trace (ZMod p) F (a ⬝ᵥ b) := by
  rw [Matrix.quditSymplecticTrace_def, dotProduct, map_sum]

private lemma exists_mem_with_quditSymplecticTrace_ne_zero {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Algebra (ZMod p) F] [Finite I] (α : Module.Basis I (ZMod p) F)
    {n : ℕ} {S : LinearCode F (Fin n)} {x : Fin n → F} (hx : x ∉ S.euclideanDual) :
    ∃ y ∈ S, Matrix.quditSymplecticTrace p x y ≠ 0 := by
  have : Module.Finite (ZMod p) F := Module.Finite.of_basis α
  rw [Submodule.mem_euclideanDual'] at hx; push Not at hx
  obtain ⟨y₀, hy₀, hdot⟩ := hx
  have hnd : ¬ ∀ c : F, Algebra.trace (ZMod p) F (c * (x ⬝ᵥ y₀)) = 0 := fun hall ↦
    hdot ((traceForm_nondegenerate (ZMod p) F).2 (x ⬝ᵥ y₀) fun c ↦ by
      simpa [Algebra.traceForm_apply] using hall c)
  obtain ⟨c, hc⟩ := not_forall.mp hnd
  refine ⟨c • y₀, S.smul_mem c hy₀, ?_⟩
  rwa [quditSymplecticTrace_eq_trace_dotProduct, dotProduct_smul, smul_eq_mul]

/-- Exact dimension formula: if `C₂.euclideanDual ≤ C₁`, then
`dim_ℂ (cssCode α β C₁ C₂) = |F|^{dim C₁ + dim C₂ - n}`. -/
theorem finrank_cssCode {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} (hdual : C₂.euclideanDual ≤ C₁) :
    Module.finrank ℂ (cssCode α β C₁ C₂) =
      Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n) := by
  classical
  let SX : Finset (Fin n → F) := Finset.univ.filter (· ∈ C₂.euclideanDual)
  let SZ : Finset (Fin n → F) := Finset.univ.filter (· ∈ C₁.euclideanDual)
  have hSX_card : SX.card = Fintype.card F ^ Module.finrank F C₂.euclideanDual := by
    have hc := Module.natCard_eq_pow_finrank (K := F) (V := C₂.euclideanDual)
    simp only [Nat.card_eq_fintype_card] at hc
    exact (Fintype.card_subtype (· ∈ C₂.euclideanDual)).symm.trans hc
  have hSZ_card : SZ.card = Fintype.card F ^ Module.finrank F C₁.euclideanDual := by
    have hc := Module.natCard_eq_pow_finrank (K := F) (V := C₁.euclideanDual)
    simp only [Nat.card_eq_fintype_card] at hc
    exact (Fintype.card_subtype (· ∈ C₁.euclideanDual)).symm.trans hc
  have hN_ne : ((SX.card * SZ.card : ℕ) : ℂ) ≠ 0 := by
    rw [hSX_card, hSZ_card]
    exact Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ Fintype.card_ne_zero)
      (pow_ne_zero _ Fintype.card_ne_zero))
  let P : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ :=
    ((SX.card * SZ.card : ℕ) : ℂ)⁻¹ • ∑ u ∈ SX, ∑ v ∈ SZ, Matrix.quditPauli α β u v
  have hsymp_zero : ∀ {u v : Fin n → F}, u ∈ C₂.euclideanDual → v ∈ C₁.euclideanDual →
      Matrix.quditSymplecticTrace p u v = 0 := fun {u v} hu hv ↦ by
    rw [quditSymplecticTrace_eq_trace_dotProduct, Submodule.mem_euclideanDual.mp hv u (hdual hu),
      map_zero]
  have hP_leftX : ∀ {u₀ : Fin n → F}, u₀ ∈ C₂.euclideanDual →
      Matrix.quditPauli α β u₀ 0 * P = P := fun {u₀} hu₀ ↦ by
    dsimp only [P]; rw [mul_smul_comm]; congr 1; rw [Finset.mul_sum]
    have hstep : (∑ u ∈ SX, Matrix.quditPauli α β u₀ 0 * ∑ v ∈ SZ, Matrix.quditPauli α β u v) =
        ∑ u ∈ SX, ∑ v ∈ SZ, Matrix.quditPauli α β (u₀ + u) v :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Matrix.quditPauli_mul hαβ, Matrix.quditSymplecticTrace_zero_right,
          WeylHeisenberg.rootOfUnity_zero, one_smul, zero_add]
    rw [hstep]
    exact Finset.sum_bij (fun u _ ↦ u₀ + u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₂.euclideanDual.add_mem hu₀ (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun u hu ↦ ⟨-u₀ + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₂.euclideanDual.add_mem (C₂.euclideanDual.neg_mem hu₀) (Finset.mem_filter.mp hu).2⟩,
        by abel⟩) (fun _ _ ↦ rfl)
  have hP_leftZ : ∀ {v₀ : Fin n → F}, v₀ ∈ C₁.euclideanDual →
      Matrix.quditPauli α β 0 v₀ * P = P := fun {v₀} hv₀ ↦ by
    dsimp only [P]; rw [mul_smul_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.mul_sum]
    have hstep : (∑ v ∈ SZ, Matrix.quditPauli α β 0 v₀ * Matrix.quditPauli α β u v) =
        ∑ v ∈ SZ, Matrix.quditPauli α β u (v₀ + v) :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [Matrix.quditPauli_mul hαβ, hsymp_zero (Finset.mem_filter.mp hu).2 hv₀,
          WeylHeisenberg.rootOfUnity_zero, one_smul, zero_add]
    rw [hstep]
    exact Finset.sum_bij (fun v _ ↦ v₀ + v)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₁.euclideanDual.add_mem hv₀ (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun v hv ↦ ⟨-v₀ + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₁.euclideanDual.add_mem (C₁.euclideanDual.neg_mem hv₀) (Finset.mem_filter.mp hv).2⟩,
        by abel⟩) (fun _ _ ↦ rfl)
  have hP_herm : Pᴴ = P := by
    dsimp only [P]
    rw [Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1; rw [Matrix.conjTranspose_sum]
    have hstep : (∑ u ∈ SX, (∑ v ∈ SZ, Matrix.quditPauli α β u v)ᴴ) =
        ∑ u ∈ SX, ∑ v ∈ SZ, Matrix.quditPauli α β (-u) (-v) :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Matrix.quditPauli_conjTranspose hαβ,
          hsymp_zero (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2,
          WeylHeisenberg.rootOfUnity_zero, one_smul]
    rw [hstep]
    refine Finset.sum_bij (fun u _ ↦ -u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₂.euclideanDual.neg_mem (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun u hu ↦ ⟨-u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₂.euclideanDual.neg_mem (Finset.mem_filter.mp hu).2⟩, neg_neg u⟩) fun u _ ↦ ?_
    exact Finset.sum_bij (fun v _ ↦ -v)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₁.euclideanDual.neg_mem (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun v hv ↦ ⟨-v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C₁.euclideanDual.neg_mem (Finset.mem_filter.mp hv).2⟩, neg_neg v⟩) (fun _ _ ↦ rfl)
  have hP_fix : ∀ {ψ : QuditSpace p I n}, ψ ∈ cssCode α β C₁ C₂ → P.mulVec ψ = ψ :=
    fun {ψ} hψ ↦ by
      dsimp only [P]; rw [Matrix.smul_mulVec]
      have hsum : (∑ u ∈ SX, ∑ v ∈ SZ, Matrix.quditPauli α β u v).mulVec ψ =
          ((SX.card * SZ.card : ℕ) : ℂ) • ψ := by
        rw [Matrix.sum_mulVec]
        have hinner : ∀ u ∈ SX, (∑ v ∈ SZ, Matrix.quditPauli α β u v).mulVec ψ =
            (SZ.card : ℂ) • ψ := fun u hu ↦ by
          rw [Matrix.sum_mulVec]
          have hterm : ∀ v ∈ SZ, (Matrix.quditPauli α β u v).mulVec ψ = ψ := fun v hv ↦ by
            have hmul : Matrix.quditPauli α β u 0 * Matrix.quditPauli α β 0 v =
                Matrix.quditPauli α β u v := by
              rw [Matrix.quditPauli_mul hαβ, Matrix.quditSymplecticTrace_zero_right,
                WeylHeisenberg.rootOfUnity_zero, one_smul, add_zero, zero_add]
            rw [← hmul, ← Matrix.mulVec_mulVec, hψ.2 v (Finset.mem_filter.mp hv).2,
              hψ.1 u (Finset.mem_filter.mp hu).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.cast_smul_eq_nsmul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
          smul_smul, Nat.cast_mul]
      rw [hsum, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  have hP_mem : ∀ φ : QuditSpace p I n, P.mulVec φ ∈ cssCode α β C₁ C₂ := fun φ ↦
    ⟨fun u hu ↦ by rw [Matrix.mulVec_mulVec, hP_leftX hu],
     fun v hv ↦ by rw [Matrix.mulVec_mulVec, hP_leftZ hv]⟩
  let Q := cssCode α β C₁ C₂
  let K := Module.finrank ℂ Q
  let w := orthonormalFamilyOfSubmodule Q
  let V : Matrix (Fin n → I → ZMod p) (Fin K) ℂ := Matrix.of fun x r ↦ w r x
  have hPV : P * V = V := by
    ext x r; exact congrFun (hP_fix (orthonormalFamilyOfSubmodule_mem Q r)) x
  have hVVP : (V * Vᴴ) * P = P := by
    ext x y
    have hcol : (fun z ↦ P z y) = P.mulVec (Pi.single y 1) := by ext z; simp [Matrix.mulVec_single]
    have hexp := orthonormalFamilyOfSubmodule_sum_repr Q (hcol ▸ hP_mem (Pi.single y 1))
    have hmul : ((V * Vᴴ) * P) x y =
        (∑ r : Fin K, (star (w r) ⬝ᵥ fun z ↦ P z y) • w r) x := by
      have hlhs : ((V * Vᴴ) * P) x y =
          ∑ z, (∑ r : Fin K, w r x * star (w r z)) * P z y := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply]
      have hrhs : (∑ r : Fin K, (star (w r) ⬝ᵥ fun z ↦ P z y) • w r) x =
          ∑ r : Fin K, (∑ z, star (w r z) * P z y) * w r x := by
        simp only [Finset.sum_apply, Pi.smul_apply, dotProduct, smul_eq_mul, Pi.star_apply]
      rw [hlhs, hrhs]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hmul, hexp]
  have hP_eq_VV : P = V * Vᴴ := by
    calc P = Pᴴ := hP_herm.symm
      _ = ((V * Vᴴ) * P)ᴴ := by rw [hVVP]
      _ = P * (V * Vᴴ) := by
        rw [Matrix.conjTranspose_mul, hP_herm, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      _ = V * Vᴴ := by rw [← Matrix.mul_assoc, hPV]
  have hVV_one : Vᴴ * V = 1 := by
    ext r s
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    exact orthonormalFamilyOfSubmodule_dotProduct Q r s
  have htr_K : P.trace = (K : ℂ) := by
    rw [hP_eq_VV, Matrix.trace_mul_comm, hVV_one, Matrix.trace_one, Fintype.card_fin]
  have htr_P : P.trace =
      ((SX.card * SZ.card : ℕ) : ℂ)⁻¹ * ((Fintype.card F ^ n : ℕ) : ℂ) := by
    dsimp only [P]; rw [Matrix.trace_smul, smul_eq_mul]; congr 1; rw [Matrix.trace_sum]
    have h0X : (0 : Fin n → F) ∈ SX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem _⟩
    have h0Z : (0 : Fin n → F) ∈ SZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem _⟩
    rw [Finset.sum_eq_single 0]
    · rw [Matrix.trace_sum, Finset.sum_eq_single 0]
      · rw [Matrix.trace_quditPauli]; simp
      · intro v _ hv0; rw [Matrix.trace_quditPauli]; simp [hv0]
      · intro hm; exact (hm h0Z).elim
    · intro u _ hu0; rw [Matrix.trace_sum]
      exact Finset.sum_eq_zero fun _ _ ↦ by rw [Matrix.trace_quditPauli]; simp [hu0]
    · intro hm; exact (hm h0X).elim
  have hdim1 := Submodule.finrank_add_finrank_euclideanDual C₁
  have hdim2 := Submodule.finrank_add_finrank_euclideanDual C₂
  rw [Fintype.card_fin] at hdim1 hdim2
  have hle_dual : Module.finrank F C₂.euclideanDual ≤ Module.finrank F C₁ :=
    Submodule.finrank_mono hdual
  have hprod_nat : (SX.card * SZ.card) *
      (Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n)) = Fintype.card F ^ n := by
    rw [hSX_card, hSZ_card, ← pow_add, ← pow_add]; congr 1; omega
  have hcast_prod : ((Fintype.card F ^ n : ℕ) : ℂ) =
      ((SX.card * SZ.card : ℕ) : ℂ) *
        ((Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n) : ℕ) : ℂ) := by
    rw [← hprod_nat, Nat.cast_mul]
  have htr_pow : P.trace =
      ((Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n) : ℕ) : ℂ) := by
    rw [htr_P, hcast_prod, inv_mul_cancel_left₀ hN_ne]
  exact Nat.cast_injective (R := ℂ) (htr_K.symm.trans htr_pow)

private lemma star_dotProduct_quditPauli_eq_zero_of_stabilizer
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F] [Finite F]
    [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {a b u v : Fin n → F} {ψ φ : QuditSpace p I n}
    (hφ : (Matrix.quditPauli α β u v).mulVec φ = φ)
    (hψ : (Matrix.quditPauli α β (-u) (-v)).mulVec ψ = ψ)
    (huv : Matrix.quditSymplecticTrace p u v = 0)
    (hne : Matrix.quditSymplecticTrace p u b - Matrix.quditSymplecticTrace p a v ≠ 0) :
    star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ = 0 := by
  have hadj_ψ : (Matrix.quditPauli α β u v)ᴴ.mulVec ψ = ψ := by
    rw [Matrix.quditPauli_conjTranspose hαβ, huv, WeylHeisenberg.rootOfUnity_zero, one_smul, hψ]
  have hadj_dot : ∀ ξ : QuditSpace p I n,
      star ψ ⬝ᵥ (Matrix.quditPauli α β u v).mulVec ξ = star ψ ⬝ᵥ ξ := fun ξ ↦ by
    conv_rhs => rw [← hadj_ψ]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let ω := WeylHeisenberg.rootOfUnity
    (Matrix.quditSymplecticTrace p u b - Matrix.quditSymplecticTrace p a v)
  have hcalc : star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ =
      ω * (star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ) := by
    calc star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ
        = star ψ ⬝ᵥ (Matrix.quditPauli α β a b * Matrix.quditPauli α β u v).mulVec φ := by
          rw [← Matrix.mulVec_mulVec, hφ]
      _ = ω * (star ψ ⬝ᵥ (Matrix.quditPauli α β u v).mulVec
            ((Matrix.quditPauli α β a b).mulVec φ)) := by
          rw [Matrix.quditPauli_mul_comm hαβ a b u v, Matrix.smul_mulVec, dotProduct_smul,
            smul_eq_mul, Matrix.mulVec_mulVec]
      _ = ω * (star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ) := by rw [hadj_dot]
  have hsub : (ω - 1) * (star ψ ⬝ᵥ (Matrix.quditPauli α β a b).mulVec φ) = 0 := by
    linear_combination -hcalc
  exact (mul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hne))

/-- Universal CSS error-detection theorem: for any `d : ℕ` bounding the Hamming weight of every
element of `cssLogicalSet C₁ C₂`, `cssCode α β C₁ C₂` detects all Pauli errors of weight `< d`. -/
theorem isQuantumCodeOfDist_cssCode_of_le {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Finite F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} {d : ℕ}
    (hd : ∀ x ∈ cssLogicalSet C₁ C₂, d ≤ hammingNorm x) :
    IsQuantumCodeOfDist α β (cssCode α β C₁ C₂) d := by
  intro a b hwt
  by_cases haC1 : a ∈ C₁
  · by_cases hbC2 : b ∈ C₂
    · have ha_stab : a ∈ C₂.euclideanDual := by
        by_contra ha_not
        exact not_le_of_gt (lt_of_le_of_lt (hammingNorm_left_le_pauliWeight a b) hwt)
          (hd a (Or.inl ⟨haC1, ha_not⟩))
      have hb_stab : b ∈ C₁.euclideanDual := by
        by_contra hb_not
        exact not_le_of_gt (lt_of_le_of_lt (hammingNorm_right_le_pauliWeight a b) hwt)
          (hd b (Or.inr ⟨hbC2, hb_not⟩))
      refine ⟨1, fun _ _ φ hφ ↦ ?_⟩
      have hmul : Matrix.quditPauli α β a 0 * Matrix.quditPauli α β 0 b =
          Matrix.quditPauli α β a b := by
        rw [Matrix.quditPauli_mul hαβ, Matrix.quditSymplecticTrace_zero_right,
          WeylHeisenberg.rootOfUnity_zero, one_smul, add_zero, zero_add]
      rw [← hmul, ← Matrix.mulVec_mulVec, hφ.2 b hb_stab, hφ.1 a ha_stab, one_mul]
    · have hb_not : b ∉ (C₂.euclideanDual).euclideanDual := by
        rwa [Submodule.euclideanDual_euclideanDual]
      obtain ⟨u, hu, htr_ne⟩ := exists_mem_with_quditSymplecticTrace_ne_zero α hb_not
      refine ⟨0, fun ψ hψ φ hφ ↦ ?_⟩; rw [zero_mul]
      refine star_dotProduct_quditPauli_eq_zero_of_stabilizer hαβ (hφ.1 u hu)
        (by simpa using hψ.1 (-u) (C₂.euclideanDual.neg_mem hu))
        (Matrix.quditSymplecticTrace_zero_right p u) ?_
      rwa [Matrix.quditSymplecticTrace_zero_right, sub_zero, Matrix.quditSymplecticTrace_comm]
  · have ha_not : a ∉ (C₁.euclideanDual).euclideanDual := by
      rwa [Submodule.euclideanDual_euclideanDual]
    obtain ⟨v, hv, htr_ne⟩ := exists_mem_with_quditSymplecticTrace_ne_zero α ha_not
    refine ⟨0, fun ψ hψ φ hφ ↦ ?_⟩; rw [zero_mul]
    refine star_dotProduct_quditPauli_eq_zero_of_stabilizer hαβ (hφ.2 v hv)
      (by simpa using hψ.2 (-v) (C₁.euclideanDual.neg_mem hv))
      (Matrix.quditSymplecticTrace_zero_left p v) ?_
    rwa [Matrix.quditSymplecticTrace_zero_left, zero_sub, neg_ne_zero]

private lemma not_detectsPauliError_of_logical_anticommute
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {Q : Submodule ℂ (QuditSpace p I n)} (hpos : 1 ≤ Module.finrank ℂ Q)
    {a b a' b' : Fin n → F}
    (hmap1 : ∀ ξ ∈ Q, (Matrix.quditPauli α β a b).mulVec ξ ∈ Q)
    (hmap2 : ∀ ξ ∈ Q, (Matrix.quditPauli α β a' b').mulVec ξ ∈ Q)
    (hne : Matrix.quditSymplecticTrace p a' b - Matrix.quditSymplecticTrace p a b' ≠ 0) :
    ¬ DetectsPauliError α β Q a b := by
  rintro ⟨c, hc⟩
  have heig : ∀ ξ ∈ Q, (Matrix.quditPauli α β a b).mulVec ξ = c • ξ := fun ξ hξ ↦ by
    let η := (Matrix.quditPauli α β a b).mulVec ξ - c • ξ
    have hη_mem : η ∈ Q := Q.sub_mem (hmap1 ξ hξ) (Q.smul_mem c hξ)
    have hη0 : star η ⬝ᵥ η = 0 := by
      dsimp only [η]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc η hη_mem ξ hξ, sub_self]
    exact sub_eq_zero.mp (star_dotProduct_self_eq_zero.mp hη0)
  let i₀ : Fin (Module.finrank ℂ Q) := ⟨0, hpos⟩
  let φ := orthonormalFamilyOfSubmodule Q i₀
  have hφ_mem : φ ∈ Q := orthonormalFamilyOfSubmodule_mem Q i₀
  have hφ_ne : φ ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : star φ ⬝ᵥ φ = 1 := by simpa [φ] using orthonormalFamilyOfSubmodule_dotProduct Q i₀ i₀
    rwa [h0, star_zero, zero_dotProduct] at h1
  let φ' := (Matrix.quditPauli α β a' b').mulVec φ
  have hφ'_ne : φ' ≠ 0 := fun h0 ↦ hφ_ne <| by
    have hinv : (Matrix.quditPauli α β a' b')ᴴ.mulVec φ' = φ := by
      dsimp only [φ']
      rw [Matrix.mulVec_mulVec, Matrix.quditPauli_conjTranspose_mul_self, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hinv; exact hinv.symm
  have hc_ne : c ≠ 0 := fun hc0 ↦ hφ_ne <| by
    have h0 : (Matrix.quditPauli α β a b).mulVec φ = 0 := by rw [heig φ hφ_mem, hc0, zero_smul]
    have hinv : (Matrix.quditPauli α β a b)ᴴ.mulVec ((Matrix.quditPauli α β a b).mulVec φ) = φ := by
      rw [Matrix.mulVec_mulVec, Matrix.quditPauli_conjTranspose_mul_self, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hinv; exact hinv.symm
  let ω := WeylHeisenberg.rootOfUnity
    (Matrix.quditSymplecticTrace p a' b - Matrix.quditSymplecticTrace p a b')
  have heq : c • φ' = (ω * c) • φ' := by
    calc c • φ' = (Matrix.quditPauli α β a b).mulVec φ' := (heig φ' (hmap2 φ hφ_mem)).symm
      _ = (Matrix.quditPauli α β a b * Matrix.quditPauli α β a' b').mulVec φ := by
          rw [Matrix.mulVec_mulVec]
      _ = ω • ((Matrix.quditPauli α β a' b').mulVec ((Matrix.quditPauli α β a b).mulVec φ)) := by
          rw [Matrix.quditPauli_mul_comm hαβ a b a' b', Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      _ = (ω * c) • φ' := by rw [heig φ hφ_mem, Matrix.mulVec_smul, smul_smul]
  have hω1 : ω = 1 :=
    mul_right_cancel₀ hc_ne (by simpa using (smul_left_injective ℂ hφ'_ne heq).symm)
  exact hne ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hω1)

/-- **Theorem 6.7 (`\label{CSS construction}`)**, general CSS construction (`main.tex` lines
561–563): for linear codes `C₁, C₂ : LinearCode F (Fin n)` with `C₂.euclideanDual ≤ C₁` and
`n < dim C₁ + dim C₂`, `cssCode α β C₁ C₂` is an `[[n, k₁ + k₂ - n, cssDist C₁ C₂]]_q` quantum code
with exact quantum minimum distance `cssDist C₁ C₂`. -/
theorem css_construction {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ C₂ : LinearCode F (Fin n)} (hdual : C₂.euclideanDual ≤ C₁)
    (hnk : n < Module.finrank F C₁ + Module.finrank F C₂) :
    quantumMinDist α β (cssCode α β C₁ C₂) = cssDist C₁ C₂ ∧
      HasQuantumCodeParams α β (cssCode α β C₁ C₂)
        n (Module.finrank F C₁ + Module.finrank F C₂ - n) (cssDist C₁ C₂) := by
  have hdim_Q := finrank_cssCode hαβ hdual
  have hk_pos : 1 ≤ Module.finrank F C₁ + Module.finrank F C₂ - n := by omega
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hK2 : 2 ≤ Module.finrank ℂ (cssCode α β C₁ C₂) := by
    rw [hdim_Q]
    exact hq2.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) hk_pos)
  have hlt_dim : Module.finrank F C₂.euclideanDual < Module.finrank F C₁ := by
    have h2 := Submodule.finrank_add_finrank_euclideanDual C₂
    rw [Fintype.card_fin] at h2; omega
  have hex_x : ∃ x ∈ C₁, x ∉ C₂.euclideanDual := by
    by_contra hnot; push Not at hnot; exact not_le_of_gt hlt_dim (Submodule.finrank_mono hnot)
  obtain ⟨x₀, hx₀1, hx₀2⟩ := hex_x
  have hlog_ne : (hammingNorm '' cssLogicalSet C₁ C₂).Nonempty :=
    ⟨hammingNorm x₀, x₀, Or.inl ⟨hx₀1, hx₀2⟩, rfl⟩
  have hle_min : cssDist C₁ C₂ ≤ quantumMinDist α β (cssCode α β C₁ C₂) := by
    rw [le_quantumMinDist_iff hαβ hK2]
    exact isQuantumCodeOfDist_cssCode_of_le hαβ fun x hx ↦
      Nat.sInf_le (Set.mem_image_of_mem hammingNorm hx)
  have hpresX : ∀ {x : Fin n → F}, x ∈ C₁ → ∀ ξ ∈ cssCode α β C₁ C₂,
      (Matrix.quditPauli α β x 0).mulVec ξ ∈ cssCode α β C₁ C₂ := fun {x} hx ξ hξ ↦
    ⟨fun u hu ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.quditPauli_mul_comm hαβ u 0 x 0,
        Matrix.quditSymplecticTrace_zero_right, Matrix.quditSymplecticTrace_zero_right,
        sub_self, WeylHeisenberg.rootOfUnity_zero, one_smul, ← Matrix.mulVec_mulVec, hξ.1 u hu],
     fun v hv ↦ by
      have htr0 : Matrix.quditSymplecticTrace p x v = 0 := by
        rw [quditSymplecticTrace_eq_trace_dotProduct, Submodule.mem_euclideanDual.mp hv x hx,
          map_zero]
      rw [Matrix.mulVec_mulVec, Matrix.quditPauli_mul_comm hαβ 0 v x 0, htr0,
        Matrix.quditSymplecticTrace_zero_left, sub_self, WeylHeisenberg.rootOfUnity_zero,
        one_smul, ← Matrix.mulVec_mulVec, hξ.2 v hv]⟩
  have hpresZ : ∀ {y : Fin n → F}, y ∈ C₂ → ∀ ξ ∈ cssCode α β C₁ C₂,
      (Matrix.quditPauli α β 0 y).mulVec ξ ∈ cssCode α β C₁ C₂ := fun {y} hy ξ hξ ↦
    ⟨fun u hu ↦ by
      have htr0 : Matrix.quditSymplecticTrace p u y = 0 := by
        rw [quditSymplecticTrace_eq_trace_dotProduct, Submodule.mem_euclideanDual'.mp hu y hy,
          map_zero]
      rw [Matrix.mulVec_mulVec, Matrix.quditPauli_mul_comm hαβ u 0 0 y,
        Matrix.quditSymplecticTrace_zero_left, htr0, sub_self, WeylHeisenberg.rootOfUnity_zero,
        one_smul, ← Matrix.mulVec_mulVec, hξ.1 u hu],
     fun v hv ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.quditPauli_mul_comm hαβ 0 v 0 y,
        Matrix.quditSymplecticTrace_zero_left, Matrix.quditSymplecticTrace_zero_left,
        sub_self, WeylHeisenberg.rootOfUnity_zero, one_smul, ← Matrix.mulVec_mulVec, hξ.2 v hv]⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := Nat.sInf_mem hlog_ne
  have hmin_le : quantumMinDist α β (cssCode α β C₁ C₂) ≤ cssDist C₁ C₂ := by
    change quantumMinDist α β (cssCode α β C₁ C₂) ≤ sInf (hammingNorm '' cssLogicalSet C₁ C₂)
    rw [← hx_eq]
    rcases hx_mem with hx | hx
    · obtain ⟨v, hv, htr_ne⟩ := exists_mem_with_quditSymplecticTrace_ne_zero α hx.2
      exact Nat.sInf_le ⟨x, 0, pauliWeight_zero_right x,
        not_detectsPauliError_of_logical_anticommute hαβ (by omega) (hpresX hx.1) (hpresZ hv)
          (by rwa [Matrix.quditSymplecticTrace_zero_left, zero_sub, neg_ne_zero])⟩
    · obtain ⟨u, hu, htr_ne⟩ := exists_mem_with_quditSymplecticTrace_ne_zero α hx.2
      exact Nat.sInf_le ⟨0, x, pauliWeight_zero_left x,
        not_detectsPauliError_of_logical_anticommute hαβ (by omega) (hpresZ hx.1) (hpresX hu)
          (by rwa [Matrix.quditSymplecticTrace_zero_left, sub_zero,
            Matrix.quditSymplecticTrace_comm])⟩
  have heq : quantumMinDist α β (cssCode α β C₁ C₂) = cssDist C₁ C₂ :=
    le_antisymm hmin_le hle_min
  exact ⟨heq, Fintype.card_fin n, hdim_Q, heq ▸ one_le_quantumMinDist hαβ hK2,
    heq ▸ isQuantumCodeOfDist_quantumMinDist hαβ hK2⟩

/-- **Theorem 6.7 (`\label{CSS construction}`)**, Euclidean dual-containing specialization
(`main.tex` lines 563–564): if `C₁.euclideanDual ≤ C₁`, `cssCode α β C₁ C₁` has dimension
`|F|^{2 dim C₁ - n}` and detects all Pauli errors of weight `< d_H(C₁)` (including `2 dim C₁ = n`).
When `n < 2 dim C₁`, `quantumMinDist α β (cssCode α β C₁ C₁) = sInf (hammingNorm '' (C₁ \ C₁⊥))`. -/
theorem css_selfDualContaining {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {C₁ : LinearCode F (Fin n)} (hdual : C₁.euclideanDual ≤ C₁) :
    Module.finrank ℂ (cssCode α β C₁ C₁) = Fintype.card F ^ (2 * Module.finrank F C₁ - n) ∧
      IsQuantumCodeOfDist α β (cssCode α β C₁ C₁) (C₁ : Set (Fin n → F)).hammingMinDist ∧
      (n < 2 * Module.finrank F C₁ →
        quantumMinDist α β (cssCode α β C₁ C₁) =
          sInf (hammingNorm '' ((C₁ : Set (Fin n → F)) \ (C₁.euclideanDual : Set (Fin n → F)))) ∧
        (C₁ : Set (Fin n → F)).hammingMinDist ≤ quantumMinDist α β (cssCode α β C₁ C₁)) := by
  have hdim : Module.finrank ℂ (cssCode α β C₁ C₁) =
      Fintype.card F ^ (2 * Module.finrank F C₁ - n) := by
    rw [finrank_cssCode hαβ hdual, two_mul]
  have hdist : IsQuantumCodeOfDist α β (cssCode α β C₁ C₁)
      (C₁ : Set (Fin n → F)).hammingMinDist :=
    isQuantumCodeOfDist_cssCode_of_le hαβ fun x hx ↦ by
      have hxC1 : x ∈ C₁ ∧ x ∉ C₁.euclideanDual := by rcases hx with h | h <;> exact h
      exact Set.hammingMinDist_le_hammingNorm C₁.zero_mem hxC1.1
        (fun h0 ↦ hxC1.2 (h0 ▸ C₁.euclideanDual.zero_mem))
  refine ⟨hdim, hdist, fun hnk ↦ ?_⟩
  obtain ⟨hqeq, _⟩ := css_construction hαβ hdual (by omega : n < Module.finrank F C₁ + _)
  have hk_pos : 1 ≤ 2 * Module.finrank F C₁ - n := by omega
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hK2 : 2 ≤ Module.finrank ℂ (cssCode α β C₁ C₁) := by
    rw [hdim]
    exact hq2.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) hk_pos)
  exact ⟨hqeq.trans (by rw [cssDist, cssLogicalSet, Set.union_self]),
    (le_quantumMinDist_iff hαβ hK2 _).mpr hdist⟩

end CSSConstruction

/-! ### 4. Quantum Codes from $(\Theta, 0, \mathbf{a})$-Cyclic Product Codes and Gram CSS -/

section ProductAndGramCSS

/-- **Theorem 6.8 (repaired `\label{Quantum code construction}`, `main.tex` lines 565–570)**:
let `C = ⨁_{i=1}^l e_i C_i` be a `(prodAlgEquiv θ, 0, a)`-cyclic code of length `n ≥ 1` over
`Fin l → F` with `a i ≠ 0`, monic component generators `g i` with two-sided factorizations
`h i * g i = X^n - C(a i) = g i * h i`, and `RightDvd (g i) (skewDagger (θ i) (h i))` for
all `i : Fin l`. Let `M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ` satisfy `M_j M_jᵀ = λ I_l`
(`λ ∈ Fˣ`, Theorem 5.4), and let `ΦC` be the Gray image of `C`. Then `Q = cssCode α β ΦC ΦC` is a
quantum code on `n * l` qudits of dimension `|F|^{2 ∑ (n - deg g_i) - n * l}` detecting all Pauli
errors of weight `< d_H(ΦC) = grayMinDist M C`.

*(Formalization notes over `arXiv:2501.01708v1` Theorem 6.8: includes `M_j M_jᵀ = λ I_l` from
Theorem 5.4 and repairs the CSS dimension typo `∑ k_i - nl` to `2 * ∑ k_i - nl`, matching
Section 7 Example 5 and Table 1.)* -/
theorem quantum_code_from_prod_skewConstacyclic
    {p : ℕ} [Fact p.Prime] {l n : ℕ} [NeZero n] {k F I : Type*} [CommSemiring k]
    [Field F] [Fintype F] [DecidableEq F] [Algebra k F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (θ : Fin l → (F ≃ₐ[k] F)) (a : Fin l → F) (ha0 : ∀ i, a i ≠ 0)
    (g h : ∀ i : Fin l, OreExtension (θ i : F →ₐ[k] F) 0)
    (hg_mon : ∀ i, (g i).Monic)
    (hfac : ∀ i, h i * g i = X ^ n - C (a i))
    (hfac_comm : ∀ i, g i * h i = X ^ n - C (a i))
    (hdvd : ∀ i, OreExtension.RightDvd (g i) (skewDagger (θ i : F →ₐ[k] F) (h i)))
    (C : LinearCode (Fin l → F) (Fin n))
    (hC : ∀ i, prodComponentCode C i = skewConstacyclicCodeOfGen (θ i : F →ₐ[k] F) 0 (a i) (g i))
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (lam : Fˣ)
    (hM : ∀ j : Fin n, (M j).1 * (M j).1.transpose = (lam : F) • (1 : Matrix (Fin l) (Fin l) F)) :
    let ΦC : LinearCode F (Fin (n * l)) :=
      (C.restrictScalars F).map (matrixGrayFinEquiv n l M).toLinearMap
    let Q : Submodule ℂ (QuditSpace p I (n * l)) := cssCode α β ΦC ΦC
    Module.finrank ℂ Q = Fintype.card F ^ (2 * (∑ i : Fin l, (n - (g i).natDegree)) - n * l) ∧
      IsQuantumCodeOfDist α β Q (ΦC : Set (Fin (n * l) → F)).hammingMinDist ∧
      (ΦC : Set (Fin (n * l) → F)).hammingMinDist =
        grayMinDist M (C : Set (Fin n → (Fin l → F))) := by
  intro ΦC Q
  have hdual_C : Submodule.euclideanDual C ≤ C :=
    (euclideanDual_le_prod_iff_rightDvd_skewDagger θ a ha0 g h hg_mon hfac hfac_comm C hC).mpr hdvd
  have hdual_ΦC : ΦC.euclideanDual ≤ ΦC :=
    (euclideanDual_matrixGrayFinEquiv_le M C hdual_C lam hM).2
  obtain ⟨hfin_ΦC, hdist_eq⟩ := image_matrixGrayFinEquiv_parameters M C
  have hfin_sum : Module.finrank F ΦC = ∑ i : Fin l, (n - (g i).natDegree) := by
    rw [hfin_ΦC, finrank_code_eq_sum_prodComponentCode]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hC i]; exact finrank_skewConstacyclicCodeOfGen (hg_mon i) ⟨h i, (hfac i).symm⟩
  obtain ⟨hdimQ, hcodeQ, _⟩ := css_selfDualContaining hαβ hdual_ΦC
  rw [hfin_sum] at hdimQ
  exact ⟨hdimQ, hcodeQ, hdist_eq⟩

/-- Dual of `C : LinearCode F (Fin n)` under Gram matrix `A`, `{y | ∀ x ∈ C, (x ᵥ* A) ⬝ᵥ y = 0}`. -/
def gramDual {F : Type*} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (C : LinearCode F (Fin n)) : LinearCode F (Fin n) :=
  (C.map (Matrix.vecMulLinear A)).euclideanDual

theorem mem_gramDual {F : Type*} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (C : LinearCode F (Fin n)) (y : Fin n → F) :
    y ∈ gramDual A C ↔ ∀ x ∈ C, Matrix.vecMul x A ⬝ᵥ y = 0 := by simp [gramDual]

/-- Symmetric Gram-matrix CSS construction (bridge for Theorem 6.12 `\label{annCSSconstruction}`,
`main.tex` lines 622–624): for any invertible symmetric matrix `A : (Matrix (Fin n) (Fin n) F)ˣ`
(`A.1ᵀ = A.1`) and `C₁, C₂ : LinearCode F (Fin n)` with `gramDual A.1 C₂ ≤ C₁`, the Euclidean CSS
code `cssCode α β C₁ (C₂.map (vecMulLinear A.1))` has dimension `|F|^{dim C₁ + dim C₂ - n}` and
logical set `(C₁ \ gramDual A.1 C₂) ∪ (C₂ A \ (gramDual A.1 C₁) A)`. -/
theorem gram_css_construction {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] {n : ℕ}
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (hAsym : A.1.transpose = A.1)
    {C₁ C₂ : LinearCode F (Fin n)} (hdual : gramDual A.1 C₂ ≤ C₁) :
    let C₂A : LinearCode F (Fin n) := C₂.map (Matrix.vecMulLinear A.1)
    let C₁dualA : LinearCode F (Fin n) := (gramDual A.1 C₁).map (Matrix.vecMulLinear A.1)
    let Q : Submodule ℂ (QuditSpace p I n) := cssCode α β C₁ C₂A
    Module.finrank ℂ Q = Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - n) ∧
      cssLogicalSet C₁ C₂A =
        (((C₁ : Set (Fin n → F)) \ (gramDual A.1 C₂ : Set (Fin n → F))) ∪
          ((C₂A : Set (Fin n → F)) \ (C₁dualA : Set (Fin n → F)))) ∧
      (n < Module.finrank F C₁ + Module.finrank F C₂ →
        quantumMinDist α β Q = cssDist C₁ C₂A ∧
          HasQuantumCodeParams α β Q n (Module.finrank F C₁ + Module.finrank F C₂ - n)
            (cssDist C₁ C₂A)) := by
  intro C₂A C₁dualA Q
  let eA : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    { toLinearMap := Matrix.vecMulLinear A.1
      invFun := Matrix.vecMulLinear (A⁻¹).1
      left_inv := fun x ↦ by
        change Matrix.vecMul (Matrix.vecMul x A.1) (A⁻¹).1 = x
        rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      right_inv := fun x ↦ by
        change Matrix.vecMul (Matrix.vecMul x (A⁻¹).1) A.1 = x
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] }
  have hfin_C2A : Module.finrank F C₂A = Module.finrank F C₂ := eA.finrank_map_eq C₂
  have hadj : ∀ x w : Fin n → F, Matrix.vecMul x A.1 ⬝ᵥ w = x ⬝ᵥ Matrix.vecMul w A.1 := fun x w ↦ by
    conv_rhs => rw [← hAsym]
    simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC1_dual : C₁.euclideanDual = C₁dualA := by
    apply le_antisymm
    · intro z hz
      refine Submodule.mem_map.mpr ⟨Matrix.vecMul z (A⁻¹).1, (mem_gramDual A.1 C₁ _).mpr ?_, ?_⟩
      · intro x hx
        rw [hadj, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
        exact Submodule.mem_euclideanDual.mp hz x hx
      · change Matrix.vecMul (Matrix.vecMul z (A⁻¹).1) A.1 = z
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    · rintro _ ⟨w, hw, rfl⟩
      rw [Submodule.mem_euclideanDual]
      intro x hx
      change x ⬝ᵥ Matrix.vecMul w A.1 = 0
      rw [← hadj]
      exact (mem_gramDual A.1 C₁ w).mp hw x hx
  have hdual' : C₂A.euclideanDual ≤ C₁ := hdual
  have hlog_eq : cssLogicalSet C₁ C₂A =
      (((C₁ : Set (Fin n → F)) \ (gramDual A.1 C₂ : Set (Fin n → F))) ∪
        ((C₂A : Set (Fin n → F)) \ (C₁dualA : Set (Fin n → F)))) := by
    simp only [cssLogicalSet, gramDual, hC1_dual, C₂A]
  refine ⟨by rw [finrank_cssCode hαβ hdual', hfin_C2A], hlog_eq, fun hnk ↦ ?_⟩
  rw [← hfin_C2A] at hnk ⊢
  exact css_construction hαβ hdual' hnk

end ProductAndGramCSS

end Papers.arxiv_2501_01708

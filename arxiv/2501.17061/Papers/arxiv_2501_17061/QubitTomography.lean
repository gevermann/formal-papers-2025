module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2501_17061.InfoCompletenessDefs
public import Papers.arxiv_2501_17061.AlgebraicStates
public import Papers.arxiv_2501_17061.LinearIndependence

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.PrimeFin

/-!
# Multi-Qubit Two-Basis Pure-State Quantum Tomography

This module formalizes the multi-qubit Hadamard-plus-phase two-measurement-basis tomography scheme
and sparse diagonal phase simplification from Feng et al. (`arXiv:2501.17061v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
`TauCeti.linearIndependent_exp`:

1. **Multi-qubit Hadamard transform $H^{\otimes n}$**: binary dot product `bitDot`, $n$-qubit
   Hadamard operator `hadamardTensorLinearMap` and unitary `hadamardTensorEquiv`, single-qubit
   gate product factorization (`gateList_prod_mul`), constant row at $|0\cdots 0\rangle$, and
   Born probability formula `basisProb_hadamardTensor_polar`.
2. **Multi-qubit two-basis scheme and sparse simplification**: diagonal phase unitary
   `qubitDiagPhaseEquiv`, two-basis family `qubitTwoBases`, support-restricted Born expansion
   `basisProb_qubitSecondBasis_of_support` and polar expansion `basisProb_qubitSecondBasis_polar`,
   informational completeness on $\mathbb{P}_A$
   (`qubitTwoBases_isInfoCompleteWrt_algebraicPureStates`,
   `qubitTwoBases_isInfoCompleteWrt_via_qudit` with geometric power-of-two and prime square-root
   angles), and sparse simplification (`qubitSparseAngles`, `qubitSparseDiagPhaseEquiv`,
   `qubitSparseTwoBases`, `qubitSparseTwoBases_isInfoCompleteOn_support`).

## Main declarations

- `Papers.arxiv_2501_17061.bitDot`,
  `Papers.arxiv_2501_17061.hadamardTensorLinearMap`,
  `Papers.arxiv_2501_17061.hadamardTensorEquiv`,
  `Papers.arxiv_2501_17061.inner_stdBasis_hadamardTensorEquiv_symm`,
  `Papers.arxiv_2501_17061.basisProb_hadamardTensor_polar`: multi-qubit Hadamard transform
  $H^{\otimes n}$, gate factorization, constant row, and Born probabilities.
- `Papers.arxiv_2501_17061.qubitDiagPhaseEquiv`,
  `Papers.arxiv_2501_17061.qubitSecondUnitary`,
  `Papers.arxiv_2501_17061.qubitSecondBasis`,
  `Papers.arxiv_2501_17061.qubitTwoBases`,
  `Papers.arxiv_2501_17061.basisProb_qubitSecondBasis_polar`,
  `Papers.arxiv_2501_17061.NonDegenerateQubitAnglesOn`,
  `Papers.arxiv_2501_17061.qubitTwoBases_isInfoCompleteWrt_algebraicPureStates`,
  `Papers.arxiv_2501_17061.qubitTwoBases_isInfoCompleteWrt_via_qudit`: multi-qubit two-basis
  tomography on $\mathbb{P}_A$.
- `Papers.arxiv_2501_17061.qubitSparseAngles`,
  `Papers.arxiv_2501_17061.qubitSparseDiagPhaseEquiv`,
  `Papers.arxiv_2501_17061.qubitSparseTwoBases`,
  `Papers.arxiv_2501_17061.qubitSparseTwoBases_isInfoCompleteOn_support`: simplified diagonal
  phase operator on support $V$.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Section II (`\label{thm:main}`, lines 389–494):
    `qubitTwoBases_isInfoCompleteWrt_algebraicPureStates`,
    `qubitTwoBases_isInfoCompleteWrt_via_qudit`, `qubitSparseTwoBases_isInfoCompleteOn_support`.
  - Supplementary Information Section II (`\label{qubitcase}`, lines 1931–2167): `bitDot`,
    `hadamardTensorLinearMap`,
    `hadamardTensorEquiv`, `basisProb_hadamardTensor_polar`, `basisProb_qubitSecondBasis_polar`,
    `qubitSparseAngles`, `qubitSparseDiagPhaseEquiv`, `qubitSparseTwoBases`,
    `qubitSparseTwoBases_isInfoCompleteOn_support`.

## Formalization Notes

- For $n = 1$ ($d = 2$), Conditions A.1–A.2 (`\label{A1A2}`, `main_arxiv_r1.tex:2118–2124`) hold
  vacuously when $\theta(0) = \theta(1) = 0$; `NonDegeneratePairwiseAngles` and
  `NonDegenerateQubitAnglesOn` include the sharp pairwise distinctness hypothesis $\theta_i \ne
  \theta_j$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped BigOperators InnerProductSpace Matrix

section BitDotAndSingleQubitHelpers

/-- Binary inner product $h(j, k) = \sum_{m=0}^{n-1} j_m \delta_{k_m, 1}$ of two $n$-bit strings. -/
def bitDot {n : ℕ} (j k : Fin n → Bool) : ℕ :=
  ∑ m : Fin n, if j m && k m then 1 else 0
/-- Evaluation lemma for `bitDot`. -/
@[simp, grind =]
lemma bitDot_apply {n : ℕ} (j k : Fin n → Bool) :
    bitDot j k = ∑ m : Fin n, if j m && k m then 1 else 0 := rfl
/-- Symmetry of `bitDot` in its two bitstring arguments. -/
lemma bitDot_comm {n : ℕ} (j k : Fin n → Bool) : bitDot j k = bitDot k j := by
  simp only [bitDot_apply, Bool.and_comm]
/-- Ordered pairs $(p_1, p_2) \in V \times V$ with $p_1 < p_2$ under a fixed linear order. -/
noncomputable def qubitOrderedPairs {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) := by
  classical
  exact @Finset.filter _ (fun p ↦ @LT.lt (Fin n → Bool) instLO.toLT p.1 p.2)
    (Classical.decPred _) (V ×ˢ V)
/-- Membership characterization for `qubitOrderedPairs`. -/
@[simp, grind =]
lemma mem_qubitOrderedPairs_iff {n : ℕ} (instLO : LinearOrder (Fin n → Bool))
    (V : Finset (Fin n → Bool)) (p : (Fin n → Bool) × (Fin n → Bool)) :
    p ∈ qubitOrderedPairs instLO V ↔
      p.1 ∈ V ∧ p.2 ∈ V ∧ @LT.lt (Fin n → Bool) instLO.toLT p.1 p.2 := by
  simp [qubitOrderedPairs, and_assoc]
private lemma singleQubitGateOp_comp (n : ℕ) (target : Fin n) (U V : Matrix Bool Bool ℂ) :
    singleQubitGateOp n target U ∘ₗ singleQubitGateOp n target V =
      singleQubitGateOp n target (U * V) := by
  ext ψ x; simp only [LinearMap.comp_apply, singleQubitGateOp_apply, Matrix.mul_apply]
  have hinner : ∀ b : Bool,
      U (x target) b * ∑ c : Bool, V (Function.update x target b target) c *
        ψ.ofLp (Function.update (Function.update x target b) target c) =
      ∑ c : Bool, U (x target) b * V b c * ψ.ofLp (Function.update x target c) := fun b ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [Function.update_self, Function.update_idem, mul_assoc]
  simp_rw [hinner]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
private lemma singleQubitGateOp_one (n : ℕ) (target : Fin n) :
    singleQubitGateOp n target (1 : Matrix Bool Bool ℂ) = LinearMap.id := by
  ext ψ x; simp only [singleQubitGateOp_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.update_eq_self, LinearMap.id_apply]
private lemma singleQubitGateOp_comm (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (U V : Matrix Bool Bool ℂ) :
    singleQubitGateOp n i U ∘ₗ singleQubitGateOp n j V =
      singleQubitGateOp n j V ∘ₗ singleQubitGateOp n i U := by
  ext ψ x; simp only [LinearMap.comp_apply, singleQubitGateOp_apply]
  have h1 : ∀ b : Bool,
      U (x i) b * ∑ c : Bool, V (Function.update x i b j) c *
        ψ.ofLp (Function.update (Function.update x i b) j c) =
      ∑ c : Bool, U (x i) b * V (x j) c *
        ψ.ofLp (Function.update (Function.update x i b) j c) := fun b ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Function.update_of_ne hij.symm, mul_assoc]
  have h2 : ∀ c : Bool,
      V (x j) c * ∑ b : Bool, U (Function.update x j c i) b *
        ψ.ofLp (Function.update (Function.update x j c) i b) =
      ∑ b : Bool, U (x i) b * V (x j) c *
        ψ.ofLp (Function.update (Function.update x i b) j c) := fun c ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Function.update_of_ne hij, Function.update_comm hij]; ring
  simp_rw [h1, h2]; exact Finset.sum_comm
private lemma gateList_comm_single (n : ℕ) (U : Fin n → Matrix Bool Bool ℂ)
    (V : Matrix Bool Bool ℂ) (i : Fin n) :
    ∀ l : List (Fin n), i ∉ l →
      singleQubitGateOp n i V ∘ₗ
        ((l.map (fun k ↦ singleQubitGateOp n k (U k))).foldr LinearMap.comp LinearMap.id) =
      ((l.map (fun k ↦ singleQubitGateOp n k (U k))).foldr LinearMap.comp LinearMap.id) ∘ₗ
        singleQubitGateOp n i V
  | [], _ => by simp
  | k :: rest, hni => by
    have hik : i ≠ k := fun h ↦ hni (h ▸ List.mem_cons_self ..)
    simp only [List.map_cons, List.foldr_cons]
    rw [← LinearMap.comp_assoc, singleQubitGateOp_comm n hik V (U k), LinearMap.comp_assoc,
      gateList_comm_single n U V i rest (fun h ↦ hni (List.mem_cons_of_mem k h)),
      ← LinearMap.comp_assoc]
/-- Product factorization for a duplicate-free list of single-qubit gates acting on distinct
wires. -/
lemma gateList_prod_mul (n : ℕ) (U V : Fin n → Matrix Bool Bool ℂ) :
    ∀ l : List (Fin n), l.Nodup →
      ((l.map (fun k ↦ singleQubitGateOp n k (U k * V k))).foldr LinearMap.comp LinearMap.id) =
        ((l.map (fun k ↦ singleQubitGateOp n k (U k))).foldr LinearMap.comp LinearMap.id) ∘ₗ
          ((l.map (fun k ↦ singleQubitGateOp n k (V k))).foldr LinearMap.comp LinearMap.id)
  | [], _ => by simp
  | k :: rest, hnd => by
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.foldr_cons]
    rw [gateList_prod_mul n U V rest hnd.2, ← singleQubitGateOp_comp]
    simp only [LinearMap.comp_assoc]; congr 1
    rw [← LinearMap.comp_assoc, gateList_comm_single n U (V k) k rest hnd.1,
      LinearMap.comp_assoc]
private lemma gateList_one (n : ℕ) :
    ∀ l : List (Fin n),
      ((l.map (fun k ↦ singleQubitGateOp n k (1 : Matrix Bool Bool ℂ))).foldr
        LinearMap.comp LinearMap.id) = LinearMap.id
  | [] => rfl
  | k :: rest => by
    rw [List.map_cons, List.foldr_cons, singleQubitGateOp_one, gateList_one n rest,
      LinearMap.id_comp]
private lemma hadamardMat2_mul_self : hadamardMat2 * hadamardMat2 = 1 := by
  have hconj : hadamardMat2ᴴ = hadamardMat2 := by
    ext a b; simp only [Matrix.conjTranspose_apply, hadamardMat2_apply, Bool.and_comm]
    split_ifs <;> simp
  calc hadamardMat2 * hadamardMat2 = hadamardMat2ᴴ * hadamardMat2 :=
        congrArg (· * hadamardMat2) hconj.symm
    _ = 1 := hadamardMat2_conjTranspose_mul_self

end BitDotAndSingleQubitHelpers

section HadamardTensor

private def partialBitDot {n : ℕ} (s : Finset (Fin n)) (x y : Fin n → Bool) : ℕ :=
  ∑ m ∈ s, if x m && y m then 1 else 0
private noncomputable def partialHadamard {n : ℕ} (s : Finset (Fin n))
    (ψ : QuantumInformation.QubitSpace n) : QuantumInformation.QubitSpace n := by
  classical
  exact WithLp.toLp 2 (fun x ↦
    ((Real.sqrt (2 ^ s.card : ℝ) : ℝ)⁻¹ : ℂ) *
      ∑ y : Fin n → Bool,
        if ∀ j, j ∉ s → y j = x j then ((-1 : ℂ) ^ partialBitDot s x y) * ψ.ofLp y else 0)
private lemma partialHadamard_empty {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    partialHadamard (∅ : Finset (Fin n)) ψ = ψ := by
  classical
  ext x
  have hcond : ∀ y : Fin n → Bool, (∀ j, j ∉ (∅ : Finset (Fin n)) → y j = x j) ↔ y = x :=
    fun y ↦ ⟨fun h ↦ funext fun j ↦ h j (Finset.notMem_empty j), fun h j _ ↦ congr_fun h j⟩
  simp only [partialHadamard, Finset.card_empty, pow_zero, Real.sqrt_one, inv_one,
    Complex.ofReal_one, one_mul, hcond]
  rw [Finset.sum_ite_eq']; simp [partialBitDot]
private lemma singleQubitGateOp_hadamard_partialHadamard {n : ℕ} {i : Fin n}
    {s : Finset (Fin n)} (hi : i ∉ s) (ψ : QuantumInformation.QubitSpace n) :
    singleQubitGateOp n i hadamardMat2 (partialHadamard s ψ) =
      partialHadamard (insert i s) ψ := by
  classical
  ext x; rw [singleQubitGateOp_apply]
  have hsqrt_scale :
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (2 ^ s.card : ℝ) : ℝ)⁻¹ : ℂ) =
        ((Real.sqrt (2 ^ (insert i s).card : ℝ) : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← pow_succ',
      Finset.card_insert_of_notMem hi, Complex.ofReal_inv]
  have hcond : ∀ (b : Bool) (y : Fin n → Bool),
      (∀ j, j ∉ s → y j = Function.update x i b j) ↔
        (y i = b ∧ ∀ j, j ∉ insert i s → y j = x j) := by
    intro b y; refine ⟨fun h ↦ ⟨by simpa [hi] using h i hi, fun j hj ↦ ?_⟩, ?_⟩
    · have hji : j ≠ i := fun hji ↦ hj (hji ▸ Finset.mem_insert_self i s)
      simpa [hji] using h j (fun hjs ↦ hj (Finset.mem_insert_of_mem hjs))
    · rintro ⟨rfl, h⟩ j hjs; by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact h j (by simp [Finset.mem_insert, hji, hjs])
  have hdot : ∀ (b : Bool) (y : Fin n → Bool), y i = b →
      partialBitDot (insert i s) x y =
        (if x i && b then 1 else 0) + partialBitDot s (Function.update x i b) y := by
    intro b y hyi; unfold partialBitDot; rw [Finset.sum_insert hi, hyi]
    refine congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_)
    have hmi : m ≠ i := fun h ↦ hi (h ▸ hm); rw [Function.update_of_ne hmi]
  have hterm : ∀ b : Bool,
      hadamardMat2 (x i) b * (partialHadamard s ψ).ofLp (Function.update x i b) =
        ((Real.sqrt (2 ^ (insert i s).card : ℝ) : ℝ)⁻¹ : ℂ) *
          ∑ y : Fin n → Bool, if y i = b then
            (if ∀ j, j ∉ insert i s → y j = x j then
              ((-1 : ℂ) ^ partialBitDot (insert i s) x y) * ψ.ofLp y else 0) else 0 := by
    intro b; simp only [hadamardMat2_apply, partialHadamard]
    have hsign : (if x i && b then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (if x i && b then 1 else 0) := by
      split_ifs <;> simp
    rw [mul_mul_mul_comm, hsqrt_scale, hsign, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
    by_cases hyb : y i = b
    · by_cases hins : ∀ j, j ∉ insert i s → y j = x j
      · rw [ite_eq_left ((hcond b y).mpr ⟨hyb, hins⟩), ite_eq_left hyb, ite_eq_left hins,
          hdot b y hyb, pow_add, mul_assoc]
      · rw [ite_eq_right (fun h ↦ hins ((hcond b y).mp h).2), mul_zero,
          ite_eq_left hyb, ite_eq_right hins]
    · rw [ite_eq_right (fun h ↦ hyb ((hcond b y).mp h).1), mul_zero, ite_eq_right hyb]
  simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [partialHadamard, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
private lemma hadamardList_eq_partialHadamard (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    ∀ l : List (Fin n), l.Nodup →
      ((l.map (fun i ↦ singleQubitGateOp n i hadamardMat2)).foldr LinearMap.comp LinearMap.id) ψ =
        partialHadamard l.toFinset ψ
  | [], _ => by simp [partialHadamard_empty]
  | i :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have hi : i ∉ rest.toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, List.toFinset_cons]
    rw [hadamardList_eq_partialHadamard n ψ rest hnd.2,
      singleQubitGateOp_hadamard_partialHadamard hi ψ]
/-- The $n$-qubit Hadamard linear operator $H^{\otimes n}$ on `QuantumInformation.QubitSpace n`. -/
noncomputable def hadamardTensorLinearMap (n : ℕ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((List.finRange n).map (fun i ↦ singleQubitGateOp n i hadamardMat2)).foldr
    LinearMap.comp LinearMap.id
/-- Definitional expansion of `hadamardTensorLinearMap n`. -/
lemma hadamardTensorLinearMap_def (n : ℕ) :
    hadamardTensorLinearMap n =
      ((List.finRange n).map (fun i ↦ singleQubitGateOp n i hadamardMat2)).foldr
        LinearMap.comp LinearMap.id := rfl
/-- Explicit computational-basis coordinate formula for $H^{\otimes n}$:
$(H^{\otimes n}\psi)(x) = 2^{-n/2} \sum_y (-1)^{h(x, y)} \psi(y)$. -/
theorem hadamardTensorLinearMap_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (hadamardTensorLinearMap n ψ).ofLp x =
      ((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ) *
        ∑ y : Fin n → Bool, ((-1 : ℂ) ^ bitDot x y) * ψ.ofLp y := by
  classical
  have heq := hadamardList_eq_partialHadamard n ψ (List.finRange n) (List.nodup_finRange n)
  rw [← hadamardTensorLinearMap_def, List.toFinset_finRange] at heq
  rw [heq]; simp only [partialHadamard, Finset.card_univ, Fintype.card_fin]
  refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [ite_eq_left (fun j hj ↦ False.elim (hj (Finset.mem_univ j)))]; rfl
/-- Action of $H^{\otimes n}$ on a computational-basis ket $|j\rangle$:
$H^{\otimes n}|j\rangle = 2^{-n/2} \sum_p (-1)^{h(j, p)} |p\rangle$. -/
theorem hadamardTensorLinearMap_ket (n : ℕ) (j : Fin n → Bool) :
    hadamardTensorLinearMap n (QuantumInformation.ket j) =
      ((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ) •
        ∑ p : Fin n → Bool, ((-1 : ℂ) ^ bitDot j p) • QuantumInformation.ket p := by
  ext x; rw [hadamardTensorLinearMap_apply]
  have hsum :
      (∑ y : Fin n → Bool, ((-1 : ℂ) ^ bitDot x y) * (QuantumInformation.ket j).ofLp y) =
        (-1 : ℂ) ^ bitDot j x := by
    rw [Finset.sum_eq_single j]
    · rw [bitDot_comm x j]; simp [QuantumInformation.ket_apply]
    · intro y _ hyj; simp [QuantumInformation.ket_apply, hyj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hket_sum :
      (∑ p : Fin n → Bool, ((-1 : ℂ) ^ bitDot j p) • QuantumInformation.ket p).ofLp x =
        (-1 : ℂ) ^ bitDot j x := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · simp [QuantumInformation.ket_apply]
    · intro p _ hpx; simp [QuantumInformation.ket_apply, hpx.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum, PiLp.smul_apply, smul_eq_mul, hket_sum]
/-- $H^{\otimes n}$ is involutive ($H^{\otimes n} \circ H^{\otimes n} = \mathrm{id}$). -/
theorem hadamardTensorLinearMap_comp_self (n : ℕ) :
    hadamardTensorLinearMap n ∘ₗ hadamardTensorLinearMap n = LinearMap.id := by
  rw [hadamardTensorLinearMap_def,
    ← gateList_prod_mul n (fun _ ↦ hadamardMat2) (fun _ ↦ hadamardMat2)
      (List.finRange n) (List.nodup_finRange n)]
  simp_rw [hadamardMat2_mul_self]; exact gateList_one n (List.finRange n)
private lemma inner_hadamardList (n : ℕ) :
    ∀ (l : List (Fin n)) (u v : QuantumInformation.QubitSpace n),
      ⟪((l.map (fun i ↦ singleQubitGateOp n i hadamardMat2)).foldr
          LinearMap.comp LinearMap.id) u,
        ((l.map (fun i ↦ singleQubitGateOp n i hadamardMat2)).foldr
          LinearMap.comp LinearMap.id) v⟫_ℂ = ⟪u, v⟫_ℂ
  | [], _, _ => rfl
  | i :: rest, u, v => by
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply]
    rw [inner_singleQubitGateOp n i hadamardMat2 hadamardMat2_conjTranspose_mul_self]
    exact inner_hadamardList n rest u v
/-- $H^{\otimes n}$ preserves inner products on `QuantumInformation.QubitSpace n`. -/
lemma inner_hadamardTensorLinearMap (n : ℕ) (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪hadamardTensorLinearMap n ψ, hadamardTensorLinearMap n φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_hadamardList n (List.finRange n) ψ φ
/-- $H^{\otimes n}$ preserves the $\ell^2$ norm. -/
@[simp]
lemma norm_hadamardTensorLinearMap (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    ‖hadamardTensorLinearMap n ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_hadamardTensorLinearMap]
/-- The $n$-qubit Hadamard unitary $H^{\otimes n}$ as a linear isometric equivalence. -/
noncomputable def hadamardTensorEquiv (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (hadamardTensorLinearMap n) (hadamardTensorLinearMap n)
      (hadamardTensorLinearMap_comp_self n) (hadamardTensorLinearMap_comp_self n)
  norm_map' := norm_hadamardTensorLinearMap n
/-- Evaluation of `hadamardTensorEquiv n` agrees with `hadamardTensorLinearMap n`. -/
@[simp, grind =]
lemma hadamardTensorEquiv_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    hadamardTensorEquiv n ψ = hadamardTensorLinearMap n ψ := rfl
/-- $H^{\otimes n}$ is self-adjoint and involutive, so `(hadamardTensorEquiv n).symm` equals
`hadamardTensorEquiv n`. -/
@[simp]
lemma hadamardTensorEquiv_symm (n : ℕ) :
    (hadamardTensorEquiv n).symm = hadamardTensorEquiv n := by ext ψ; rfl
/-- `hadamardTensorEquiv n` equals the sequential product of single-qubit Hadamard gates over
`i : Fin n`. -/
theorem hadamardTensorEquiv_toLinearMap (n : ℕ) :
    (hadamardTensorEquiv n).toLinearEquiv.toLinearMap =
      ((List.finRange n).map (fun i ↦ singleQubitGateOp n i hadamardMat2)).foldr
        LinearMap.comp LinearMap.id := LinearMap.ext fun _ ↦ rfl
/-- The normalization factor $2^{-n/2} \in \mathbb{C}$ is nonzero for every $n \in \mathbb{N}$. -/
lemma inv_sqrt_two_pow_ne_zero (n : ℕ) : ((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ) ≠ 0 := by
  apply inv_ne_zero; rw [Complex.ofReal_ne_zero]
  exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
/-- Constant-row property of $(H^{\otimes n})^\dagger$ at the all-zero bitstring
$j_0 = |0\cdots 0\rangle$: $\langle 0\cdots 0 | (H^{\otimes n})^\dagger | k \rangle = 2^{-n/2}$. -/
theorem inner_stdBasis_hadamardTensorEquiv_symm (n : ℕ) (k : Fin n → Bool) :
    ⟪stdBasis (Fin n → Bool) (fun _ ↦ false),
      (hadamardTensorEquiv n).symm (stdBasis (Fin n → Bool) k)⟫_ℂ =
      ((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ) := by
  rw [hadamardTensorEquiv_symm, stdBasis_apply, stdBasis_apply]
  change ⟪QuantumInformation.ket (fun _ ↦ false),
    hadamardTensorLinearMap n (QuantumInformation.ket k)⟫_ℂ = _
  rw [QuantumInformation.inner_ket_left, hadamardTensorLinearMap_apply]
  have hsum :
      (∑ y : Fin n → Bool,
        ((-1 : ℂ) ^ bitDot (fun _ ↦ false) y) * (QuantumInformation.ket k).ofLp y) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [bitDot_apply]
    · intro y _ hyk; simp [QuantumInformation.ket_apply, hyk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum, mul_one]
private lemma norm_sq_complex_phase_sum {ι : Type*} [LinearOrder ι] (V : Finset ι)
    (θ : ι → ℝ) (w : ι → ℂ) :
    ‖∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * w k‖ ^ 2 =
      (∑ k ∈ V, ‖w k‖ ^ 2) +
        2 * ∑ p ∈ (V ×ˢ V).filter (fun p ↦ p.1 < p.2),
          ((w p.1 * starRingEnd ℂ (w p.2)).re * Real.cos (θ p.1 - θ p.2) +
            (w p.1 * starRingEnd ℂ (w p.2)).im * Real.sin (θ p.1 - θ p.2)) := by
  apply Complex.ofReal_injective
  let S : ℂ := ∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * w k
  let F : ι × ι → ℂ := fun p ↦
    w p.1 * starRingEnd ℂ (w p.2) * Complex.exp (-(Complex.I * ((θ p.1 - θ p.2 : ℝ) : ℂ)))
  have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hprod : S * starRingEnd ℂ S = ∑ p ∈ V ×ˢ V, F p := by
    rw [Finset.sum_product]; simp only [S, map_sum, map_mul, ← Complex.exp_conj]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hconj_l : (starRingEnd ℂ) (-(Complex.I * (θ l : ℂ))) = Complex.I * (θ l : ℂ) := by simp
    have hexp : Complex.exp (-(Complex.I * (θ s : ℂ))) * Complex.exp (Complex.I * (θ l : ℂ)) =
        Complex.exp (-(Complex.I * ((θ s - θ l : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hconj_l, mul_mul_mul_comm, hexp, mul_comm]
  let D := (V ×ˢ V).filter (fun p ↦ p.1 = p.2)
  let L := (V ×ˢ V).filter (fun p ↦ p.1 < p.2)
  let U_set := (V ×ˢ V).filter (fun p ↦ p.2 < p.1)
  have hpart : ∑ p ∈ V ×ˢ V, F p = (∑ p ∈ D, F p) + (∑ p ∈ L, F p) + (∑ p ∈ U_set, F p) := by
    simp only [D, L, U_set, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · simp [hlt, hlt.ne, lt_asymm hlt]
    · simp [heq]
    · simp [hgt, hgt.ne', lt_asymm hgt]
  have hdiag : ∑ p ∈ D, F p = ((∑ s ∈ V, ‖w s‖ ^ 2 : ℝ) : ℂ) := by
    simp only [D, Finset.sum_filter, Finset.sum_product, Finset.sum_ite_eq]
    push_cast; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [ite_eq_left hs]; simp [F, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hupper : ∑ p ∈ U_set, F p = ∑ p ∈ L, starRingEnd ℂ (F p) := by
    simp only [U_set, L, Finset.sum_filter, Finset.sum_product]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hsl : s < l
    · have hexp : -(Complex.I * ((θ l - θ s : ℝ) : ℂ)) =
          starRingEnd ℂ (-(Complex.I * ((θ s - θ l : ℝ) : ℂ))) := by
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
      simp only [hsl, ↓reduceIte, F, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, ← Complex.exp_conj]
      rw [hexp, mul_comm (starRingEnd ℂ (w s)) (w l)]
    · simp [hsl]
  have hpair : ∀ p : ι × ι,
      F p + starRingEnd ℂ (F p) =
        ((2 * ((w p.1 * starRingEnd ℂ (w p.2)).re * Real.cos (θ p.1 - θ p.2) +
          (w p.1 * starRingEnd ℂ (w p.2)).im * Real.sin (θ p.1 - θ p.2)) : ℝ) : ℂ) := by
    intro p; let z : ℂ := w p.1 * starRingEnd ℂ (w p.2); let Δ : ℝ := θ p.1 - θ p.2
    have hexp_eq : Complex.exp (-(Complex.I * (Δ : ℂ))) =
        (Real.cos Δ : ℂ) - (Real.sin Δ : ℂ) * Complex.I := by
      have harg : -(Complex.I * (Δ : ℂ)) = ((-Δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hre_fp : (F p).re = z.re * Real.cos Δ + z.im * Real.sin Δ := by
      change (z * Complex.exp (-(Complex.I * (Δ : ℂ)))).re = _
      rw [hexp_eq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.add_conj, hre_fp]
  have hsumL : ∑ p ∈ L, (F p + starRingEnd ℂ (F p)) =
      ((2 * ∑ p ∈ L, ((w p.1 * starRingEnd ℂ (w p.2)).re * Real.cos (θ p.1 - θ p.2) +
        (w p.1 * starRingEnd ℂ (w p.2)).im * Real.sin (θ p.1 - θ p.2)) : ℝ) : ℂ) := by
    simp_rw [hpair, ← Complex.ofReal_sum, Finset.mul_sum]
  rw [hnormSq, hprod, hpart, hdiag, hupper, add_assoc, ← Finset.sum_add_distrib, hsumL,
    ← Complex.ofReal_add]

end HadamardTensor

section MultiQubitTomography

/-- Multi-qubit diagonal phase unitary $D(\theta) = \mathrm{Diag}(e^{i\theta_x})$. -/
noncomputable def qubitDiagPhaseEquiv {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (diagPhaseLinearMap θ) (diagPhaseLinearMap (fun k ↦ -θ k))
      (diagPhaseLinearMap_self_comp_neg θ) (diagPhaseLinearMap_neg_comp_self θ)
  norm_map' := norm_diagPhaseLinearMap θ
/-- Coordinate evaluation of `qubitDiagPhaseEquiv θ`. -/
@[simp, grind =]
lemma qubitDiagPhaseEquiv_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (k : Fin n → Bool) :
    (qubitDiagPhaseEquiv θ ψ).ofLp k = Complex.exp (Complex.I * (θ k : ℂ)) * ψ.ofLp k := rfl
/-- Coordinate evaluation of the inverse `(qubitDiagPhaseEquiv θ).symm`. -/
@[simp]
lemma qubitDiagPhaseEquiv_symm_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ)
    (ψ : QuantumInformation.QubitSpace n) (k : Fin n → Bool) :
    ((qubitDiagPhaseEquiv θ).symm ψ).ofLp k =
      Complex.exp (-(Complex.I * (θ k : ℂ))) * ψ.ofLp k := by
  change (diagPhaseLinearMap (fun k ↦ -θ k) ψ).ofLp k = _; simp [diagPhaseLinearMap_apply]
/-- The second measurement unitary $S' = D(\theta) H^{\otimes n}$ for multi-qubit tomography. -/
noncomputable def qubitSecondUnitary (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (hadamardTensorEquiv n).trans (qubitDiagPhaseEquiv θ)
/-- Definitional unfolding of `qubitSecondUnitary`. -/
lemma qubitSecondUnitary_def (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    qubitSecondUnitary n θ = (hadamardTensorEquiv n).trans (qubitDiagPhaseEquiv θ) := rfl
/-- The second orthonormal measurement basis $\mathcal{B}_2 = \{D(\theta) H^{\otimes n}|j\rangle\}$
for multi-qubit pure-state tomography. -/
noncomputable def qubitSecondBasis (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n) :=
  unitaryBasis (stdBasis (Fin n → Bool)) (qubitSecondUnitary n θ)
/-- Definitional unfolding of `qubitSecondBasis`. -/
lemma qubitSecondBasis_def (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    qubitSecondBasis n θ = unitaryBasis (stdBasis (Fin n → Bool)) (qubitSecondUnitary n θ) := rfl
/-- The two-basis measurement family $(\mathcal{B}_1, \mathcal{B}_2)$ for $n$-qubit tomography. -/
noncomputable def qubitTwoBases (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    Fin 2 → OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n)
  | 0 => stdBasis (Fin n → Bool)
  | 1 => qubitSecondBasis n θ
/-- Definitional unfolding of `qubitTwoBases`. -/
lemma qubitTwoBases_def (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    qubitTwoBases n θ =
      (fun k : Fin 2 ↦ match k with
        | 0 => stdBasis (Fin n → Bool)
        | 1 => qubitSecondBasis n θ) := by
  ext k; fin_cases k <;> rfl
/-- The first basis of `qubitTwoBases n θ` is the computational basis. -/
@[simp, grind =]
lemma qubitTwoBases_zero (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    qubitTwoBases n θ 0 = stdBasis (Fin n → Bool) := rfl
/-- The second basis of `qubitTwoBases n θ` is `qubitSecondBasis n θ`. -/
@[simp, grind =]
lemma qubitTwoBases_one (n : ℕ) (θ : (Fin n → Bool) → ℝ) :
    qubitTwoBases n θ 1 = qubitSecondBasis n θ := rfl
/-- Support-restricted Born probability expansion for `qubitSecondBasis n θ`. -/
lemma basisProb_qubitSecondBasis_of_support {n : ℕ}
    (instLO : LinearOrder (Fin n → Bool)) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) (ψ : QuantumInformation.QubitSpace n)
    (hsupp : ∀ k, ψ.ofLp k ≠ 0 → k ∈ V) (j : Fin n → Bool) :
    basisProb (qubitSecondBasis n θ) ψ j =
      (1 / (2 ^ n : ℝ)) * (∑ k ∈ V, ‖ψ.ofLp k‖ ^ 2) +
        (2 / (2 ^ n : ℝ)) *
          ∑ p ∈ qubitOrderedPairs instLO V,
            (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
              ((ψ.ofLp p.1 * starRingEnd ℂ (ψ.ofLp p.2)).re * Real.cos (θ p.1 - θ p.2) +
                (ψ.ofLp p.1 * starRingEnd ℂ (ψ.ofLp p.2)).im * Real.sin (θ p.1 - θ p.2)) := by
  rw [qubitSecondBasis, basisProb_unitaryBasis_stdBasis, QuantumInformation.bornProb_apply]
  change ‖((hadamardTensorEquiv n).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ)).ofLp j‖ ^ 2 = _
  rw [hadamardTensorEquiv_symm, hadamardTensorEquiv_apply, hadamardTensorLinearMap_apply,
    norm_mul, mul_pow]
  have hscale : ‖((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / (2 ^ n : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity), one_div]
  let w : (Fin n → Bool) → ℂ := fun k ↦ (((-1 : ℝ) ^ bitDot j k : ℝ) : ℂ) * ψ.ofLp k
  have hsum_V :
      (∑ k : Fin n → Bool,
        ((-1 : ℂ) ^ bitDot j k) * (diagPhaseLinearMap (fun k ↦ -θ k) ψ).ofLp k) =
      ∑ k ∈ V, Complex.exp (-(Complex.I * (θ k : ℂ))) * w k := by
    symm
    refine (Finset.sum_subset (Finset.subset_univ V) fun k _ hkV ↦ ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    · have hk0 : ψ.ofLp k = 0 := by_contra fun hne ↦ hkV (hsupp k hne)
      simp [w, hk0]
    · simp only [w, diagPhaseLinearMap_apply, Complex.ofReal_neg, mul_neg,
        Complex.ofReal_pow, Complex.ofReal_one]; ring
  have hnorm_eq := @norm_sq_complex_phase_sum (Fin n → Bool) instLO V θ w
  have hfilt : ∀ d : DecidablePred (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
      @LT.lt (Fin n → Bool) instLO.toLT p.1 p.2),
      @Finset.filter _ (fun p ↦ @LT.lt (Fin n → Bool) instLO.toLT p.1 p.2) d (V ×ˢ V) =
        qubitOrderedPairs instLO V := fun _ ↦ by ext p; simp [qubitOrderedPairs, and_assoc]
  rw [hfilt _] at hnorm_eq; rw [hsum_V, hnorm_eq]
  have hdiag : (∑ k ∈ V, ‖w k‖ ^ 2) = ∑ k ∈ V, ‖ψ.ofLp k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [w]
  have hoff :
      (∑ p ∈ qubitOrderedPairs instLO V,
        ((w p.1 * starRingEnd ℂ (w p.2)).re * Real.cos (θ p.1 - θ p.2) +
          (w p.1 * starRingEnd ℂ (w p.2)).im * Real.sin (θ p.1 - θ p.2))) =
      ∑ p ∈ qubitOrderedPairs instLO V,
        (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
          ((ψ.ofLp p.1 * starRingEnd ℂ (ψ.ofLp p.2)).re * Real.cos (θ p.1 - θ p.2) +
            (ψ.ofLp p.1 * starRingEnd ℂ (ψ.ofLp p.2)).im * Real.sin (θ p.1 - θ p.2)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hw_prod : w p.1 * starRingEnd ℂ (w p.2) =
        (((-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) : ℝ) : ℂ) *
          (ψ.ofLp p.1 * starRingEnd ℂ (ψ.ofLp p.2)) := by
      simp only [w, map_mul, Complex.conj_ofReal]; push_cast; rw [pow_add]; ring
    rw [hw_prod, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
  rw [hscale, hdiag, hoff]; ring
/-- Real and imaginary parts of $(r_1 e^{i\varphi_1}) \overline{(r_2 e^{i\varphi_2})}$. -/
lemma re_im_polar_mul_conj (r₁ r₂ φ₁ φ₂ : ℝ) :
    (((r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ))) *
      starRingEnd ℂ ((r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)))).re =
      r₁ * r₂ * Real.cos (φ₁ - φ₂) ∧
    (((r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ))) *
      starRingEnd ℂ ((r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)))).im =
      r₁ * r₂ * Real.sin (φ₁ - φ₂) := by
  have hconj : starRingEnd ℂ ((r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ))) =
      (r₂ : ℂ) * Complex.exp (-(Complex.I * (φ₂ : ℂ))) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp
  have hexp : Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp (-(Complex.I * (φ₂ : ℂ))) =
      Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hconj, mul_mul_mul_comm, ← Complex.ofReal_mul, hexp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re]; ring
  · rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im]; ring
/-- Exact multi-qubit second-basis Born probability formula in polar coordinates
$\psi_k = r_k e^{i\varphi_k}$ ($r_k \ge 0$, $\sum_k r_k^2 = 1$). -/
theorem basisProb_qubitSecondBasis_polar (n : ℕ) (instLO : LinearOrder (Fin n → Bool))
    (θ r φ : (Fin n → Bool) → ℝ) (hr : ∀ k, 0 ≤ r k) (hsum : ∑ k, r k ^ 2 = 1)
    (j : Fin n → Bool) :
    basisProb (qubitSecondBasis n θ)
        (WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))) j =
      1 / (2 ^ n : ℝ) +
        (2 / (2 ^ n : ℝ)) *
          ∑ p ∈ qubitOrderedPairs instLO Finset.univ,
            (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
              Real.cos (φ p.1 - φ p.2 - (θ p.1 - θ p.2)) := by
  let ψ : QuantumInformation.QubitSpace n :=
    WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
  rw [basisProb_qubitSecondBasis_of_support instLO Finset.univ θ ψ (fun k _ ↦ Finset.mem_univ k) j]
  have hnorm_k : ∀ k, ‖ψ.ofLp k‖ = r k := fun k ↦ by simp [ψ, abs_of_nonneg (hr k)]
  have hdiag : (∑ k ∈ Finset.univ, ‖ψ.ofLp k‖ ^ 2) = 1 := by simp_rw [hnorm_k]; exact hsum
  rw [hdiag, mul_one]
  refine congrArg (fun x ↦ 1 / (2 ^ n : ℝ) + (2 / (2 ^ n : ℝ)) * x)
    (Finset.sum_congr rfl fun p _ ↦ ?_)
  obtain ⟨hre, him⟩ := re_im_polar_mul_conj (r p.1) (r p.2) (φ p.1) (φ p.2)
  change (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) *
      (((r p.1 : ℂ) * Complex.exp (Complex.I * (φ p.1 : ℂ)) *
          starRingEnd ℂ ((r p.2 : ℂ) * Complex.exp (Complex.I * (φ p.2 : ℂ)))).re *
        Real.cos (θ p.1 - θ p.2) +
      ((r p.1 : ℂ) * Complex.exp (Complex.I * (φ p.1 : ℂ)) *
          starRingEnd ℂ ((r p.2 : ℂ) * Complex.exp (Complex.I * (φ p.2 : ℂ)))).im *
        Real.sin (θ p.1 - θ p.2)) = _
  rw [hre, him, Real.cos_sub (φ p.1 - φ p.2) (θ p.1 - θ p.2)]; ring
/-- Exact Hadamard-basis Born probability formula for a multi-qubit state in polar coordinates
$\psi_k = r_k e^{i\varphi_k}$ ($r_k \ge 0$, $\sum_k r_k^2 = 1$). -/
theorem basisProb_hadamardTensor_polar (n : ℕ) (instLO : LinearOrder (Fin n → Bool))
    (r φ : (Fin n → Bool) → ℝ) (hr : ∀ k, 0 ≤ r k) (hsum : ∑ k, r k ^ 2 = 1)
    (j : Fin n → Bool) :
    basisProb (unitaryBasis (stdBasis (Fin n → Bool)) (hadamardTensorEquiv n))
        (WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))) j =
      1 / (2 ^ n : ℝ) +
        (2 / (2 ^ n : ℝ)) *
          ∑ p ∈ qubitOrderedPairs instLO Finset.univ,
            (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
              Real.cos (φ p.1 - φ p.2) := by
  let ψ : QuantumInformation.QubitSpace n :=
    WithLp.toLp 2 (fun k ↦ (r k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)))
  have hprob : basisProb (unitaryBasis (stdBasis (Fin n → Bool)) (hadamardTensorEquiv n)) ψ j =
      basisProb (qubitSecondBasis n (fun _ ↦ 0)) ψ j := by
    rw [qubitSecondBasis, basisProb_unitaryBasis_eq, basisProb_unitaryBasis_eq]
    have hid : (qubitSecondUnitary n (fun _ ↦ 0)).symm ψ = (hadamardTensorEquiv n).symm ψ := by
      change (hadamardTensorEquiv n).symm (diagPhaseLinearMap (fun _ ↦ -(0 : ℝ)) ψ) = _
      congr 1; ext x; simp
    rw [hid]
  rw [hprob, basisProb_qubitSecondBasis_polar n instLO (fun _ ↦ 0) r φ hr hsum j]
  simp only [sub_self, sub_zero]
/-- The subset of normalized algebraic pure states whose computational-basis support lies in $V$. -/
def qubitSupportedAlgebraicPureStates {n : ℕ} (V : Finset (Fin n → Bool)) :
    Set (QuantumInformation.QubitSpace n) :=
  {ψ ∈ algebraicPureStates (Fin n → Bool) | ∀ k, ψ.ofLp k ≠ 0 → k ∈ V}
/-- Membership characterization for `qubitSupportedAlgebraicPureStates`. -/
@[simp, grind =]
lemma mem_qubitSupportedAlgebraicPureStates_iff {n : ℕ} (V : Finset (Fin n → Bool))
    (ψ : QuantumInformation.QubitSpace n) :
    ψ ∈ qubitSupportedAlgebraicPureStates V ↔
      ψ ∈ algebraicPureStates (Fin n → Bool) ∧ ∀ k, ψ.ofLp k ≠ 0 → k ∈ V := Iff.rfl
/-- Order-independent unordered-pair non-degeneracy of a multi-qubit phase assignment $\theta$
restricted to a finite support set $V \subseteq \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def NonDegenerateQubitAnglesOn {n : ℕ} (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) : Prop :=
  (∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
  (∀ i ∈ V, ∀ j ∈ V, i ≠ j → θ i ≠ θ j) ∧
  (∀ i ∈ V, ∀ j ∈ V, ∀ i' ∈ V, ∀ j' ∈ V,
    i ≠ j → i' ≠ j' → ({i, j} : Finset (Fin n → Bool)) ≠ {i', j'} → |θ i - θ j| ≠ |θ i' - θ j'|)
/-- Definitional unfolding of `NonDegenerateQubitAnglesOn`. -/
lemma nonDegenerateQubitAnglesOn_def {n : ℕ} (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    NonDegenerateQubitAnglesOn V θ =
      ((∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
        (∀ i ∈ V, ∀ j ∈ V, i ≠ j → θ i ≠ θ j) ∧
        (∀ i ∈ V, ∀ j ∈ V, ∀ i' ∈ V, ∀ j' ∈ V,
          i ≠ j → i' ≠ j' → ({i, j} : Finset (Fin n → Bool)) ≠ {i', j'} →
            |θ i - θ j| ≠ |θ i' - θ j'|)) := rfl
/-- Characterization of `NonDegenerateQubitAnglesOn`. -/
@[simp, grind =]
lemma nonDegenerateQubitAnglesOn_iff {n : ℕ} (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    NonDegenerateQubitAnglesOn V θ ↔
      (∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → θ i ≠ θ j) ∧
      (∀ i ∈ V, ∀ j ∈ V, ∀ i' ∈ V, ∀ j' ∈ V,
        i ≠ j → i' ≠ j' → ({i, j} : Finset (Fin n → Bool)) ≠ {i', j'} →
          |θ i - θ j| ≠ |θ i' - θ j'|) := Iff.rfl
private lemma unordered_pair_eq_imp_ordered_local {ι : Type*} [LinearOrder ι] {s l s' l' : ι}
    (hsl : s < l) (hs'l' : s' < l') (hpair : ({s, l} : Finset ι) = {s', l'}) :
    (s, l) = (s', l') := by
  have hs : s ∈ ({s', l'} : Finset ι) := hpair ▸ by simp
  have hl : l ∈ ({s', l'} : Finset ι) := hpair ▸ by simp
  have hs' : s' ∈ ({s, l} : Finset ι) := hpair.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hl hs'
  rcases hs with rfl | rfl
  · rcases hl with rfl | rfl
    · exact False.elim (lt_irrefl _ hsl)
    · rfl
  · rcases hs' with rfl | rfl
    · exact False.elim (lt_irrefl _ hs'l')
    · exact False.elim (lt_asymm hsl hs'l')
private lemma nonDegeneratePairwiseAnglesOn_iff_ordered {ι : Type*} [LinearOrder ι]
    (V : Finset ι) (θ : ι → ℝ) :
    ((∀ i ∈ V, IsAlgebraic ℚ (θ i)) ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → θ i ≠ θ j) ∧
      (∀ i ∈ V, ∀ j ∈ V, ∀ i' ∈ V, ∀ j' ∈ V,
        i ≠ j → i' ≠ j' → ({i, j} : Finset ι) ≠ {i', j'} → |θ i - θ j| ≠ |θ i' - θ j'|)) ↔
      NonDegenerateAnglesOn V θ := by
  rw [nonDegenerateAnglesOn_iff]
  refine ⟨fun ⟨halg, hne, habs⟩ ↦ ⟨halg, ?_, ?_⟩, fun ⟨halg, hne, habs⟩ ↦ ⟨halg, ?_, ?_⟩⟩
  · exact fun s hs l hl hsl ↦ sub_ne_zero.mpr (hne s hs l hl hsl.ne)
  · exact fun s hs l hl s' hs' l' hl' hsl hs'l' hne_pair ↦
      habs s hs l hl s' hs' l' hl' hsl.ne hs'l'.ne fun hpair ↦
        hne_pair (unordered_pair_eq_imp_ordered_local hsl hs'l' hpair)
  · intro i hi j hj hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact sub_ne_zero.mp (hne i hi j hj hlt)
    · exact False.elim (hij rfl)
    · exact (sub_ne_zero.mp (hne j hj i hi hgt)).symm
  · intro i hi j hj i' hi' j' hj' hij hi'j' hpair
    have hord : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
        min a b ∈ V ∧ max a b ∈ V ∧ min a b < max a b ∧
          ({min a b, max a b} : Finset ι) = {a, b} ∧
          |θ (min a b) - θ (max a b)| = |θ a - θ b| := fun a ha b hb hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [min_eq_left hlt.le, max_eq_right hlt.le, ha, hb, hlt]
      · exact False.elim (hab rfl)
      · simp [min_eq_right hgt.le, max_eq_left hgt.le, ha, hb, hgt, Finset.pair_comm b a,
          abs_sub_comm (θ b) (θ a)]
    obtain ⟨hmin1, hmax1, hlt1, hset1, habs1⟩ := hord i hi j hj hij
    obtain ⟨hmin2, hmax2, hlt2, hset2, habs2⟩ := hord i' hi' j' hj' hi'j'
    rw [← habs1, ← habs2]
    refine habs (min i j) hmin1 (max i j) hmax1 (min i' j') hmin2 (max i' j') hmax2
      hlt1 hlt2 fun heq ↦ hpair ?_
    rw [← hset1, ← hset2]; exact congr_arg (fun p : ι × ι ↦ ({p.1, p.2} : Finset ι)) heq
/-- Equivalence between `NonDegenerateQubitAnglesOn V θ` and `NonDegenerateAnglesOn V θ` under
any fixed linear order `instLO : LinearOrder (Fin n → Bool)`. -/
theorem nonDegenerateQubitAnglesOn_iff_linearOrder {n : ℕ}
    (instLO : LinearOrder (Fin n → Bool)) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    NonDegenerateQubitAnglesOn V θ ↔ @NonDegenerateAnglesOn (Fin n → Bool) instLO V θ := by
  have hpair_dec : ∀ (d₁ d₂ : DecidableEq (Fin n → Bool)) (a b : Fin n → Bool),
      @insert _ (Finset _) (@Finset.instInsert _ d₁) a {b} =
        @insert _ (Finset _) (@Finset.instInsert _ d₂) a {b} := fun d₁ d₂ a b ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  rw [← @nonDegeneratePairwiseAnglesOn_iff_ordered (Fin n → Bool) instLO V θ,
    NonDegenerateQubitAnglesOn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun i _ j _ i' ↦ forall₅_congr fun _ j' _ _ _ ↦ ?_
  rw [hpair_dec Fintype.decidablePiFintype instLO.toDecidableEq i j,
    hpair_dec Fintype.decidablePiFintype instLO.toDecidableEq i' j']
/-- Agreement of computational-basis Born probabilities forces equality of coordinate moduli. -/
lemma norm_ofLp_eq_of_same_stdBasis {ι : Type*} [Fintype ι]
    {ψ₁ ψ₂ : EuclideanSpace ℂ ι}
    (h0 : ∀ j : ι, basisProb (stdBasis ι) ψ₁ j = basisProb (stdBasis ι) ψ₂ j) (k : ι) :
    ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖ := by
  have hk := h0 k
  rw [basisProb_stdBasis_eq_bornProb, basisProb_stdBasis_eq_bornProb,
    QuantumInformation.bornProb_apply, QuantumInformation.bornProb_apply] at hk
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk
/-- Support-restricted informational completeness of `qubitTwoBases n θ`: if $\theta$ is
non-degenerate on $V$, then `qubitTwoBases n θ` distinguishes any algebraic pure state supported
on $V$ from every algebraic pure state. -/
theorem qubitTwoBases_isInfoCompleteOn_support (n : ℕ) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) (hθ : NonDegenerateQubitAnglesOn V θ) :
    IsInfoCompleteOn (qubitTwoBases n θ) (qubitSupportedAlgebraicPureStates V)
      (algebraicPureStates (Fin n → Bool)) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hsame
  let instLO : LinearOrder (Fin n → Bool) :=
    LinearOrder.lift' (finBoolEquivFinPow n) (finBoolEquivFinPow n).injective
  have hθ_ord : @NonDegenerateAnglesOn (Fin n → Bool) instLO V θ :=
    (nonDegenerateQubitAnglesOn_iff_linearOrder instLO V θ).mp hθ
  have hnorm : ∀ k : Fin n → Bool, ‖ψ₁.ofLp k‖ = ‖ψ₂.ofLp k‖ :=
    norm_ofLp_eq_of_same_stdBasis fun j ↦ hsame 0 j
  have hprob :
      ‖⟪EuclideanSpace.basisFun (Fin n → Bool) ℂ (fun _ ↦ false),
        (hadamardTensorEquiv n).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ₁)⟫_ℂ‖ ^ 2 =
      ‖⟪EuclideanSpace.basisFun (Fin n → Bool) ℂ (fun _ ↦ false),
        (hadamardTensorEquiv n).symm (diagPhaseLinearMap (fun k ↦ -θ k) ψ₂)⟫_ℂ‖ ^ 2 := by
    have h1 := hsame 1 (fun _ ↦ false)
    simp only [qubitTwoBases_one, qubitSecondBasis, basisProb_unitaryBasis, stdBasis_def] at h1
    exact h1
  exact @phase_recovery_of_constant_row_unitary (Fin n → Bool) _ instLO
    (hadamardTensorEquiv n).symm (fun _ ↦ false) ((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ)
    (inv_sqrt_two_pow_ne_zero n) (inner_stdBasis_hadamardTensorEquiv_symm n)
    V θ hθ_ord ψ₁ ψ₂ hψ₁.1.2 hψ₂.2 hψ₁.2 hnorm hprob
/-- **Informational completeness of two measurement bases for multi-qubit algebraic pure states**:
whenever $\theta : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ satisfies
`NonDegeneratePairwiseAngles θ`, `qubitTwoBases n θ` is informationally complete with respect to
all $n$-qubit algebraic pure states $\mathbb{P}_A$. -/
theorem qubitTwoBases_isInfoCompleteWrt_algebraicPureStates (n : ℕ)
    (θ : (Fin n → Bool) → ℝ) (hθ : NonDegeneratePairwiseAngles θ) :
    IsInfoCompleteWrt (qubitTwoBases n θ) (algebraicPureStates (Fin n → Bool)) := by
  obtain ⟨halg, hne, habs⟩ := (nonDegeneratePairwiseAngles_iff θ).mp hθ
  have hsub : algebraicPureStates (Fin n → Bool) ⊆
      qubitSupportedAlgebraicPureStates (Finset.univ : Finset (Fin n → Bool)) :=
    fun ψ (h : ψ ∈ algebraicPureStates (Fin n → Bool)) ↦
      (mem_qubitSupportedAlgebraicPureStates_iff _ ψ).mpr ⟨h, fun k _ ↦ Finset.mem_univ k⟩
  exact IsInfoCompleteOn.mono hsub Set.Subset.rfl
    (qubitTwoBases_isInfoCompleteOn_support n Finset.univ θ
      ⟨fun i _ ↦ halg i, fun i _ j _ hij ↦ hne i j hij,
        fun i _ j _ i' _ j' _ hij hi'j' hpair ↦ habs i j i' j' hij hi'j' hpair⟩)
/-- Informational completeness of `qubitTwoBases n` on multi-qubit algebraic pure states induced
from any non-degenerate $2^n$-dimensional qudit phase assignment via `finBoolEquivFinPow n`. -/
theorem qubitTwoBases_isInfoCompleteWrt_via_qudit (n : ℕ) (θ : Fin (2 ^ n) → ℝ)
    (hθ : NonDegenerateAngles θ) :
    IsInfoCompleteWrt (qubitTwoBases n (fun x ↦ θ (finBoolEquivFinPow n x)))
      (algebraicPureStates (Fin n → Bool)) := by
  let e := finBoolEquivFinPow n
  obtain ⟨halg, hne, habs⟩ :=
    (nonDegeneratePairwiseAngles_iff θ).mp ((nonDegenerateAngles_iff_pairwise θ).mp hθ)
  refine qubitTwoBases_isInfoCompleteWrt_algebraicPureStates n (fun x ↦ θ (e x))
    ((nonDegeneratePairwiseAngles_iff _).mpr
      ⟨fun x ↦ halg (e x), fun x y hxy ↦ hne (e x) (e y) (e.injective.ne hxy), ?_⟩)
  intro x y x' y' hxy hx'y' hpair
  refine habs (e x) (e y) (e x') (e y') (e.injective.ne hxy) (e.injective.ne hx'y') fun heq ↦ ?_
  apply hpair; ext z
  have hz := Finset.ext_iff.mp heq (e z)
  simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff] at hz ⊢
  exact hz
/-- Explicit geometric power-of-two instantiation $\theta_x = 2^{\mathrm{bin}(x)} z_0$ ($z_0 \ne 0$
algebraic) for multi-qubit pure-state tomography on $\mathbb{P}_A$. -/
theorem qubitTwoBases_geomAngleTwo_isInfoCompleteWrt (n : ℕ) (z₀ : ℝ)
    (hz₀_alg : IsAlgebraic ℚ z₀) (hz₀_ne : z₀ ≠ 0) :
    IsInfoCompleteWrt (qubitTwoBases n (fun x ↦ geomAngleTwo z₀ (finBoolEquivFinPow n x)))
      (algebraicPureStates (Fin n → Bool)) :=
  qubitTwoBases_isInfoCompleteWrt_via_qudit n (fun k ↦ geomAngleTwo z₀ k)
    (nonDegenerateAngles_geomAngleTwo (2 ^ n) z₀ hz₀_alg hz₀_ne)
/-- Explicit prime square-root instantiation $\theta_x = \sqrt{p_{\mathrm{bin}(x)}}$ for any
injective family $p : \mathrm{Fin}(2^n) \to \mathbb{N}$ of primes. -/
theorem qubitTwoBases_primeSqrt_isInfoCompleteWrt (n : ℕ) (p : Fin (2 ^ n) → ℕ)
    (hp : ∀ k, Nat.Prime (p k)) (hp_inj : Function.Injective p) :
    IsInfoCompleteWrt (qubitTwoBases n (fun x ↦ primeSqrtAngle p (finBoolEquivFinPow n x)))
      (algebraicPureStates (Fin n → Bool)) :=
  qubitTwoBases_isInfoCompleteWrt_via_qudit n (primeSqrtAngle p)
    (nonDegenerateAngles_primeSqrt p hp hp_inj)
/-- Sparse simplified angle assignment $\theta^{(V)}_m = \theta_m \cdot (1 - \delta_{r_m, 0})$. -/
def qubitSparseAngles {n : ℕ} (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) (m : Fin n → Bool) : ℝ :=
  if m ∈ V then θ m else 0
/-- Evaluation of `qubitSparseAngles` on $m \in V$. -/
@[simp]
lemma qubitSparseAngles_of_mem {n : ℕ} {V : Finset (Fin n → Bool)}
    (θ : (Fin n → Bool) → ℝ) {m : Fin n → Bool} (hm : m ∈ V) :
    qubitSparseAngles V θ m = θ m := by simp [qubitSparseAngles, hm]
/-- Simplified sparse diagonal phase unitary $D_V$ acting only on $V$. -/
noncomputable def qubitSparseDiagPhaseEquiv {n : ℕ} (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  qubitDiagPhaseEquiv (qubitSparseAngles V θ)
/-- Second unitary $S'_V = D_V H^{\otimes n}$ for sparse multi-qubit states supported on $V$. -/
noncomputable def qubitSparseSecondUnitary (n : ℕ) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  (hadamardTensorEquiv n).trans (qubitSparseDiagPhaseEquiv V θ)
/-- Second measurement basis for sparse multi-qubit states supported on $V$. -/
noncomputable def qubitSparseSecondBasis (n : ℕ) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n) :=
  unitaryBasis (stdBasis (Fin n → Bool)) (qubitSparseSecondUnitary n V θ)

/-- Two-basis measurement family using the simplified sparse diagonal phase operator on $V$. -/
noncomputable def qubitSparseTwoBases (n : ℕ) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) :
    Fin 2 → OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n)
  | 0 => stdBasis (Fin n → Bool)
  | 1 => qubitSparseSecondBasis n V θ

/-- **Informational completeness for sparse multi-qubit algebraic states**: if $\theta$ is
non-degenerate on $V$, `qubitSparseTwoBases n V θ` uniquely identifies any algebraic pure state
supported on $V$ among all algebraic pure states. -/
theorem qubitSparseTwoBases_isInfoCompleteOn_support (n : ℕ) (V : Finset (Fin n → Bool))
    (θ : (Fin n → Bool) → ℝ) (hθ : NonDegenerateQubitAnglesOn V θ) :
    IsInfoCompleteOn (qubitSparseTwoBases n V θ) (qubitSupportedAlgebraicPureStates V)
      (algebraicPureStates (Fin n → Bool)) := by
  have heq : qubitSparseTwoBases n V θ = qubitTwoBases n (qubitSparseAngles V θ) := by
    ext k; fin_cases k <;> rfl
  rw [heq]; obtain ⟨halg, hne, habs⟩ := hθ
  refine qubitTwoBases_isInfoCompleteOn_support n V (qubitSparseAngles V θ)
    ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi j hj i' hi' j' hj' hij hi'j' hpair ↦ ?_⟩
  · rw [qubitSparseAngles_of_mem θ hi]; exact halg i hi
  · rw [qubitSparseAngles_of_mem θ hi, qubitSparseAngles_of_mem θ hj]; exact hne i hi j hj hij
  · rw [qubitSparseAngles_of_mem θ hi, qubitSparseAngles_of_mem θ hj,
      qubitSparseAngles_of_mem θ hi', qubitSparseAngles_of_mem θ hj']
    exact habs i hi j hj i' hi' j' hj' hij hi'j' hpair

end MultiQubitTomography

end Papers.arxiv_2501_17061

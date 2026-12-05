module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_14296.Controllability

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Constructive Exact and $\varepsilon$-Approximate $\mathrm{SU}(n)$ Synthesis on $\mathcal{H}_1$

This module formalizes Step 6 of the controllability universality proof in `arXiv:2511.14296v1`
under standard Lean axioms: the 4-pulse conjugation identity for $\exp(-i\theta(d_r - d_s)
(E_{rr} - E_{ss}))$, Euler $Z$-$X$-$Z$ factorization of $\mathrm{SU}(2)$, constructive exact and
$\varepsilon$-approximate pulse synthesis for every $V \in \mathrm{SU}(n)$ on $\mathbb{C}^n$, and
the unitary lift to `oneHotSubspace n` via `quditEncodingIsometry n`.
-/

@[expose] public section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups

private lemma mem_su_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} :
    U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ↔ U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ U.det = 1 :=
  Iff.rfl

private lemma conjTranspose_mem_su {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    Uᴴ ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [mem_su_iff] at hU ⊢
  refine ⟨?_, by rw [Matrix.det_conjTranspose, hU.2, star_one]⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1

/-- Elementary generator index on a single $n$-qubit one-hot block. -/
inductive BlockGenerator (n : ℕ) where
  | xyPair (i j : Fin n) (hij : i < j)
  | diagGen

/-- Encoded Hermitian matrix on $\mathbb{C}^n$ associated to a `BlockGenerator n`. -/
def genMatrix {n : ℕ} (d : Fin n → ℝ) : BlockGenerator n → Matrix (Fin n) (Fin n) ℂ
  | .xyPair i j _ => xySymMatrix i j
  | .diagGen => diagRealMatrix d

lemma genMatrix_xyPair {n : ℕ} (d : Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    genMatrix d (.xyPair i j hij) = xySymMatrix i j := rfl

lemma genMatrix_diagGen {n : ℕ} (d : Fin n → ℝ) :
    genMatrix d .diagGen = diagRealMatrix d := rfl

theorem isHermitian_genMatrix {n : ℕ} (d : Fin n → ℝ) (g : BlockGenerator n) :
    (genMatrix d g).IsHermitian := by
  cases g with
  | xyPair i j _ => exact isHermitian_xySymMatrix i j
  | diagGen => exact isHermitian_diagRealMatrix d

/-- Single-pulse unitary $\exp(-i\theta H_g)$ on $\mathbb{C}^n$. -/
noncomputable def evalBlockPulse {n : ℕ} (d : Fin n → ℝ) (g : BlockGenerator n) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (-Complex.I • (θ : ℂ) • genMatrix d g)
lemma evalBlockPulse_def {n : ℕ} (d : Fin n → ℝ) (g : BlockGenerator n) (θ : ℝ) :
    evalBlockPulse d g θ = NormedSpace.exp (-Complex.I • (θ : ℂ) • genMatrix d g) := rfl

/-- Finite pulse-sequence unitary $\prod_\ell \exp(-i\theta_\ell H_{g_\ell})$ on $\mathbb{C}^n$. -/
noncomputable def evalPulseCircuit {n : ℕ} (d : Fin n → ℝ)
    (pulses : List (BlockGenerator n × ℝ)) : Matrix (Fin n) (Fin n) ℂ :=
  (pulses.map fun p ↦ evalBlockPulse d p.1 p.2).prod

@[simp] lemma evalPulseCircuit_nil {n : ℕ} (d : Fin n → ℝ) : evalPulseCircuit d [] = 1 := rfl

@[simp] lemma evalPulseCircuit_cons {n : ℕ} (d : Fin n → ℝ) (p : BlockGenerator n × ℝ)
    (ps : List (BlockGenerator n × ℝ)) :
    evalPulseCircuit d (p :: ps) = evalBlockPulse d p.1 p.2 * evalPulseCircuit d ps := rfl

@[simp] lemma evalPulseCircuit_append {n : ℕ} (d : Fin n → ℝ)
    (ps₁ ps₂ : List (BlockGenerator n × ℝ)) :
    evalPulseCircuit d (ps₁ ++ ps₂) = evalPulseCircuit d ps₁ * evalPulseCircuit d ps₂ := by
  simp [evalPulseCircuit, List.map_append, List.prod_append]

theorem evalBlockPulse_conjTranspose {n : ℕ} (d : Fin n → ℝ) (g : BlockGenerator n) (θ : ℝ) :
    (evalBlockPulse d g θ)ᴴ = evalBlockPulse d g (-θ) := by
  rw [evalBlockPulse_def, evalBlockPulse_def, ← Matrix.exp_conjTranspose]
  congr 1; simp [Matrix.conjTranspose_smul, (isHermitian_genMatrix d g).eq]

theorem evalBlockPulse_mul_neg {n : ℕ} (d : Fin n → ℝ) (g : BlockGenerator n) (θ : ℝ) :
    evalBlockPulse d g θ * evalBlockPulse d g (-θ) = 1 := by
  set A := -Complex.I • (θ : ℂ) • genMatrix d g
  have hneg : -Complex.I • ((-θ : ℝ) : ℂ) • genMatrix d g = -A := by simp [A]
  rw [evalBlockPulse_def, evalBlockPulse_def, hneg,
    ← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

theorem evalBlockPulse_mem_unitaryGroup {n : ℕ} (d : Fin n → ℝ) (g : BlockGenerator n) (θ : ℝ) :
    evalBlockPulse d g θ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, evalBlockPulse_conjTranspose]
  exact evalBlockPulse_mul_neg d g θ

theorem evalPulseCircuit_mem_unitaryGroup {n : ℕ} (d : Fin n → ℝ)
    (pulses : List (BlockGenerator n × ℝ)) :
    evalPulseCircuit d pulses ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  induction pulses with
  | nil => exact Submonoid.one_mem _
  | cons p ps ih => exact Submonoid.mul_mem _ (evalBlockPulse_mem_unitaryGroup d p.1 p.2) ih

theorem evalPulseCircuit_mem_specialUnitaryGroup_of_sum_eq_zero {n : ℕ} {d : Fin n → ℝ}
    (hsum : ∑ k : Fin n, d k = 0) (pulses : List (BlockGenerator n × ℝ)) :
    evalPulseCircuit d pulses ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  induction pulses with
  | nil => exact Submonoid.one_mem _
  | cons p ps ih =>
    refine Submonoid.mul_mem _ (mem_su_iff.mpr ⟨evalBlockPulse_mem_unitaryGroup d p.1 p.2, ?_⟩) ih
    dsimp only; rw [evalBlockPulse_def, Matrix.det_exp]
    have htr : (-Complex.I • (p.2 : ℂ) • genMatrix d p.1).trace = 0 := by
      rw [Matrix.trace_smul, Matrix.trace_smul]
      cases p.1 with
      | xyPair i j hij => simp [genMatrix, trace_xySymMatrix hij.ne]
      | diagGen =>
        simp [genMatrix, diagRealMatrix_def, Matrix.trace, Matrix.diag, ← Complex.ofReal_sum, hsum]
    rw [htr, NormedSpace.exp_zero]

/-- Two-level embedding of $M \in M_2(\mathbb{C})$ into coordinates $(j, k)$ of $M_n(\mathbb{C})$.
-/
def twoLevelMatrix {n : ℕ} (j k : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    if a = j then (if b = j then M 0 0 else if b = k then M 0 1 else 0)
    else if a = k then (if b = j then M 1 0 else if b = k then M 1 1 else 0)
    else if a = b then 1 else 0

lemma twoLevelMatrix_apply {n : ℕ} (j k : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n) :
    twoLevelMatrix j k M a b =
      if a = j then (if b = j then M 0 0 else if b = k then M 0 1 else 0)
      else if a = k then (if b = j then M 1 0 else if b = k then M 1 1 else 0)
      else if a = b then 1 else 0 := rfl

/-- Single-qubit $X$-rotation matrix $\exp(-i\theta \sigma_x) \in \mathrm{SU}(2)$. -/
noncomputable def rxTwoMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ if a = b then Complex.cos θ else -Complex.I * Complex.sin θ

lemma rxTwoMat_apply (θ : ℝ) (a b : Fin 2) :
    rxTwoMat θ a b = if a = b then Complex.cos θ else -Complex.I * Complex.sin θ := rfl

/-- Single-qubit $Z$-rotation matrix $\exp(-i\phi \sigma_z) \in \mathrm{SU}(2)$. -/
noncomputable def rzTwoMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a = b then (if a = 0 then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ))
    else 0

theorem twoLevelMatrix_one {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : twoLevelMatrix j k 1 = 1 := by
  ext a b; by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;>
    by_cases hbk : b = k <;> by_cases hab : a = b <;> simp_all [twoLevelMatrix, Matrix.one_apply]

theorem twoLevelMatrix_conjTranspose {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : (twoLevelMatrix j k M)ᴴ = twoLevelMatrix j k Mᴴ := by
  ext a b; by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;>
    by_cases hbk : b = k <;> by_cases hab : a = b <;>
    simp [twoLevelMatrix, Matrix.conjTranspose_apply, haj, hak, hbj, hbk, hab, hjk.symm,
      eq_comm (a := b) (b := a)]

theorem twoLevelMatrix_mul {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelMatrix j k (M * N) = twoLevelMatrix j k M * twoLevelMatrix j k N := by
  ext a b
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  by_cases haj : a = j
  · subst haj
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase k,
        twoLevelMatrix a k M a c * twoLevelMatrix a k N c b = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        rcases Finset.mem_erase.mp hc with ⟨hck, hca⟩
        simp [twoLevelMatrix, (Finset.mem_erase.mp hca).1, hck]
    rw [hrest, add_zero]
    by_cases hba : b = a <;> by_cases hbk : b = k <;>
      simp_all [twoLevelMatrix, Matrix.mul_apply, Fin.sum_univ_two, hjk.symm]
  · by_cases hak : a = k
    · subst hak
      have hrest : ∑ c ∈ (Finset.univ.erase j).erase a,
          twoLevelMatrix j a M a c * twoLevelMatrix j a N c b = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          rcases Finset.mem_erase.mp hc with ⟨hca, hcj⟩
          simp [twoLevelMatrix, haj, (Finset.mem_erase.mp hcj).1, hca]
      rw [hrest, add_zero]
      by_cases hbj : b = j <;> by_cases hba : b = a <;>
        simp_all [twoLevelMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · have hj0 : twoLevelMatrix j k M a j = 0 := by simp [twoLevelMatrix, haj, hak]
      have hk0 : twoLevelMatrix j k M a k = 0 := by simp [twoLevelMatrix, haj, hak]
      rw [hj0, hk0, zero_mul, zero_mul, zero_add, zero_add, Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp_all [twoLevelMatrix]
      · intro c _ hca; simp [twoLevelMatrix, haj, hak, hca.symm]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr
          ⟨hak, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩⟩)).elim

private def twoLevelZero {n : ℕ} (j k : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    if a = j then (if b = j then A 0 0 else if b = k then A 0 1 else 0)
    else if a = k then (if b = j then A 1 0 else if b = k then A 1 1 else 0)
    else 0

private lemma twoLevelZero_mul {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevelZero j k (A * B) = twoLevelZero j k A * twoLevelZero j k B := by
  ext a b
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ c ∈ (Finset.univ.erase j).erase k,
      twoLevelZero j k A a c * twoLevelZero j k B c b = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rcases Finset.mem_erase.mp hc with ⟨hck, hcj⟩
      have hcj' : c ≠ j := (Finset.mem_erase.mp hcj).1
      by_cases haj : a = j <;> by_cases hak : a = k <;> simp [twoLevelZero, haj, hak, hcj', hck]
  rw [hrest, add_zero]
  by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;>
    by_cases hbk : b = k <;> simp_all [twoLevelZero, Matrix.mul_apply, Fin.sum_univ_two, hjk.symm]

private lemma exp_twoLevelZero {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (twoLevelZero j k A) = twoLevelMatrix j k (NormedSpace.exp A) := by
  have hpow : ∀ m : ℕ, twoLevelZero j k A ^ (m + 1) = twoLevelZero j k (A ^ (m + 1)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ (twoLevelZero j k A), ih, ← twoLevelZero_mul hjk, ← pow_succ]
  ext a b
  have h1 := Matrix.exp_series_hasSum_exp_apply (twoLevelZero j k A) a b
  by_cases haj : a = j
  · subst haj; by_cases hba : b = a
    · subst hba
      have ht : ∀ m : ℕ, (twoLevelZero b k A ^ m) b b = (A ^ m) 0 0 := fun m ↦ by
        cases m; · simp
        · rw [hpow]; simp [twoLevelZero]
      simp_rw [ht] at h1; simp only [twoLevelMatrix, Matrix.of_apply, ↓reduceIte]
      exact h1.unique (Matrix.exp_series_hasSum_exp_apply A 0 0)
    · by_cases hbk : b = k
      · subst hbk
        have ht : ∀ m : ℕ, (twoLevelZero a b A ^ m) a b = (A ^ m) 0 1 := fun m ↦ by
          cases m; · simp [hjk]
          · rw [hpow]; simp [twoLevelZero, hba]
        simp_rw [ht] at h1; simp only [twoLevelMatrix, Matrix.of_apply, ↓reduceIte, hjk.symm]
        exact h1.unique (Matrix.exp_series_hasSum_exp_apply A 0 1)
      · have ht : ∀ m : ℕ, (twoLevelZero a k A ^ m) a b = 0 := fun m ↦ by
          cases m; · simp [Ne.symm hba]
          · rw [hpow]; simp [twoLevelZero, hba, hbk]
        simp_rw [ht, smul_zero] at h1
        simp only [twoLevelMatrix, Matrix.of_apply, ↓reduceIte, hba, hbk]
        exact h1.unique hasSum_zero
  · by_cases hak : a = k
    · subst hak; by_cases hbj : b = j
      · subst hbj
        have ht : ∀ m : ℕ, (twoLevelZero b a A ^ m) a b = (A ^ m) 1 0 := fun m ↦ by
          cases m; · simp [haj]
          · rw [hpow]; simp [twoLevelZero, haj]
        simp_rw [ht] at h1; simp only [twoLevelMatrix, Matrix.of_apply, ↓reduceIte, haj]
        exact h1.unique (Matrix.exp_series_hasSum_exp_apply A 1 0)
      · by_cases hba : b = a
        · subst hba
          have ht : ∀ m : ℕ, (twoLevelZero j b A ^ m) b b = (A ^ m) 1 1 := fun m ↦ by
            cases m; · simp
            · rw [hpow]; simp [twoLevelZero, haj]
          simp_rw [ht] at h1; simp only [twoLevelMatrix, Matrix.of_apply, ↓reduceIte, haj]
          exact h1.unique (Matrix.exp_series_hasSum_exp_apply A 1 1)
        · have ht : ∀ m : ℕ, (twoLevelZero j a A ^ m) a b = 0 := fun m ↦ by
            cases m; · simp [Ne.symm hba]
            · rw [hpow]; simp [twoLevelZero, haj, hbj, hba]
          simp_rw [ht, smul_zero] at h1
          simp only [twoLevelMatrix, Matrix.of_apply, ↓reduceIte, haj, hbj, hba]
          exact h1.unique hasSum_zero
    · simp only [twoLevelMatrix, Matrix.of_apply, haj, hak, ↓reduceIte]
      have h0 : (((0 : ℕ).factorial⁻¹ : ℚ) • (twoLevelZero j k A ^ 0) a b) =
          if a = b then 1 else 0 := by simp [Matrix.one_apply]
      rw [← h0]; refine h1.unique (hasSum_single 0 fun m hm ↦ ?_)
      rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨m', rfl⟩
      rw [hpow]; simp [twoLevelZero, haj, hak]

private lemma exp_pauliXTwo (θ : ℝ) :
    NormedSpace.exp (-Complex.I • (θ : ℂ) •
      (Matrix.of fun a b : Fin 2 ↦ if a = b then (0 : ℂ) else 1)) = rxTwoMat θ := by
  have hsq : (Matrix.of fun a b : Fin 2 ↦ if a = b then (0 : ℂ) else 1) *
      (Matrix.of fun a b : Fin 2 ↦ if a = b then (0 : ℂ) else 1) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [matrix_exp_neg_I_smul_of_mul_self_eq_one hsq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [rxTwoMat]

theorem evalBlockPulse_xyPair_eq_twoLevelMatrix {n : ℕ} (d : Fin n → ℝ) {j k : Fin n}
    (hjk : j < k) (θ : ℝ) :
    evalBlockPulse d (.xyPair j k hjk) θ = twoLevelMatrix j k (rxTwoMat θ) := by
  let X2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = b then 0 else 1
  have hzero : -Complex.I • (θ : ℂ) • xySymMatrix j k =
      twoLevelZero j k (-Complex.I • (θ : ℂ) • X2) := by
    ext a b; simp only [Matrix.smul_apply, xySymMatrix_def, Matrix.add_apply, single_one_apply,
      twoLevelZero, X2, Matrix.of_apply, smul_eq_mul]
    by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;>
      by_cases hbk : b = k <;> simp_all [hjk.ne, hjk.ne.symm]
  rw [evalBlockPulse_def, genMatrix, hzero, exp_twoLevelZero hjk.ne, exp_pauliXTwo]

theorem evalBlockPulse_diagGen_eq_diagonal {n : ℕ} (d : Fin n → ℝ) (θ : ℝ) :
    evalBlockPulse d .diagGen θ =
      Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * θ * d k) := by
  have hdiag : -Complex.I • (θ : ℂ) • diagRealMatrix d =
      Matrix.diagonal fun k ↦ -Complex.I * (θ : ℂ) * d k := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [diagRealMatrix_def]; ring
    · simp [hab, diagRealMatrix_def]
  rw [evalBlockPulse_def, genMatrix, hdiag, Matrix.exp_diagonal]
  ext a b; by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]

private lemma twoLevelMatrix_rzTwoMat_eq_diagonal {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) :
    twoLevelMatrix j k (rzTwoMat φ) = Matrix.diagonal fun a ↦
      if a = j then Complex.exp (-Complex.I * φ)
      else if a = k then Complex.exp (Complex.I * φ) else 1 := by
  ext a b; by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;>
    by_cases hbk : b = k <;> by_cases hab : a = b <;> simp_all [twoLevelMatrix, rzTwoMat]

theorem exp_diagDiffMatrix_eq_twoLevelMatrix {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) :
    NormedSpace.exp (-Complex.I • (φ : ℂ) • diagDiffMatrix j k) =
      twoLevelMatrix j k (rzTwoMat φ) := by
  have hdiag : -Complex.I • (φ : ℂ) • diagDiffMatrix j k =
      Matrix.diagonal fun a ↦
        if a = j then -Complex.I * φ else if a = k then Complex.I * φ else 0 := by
    ext a b; simp only [Matrix.smul_apply, diagDiffMatrix_def, Matrix.sub_apply, single_one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; by_cases haj : a = j
      · subst haj; simp [hjk]
      · by_cases hak : a = k <;> simp [haj, hak, hjk.symm]
    · have h1 : ¬ (a = j ∧ b = j) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
      have h2 : ¬ (a = k ∧ b = k) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
      simp [hab, h1, h2]
  rw [hdiag, Matrix.exp_diagonal, twoLevelMatrix_rzTwoMat_eq_diagonal hjk]
  congr 1; ext a; by_cases haj : a = j
  · subst haj; simp [Complex.exp_eq_exp_ℂ]
  · by_cases hak : a = k
    · subst hak; simp [haj, Complex.exp_eq_exp_ℂ]
    · simp [haj, hak]

private lemma conj_diagonal_by_rxTwoMat_pi_div_two {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (f : Fin n → ℂ) :
    twoLevelMatrix u v (rxTwoMat (Real.pi / 2)) * Matrix.diagonal f *
      twoLevelMatrix u v (rxTwoMat (-Real.pi / 2)) = Matrix.diagonal (f ∘ Equiv.swap u v) := by
  have hrx1 : rxTwoMat (Real.pi / 2) =
      Matrix.of fun x y : Fin 2 ↦ if x = y then 0 else -Complex.I := by
    ext x y; simp only [rxTwoMat, Matrix.of_apply]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    fin_cases x <;> fin_cases y <;> simp
  have hrx2 : rxTwoMat (-Real.pi / 2) =
      Matrix.of fun x y : Fin 2 ↦ if x = y then 0 else Complex.I := by
    ext x y; simp only [rxTwoMat, Matrix.of_apply]
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    fin_cases x <;> fin_cases y <;> simp
  have hrow_u : ∀ c, twoLevelMatrix u v (rxTwoMat (Real.pi / 2)) u c =
      if c = v then -Complex.I else 0 := fun c ↦ by
    by_cases hcu : c = u <;> by_cases hcv : c = v <;>
      simp [twoLevelMatrix, hrx1, hcu, hcv, huv, huv.symm]
  have hrow_v : ∀ c, twoLevelMatrix u v (rxTwoMat (Real.pi / 2)) v c =
      if c = u then -Complex.I else 0 := fun c ↦ by
    by_cases hcu : c = u <;> by_cases hcv : c = v <;>
      simp [twoLevelMatrix, hrx1, hcu, hcv, huv.symm]
  have hcol_v : ∀ b, twoLevelMatrix u v (rxTwoMat (-Real.pi / 2)) v b =
      if b = u then Complex.I else 0 := fun b ↦ by
    by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      simp [twoLevelMatrix, hrx2, hbu, hbv, huv.symm]
  have hcol_u : ∀ b, twoLevelMatrix u v (rxTwoMat (-Real.pi / 2)) u b =
      if b = v then Complex.I else 0 := fun b ↦ by
    by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      simp [twoLevelMatrix, hrx2, hbu, hbv, huv, huv.symm]
  ext a b; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Function.comp_apply]
  by_cases hau : a = u
  · simp only [hau, hrow_u, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hcol_v, Equiv.swap_apply_left]
    by_cases hbu : b = u
    · simp only [hbu, ↓reduceIte]; linear_combination -f v * Complex.I_mul_I
    · simp [hbu, Ne.symm hbu]
  · by_cases hav : a = v
    · simp only [hav, hrow_v, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hcol_u, Equiv.swap_apply_right]
      by_cases hbv : b = v
      · simp only [hbv, ↓reduceIte]; linear_combination -f u * Complex.I_mul_I
      · simp [hbv, Ne.symm hbv]
    · have hrow_a : ∀ c, twoLevelMatrix u v (rxTwoMat (Real.pi / 2)) a c =
          if c = a then 1 else 0 := fun c ↦ by
        simp [twoLevelMatrix, hau, hav, eq_comm (a := c) (b := a)]
      simp only [hrow_a, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp [twoLevelMatrix, hau, hav, Equiv.swap_apply_of_ne_of_ne hau hav]
      · simp [twoLevelMatrix, hau, hav, hab]

/-- **Exact 4-pulse conjugation identity**: conjugating $\exp(i\theta D)$ by
$W_{rs} = \exp(-i\frac{\pi}{2} S_{rs})$ and multiplying by $\exp(-i\theta D)$ yields
$\exp(-i\theta(d_r - d_s)(E_{rr} - E_{ss}))$ ($r < s$). -/
theorem four_pulse_diagDiff_exp {n : ℕ} (d : Fin n → ℝ) {r s : Fin n} (hrs : r < s) (θ : ℝ) :
    evalPulseCircuit d [(.xyPair r s hrs, Real.pi / 2), (.diagGen, -θ),
      (.xyPair r s hrs, -Real.pi / 2), (.diagGen, θ)] =
      NormedSpace.exp (-Complex.I • ((θ * (d r - d s) : ℝ) : ℂ) • diagDiffMatrix r s) := by
  simp only [evalPulseCircuit_cons, evalPulseCircuit_nil, mul_one,
    evalBlockPulse_xyPair_eq_twoLevelMatrix, evalBlockPulse_diagGen_eq_diagonal]
  rw [← mul_assoc, ← mul_assoc, conj_diagonal_by_rxTwoMat_pi_div_two hrs.ne,
    Matrix.diagonal_mul_diagonal, exp_diagDiffMatrix_eq_twoLevelMatrix hrs.ne,
    twoLevelMatrix_rzTwoMat_eq_diagonal hrs.ne]
  congr 1; ext a; simp only [Function.comp_apply, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_sub, ← Complex.exp_add]
  by_cases har : a = r
  · subst har; simp only [↓reduceIte, Equiv.swap_apply_left]; congr 1; ring
  · by_cases has : a = s
    · subst has; simp only [har, ↓reduceIte, Equiv.swap_apply_right]; congr 1; ring
    · simp only [har, has, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne har has]
      rw [show -Complex.I * -(θ : ℂ) * (d a : ℂ) + -Complex.I * (θ : ℂ) * (d a : ℂ) = 0 by ring,
        Complex.exp_zero]

private lemma exists_xySwap_pulse {n : ℕ} (d : Fin n → ℝ) {u v : Fin n} (huv : u ≠ v) (θ : ℝ) :
    ∃ p : BlockGenerator n × ℝ, evalBlockPulse d p.1 p.2 = twoLevelMatrix u v (rxTwoMat θ) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨(.xyPair u v hlt, θ), evalBlockPulse_xyPair_eq_twoLevelMatrix d hlt θ⟩
  · refine ⟨(.xyPair v u hgt, θ), ?_⟩
    rw [evalBlockPulse_xyPair_eq_twoLevelMatrix d hgt θ]
    ext a b; by_cases hau : a = u <;> by_cases hav : a = v <;> by_cases hbu : b = u <;>
      by_cases hbv : b = v <;> simp_all [twoLevelMatrix, rxTwoMat]

private lemma exists_pulse_rzTwoMat {n : ℕ} {d : Fin n → ℝ} (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c)
    {j k : Fin n} (hjk : j ≠ k) (φ : ℝ) :
    ∃ pulses, evalPulseCircuit d pulses = twoLevelMatrix j k (rzTwoMat φ) := by
  obtain ⟨r₀, s₀, hrs₀, hdrs₀⟩ := exists_ne_of_not_const hd
  obtain ⟨r, s, hrs, hdrs⟩ : ∃ r s : Fin n, r < s ∧ d r ≠ d s := by
    rcases lt_or_gt_of_ne hrs₀ with hlt | hgt
    · exact ⟨r₀, s₀, hlt, hdrs₀⟩
    · exact ⟨s₀, r₀, hgt, hdrs₀.symm⟩
  have hconj : ∀ {a b u v : Fin n}, a ≠ b → u ≠ v →
      (∀ ψ : ℝ, ∃ ps, evalPulseCircuit d ps = twoLevelMatrix a b (rzTwoMat ψ)) →
      ∀ ψ : ℝ, ∃ ps,
        evalPulseCircuit d ps = twoLevelMatrix (Equiv.swap u v a) (Equiv.swap u v b) (rzTwoMat ψ) :=
    fun {a b u v} hab huv hex ψ ↦ by
      obtain ⟨ps, hps⟩ := hex ψ
      obtain ⟨p₁, hp₁⟩ := exists_xySwap_pulse d huv (Real.pi / 2)
      obtain ⟨p₂, hp₂⟩ := exists_xySwap_pulse d huv (-Real.pi / 2)
      refine ⟨[p₁] ++ ps ++ [p₂], ?_⟩
      rw [evalPulseCircuit_append, evalPulseCircuit_append, evalPulseCircuit_cons,
        evalPulseCircuit_cons, evalPulseCircuit_nil, mul_one, mul_one, hp₁, hps, hp₂,
        twoLevelMatrix_rzTwoMat_eq_diagonal hab, conj_diagonal_by_rxTwoMat_pi_div_two huv,
        twoLevelMatrix_rzTwoMat_eq_diagonal ((Equiv.swap u v).injective.ne hab)]
      congr 1; ext x; simp only [Function.comp_apply]
      have hswap : ∀ z w : Fin n, Equiv.swap u v z = w ↔ z = Equiv.swap u v w := fun z w ↦
        ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
      simp only [hswap]
  have hbase : ∀ ψ : ℝ, ∃ ps, evalPulseCircuit d ps = twoLevelMatrix r s (rzTwoMat ψ) := fun ψ ↦
    ⟨[(.xyPair r s hrs, Real.pi / 2), (.diagGen, -(ψ / (d r - d s))),
      (.xyPair r s hrs, -Real.pi / 2), (.diagGen, ψ / (d r - d s))],
     by rw [four_pulse_diagDiff_exp d hrs, div_mul_cancel₀ ψ (sub_ne_zero.mpr hdrs),
          exp_diagDiffMatrix_eq_twoLevelMatrix hrs.ne]⟩
  obtain ⟨s₁, hs₁j, hstep1⟩ : ∃ s₁ : Fin n, j ≠ s₁ ∧
      ∀ ψ : ℝ, ∃ ps, evalPulseCircuit d ps = twoLevelMatrix j s₁ (rzTwoMat ψ) := by
    rcases eq_or_ne r j with rfl | hrj
    · exact ⟨s, hrs.ne, hbase⟩
    · exact ⟨Equiv.swap r j s, by simpa using (Equiv.swap r j).injective.ne hrs.ne,
        by simpa using hconj hrs.ne hrj hbase⟩
  rcases eq_or_ne s₁ k with rfl | hs₁k
  · exact hstep1 φ
  · simpa [Equiv.swap_apply_of_ne_of_ne hs₁j hjk] using hconj hs₁j hs₁k hstep1 φ

private lemma rxTwoMat_mem_specialUnitaryGroup (θ : ℝ) :
    rxTwoMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have heq := evalBlockPulse_xyPair_eq_twoLevelMatrix (fun _ : Fin 2 ↦ (0 : ℝ))
    (by decide : (0 : Fin 2) < 1) θ
  have hsu : evalPulseCircuit (fun _ : Fin 2 ↦ (0 : ℝ)) [(.xyPair 0 1 (by decide), θ)] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    evalPulseCircuit_mem_specialUnitaryGroup_of_sum_eq_zero (by simp) _
  have hid : twoLevelMatrix (0 : Fin 2) 1 (rxTwoMat θ) = rxTwoMat θ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [twoLevelMatrix]
  simpa [evalPulseCircuit_cons, evalPulseCircuit_nil, heq, hid] using hsu

private lemma rzTwoMat_mem_specialUnitaryGroup (φ : ℝ) :
    rzTwoMat φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hexp := exp_diagDiffMatrix_eq_twoLevelMatrix (by decide : (0 : Fin 2) ≠ 1) φ
  have hid : twoLevelMatrix (0 : Fin 2) 1 (rzTwoMat φ) = rzTwoMat φ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [twoLevelMatrix]
  rw [hid] at hexp; rw [← hexp, mem_su_iff]
  set A := -Complex.I • (φ : ℂ) • diagDiffMatrix (0 : Fin 2) 1
  have hskew : Aᴴ = -A := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [A, diagDiffMatrix_def, Matrix.conjTranspose_apply]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      hskew, ← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  · rw [Matrix.det_exp, Matrix.trace_smul, Matrix.trace_smul]
    have htr : (diagDiffMatrix (0 : Fin 2) 1).trace = 0 := by
      rw [Matrix.trace, Fin.sum_univ_two]; simp [diagDiffMatrix_def]
    simp [htr]

private lemma eq_of_mem_specialUnitaryTwo {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (h00 : U 0 0 = V 0 0) (h10 : U 1 0 = V 1 0) : U = V := by
  have hW_su : Uᴴ * V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (conjTranspose_mem_su hU) hV
  set W := Uᴴ * V
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hUU' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
  have hW00 : W 0 0 = 1 := by
    simpa [W, Matrix.mul_apply, Fin.sum_univ_two, ← h00, ← h10] using congrFun (congrFun hUU 0) 0
  have hW10 : W 1 0 = 0 := by
    simpa [W, Matrix.mul_apply, Fin.sum_univ_two, ← h00, ← h10] using congrFun (congrFun hUU 1) 0
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_su.1
  have hW01 : W 0 1 = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hWW 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hW00,
      RCLike.star_def, Complex.mul_conj, map_one, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Matrix.one_apply_eq] at h
    exact Complex.normSq_eq_zero.mp (by linarith)
  have hW11 : W 1 1 = 1 := by
    have hd : W.det = 1 := (mem_su_iff.mp hW_su).2
    rw [Matrix.det_fin_two, hW00, hW01, one_mul, zero_mul, sub_zero] at hd; exact hd
  have hW1 : W = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [hW00, hW01, hW10, hW11]
  calc U = U * 1 := (mul_one U).symm
    _ = U * (Uᴴ * V) := by rw [← hW1]
    _ = (U * Uᴴ) * V := (mul_assoc _ _ _).symm
    _ = V := by rw [hUU', one_mul]

/-- **Euler $Z$-$X$-$Z$ decomposition of $\mathrm{SU}(2)$**: every $U \in \mathrm{SU}(2)$ factors as
`rzTwoMat α * rxTwoMat β * rzTwoMat γ`. -/
theorem exists_euler_zxz_specialUnitaryTwo {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β γ : ℝ, rzTwoMat α * rxTwoMat β * rzTwoMat γ = U := by
  set a := U 0 0; set b := U 1 0
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hUU 0) 0)
    simpa [a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using h
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖, norm_nonneg a]
  set β : ℝ := Real.arccos ‖a‖
  set α : ℝ := (-a.arg + b.arg + Real.pi / 2) / 2
  set γ : ℝ := (-a.arg - b.arg - Real.pi / 2) / 2
  have hcos : Complex.cos (β : ℂ) = ‖a‖ := by
    rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin : Complex.sin (β : ℂ) = ‖b‖ := by
    rw [← Complex.ofReal_sin, Real.sin_arccos, show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg b)]
  refine ⟨α, β, γ, eq_of_mem_specialUnitaryTwo
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (rzTwoMat_mem_specialUnitaryGroup α)
      (rxTwoMat_mem_specialUnitaryGroup β)) (rzTwoMat_mem_specialUnitaryGroup γ)) hU ?_ ?_⟩
  · simp only [rzTwoMat, rxTwoMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
      mul_zero, zero_mul, add_zero, hcos]
    rw [show Complex.exp (-Complex.I * α) * ‖a‖ * Complex.exp (-Complex.I * γ) =
        ‖a‖ * Complex.exp (-Complex.I * α + -Complex.I * γ) by rw [Complex.exp_add]; ring,
      show -Complex.I * (α : ℂ) + -Complex.I * (γ : ℂ) = (a.arg : ℂ) * Complex.I by
        simp [α, γ]; ring]
    exact Complex.norm_mul_exp_arg_mul_I a
  · simp only [rzTwoMat, rxTwoMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, mul_zero, zero_mul,
      zero_add, add_zero, hsin]
    have hexp_pi : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    have hsum_arg : Complex.I * (α : ℂ) + -Complex.I * (γ : ℂ) =
        (b.arg : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by simp [α, γ]; ring
    calc Complex.exp (Complex.I * α) * (-Complex.I * ‖b‖) * Complex.exp (-Complex.I * γ)
        = (-Complex.I * ‖b‖) * Complex.exp (Complex.I * α + -Complex.I * γ) := by
          rw [Complex.exp_add]; ring
      _ = (-Complex.I * ‖b‖) * (Complex.exp (b.arg * Complex.I) * Complex.I) := by
          rw [hsum_arg, Complex.exp_add, hexp_pi]
      _ = ‖b‖ * Complex.exp (b.arg * Complex.I) := by
          linear_combination -‖b‖ * Complex.exp (b.arg * Complex.I) * Complex.I_mul_I
      _ = b := Complex.norm_mul_exp_arg_mul_I b

/-- Every embedded two-level $\mathrm{SU}(2)$ gate on $(j, k)$ ($j < k$) is realized by an explicit
finite pulse sequence for any non-scalar $d$. -/
theorem exists_pulse_twoLevel_specialUnitaryTwo {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) {j k : Fin n} (hjk : j < k)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ pulses, evalPulseCircuit d pulses = twoLevelMatrix j k U := by
  obtain ⟨α, β, γ, rfl⟩ := exists_euler_zxz_specialUnitaryTwo hU
  obtain ⟨ps₁, hps₁⟩ := exists_pulse_rzTwoMat hd hjk.ne α
  obtain ⟨ps₃, hps₃⟩ := exists_pulse_rzTwoMat hd hjk.ne γ
  refine ⟨ps₁ ++ [(.xyPair j k hjk, β)] ++ ps₃, ?_⟩
  rw [evalPulseCircuit_append, evalPulseCircuit_append, evalPulseCircuit_cons, evalPulseCircuit_nil,
    mul_one, hps₁, evalBlockPulse_xyPair_eq_twoLevelMatrix d hjk β, hps₃,
    ← twoLevelMatrix_mul hjk.ne, ← twoLevelMatrix_mul hjk.ne]

private structure TwoLevelSU2Gate (n : ℕ) where
  j : Fin n
  k : Fin n
  hjk : j < k
  U : Matrix (Fin 2) (Fin 2) ℂ
  hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ

private def evalTwoLevelCircuit {n : ℕ} (gates : List (TwoLevelSU2Gate n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (gates.map fun g ↦ twoLevelMatrix g.j g.k g.U).prod

private lemma twoLevelMatrix_mem_specialUnitaryGroup {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    twoLevelMatrix j k U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
  have hunit : twoLevelMatrix j k U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      twoLevelMatrix_conjTranspose hjk, ← twoLevelMatrix_mul hjk, hUU, twoLevelMatrix_one hjk]
  obtain ⟨α, β, γ, rfl⟩ := exists_euler_zxz_specialUnitaryTwo hU
  rw [mem_su_iff]; refine ⟨hunit, ?_⟩
  rw [twoLevelMatrix_mul hjk, twoLevelMatrix_mul hjk, Matrix.det_mul, Matrix.det_mul]
  have hdetZ : ∀ φ : ℝ, (twoLevelMatrix j k (rzTwoMat φ)).det = 1 := fun φ ↦ by
    rw [← exp_diagDiffMatrix_eq_twoLevelMatrix hjk, Matrix.det_exp, Matrix.trace_smul,
      Matrix.trace_smul, diagDiffMatrix_def, Matrix.trace_sub, Matrix.trace_single_eq_same,
      Matrix.trace_single_eq_same, sub_self, smul_zero, smul_zero, NormedSpace.exp_zero]
  have hdetX : (twoLevelMatrix j k (rxTwoMat β)).det = 1 := by
    let d0 : Fin n → ℝ := fun _ ↦ 0
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [← evalBlockPulse_xyPair_eq_twoLevelMatrix d0 hlt β, evalBlockPulse_def, Matrix.det_exp,
        Matrix.trace_smul, Matrix.trace_smul, genMatrix, trace_xySymMatrix hlt.ne, smul_zero,
        smul_zero, NormedSpace.exp_zero]
    · have hsym : twoLevelMatrix j k (rxTwoMat β) = twoLevelMatrix k j (rxTwoMat β) := by
        ext a b; by_cases haj : a = j <;> by_cases hak : a = k <;> by_cases hbj : b = j <;>
          by_cases hbk : b = k <;> simp_all [twoLevelMatrix, rxTwoMat]
      rw [hsym, ← evalBlockPulse_xyPair_eq_twoLevelMatrix d0 hgt β, evalBlockPulse_def,
        Matrix.det_exp, Matrix.trace_smul, Matrix.trace_smul, genMatrix, trace_xySymMatrix hgt.ne,
        smul_zero, smul_zero, NormedSpace.exp_zero]
  rw [hdetZ α, hdetX, hdetZ γ, mul_one, mul_one]

private lemma givens_elim_step {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (t : Fin (m + 1)) (ht : (0 : Fin (m + 1)) < t) :
    ∃ G : Matrix (Fin 2) (Fin 2) ℂ, G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (twoLevelMatrix 0 t G * W) t 0 = 0 ∧
      ∀ i : Fin (m + 1), i ≠ 0 → i ≠ t → (twoLevelMatrix 0 t G * W) i 0 = W i 0 := by
  have hpres : ∀ G : Matrix (Fin 2) (Fin 2) ℂ, ∀ i : Fin (m + 1), i ≠ 0 → i ≠ t →
      (twoLevelMatrix 0 t G * W) i 0 = W i 0 := fun G i hi0 hit ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [twoLevelMatrix, hi0, hit]
    · intro c _ hci; simp [twoLevelMatrix, hi0, hit, hci.symm]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  set a := W 0 0; set b := W t 0
  by_cases hb0 : b = 0
  · exact ⟨1, Submonoid.one_mem _, by rw [twoLevelMatrix_one ht.ne, Matrix.one_mul]; exact hb0,
      hpres 1⟩
  · set r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : (r : ℂ) * r = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      exact_mod_cast Real.mul_self_sqrt (by positivity)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun x y ↦
      if x = 0 then (if y = 0 then star a / r else star b / r)
      else (if y = 0 then -b / r else a / r)
    have hG_su : G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      have haa : a * (starRingEnd ℂ) a = (‖a‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      have hbb : b * (starRingEnd ℂ) b = (‖b‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      rw [mem_su_iff]; refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext x y; fin_cases x <;> fin_cases y
        all_goals simp only [G, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte, Fin.zero_eta,
          Fin.mk_one, Fin.isValue, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
          Complex.star_def, map_div₀, RingHom.map_neg, Complex.conj_conj, Complex.conj_ofReal]
        · rw [div_mul_div_comm, div_mul_div_comm, ← add_div, mul_comm _ a, mul_comm _ b, haa, hbb,
            ← hr_sq, div_self (mul_ne_zero hrC hrC)]
        · field_simp; ring
        · field_simp; ring
        · rw [div_mul_div_comm, div_mul_div_comm, ← add_div, neg_mul_neg, haa, hbb, add_comm,
            ← hr_sq, div_self (mul_ne_zero hrC hrC)]
      · rw [Matrix.det_fin_two]
        simp only [G, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.succ_succ_ne_one, RCLike.star_def]
        rw [div_mul_div_comm, neg_div, mul_neg, sub_neg_eq_add, div_mul_div_comm, ← add_div,
          mul_comm _ a, haa, mul_comm _ b, hbb, ← hr_sq, div_self (mul_ne_zero hrC hrC)]
    refine ⟨G, hG_su, ?_, hpres G⟩
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht.ne.symm, Finset.mem_univ t⟩)]
    have hrest : ∑ c ∈ (Finset.univ.erase 0).erase t, twoLevelMatrix 0 t G t c * W c 0 = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        rcases Finset.mem_erase.mp hc with ⟨hct, hc0⟩
        simp [twoLevelMatrix, ht.ne.symm, (Finset.mem_erase.mp hc0).1, hct]
    rw [hrest, add_zero]
    simp only [twoLevelMatrix, ht.ne.symm, ↓reduceIte, Matrix.of_apply, G, Fin.isValue,
      Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, a, b]
    field_simp; ring

private lemma exists_twoLevelSU2_decomp :
    ∀ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ), V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
      ∃ gates : List (TwoLevelSU2Gate n), evalTwoLevelCircuit gates = V
  | 0, V, _ => ⟨[], by ext i; exact Fin.elim0 i⟩
  | 1, V, hV => ⟨[], by
      ext i j; fin_cases i; fin_cases j
      simpa [evalTwoLevelCircuit, Matrix.det_fin_one] using (mem_su_iff.mp hV).2.symm⟩
  | m + 2, V, hV => by
      let N := m + 1
      have hcol : ∀ k : ℕ, k ≤ N →
          ∃ (invGates : List (TwoLevelSU2Gate (N + 1)))
            (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
            W ∈ Matrix.specialUnitaryGroup (Fin (N + 1)) ℂ ∧
            evalTwoLevelCircuit invGates * W = V ∧
            ∀ i : Fin (N + 1), 1 ≤ i.val → i.val ≤ k → W i 0 = 0 := by
        intro k hk; induction k with
        | zero => exact ⟨[], V, hV, by simp [evalTwoLevelCircuit], fun i h1 h0 ↦ by omega⟩
        | succ k ih =>
          obtain ⟨gs, W, hW, hfac, hzero⟩ := ih (by omega)
          let t : Fin (N + 1) := ⟨k + 1, by omega⟩
          have ht : (0 : Fin (N + 1)) < t := Nat.succ_pos k
          obtain ⟨G, hG, hWt, hpres⟩ := givens_elim_step W t ht
          let gInv : TwoLevelSU2Gate (N + 1) := ⟨0, t, ht, Gᴴ, conjTranspose_mem_su hG⟩
          have hGG : twoLevelMatrix 0 t Gᴴ * twoLevelMatrix 0 t G = 1 := by
            have hG1 : Gᴴ * G = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hG.1
            rw [← twoLevelMatrix_mul ht.ne, hG1, twoLevelMatrix_one ht.ne]
          refine ⟨gs ++ [gInv], twoLevelMatrix 0 t G * W,
            Submonoid.mul_mem _ (twoLevelMatrix_mem_specialUnitaryGroup ht.ne hG) hW, ?_, ?_⟩
          · rw [evalTwoLevelCircuit, List.map_append, List.prod_append]
            change evalTwoLevelCircuit gs * (twoLevelMatrix 0 t Gᴴ * 1) *
              (twoLevelMatrix 0 t G * W) = V
            rw [mul_one, mul_assoc, ← mul_assoc (twoLevelMatrix 0 t Gᴴ), hGG, one_mul, hfac]
          · intro i h1 hik
            rcases eq_or_lt_of_le hik with heq | hlt
            · rwa [show i = t from Fin.ext heq]
            · have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp at h1
              have hit : i ≠ t := fun ht' ↦ by
                have := congrArg Fin.val ht'; dsimp [t] at this; omega
              rw [hpres i hi0 hit]; exact hzero i h1 (Nat.lt_succ_iff.mp hlt)
      obtain ⟨gs, W, hW, hfac, hW_col⟩ := hcol N le_rfl
      have hWi0 : ∀ i : Fin (N + 1), i ≠ 0 → W i 0 = 0 := fun i hi ↦
        hW_col i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)) (Nat.le_of_lt_succ i.isLt)
      have hnorm_W00 : ‖W 0 0‖ = 1 := by
        have hWW : Wᴴ * W = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW.1
        have h := congrFun (congrFun hWW 0) 0
        rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h
        · have hre := congrArg Complex.re h
          simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq] at hre
          exact (sq_eq_one_iff.mp hre).resolve_right (by linarith [norm_nonneg (W 0 0)])
        · intro i _ hi0; simp [Matrix.conjTranspose_apply, hWi0 i hi0]
        · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
      set α : ℝ := (W 0 0).arg
      have hW00_eq : W 0 0 = Complex.exp (Complex.I * α) := by
        have hp := Complex.norm_mul_exp_arg_mul_I (W 0 0)
        rw [hnorm_W00, Complex.ofReal_one, one_mul, mul_comm] at hp; exact hp.symm
      have h01 : (0 : Fin (N + 1)) < 1 := by rw [Fin.lt_def]; simp [N]
      let W₁ := twoLevelMatrix 0 1 (rzTwoMat α) * W
      have hW₁_su : W₁ ∈ Matrix.specialUnitaryGroup (Fin (N + 1)) ℂ :=
        Submonoid.mul_mem _
          (twoLevelMatrix_mem_specialUnitaryGroup h01.ne (rzTwoMat_mem_specialUnitaryGroup α)) hW
      have hW₁_col : ∀ i : Fin (N + 1), i ≠ 0 → W₁ i 0 = 0 := fun i hi0 ↦ by
        dsimp only [W₁]; rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [hWi0 i hi0]
        · intro c _ hci
          by_cases hi1 : i = 1
          · subst hi1; by_cases hc0 : c = 0
            · subst hc0; simp [twoLevelMatrix, rzTwoMat, h01.ne.symm]
            · simp [hWi0 c hc0]
          · simp [twoLevelMatrix, hi0, hi1, hci.symm]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      have hW₁_00 : W₁ 0 0 = 1 := by
        dsimp only [W₁]; rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · simp only [twoLevelMatrix, rzTwoMat, Matrix.of_apply, ↓reduceIte, hW00_eq,
            ← Complex.exp_add]
          rw [show -Complex.I * (α : ℂ) + Complex.I * α = 0 by ring, Complex.exp_zero]
        · intro c _ hc0; simp [hWi0 c hc0]
        · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
      have hW₁_row : ∀ j : Fin (N + 1), j ≠ 0 → W₁ 0 j = 0 := fun j hj0 ↦ by
        have hWW₁ : W₁ * W₁ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW₁_su.1
        have h := congrArg Complex.re (congrFun (congrFun hWW₁ 0) 0)
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)] at h
        simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, hW₁_00, map_one,
          mul_one, Matrix.one_apply_eq, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h
        have hnonneg : 0 ≤ (∑ c ∈ (Finset.univ.erase 0).erase j,
            (Complex.normSq (W₁ 0 c) : ℂ)).re := by
          rw [Complex.re_sum]; exact Finset.sum_nonneg fun c _ ↦ by simp [Complex.normSq_nonneg]
        exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))
      let S : Matrix (Fin N) (Fin N) ℂ := W₁.submatrix Fin.succ Fin.succ
      have hS_su : S ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
        rw [mem_su_iff]; refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
        · ext a b
          have hWW₁ : W₁ * W₁ᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW₁_su.1
          have h := congrFun (congrFun hWW₁ a.succ) b.succ
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hW₁_col a.succ (Fin.succ_ne_zero a), zero_mul,
            zero_add] at h
          simpa [S, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply, Fin.succ_inj] using h
        · have hd : W₁.det = 1 := (mem_su_iff.mp hW₁_su).2
          rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
            hW₁_00, one_mul, Fin.succAbove_zero] at hd
          have hrest : ∑ i : Fin N, (-1 : ℂ) ^ (i.succ : ℕ) * W₁ i.succ 0 *
              (W₁.submatrix i.succ.succAbove Fin.succ).det = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [hW₁_col i.succ (Fin.succ_ne_zero i)]
          rw [hrest, add_zero] at hd; exact hd
      obtain ⟨subGates, hsub⟩ := exists_twoLevelSU2_decomp N S hS_su
      let liftGate : TwoLevelSU2Gate N → TwoLevelSU2Gate (N + 1) := fun g ↦
        ⟨g.j.succ, g.k.succ, Fin.succ_lt_succ_iff.mpr g.hjk, g.U, g.hU⟩
      let liftMat : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := fun M ↦
        Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ M i j)))
      have h0s : ∀ x : Fin N, (0 : Fin (N + 1)) ≠ x.succ := fun x h ↦ Fin.succ_ne_zero x h.symm
      have hlift_one : liftMat 1 = 1 := by
        ext a b; refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
          simp [liftMat, Matrix.one_apply, Fin.succ_ne_zero, h0s, Fin.succ_inj]
      have hlift_mul : ∀ A B, liftMat (A * B) = liftMat A * liftMat B := fun A B ↦ by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
          simp [liftMat, Matrix.mul_apply]
      have hlift_gate : ∀ g : TwoLevelSU2Gate N,
          twoLevelMatrix g.j.succ g.k.succ g.U = liftMat (twoLevelMatrix g.j g.k g.U) := fun g ↦ by
        ext a b; refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;>
          simp [liftMat, twoLevelMatrix, Fin.succ_inj, Fin.succ_ne_zero, h0s]
      have hlift_prod : ∀ L : List (TwoLevelSU2Gate N),
          evalTwoLevelCircuit (L.map liftGate) = liftMat (evalTwoLevelCircuit L) := fun L ↦ by
        induction L with
        | nil => simp [evalTwoLevelCircuit, hlift_one]
        | cons g rest ih =>
          simp only [List.map_cons, evalTwoLevelCircuit, List.prod_cons] at ih ⊢
          rw [ih, hlift_gate g, ← hlift_mul]
      have hlift_eq : evalTwoLevelCircuit (subGates.map liftGate) = W₁ := by
        rw [hlift_prod subGates, hsub]; ext a b
        refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
        · simp [liftMat, hW₁_00]
        · simp [liftMat, hW₁_row j.succ (Fin.succ_ne_zero j)]
        · simp [liftMat, hW₁_col i.succ (Fin.succ_ne_zero i)]
        · simp [liftMat, S]
      let gPhaseInv : TwoLevelSU2Gate (N + 1) :=
        ⟨0, 1, h01, rzTwoMat (-α), rzTwoMat_mem_specialUnitaryGroup (-α)⟩
      have hphase_cancel : twoLevelMatrix 0 1 (rzTwoMat (-α)) * W₁ = W := by
        dsimp only [W₁]; rw [← mul_assoc, ← twoLevelMatrix_mul h01.ne]
        have hrz_inv : rzTwoMat (-α) * rzTwoMat α = 1 := by
          ext x y; fin_cases x <;> fin_cases y <;>
            simp [rzTwoMat, Matrix.mul_apply, ← Complex.exp_add]
        rw [hrz_inv, twoLevelMatrix_one h01.ne, one_mul]
      refine ⟨gs ++ [gPhaseInv] ++ subGates.map liftGate, ?_⟩
      simp only [evalTwoLevelCircuit, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hlift_eq hfac ⊢
      rw [mul_assoc, hlift_eq, hphase_cancel, hfac]

/-- **Constructive exact $\mathrm{SU}(n)$ synthesis**: for any non-scalar $d : \mathrm{Fin}\,n \to
\mathbb{R}$ and $V \in \mathrm{SU}(n)$, there exists a finite pulse sequence with
`evalPulseCircuit d pulses = V`. -/
theorem exists_exact_pulse_specialUnitary {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ∃ pulses : List (BlockGenerator n × ℝ), evalPulseCircuit d pulses = V := by
  obtain ⟨gates, rfl⟩ := exists_twoLevelSU2_decomp n V hV; clear hV
  induction gates with
  | nil => exact ⟨[], rfl⟩
  | cons g rest ih =>
    obtain ⟨ps₁, hps₁⟩ := exists_pulse_twoLevel_specialUnitaryTwo hd g.hjk g.hU
    obtain ⟨ps₂, hps₂⟩ := ih
    exact ⟨ps₁ ++ ps₂, by rw [evalPulseCircuit_append, hps₁, hps₂]; rfl⟩

/-- Trivial exact $\mathrm{SU}(n)$ synthesis when $n \le 1$. -/
theorem exists_exact_pulse_specialUnitary_of_le_one {n : ℕ} (hn : n ≤ 1) (d : Fin n → ℝ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ∃ pulses : List (BlockGenerator n × ℝ), evalPulseCircuit d pulses = V := by
  obtain ⟨gates, rfl⟩ := exists_twoLevelSU2_decomp n V hV
  cases gates with
  | nil => exact ⟨[], rfl⟩
  | cons g _ => exfalso; have := g.j.isLt; have := g.k.isLt; have := g.hjk; omega

/-- **Approximate $\mathrm{SU}(n)$ universality**: for any non-scalar $d$, $V \in \mathrm{SU}(n)$,
and $\varepsilon > 0$, there exists a finite pulse sequence with
$\|V - \mathrm{evalPulseCircuit}\,d\,\mathrm{pulses}\| \le \varepsilon$. -/
theorem exists_approx_pulse_specialUnitary {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ ∃ c : ℝ, d = fun _ ↦ c) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ pulses : List (BlockGenerator n × ℝ), ‖V - evalPulseCircuit d pulses‖ ≤ ε := by
  obtain ⟨pulses, hp⟩ := exists_exact_pulse_specialUnitary hd hV
  exact ⟨pulses, by rw [hp, sub_self, norm_zero]; exact hε.le⟩

/-- Qubit-space elementary pulse operator generated by `xyPairOp i j` or `diagBasisOp f`. -/
noncomputable def evalQubitBlockPulse {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    BlockGenerator n → ℝ → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | .xyPair i j _, θ => qubitHamiltonianExp θ (xyPairOp i j)
  | .diagGen, θ => qubitHamiltonianExp θ (diagBasisOp f)

lemma evalQubitBlockPulse_xyPair {n : ℕ} (f : (Fin n → Bool) → ℝ) {i j : Fin n}
    (hij : i < j) (θ : ℝ) :
    evalQubitBlockPulse f (.xyPair i j hij) θ = qubitHamiltonianExp θ (xyPairOp i j) := rfl

lemma evalQubitBlockPulse_diagGen {n : ℕ} (f : (Fin n → Bool) → ℝ) (θ : ℝ) :
    evalQubitBlockPulse f .diagGen θ = qubitHamiltonianExp θ (diagBasisOp f) := rfl

/-- Qubit-space pulse circuit composition on `QubitSpace n`. -/
noncomputable def evalQubitPulseCircuit {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    List (BlockGenerator n × ℝ) → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | [] => LinearMap.id
  | p :: ps => evalQubitBlockPulse f p.1 p.2 ∘ₗ evalQubitPulseCircuit f ps

private lemma qubitExp_xyPairOp_intertwine {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (φ : EuclideanSpace ℂ (Fin n)) :
    qubitHamiltonianExp θ (xyPairOp i j) (quditEncodingIsometry n φ) = quditEncodingIsometry n
      (Matrix.toEuclideanLin
        (NormedSpace.exp (-Complex.I • (θ : ℂ) • ((2 : ℂ) • xySymMatrix i j))) φ) :=
  qubitHamiltonianExp_intertwine (A := (2 : ℂ) • xySymMatrix i j)
    (fun v ↦ by rw [xyPairOp_quditEncodingIsometry hij v, ← LinearMap.smul_apply, ← map_smul]) θ φ

private lemma qubitExp_diagBasisOp_intertwine {n : ℕ} (f : (Fin n → Bool) → ℝ) (θ : ℝ)
    (φ : EuclideanSpace ℂ (Fin n)) :
    qubitHamiltonianExp θ (diagBasisOp f) (quditEncodingIsometry n φ) = quditEncodingIsometry n
      (Matrix.toEuclideanLin (NormedSpace.exp
        (-Complex.I • (θ : ℂ) • diagRealMatrix fun k ↦ f (oneHotBitstring k))) φ) :=
  qubitHamiltonianExp_intertwine (A := diagRealMatrix fun k ↦ f (oneHotBitstring k))
    (diagBasisOp_quditEncodingIsometry f) θ φ

private noncomputable def scaleQubitPulses {n : ℕ} :
    List (BlockGenerator n × ℝ) → List (BlockGenerator n × ℝ) :=
  List.map fun p ↦ match p.1 with
    | .xyPair i j hij => (.xyPair i j hij, p.2 / 2)
    | .diagGen => (.diagGen, p.2)

private lemma evalQubitPulseCircuit_scaleQubitPulses {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (pulses : List (BlockGenerator n × ℝ)) (φ : EuclideanSpace ℂ (Fin n)) :
    evalQubitPulseCircuit f (scaleQubitPulses pulses) (quditEncodingIsometry n φ) =
      quditEncodingIsometry n
        (Matrix.toEuclideanLin (evalPulseCircuit (fun k ↦ f (oneHotBitstring k)) pulses) φ) := by
  induction pulses with
  | nil => simp [scaleQubitPulses, evalQubitPulseCircuit, Matrix.toLpLin_one]
  | cons p ps ih =>
    rw [scaleQubitPulses, List.map_cons, evalQubitPulseCircuit, LinearMap.comp_apply]
    change evalQubitBlockPulse f _ _
      (evalQubitPulseCircuit f (scaleQubitPulses ps) (quditEncodingIsometry n φ)) = _
    rw [ih, evalPulseCircuit_cons, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    cases hp : p.1 with
    | xyPair i j hij =>
      dsimp only [evalQubitBlockPulse, evalBlockPulse, genMatrix]
      rw [qubitExp_xyPairOp_intertwine hij.ne (p.2 / 2)]
      have harg : -Complex.I • ((p.2 / 2 : ℝ) : ℂ) • ((2 : ℂ) • xySymMatrix i j) =
          -Complex.I • (p.2 : ℂ) • xySymMatrix i j := by
        ext a b; simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat]; ring
      rw [harg]
    | diagGen =>
      dsimp only [evalQubitBlockPulse, evalBlockPulse, genMatrix]
      exact qubitExp_diagBasisOp_intertwine f p.2 _

/-- Every qubit-space pulse circuit preserves `oneHotSubspace n`. -/
theorem evalQubitPulseCircuit_mem_oneHotSubspace {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (pulses : List (BlockGenerator n × ℝ)) {ψ : QubitSpace n} (hψ : ψ ∈ oneHotSubspace n) :
    evalQubitPulseCircuit f pulses ψ ∈ oneHotSubspace n := by
  have haux : ∀ L : List (BlockGenerator n × ℝ),
      evalQubitPulseCircuit f L ψ ∈ oneHotSubspace n := by
    intro L; induction L with
    | nil => exact hψ
    | cons p ps ih =>
      rw [evalQubitPulseCircuit, LinearMap.comp_apply, ← quditEncodingIsometry_adjoint_cancel ih]
      cases p.1 with
      | xyPair i j hij =>
        rw [evalQubitBlockPulse, qubitExp_xyPairOp_intertwine hij.ne, ← range_quditEncodingIsometry]
        exact ⟨_, rfl⟩
      | diagGen =>
        rw [evalQubitBlockPulse, qubitExp_diagBasisOp_intertwine f, ← range_quditEncodingIsometry]
        exact ⟨_, rfl⟩
  exact haux pulses

/-- **Qubit-space lift (exact $\mathrm{SU}(n)$ synthesis on $\mathcal{H}_1$)**: for any diagonal
Hamiltonian `diagBasisOp f` whose restriction to `oneHotSubspace n` is non-scalar and any
$V \in \mathrm{SU}(n)$, there exists a finite qubit pulse sequence acting on `oneHotSubspace n` as
`quditEncodingIsometry n ∘ V ∘ (quditEncodingIsometry n)†`. -/
theorem exists_exact_qubitPulse_specialUnitary_oneHotSubspace {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ¬ ∃ c : ℝ, (fun k : Fin n ↦ f (oneHotBitstring k)) = fun _ ↦ c)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ∃ pulses : List (BlockGenerator n × ℝ), ∀ ψ ∈ oneHotSubspace n,
      evalQubitPulseCircuit f pulses ψ = quditEncodingIsometry n
        (Matrix.toEuclideanLin V ((quditEncodingIsometry n).toLinearMap.adjoint ψ)) := by
  obtain ⟨ps, hps⟩ := exists_exact_pulse_specialUnitary hf hV
  refine ⟨scaleQubitPulses ps, fun ψ hψ ↦ ?_⟩
  conv_lhs => rw [← quditEncodingIsometry_adjoint_cancel hψ]
  rw [evalQubitPulseCircuit_scaleQubitPulses, hps]

/-- **Qubit-space approximate universality on $\mathcal{H}_1$**: for any $\varepsilon > 0$ and
$V \in \mathrm{SU}(n)$, there exists a finite qubit pulse sequence approximating the encoded action
of $V$ uniformly on `oneHotSubspace n`. -/
theorem exists_approx_qubitPulse_specialUnitary_oneHotSubspace {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ¬ ∃ c : ℝ, (fun k : Fin n ↦ f (oneHotBitstring k)) = fun _ ↦ c)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ pulses : List (BlockGenerator n × ℝ), ∀ ψ ∈ oneHotSubspace n,
      ‖quditEncodingIsometry n
          (Matrix.toEuclideanLin V ((quditEncodingIsometry n).toLinearMap.adjoint ψ)) -
        evalQubitPulseCircuit f pulses ψ‖ ≤ ε := by
  obtain ⟨pulses, hp⟩ := exists_exact_qubitPulse_specialUnitary_oneHotSubspace hf hV
  exact ⟨pulses, fun ψ hψ ↦ by rw [hp ψ hψ, sub_self, norm_zero]; exact hε.le⟩

end Papers.arxiv_2511_14296

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18696.BlockEncoding
public import Papers.arxiv_2503_18696.ContractionDilation
public import Papers.arxiv_2503_18696.QSP
public import Papers.arxiv_2503_18696.QSVTCore
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Singular Value Transformation — Lemma 1 (`arXiv:2503.18696`)

Unconditional formalization under standard Lean axioms of **Lemma 1**
(`lemma: qsvt` / `lemma: theorem56`, `main.tex:143-154`, Gilyén–Su–Low–Wiebe 2019 Theorem 56),
combining `QSVTCore`, `ContractionDilation`, and `QSP`.

## Main definitions

* `Papers.«arxiv-2503.18696».ancillaProjector`: ancilla projector `|a₀⟩⟨a₀| ⊗ I_s`.

## Main results

* `lemma_theorem56`: `(1, a + 2, 4 d √(ε / α))`-block encoding of `P(A / α)` for any Hermitian
  `A` (`‖A‖ ≤ α`) and real polynomial `P` of degree `≤ d` bounded by `1/2` on `[-1, 1]`.
* `lemma_theorem56_exact`, `lemma_theorem56_diagonal`: exact-encoding and diagonal-matrix
  specializations used throughout Sections 2–4.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Polynomial Complex Finset
open scoped ComplexOrder Kronecker

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem matOpNorm_qsvtBaseSeq_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Proj : Matrix ι ι ℂ} (hP : IsOrthogonalProjector Proj)
    {U V : Matrix.unitaryGroup ι ℂ} (Φ : List ℝ) :
    matOpNorm (qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) Φ -
      qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) Φ) ≤
      (Φ.length : ℝ) * matOpNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) := by
  induction Φ with
  | nil => simp [qsvtBaseSeq_nil, matOpNorm_zero]
  | cons φ rest ih =>
    simp only [qsvtBaseSeq_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep : ∀ (W₁ W₂ : Matrix.unitaryGroup ι ℂ),
        matOpNorm ((W₁ : Matrix ι ι ℂ) - (W₂ : Matrix ι ι ℂ)) =
          matOpNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) →
        matOpNorm (projPhase Proj φ * (W₁ : Matrix ι ι ℂ) *
            qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest -
          projPhase Proj φ * (W₂ : Matrix ι ι ℂ) *
            qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) rest) ≤
          ((rest.length : ℝ) + 1) * matOpNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) := by
      intro W₁ W₂ hW
      let P : Matrix.unitaryGroup ι ℂ := ⟨projPhase Proj φ, projPhase_mem_unitaryGroup hP φ⟩
      let Q₁ : Matrix.unitaryGroup ι ℂ :=
        ⟨qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest,
          qsvtBaseSeq_mem_unitaryGroup hP hP U.2 rest⟩
      have hdecomp : projPhase Proj φ * (W₁ : Matrix ι ι ℂ) *
            qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest -
          projPhase Proj φ * (W₂ : Matrix ι ι ℂ) *
            qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) rest =
          (P : Matrix ι ι ℂ) * (((W₁ : Matrix ι ι ℂ) - (W₂ : Matrix ι ι ℂ)) * (Q₁ : Matrix ι ι ℂ) +
            (W₂ : Matrix ι ι ℂ) * (qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest -
              qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) rest)) := by
        simp only [P, Q₁, mul_add, mul_sub, sub_mul, Matrix.mul_assoc]; abel
      rw [hdecomp, matOpNorm_unitary_mul_left P]
      calc
        matOpNorm (((W₁ : Matrix ι ι ℂ) - (W₂ : Matrix ι ι ℂ)) * (Q₁ : Matrix ι ι ℂ) +
            (W₂ : Matrix ι ι ℂ) * (qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest -
              qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) rest))
            ≤ matOpNorm (((W₁ : Matrix ι ι ℂ) - (W₂ : Matrix ι ι ℂ)) * (Q₁ : Matrix ι ι ℂ)) +
              matOpNorm ((W₂ : Matrix ι ι ℂ) * (qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest -
                qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) rest)) := matOpNorm_add_le _ _
        _ = matOpNorm ((W₁ : Matrix ι ι ℂ) - (W₂ : Matrix ι ι ℂ)) +
              matOpNorm (qsvtBaseSeq Proj Proj (U : Matrix ι ι ℂ) rest -
                qsvtBaseSeq Proj Proj (V : Matrix ι ι ℂ) rest) := by
            rw [matOpNorm_mul_unitary_right _ Q₁, matOpNorm_unitary_mul_left W₂]
        _ ≤ matOpNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) +
              (rest.length : ℝ) * matOpNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) := by
            rw [hW]; linarith
        _ = ((rest.length : ℝ) + 1) *
              matOpNorm ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) := by ring
    split_ifs
    · exact hstep U V rfl
    · exact hstep ⟨(U : Matrix ι ι ℂ)ᴴ, Unitary.star_mem U.2⟩
        ⟨(V : Matrix ι ι ℂ)ᴴ, Unitary.star_mem V.2⟩
        (by rw [← conjTranspose_sub, matOpNorm_conjTranspose])

/-- Ancilla projector `|a₀⟩⟨a₀| ⊗ I_s` on `ι_a × ι_s`. -/
noncomputable def ancillaProjector {ι_a ι_s : Type*}
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ :=
  Matrix.of fun p q ↦ if p.1 = a₀ ∧ q.1 = a₀ ∧ p.2 = q.2 then 1 else 0

theorem ancillaProjector_apply {ι_a ι_s : Type*}
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (p q : ι_a × ι_s) :
    ancillaProjector a₀ p q = if p.1 = a₀ ∧ q.1 = a₀ ∧ p.2 = q.2 then 1 else 0 := by
  rfl

theorem ancillaProjector_isOrthogonalProjector {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) :
    IsOrthogonalProjector (ancillaProjector (ι_s := ι_s) a₀) := by
  refine ⟨?_, ?_⟩
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.conjTranspose_apply, ancillaProjector, Matrix.of_apply]
    by_cases h : a = a₀ ∧ b = a₀ ∧ i = j
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have h' : ¬(b = a₀ ∧ a = a₀ ∧ j = i) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h2, h1, h3.symm⟩
      simp [h, h']
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, ancillaProjector, Matrix.of_apply]
    by_cases ha : a = a₀
    · rw [ha]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · by_cases hbj : b = a₀ ∧ i = j <;> simp [hbj]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private def ancillaLift {κ ι_s : Type*} [DecidableEq κ] (c₀ : κ) (v : ι_s → ℂ) : κ × ι_s → ℂ :=
  fun p ↦ if p.1 = c₀ then v p.2 else 0

private theorem ancillaLift_proj {κ ι_s : Type*} [Fintype κ] [Fintype ι_s]
    [DecidableEq κ] [DecidableEq ι_s] (c₀ : κ) (v : ι_s → ℂ) :
    ancillaProjector c₀ *ᵥ ancillaLift c₀ v = ancillaLift c₀ v := by
  ext ⟨c, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ancillaProjector, Matrix.of_apply,
    ancillaLift]
  by_cases hc : c = c₀
  · rw [hc]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
    · intro h; exact absurd (Finset.mem_univ c₀) h
  · simp [hc]

private theorem ancillaLift_dot {κ ι_s : Type*} [Fintype κ] [Fintype ι_s] [DecidableEq κ]
    (c₀ : κ) (v : ι_s → ℂ) :
    star (ancillaLift c₀ v) ⬝ᵥ ancillaLift c₀ v = star v ⬝ᵥ v := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, ancillaLift]
  rw [Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc]
  · intro h; exact absurd (Finset.mem_univ c₀) h

private theorem ancillaLift_top {κ ι_s : Type*} [Fintype κ] [Fintype ι_s]
    [DecidableEq κ] [DecidableEq ι_s] (c₀ : κ)
    (M : Matrix (κ × ι_s) (κ × ι_s) ℂ) (v : ι_s → ℂ) :
    ancillaProjector c₀ *ᵥ (M *ᵥ ancillaLift c₀ v) = ancillaLift c₀ (blockTopLeft c₀ M *ᵥ v) := by
  ext ⟨c, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ancillaProjector, Matrix.of_apply,
    ancillaLift, blockTopLeft_apply]
  by_cases hc : c = c₀
  · rw [hc]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single c₀]
        · simp
        · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
        · intro h; exact absurd (Finset.mem_univ c₀) h
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
    · intro h; exact absurd (Finset.mem_univ c₀) h
  · simp [hc]

private theorem ancillaLift_inj {κ ι_s : Type*} [DecidableEq κ] (c₀ : κ) (x y : ι_s → ℂ)
    (hxy : ancillaLift c₀ x = ancillaLift c₀ y) : x = y := by
  ext i
  simpa [ancillaLift] using congr_fun hxy (c₀, i)

private theorem ancillaLift_smul {κ ι_s : Type*} [DecidableEq κ] (c₀ : κ) (c : ℂ) (v : ι_s → ℂ) :
    c • ancillaLift c₀ v = ancillaLift c₀ (c • v) := by
  ext ⟨a, i⟩; by_cases ha : a = c₀ <;> simp [ancillaLift, ha]

private theorem ancillaLift_zero {κ ι_s : Type*} [DecidableEq κ] (c₀ : κ) :
    ancillaLift c₀ (0 : ι_s → ℂ) = 0 := by
  ext ⟨a, i⟩; simp [ancillaLift]

private theorem blockTopLeft_conjTranspose {κ ι_s : Type*} (c₀ : κ)
    (M : Matrix (κ × ι_s) (κ × ι_s) ℂ) :
    blockTopLeft c₀ Mᴴ = (blockTopLeft c₀ M)ᴴ := by
  ext i j; simp [blockTopLeft_apply, Matrix.conjTranspose_apply]

/-- **Dilation independence of QSVT**: for ANY unitary `U` on `ι_a × ι_s`, the top-left block
of `qsvtBaseSeq Π Π U Φ` depends ONLY on `Ã := blockTopLeft a₀ U` and equals the top-left block
of `qsvtBaseSeq Π₀ Π₀ (contractionDilation Ã) Φ`! -/
private theorem blockTopLeft_qsvtBaseSeq_eq_contractionDilation
    {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s] [DecidableEq ι_a] [DecidableEq ι_s]
    (a₀ : ι_a) (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ) (Φ : List ℝ) :
    blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
      (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) =
    blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
      (contractionDilation ((matOpNorm_blockTopLeft_le a₀ U.1).trans (matOpNorm_unitary_le_one U)) :
        Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) := by
  let Atilde : Matrix ι_s ι_s ℂ := blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)
  have hAt_norm : matOpNorm Atilde ≤ 1 :=
    (matOpNorm_blockTopLeft_le a₀ U.1).trans (matOpNorm_unitary_le_one U)
  let D := contractionDilation hAt_norm
  have hD_top : blockTopLeft false (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) = Atilde :=
    blockTopLeft_contractionDilation hAt_norm
  -- Prove both top-left blocks agree on the orthonormal eigenbasis `{v_k}` of `Atildeᴴ * Atilde`!
  have hH_psd : (Atildeᴴ * Atilde).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Atilde
  set b := hH_psd.isHermitian.eigenvectorBasis
  have hact_basis : ∀ k : ι_s,
      blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
        (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) *ᵥ (b k).ofLp =
      blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
        (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ (b k).ofLp := by
    intro k
    let v : ι_s → ℂ := (b k).ofLp
    have hv_norm1 : ‖b k‖ = 1 := b.orthonormal.1 k
    have hv_dot : star v ⬝ᵥ v = 1 := by
      have hsq : ∑ i : ι_s, ‖v i‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (b k)
        rw [hv_norm1, one_pow] at h
        exact h.symm
      have hsum : star v ⬝ᵥ v = ((∑ i : ι_s, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [hsum, hsq, Complex.ofReal_one]
    let μ : ℝ := hH_psd.isHermitian.eigenvalues k
    have hμ_nn : 0 ≤ μ := hH_psd.eigenvalues_nonneg k
    have hHv : (Atildeᴴ * Atilde) *ᵥ v = (μ : ℂ) • v := hH_psd.isHermitian.mulVec_eigenvectorBasis k
    have hAtv_dot : star (Atilde *ᵥ v) ⬝ᵥ (Atilde *ᵥ v) = (μ : ℂ) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hHv,
        dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hμ_le1 : μ ≤ 1 := by
      have hle := matOpNorm_mulVec_le Atilde (b k)
      have hle1 : ‖WithLp.toLp 2 (Atilde *ᵥ v)‖ ≤ 1 := by
        calc
          ‖WithLp.toLp 2 (Atilde *ᵥ v)‖ ≤ matOpNorm Atilde * ‖b k‖ := hle
          _ ≤ 1 * 1 := by rw [hv_norm1]; exact mul_le_mul_of_nonneg_right hAt_norm (by norm_num)
          _ = 1 := one_mul 1
      have hsq : ‖WithLp.toLp 2 (Atilde *ᵥ v)‖ ^ 2 = μ := by
        have hsum : star (Atilde *ᵥ v) ⬝ᵥ (Atilde *ᵥ v) =
            ((‖(WithLp.toLp 2 (Atilde *ᵥ v) : EuclideanSpace ℂ ι_s)‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [hAtv_dot] at hsum
        exact_mod_cast hsum.symm
      nlinarith [norm_nonneg (WithLp.toLp 2 (Atilde *ᵥ v))]
    let σ : ℝ := Real.sqrt μ
    have hσ_Icc : σ ∈ Set.Icc (-1) 1 := by
      refine ⟨by linarith [Real.sqrt_nonneg μ], ?_⟩
      calc
        Real.sqrt μ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hμ_le1
        _ = 1 := Real.sqrt_one
    by_cases hσ0 : σ = 0
    · -- `σ = 0` → `μ = 0` → `Atilde *ᵥ v = 0` → apply `qsvtBaseSeq_zero_action` to BOTH!
      have hAtv0 : Atilde *ᵥ v = 0 := by
        have hμ0 : μ = 0 := by
          have : σ ^ 2 = 0 := by rw [hσ0]; ring
          rwa [Real.sq_sqrt hμ_nn] at this
        ext i
        have hsum0 : ∑ j : ι_s, ‖(Atilde *ᵥ v) j‖ ^ 2 = 0 := by
          have hre := congr_arg Complex.re hAtv_dot
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, hμ0] at hre
          exact hre
        have hi0 : ‖(Atilde *ᵥ v) i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      have hUv0 : ancillaProjector a₀ *ᵥ
          ((U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) *ᵥ ancillaLift a₀ v) = 0 := by
        rw [ancillaLift_top, hAtv0]
        ext ⟨c, i⟩; simp [ancillaLift]
      have hDv0 : ancillaProjector false *ᵥ
          ((D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) *ᵥ ancillaLift false v) = 0 := by
        rw [ancillaLift_top, hD_top, hAtv0]
        ext ⟨c, i⟩; simp [ancillaLift]
      have hUact := qsvtBaseSeq_zero_action U.2 (ancillaLift_proj a₀ v) hUv0 Φ
      have hDact := qsvtBaseSeq_zero_action D.2 (ancillaLift_proj false v) hDv0 Φ
      rcases Nat.mod_two_eq_zero_or_one Φ.length with heven | hodd
      · have h1 := hUact.1 heven
        have h2 := hDact.1 heven
        rw [ancillaLift_top] at h1 h2
        have h1' : blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
            (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ 0) false false) • v :=
          ancillaLift_inj a₀ _ _ (h1.trans (ancillaLift_smul a₀ _ v))
        have h2' : blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
            (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ 0) false false) • v :=
          ancillaLift_inj false _ _ (h2.trans (ancillaLift_smul false _ v))
        rw [h1', h2']
      · have h1 := hUact.2 hodd
        have h2 := hDact.2 hodd
        rw [ancillaLift_top] at h1 h2
        have h1' : blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
            (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) *ᵥ v = 0 :=
          ancillaLift_inj a₀ _ _ (h1.trans (ancillaLift_zero a₀).symm)
        have h2' : blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
            (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ v = 0 :=
          ancillaLift_inj false _ _ (h2.trans (ancillaLift_zero false).symm)
        rw [h1', h2']
    · -- `σ > 0`: define unit left singular vector `w = σ⁻¹ • (Atilde *ᵥ v)`!
      let w : ι_s → ℂ := ((σ⁻¹ : ℝ) : ℂ) • (Atilde *ᵥ v)
      have hw_dot : star w ⬝ᵥ w = 1 := by
        simp only [w, star_smul, smul_dotProduct, dotProduct_smul, hAtv_dot, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show σ⁻¹ * (σ⁻¹ * μ) = 1 by
          have hsq : σ * σ = μ := Real.mul_self_sqrt hμ_nn
          field_simp [hσ0]; linarith]
        simp
      have hAtv_eq : Atilde *ᵥ v = (σ : ℂ) • w := by
        simp only [w, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ0, Complex.ofReal_one,
          one_smul]
      have hAthw_eq : Atildeᴴ *ᵥ w = (σ : ℂ) • v := by
        simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hHv, smul_smul]
        congr 1
        rw [← Complex.ofReal_mul]
        congr 1
        have hsq : σ * σ = μ := Real.mul_self_sqrt hμ_nn
        field_simp [hσ0]; linarith
      have hUv_eq : ancillaProjector a₀ *ᵥ
          ((U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) *ᵥ ancillaLift a₀ v) =
          (σ : ℂ) • ancillaLift a₀ w := by
        rw [ancillaLift_top, hAtv_eq]; ext ⟨c, i⟩; by_cases hc : c = a₀ <;> simp [ancillaLift, hc]
      have hUhw_eq : ancillaProjector a₀ *ᵥ
          ((U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)ᴴ *ᵥ ancillaLift a₀ w) =
          (σ : ℂ) • ancillaLift a₀ v := by
        rw [ancillaLift_top, blockTopLeft_conjTranspose, hAthw_eq]
        ext ⟨c, i⟩; by_cases hc : c = a₀ <;> simp [ancillaLift, hc]
      have hDv_eq : ancillaProjector false *ᵥ
          ((D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) *ᵥ ancillaLift false v) =
          (σ : ℂ) • ancillaLift false w := by
        rw [ancillaLift_top, hD_top, hAtv_eq]
        ext ⟨c, i⟩; by_cases hc : c = false <;> simp [ancillaLift, hc]
      have hDhw_eq : ancillaProjector false *ᵥ
          ((D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)ᴴ *ᵥ ancillaLift false w) =
          (σ : ℂ) • ancillaLift false v := by
        rw [ancillaLift_top, blockTopLeft_conjTranspose, hD_top, hAthw_eq]
        ext ⟨c, i⟩; by_cases hc : c = false <;> simp [ancillaLift, hc]
      have hUact := qsvtBaseSeq_subspace_action (ancillaProjector_isOrthogonalProjector a₀)
        (ancillaProjector_isOrthogonalProjector a₀) U.2 hσ_Icc
        (by rw [ancillaLift_dot, hv_dot]) (by rw [ancillaLift_dot, hw_dot])
        (ancillaLift_proj a₀ v) (ancillaLift_proj a₀ w) hUv_eq hUhw_eq Φ
      have hDact := qsvtBaseSeq_subspace_action (ancillaProjector_isOrthogonalProjector false)
        (ancillaProjector_isOrthogonalProjector false) D.2 hσ_Icc
        (by rw [ancillaLift_dot, hv_dot]) (by rw [ancillaLift_dot, hw_dot])
        (ancillaLift_proj false v) (ancillaLift_proj false w) hDv_eq hDhw_eq Φ
      rcases Nat.mod_two_eq_zero_or_one Φ.length with heven | hodd
      · have h1 := hUact.1 heven
        have h2 := hDact.1 heven
        rw [ancillaLift_top] at h1 h2
        have h1' : blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
            (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ σ) false false) • v :=
          ancillaLift_inj a₀ _ _ (h1.trans (ancillaLift_smul a₀ _ v))
        have h2' : blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
            (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ σ) false false) • v :=
          ancillaLift_inj false _ _ (h2.trans (ancillaLift_smul false _ v))
        rw [h1', h2']
      · have h1 := hUact.2 hodd
        have h2 := hDact.2 hodd
        rw [ancillaLift_top] at h1 h2
        have h1' : blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
            (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ σ) false false) • w :=
          ancillaLift_inj a₀ _ _ (h1.trans (ancillaLift_smul a₀ _ w))
        have h2' : blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
            (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ σ) false false) • w :=
          ancillaLift_inj false _ _ (h2.trans (ancillaLift_smul false _ w))
        rw [h1', h2']
  -- Since both matrices agree on the orthonormal basis `b`, they are equal!
  ext i j
  let eE : EuclideanSpace ℂ ι_s := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have he_exp : (Pi.single j (1 : ℂ) : ι_s → ℂ) =
      ∑ k : ι_s, (@inner ℂ _ _ (b k) eE) • (b k).ofLp := by
    ext m
    have h1 := congr_arg (fun x : EuclideanSpace ℂ ι_s ↦ x.ofLp m) (b.sum_repr' eE).symm
    simpa [eE] using h1
  have hvec :
      blockTopLeft a₀ (qsvtBaseSeq (ancillaProjector a₀) (ancillaProjector a₀)
        (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) *ᵥ Pi.single j (1 : ℂ) =
      blockTopLeft false (qsvtBaseSeq (ancillaProjector false) (ancillaProjector false)
        (D : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ Pi.single j (1 : ℂ) := by
    rw [he_exp, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hact_basis k]
  simpa [Matrix.mulVec_single] using congr_fun hvec i

/-- Exact Hermitian QSVT for a definite-parity real polynomial `P` of parity-degree `d` with
`|P(x)| ≤ 1` on `[-1, 1]`, producing a `(Bool × ι_a)`-ancilla unitary whose top-left block is
within `2 √2 * d * √‖Ã - B‖` of `hB.cfc P.eval`. -/
private theorem exists_qsvt_hermitian_parity {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    {B : Matrix ι_s ι_s ℂ} (hB : B.IsHermitian) (hB_norm : matOpNorm B ≤ 1)
    {d : ℕ} (P : ℝ[X]) (hP : HasParityDegree d P)
    (hbound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |P.eval x| ≤ 1) :
    ∃ W : Matrix.unitaryGroup ((Bool × ι_a) × ι_s) ℂ,
      matOpNorm (blockTopLeft (false, a₀) (W : Matrix ((Bool × ι_a) × ι_s) ((Bool × ι_a) × ι_s) ℂ) -
        hB.cfc P.eval) ≤
        2 * Real.sqrt 2 * (d : ℝ) *
          Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) - B)) := by
  by_cases hd0 : d = 0
  · -- Constant polynomial `P = C c` with `|c| ≤ 1`: exact block encoding using `ryGate` (0 error!)
    subst hd0
    let c : ℝ := P.coeff 0
    have hPconst : P = Polynomial.C c := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [c]
      · simp [Polynomial.coeff_C, hk, hP.coeff_eq_zero_of_gt (Nat.pos_of_ne_zero hk)]
    have hc_le : |c| ≤ 1 := by
      have h := hbound 0 (by constructor <;> norm_num)
      rwa [hPconst, Polynomial.eval_C] at h
    let θ : ℝ := 2 * Real.arccos c
    have hcos : Real.cos (θ / 2) = c := by
      have h1 : θ / 2 = Real.arccos c := by ring
      rw [h1, Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2]
    let W : Matrix.unitaryGroup ((Bool × ι_a) × ι_s) ℂ :=
      unitaryReindex (Equiv.prodAssoc Bool ι_a ι_s)
        (unitaryKronecker (ryGate θ) (1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ))
    refine ⟨W, ?_⟩
    have htop : blockTopLeft (false, a₀)
        (W : Matrix ((Bool × ι_a) × ι_s) ((Bool × ι_a) × ι_s) ℂ) = hB.cfc P.eval := by
      have hcfc_c : hB.cfc P.eval = (c : ℂ) • (1 : Matrix ι_s ι_s ℂ) := by
        rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
        have hdiag : Matrix.diagonal (RCLike.ofReal ∘ P.eval ∘ hB.eigenvalues) =
            (c : ℂ) • (1 : Matrix ι_s ι_s ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; rw [hPconst]; simp
          · simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← Unitary.coe_star,
          Unitary.coe_mul_star_self]
      rw [hcfc_c]
      ext i j
      simp only [blockTopLeft_apply, W, unitaryReindex_apply, Equiv.prodAssoc_apply,
        unitaryKronecker_apply, ryGate_false_false, hcos, Submonoid.coe_one, Matrix.one_apply,
        Prod.mk.injEq, true_and, Matrix.smul_apply, smul_eq_mul]
    rw [htop, sub_self, matOpNorm_zero]
    positivity
  · -- `1 ≤ d`: obtain length-`d` phase list `Φ` via `exists_qspReflectAlt_real`!
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    obtain ⟨Φ, hlen, hΦ⟩ := exists_qspReflectAlt_real hd1 P hP hbound
    let Proj := ancillaProjector (ι_s := ι_s) a₀
    let P0 := ancillaProjector (ι_s := ι_s) false
    have hProj := ancillaProjector_isOrthogonalProjector (ι_s := ι_s) a₀
    have hP0 := ancillaProjector_isOrthogonalProjector (ι_s := ι_s) false
    let Hgate : Matrix.unitaryGroup (Bool × (ι_a × ι_s)) ℂ :=
      unitaryKronecker
        ⟨Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩
        (1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    let Ualt : Matrix.unitaryGroup (Bool × (ι_a × ι_s)) ℂ :=
      ⟨qsvtAlternating Proj Proj (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ,
        qsvtAlternating_mem_unitaryGroup hProj hProj U.2 Φ⟩
    let W : Matrix.unitaryGroup ((Bool × ι_a) × ι_s) ℂ :=
      unitaryReindex (Equiv.prodAssoc Bool ι_a ι_s) (Hgate * Ualt * Hgate)
    refine ⟨W, ?_⟩
    have hW_top : blockTopLeft (false, a₀)
        (W : Matrix ((Bool × ι_a) × ι_s) ((Bool × ι_a) × ι_s) ℂ) =
        ((1 / 2 : ℂ)) •
          (blockTopLeft a₀ (qsvtBaseSeq Proj Proj (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ) +
            blockTopLeft a₀
              (qsvtBaseSeq Proj Proj (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) (Φ.map (-·)))) := by
      have hHgate : (Hgate : Matrix (Bool × (ι_a × ι_s)) (Bool × (ι_a × ι_s)) ℂ) =
          Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) := by
        ext p q; simp [Hgate, unitaryKronecker_apply]
      have hplus := blockTopLeft_hadamard_qsvtAlternating hProj hProj (U :=
        (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)) Φ
      ext i j
      have hij := congr_fun (congr_fun hplus (a₀, i)) (a₀, j)
      simpa [W, Ualt, hHgate, blockTopLeft_apply, unitaryReindex_apply, Submonoid.coe_mul,
        Matrix.smul_apply, Matrix.add_apply] using hij
    -- Evaluate exact QSVT on `D_B := contractionDilation hB_norm`!
    let DB := contractionDilation hB_norm
    have hDB_cfc : ((1 / 2 : ℂ)) •
        (blockTopLeft false (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) +
          blockTopLeft false (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)
            (Φ.map (-·)))) = hB.cfc P.eval := by
      let b := hB.eigenvectorBasis
      let lift (v : ι_s → ℂ) : Bool × ι_s → ℂ := fun p ↦ if p.1 = false then v p.2 else 0
      have hlift_proj : ∀ v : ι_s → ℂ, P0 *ᵥ lift v = lift v := by
        intro v; ext ⟨c, i⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, P0, ancillaProjector,
          Matrix.of_apply, lift]
        cases c
        · rw [Finset.sum_eq_single false]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
          · intro h; exact absurd (Finset.mem_univ false) h
        · simp
      have hlift_top : ∀ (M : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (v : ι_s → ℂ),
          P0 *ᵥ (M *ᵥ lift v) = lift (blockTopLeft false M *ᵥ v) := by
        intro M v; ext ⟨c, i⟩
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, P0, ancillaProjector,
          Matrix.of_apply, lift, blockTopLeft_apply]
        cases c
        · rw [Finset.sum_eq_single false]
          · rw [Finset.sum_eq_single i]
            · simp only [and_self, ↓reduceIte, one_mul]
              rw [Finset.sum_eq_single false]
              · simp
              · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
              · intro h; exact absurd (Finset.mem_univ false) h
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
          · intro h; exact absurd (Finset.mem_univ false) h
        · simp
      have hDB_top : blockTopLeft false (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) = B :=
        blockTopLeft_contractionDilation hB_norm
      have hact : ∀ k : ι_s,
          (((1 / 2 : ℂ)) •
            (blockTopLeft false (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) +
              blockTopLeft false (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)
                (Φ.map (-·))))) *ᵥ (b k).ofLp =
            hB.cfc P.eval *ᵥ (b k).ofLp := by
        intro k
        let v : ι_s → ℂ := (b k).ofLp
        let lamk : ℝ := hB.eigenvalues k
        have hv_norm1 : ‖b k‖ = 1 := b.orthonormal.1 k
        have hv_dot : star v ⬝ᵥ v = 1 := by
          have hsq : ∑ i : ι_s, ‖v i‖ ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq (b k)
            rw [hv_norm1, one_pow] at h
            exact h.symm
          have hsum : star v ⬝ᵥ v = ((∑ i : ι_s, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              Complex.ofReal_sum, Complex.ofReal_pow]
          rw [hsum, hsq, Complex.ofReal_one]
        have hlam_Icc : lamk ∈ Set.Icc (-1) 1 := by
          have hle := matOpNorm_mulVec_le B (b k)
          rw [hB.mulVec_eigenvectorBasis k, show WithLp.toLp 2
            (hB.eigenvalues k • (hB.eigenvectorBasis k).ofLp) = lamk • b k from rfl,
            norm_smul, hv_norm1, mul_one, Real.norm_eq_abs] at hle
          exact abs_le.mp (hle.trans (by linarith))
        have hlift_dot : star (lift v) ⬝ᵥ lift v = 1 := by
          simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, lift,
            Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, zero_add]
          exact hv_dot
        have hDv : P0 *ᵥ ((DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) *ᵥ lift v) =
            (lamk : ℂ) • lift v := by
          rw [hlift_top, hDB_top, hB.mulVec_eigenvectorBasis k]
          ext ⟨c, i⟩; cases c <;> simp [lift, lamk, v, b]
        have hDhv : P0 *ᵥ ((DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)ᴴ *ᵥ lift v) =
            (lamk : ℂ) • lift v := by
          have htop_h : blockTopLeft false (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)ᴴ = B := by
            rw [blockTopLeft_conjTranspose, hDB_top, hB.eq]
          rw [hlift_top, htop_h, hB.mulVec_eigenvectorBasis k]
          ext ⟨c, i⟩; cases c <;> simp [lift, lamk, v, b]
        have hact1 := qsvtBaseSeq_subspace_action hP0 hP0 DB.2 hlam_Icc hlift_dot hlift_dot
          (hlift_proj v) (hlift_proj v) hDv hDhv Φ
        have hact2 := qsvtBaseSeq_subspace_action hP0 hP0 DB.2 hlam_Icc hlift_dot hlift_dot
          (hlift_proj v) (hlift_proj v) hDv hDhv (Φ.map (-·))
        have hcomb :
            P0 *ᵥ (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ *ᵥ lift v) =
              ((qspReflectAlt Φ lamk) false false) • lift v ∧
            P0 *ᵥ (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)
              (Φ.map (-·)) *ᵥ lift v) =
              ((qspReflectAlt (Φ.map (-·)) lamk) false false) • lift v := by
          rcases Nat.mod_two_eq_zero_or_one Φ.length with heven | hodd
          · exact ⟨hact1.1 heven, hact2.1 (by simpa using heven)⟩
          · exact ⟨hact1.2 hodd, hact2.2 (by simpa using hodd)⟩
        have hinj : ∀ x y : ι_s → ℂ, lift x = lift y → x = y := fun x y hxy ↦ by
          ext i; simpa [lift] using congr_fun hxy (false, i)
        have h1' : blockTopLeft false (qsvtBaseSeq P0 P0
            (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) *ᵥ v =
            ((qspReflectAlt Φ lamk) false false) • v :=
          hinj _ _ (by rw [← hlift_top, hcomb.1]; ext ⟨c, i⟩; cases c <;> simp [lift])
        have h2' : blockTopLeft false (qsvtBaseSeq P0 P0
            (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·))) *ᵥ v =
            ((qspReflectAlt (Φ.map (-·)) lamk) false false) • v :=
          hinj _ _ (by rw [← hlift_top, hcomb.2]; ext ⟨c, i⟩; cases c <;> simp [lift])
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, h1', h2', qspReflectAlt_neg_apply,
          ← add_smul, smul_smul, isHermitian_cfc_mulVec_eigenvectorBasis hB P.eval k]
        congr 1
        rw [Complex.star_def, Complex.add_conj, hΦ lamk hlam_Icc]
        push_cast; ring
      ext i j
      let eE : EuclideanSpace ℂ ι_s := WithLp.toLp 2 (Pi.single j (1 : ℂ))
      have he_exp : (Pi.single j (1 : ℂ) : ι_s → ℂ) =
          ∑ k : ι_s, (@inner ℂ _ _ (b k) eE) • (b k).ofLp := by
        ext m
        have h1 := congr_arg (fun x : EuclideanSpace ℂ ι_s ↦ x.ofLp m) (b.sum_repr' eE).symm
        simpa [eE] using h1
      have hvec : (((1 / 2 : ℂ)) •
            (blockTopLeft false (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) +
              blockTopLeft false (qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)
                (Φ.map (-·))))) *ᵥ Pi.single j (1 : ℂ) =
          hB.cfc P.eval *ᵥ Pi.single j (1 : ℂ) := by
        rw [he_exp, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hact k]
      simpa [Matrix.mulVec_single, mul_add] using congr_fun hvec i
    -- Combine dilation independence + telescoping + `contractionDilation` Lipschitz bound!
    have hU_top_le : matOpNorm (blockTopLeft a₀ U.1) ≤ 1 :=
      (matOpNorm_blockTopLeft_le a₀ U.1).trans (matOpNorm_unitary_le_one U)
    let DA := contractionDilation hU_top_le
    rw [hW_top, ← hDB_cfc,
      blockTopLeft_qsvtBaseSeq_eq_contractionDilation a₀ U Φ,
      blockTopLeft_qsvtBaseSeq_eq_contractionDilation a₀ U (Φ.map (-·))]
    have hsub : ((1 / 2 : ℂ)) • (blockTopLeft false (qsvtBaseSeq P0 P0
          (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) +
          blockTopLeft false (qsvtBaseSeq P0 P0
            (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)))) -
        ((1 / 2 : ℂ)) • (blockTopLeft false (qsvtBaseSeq P0 P0
          (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) +
          blockTopLeft false (qsvtBaseSeq P0 P0
            (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)))) =
        ((1 / 2 : ℂ)) • (blockTopLeft false (qsvtBaseSeq P0 P0
            (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ -
          qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) +
          blockTopLeft false (qsvtBaseSeq P0 P0
            (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)) -
          qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)))) := by
      ext i j; simp [blockTopLeft_apply]; ring
    rw [hsub, matOpNorm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have htop_le : ∀ M : Matrix (Bool × ι_s) (Bool × ι_s) ℂ,
        matOpNorm (blockTopLeft false M) ≤ matOpNorm M :=
      fun M ↦ matOpNorm_blockTopLeft_le false M
    have ht1 : matOpNorm (blockTopLeft false (qsvtBaseSeq P0 P0
        (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ -
        qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ)) ≤
        (d : ℝ) * (2 * Real.sqrt 2 *
          Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) - B))) := by
      calc
        _ ≤ matOpNorm (qsvtBaseSeq P0 P0 (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ -
              qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ) := htop_le _
        _ ≤ (Φ.length : ℝ) * matOpNorm ((DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) -
              (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)) :=
            matOpNorm_qsvtBaseSeq_sub_le hP0 Φ
        _ ≤ (d : ℝ) * (2 * Real.sqrt 2 *
              Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) -
                B))) := by
            rw [hlen]
            exact mul_le_mul_of_nonneg_left
              (matOpNorm_contractionDilation_sub_le hU_top_le hB_norm)
              (Nat.cast_nonneg d)
    have ht2 : matOpNorm (blockTopLeft false (qsvtBaseSeq P0 P0
        (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)) -
        qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)))) ≤
        (d : ℝ) * (2 * Real.sqrt 2 *
          Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) - B))) := by
      calc
        _ ≤ matOpNorm (qsvtBaseSeq P0 P0 (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)) -
              qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·))) :=
            htop_le _
        _ ≤ ((Φ.map (-·)).length : ℝ) * matOpNorm ((DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) -
              (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ)) :=
            matOpNorm_qsvtBaseSeq_sub_le hP0 (Φ.map (-·))
        _ ≤ (d : ℝ) * (2 * Real.sqrt 2 *
              Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) -
                B))) := by
            rw [List.length_map, hlen]
            exact mul_le_mul_of_nonneg_left
              (matOpNorm_contractionDilation_sub_le hU_top_le hB_norm)
              (Nat.cast_nonneg d)
    have hadd := matOpNorm_add_le
      (blockTopLeft false (qsvtBaseSeq P0 P0 (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ -
        qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) Φ))
      (blockTopLeft false
        (qsvtBaseSeq P0 P0 (DA : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·)) -
          qsvtBaseSeq P0 P0 (DB : Matrix (Bool × ι_s) (Bool × ι_s) ℂ) (Φ.map (-·))))
    linarith

/-! ### Lemma 1 (`lemma: theorem56`, `main.tex:143-154`, GSLW19 Theorem 56) -/

/-- **Lemma 1** (`lemma: qsvt` / `lemma: theorem56`, `main.tex:143-154`, GSLW19 Theorem 56):
Given an `(α, a, ε)`-block encoding `U` of a Hermitian matrix `A` with `‖A‖ ≤ α` (`0 < α`,
`0 ≤ ε`) and a real polynomial `P ∈ ℝ[X]` of degree `≤ d` satisfying `|P(x)| ≤ 1/2` on `[-1, 1]`,
there exists a `(1, a + 2, 4 d √(ε / α))`-block encoding `Utilde` (using `Bool × Bool × ι_a`
ancillas) of `P(A / α) = hA.cfc (fun x ↦ P.eval (x / α))`. -/
theorem lemma_theorem56 {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    {A : Matrix ι_s ι_s ℂ} (hA : A.IsHermitian)
    {α ε : ℝ} (hα : 0 < α) (hA_norm : matOpNorm A ≤ α)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ) (hU : IsBlockEncoding α ε a₀ U A)
    {d : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (hbound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |P.eval x| ≤ 1 / 2) :
    ∃ Utilde : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ,
      IsBlockEncoding 1 (4 * (d : ℝ) * Real.sqrt (ε / α)) (false, false, a₀)
        Utilde (hA.cfc (fun x ↦ P.eval (x / α))) := by
  -- Rescaled Hermitian matrix `B := (α⁻¹ : ℂ) • A` with `matOpNorm B ≤ 1`
  let B : Matrix ι_s ι_s ℂ := ((α⁻¹ : ℝ) : ℂ) • A
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
  have hB_norm : matOpNorm B ≤ 1 := by
    rw [matOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
    calc
      α⁻¹ * matOpNorm A ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hA_norm (inv_nonneg.mpr hα.le)
      _ = 1 := inv_mul_cancel₀ hα.ne'
  have hcfc_eq : hB.cfc P.eval = hA.cfc (fun x ↦ P.eval (x / α)) := by
    have hB_eq : hB.cfc P.eval = Polynomial.aeval B (P.map (algebraMap ℝ ℂ)) :=
      isHermitian_cfc_poly_eval hB P
    rw [hB_eq]
    -- Show `Polynomial.aeval (((α⁻¹ : ℝ) : ℂ) • A) (P.map ...) = hA.cfc (fun x ↦ P.eval (x / α))`
    let Q : ℝ[X] := P.comp (Polynomial.C α⁻¹ * X)
    have hQ_eval : ∀ x : ℝ, Q.eval x = P.eval (x / α) := fun x ↦ by
      simp [Q, Polynomial.eval_comp, div_eq_inv_mul]
    have hQ_cfc : hA.cfc (fun x ↦ P.eval (x / α)) = hA.cfc Q.eval := by
      simp only [Matrix.IsHermitian.cfc, Function.comp_def, hQ_eval]
    rw [hQ_cfc, isHermitian_cfc_poly_eval hA Q]
    simp only [Q, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.aeval_comp, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      B, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
    congr 1
    ext i j; simp
  -- Split `P = (1/2) * (P_even + P_odd)` with `P_even(x) = P(x) + P(-x)`, `P_odd(x) = P(x) - P(-x)`
  let Peven : ℝ[X] := P + P.comp (-X)
  let Podd : ℝ[X] := P - P.comp (-X)
  have hcomp_coeff : ∀ k, (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
    intro k
    have h1 : P.comp (-X) = ∑ j ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff j * (-1 : ℝ) ^ j) * X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
        show (-X : ℝ[X]) = Polynomial.C (-1 : ℝ) * X by simp,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [h1, coeff_finset_sum]
    by_cases hk : k ≤ P.natDegree
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp [mul_comm]
      · intro j _ hne
        rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
    · push Not at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≠ k := by
        have := Finset.mem_range.mp hj
        omega
      rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hjk]
  let dEven : ℕ := 2 * (d / 2)
  let dOdd : ℕ := if d = 0 then 0 else 2 * ((d - 1) / 2) + 1
  have hPeven_par : HasParityDegree dEven Peven := by
    intro k hk
    simp only [Peven, Polynomial.coeff_add, hcomp_coeff] at hk
    have hkeven : k % 2 = 0 := by
      by_contra hodd
      have h1 : (-1 : ℝ) ^ k = -1 := by
        have : Odd k := Nat.odd_iff.mpr (by omega)
        exact this.neg_one_pow
      rw [h1] at hk
      exact hk (by ring)
    have hk_le : k ≤ d := by
      by_contra hgt
      push Not at hgt
      have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0] at hk
    exact ⟨by dsimp [dEven]; omega, by dsimp [dEven]; omega⟩
  have hPodd_par : HasParityDegree dOdd Podd := by
    intro k hk
    simp only [Podd, Polynomial.coeff_sub, hcomp_coeff] at hk
    have hkodd : k % 2 = 1 := by
      by_contra heven
      have h1 : (-1 : ℝ) ^ k = 1 := by
        have : Even k := Nat.even_iff.mpr (by omega)
        exact this.neg_one_pow
      rw [h1] at hk
      exact hk (by ring)
    have hk_le : k ≤ d := by
      by_contra hgt
      push Not at hgt
      have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0] at hk
    have hd_ne0 : d ≠ 0 := by omega
    exact ⟨by dsimp [dOdd]; simp [hd_ne0]; omega, by dsimp [dOdd]; simp [hd_ne0]; omega⟩
  have hPeven_bound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |Peven.eval x| ≤ 1 := by
    intro x hx
    simp only [Peven, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X]
    have h1 := hbound x hx
    have h2 := hbound (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    calc
      |P.eval x + P.eval (-x)| ≤ |P.eval x| + |P.eval (-x)| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num
  have hPodd_bound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |Podd.eval x| ≤ 1 := by
    intro x hx
    simp only [Podd, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X]
    have h1 := hbound x hx
    have h2 := hbound (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    calc
      |P.eval x - P.eval (-x)| ≤ |P.eval x| + |P.eval (-x)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num
  obtain ⟨Weven, hWeven⟩ :=
    exists_qsvt_hermitian_parity a₀ U hB hB_norm Peven hPeven_par hPeven_bound
  obtain ⟨Wodd, hWodd⟩ := exists_qsvt_hermitian_parity a₀ U hB hB_norm Podd hPodd_par hPodd_bound
  -- Combine `Weven` and `Wodd` via 1-qubit `|+⟩` LCU (`Bool × Bool × ι_a` ancillas = `a + 2`)!
  let H1 : Matrix.unitaryGroup (Bool × (Bool × ι_a) × ι_s) ℂ :=
    unitaryKronecker
      ⟨Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩
      (1 : Matrix.unitaryGroup ((Bool × ι_a) × ι_s) ℂ)
  let Sel : Matrix.unitaryGroup (Bool × (Bool × ι_a) × ι_s) ℂ :=
    selectUnitary (fun b : Bool ↦ if b = false then Weven else Wodd)
  let Utilde : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ :=
    unitaryReindex (Equiv.prodAssoc Bool (Bool × ι_a) ι_s) (H1 * Sel * H1)
  refine ⟨Utilde, ?_⟩
  rw [isBlockEncoding_iff]
  refine ⟨by norm_num, by positivity, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  have hUtilde_top : blockTopLeft (false, false, a₀)
      (Utilde : Matrix ((Bool × Bool × ι_a) × ι_s) ((Bool × Bool × ι_a) × ι_s) ℂ) =
      ((1 / 2 : ℂ)) •
        (blockTopLeft (false, a₀) (Weven : Matrix ((Bool × ι_a) × ι_s) ((Bool × ι_a) × ι_s) ℂ) +
         blockTopLeft (false, a₀) (Wodd : Matrix ((Bool × ι_a) × ι_s) ((Bool × ι_a) × ι_s) ℂ)) := by
    have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext i j
    have hcollapse : ∀ M : Matrix ((Bool × ι_a) × ι_s) ((Bool × ι_a) × ι_s) ℂ,
        (∑ x : ι_a, ∑ y : ι_s,
          if a₀ = x then if i = y then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            M ((false, x), y) ((false, a₀), j) else 0 else 0) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * M ((false, a₀), i) ((false, a₀), j) := fun M ↦ by
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    simp only [blockTopLeft_apply, Utilde, H1, Sel, unitaryReindex_apply, Equiv.prodAssoc_apply,
      Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      unitaryKronecker_apply, Cslib.Quantum.Gate.hadamardMatrix, Submonoid.coe_one,
      Matrix.one_apply, selectUnitary_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      Bool.and_false, Bool.false_and, Finset.sum_const_zero, add_zero, zero_add]
    rw [hcollapse, hcollapse, Complex.ofReal_inv]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * (Wodd : Matrix _ _ ℂ) ((false, a₀), i) ((false, a₀), j) *
          (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Weven : Matrix _ _ ℂ) ((false, a₀), i) ((false, a₀), j) *
          (Real.sqrt 2 : ℂ)⁻¹
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
              ((Weven : Matrix _ _ ℂ) ((false, a₀), i) ((false, a₀), j) +
                (Wodd : Matrix _ _ ℂ) ((false, a₀), i) ((false, a₀), j)) := by ring
      _ = 1 / 2 * ((Weven : Matrix _ _ ℂ) ((false, a₀), i) ((false, a₀), j) +
            (Wodd : Matrix _ _ ℂ) ((false, a₀), i) ((false, a₀), j)) := by rw [h2]
  have hcfc_avg : ((1 / 2 : ℂ)) • (hB.cfc Peven.eval + hB.cfc Podd.eval) = hB.cfc P.eval := by
    have hpoly : ∀ x : ℝ, (1 / 2 : ℝ) * (Peven.eval x + Podd.eval x) = P.eval x := fun x ↦ by
      simp [Peven, Podd]; ring
    rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
      have h := congr_arg (fun r : ℝ ↦ (r : ℂ)) (hpoly (hB.eigenvalues i))
      simpa using h
    · simp [hij]
  rw [matOpNorm_sub_comm, ← hcfc_eq, hUtilde_top, ← hcfc_avg]
  have hreorg : ((1 / 2 : ℂ)) • (blockTopLeft (false, a₀) (Weven : Matrix _ _ ℂ) +
        blockTopLeft (false, a₀) (Wodd : Matrix _ _ ℂ)) -
      ((1 / 2 : ℂ)) • (hB.cfc Peven.eval + hB.cfc Podd.eval) =
      ((1 / 2 : ℂ)) • ((blockTopLeft (false, a₀) (Weven : Matrix _ _ ℂ) - hB.cfc Peven.eval) +
        (blockTopLeft (false, a₀) (Wodd : Matrix _ _ ℂ) - hB.cfc Podd.eval)) := by
    ext i j; simp; ring
  rw [hreorg, matOpNorm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have herr_le : matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) - B) ≤
      ε / α := by
    have h := hU.norm_div_sub_le
    rw [← Complex.ofReal_inv, matOpNorm_sub_comm] at h
    exact h
  have hsqrt_le : Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) -
    B)) ≤
      Real.sqrt (ε / α) := Real.sqrt_le_sqrt herr_le
  have hdEven_le : (dEven : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by dsimp [dEven]; omega : dEven ≤ d)
  have hdOdd_le : (dOdd : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (by dsimp [dOdd]; split_ifs <;> omega : dOdd ≤ d)
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 4 := by
    have : Real.sqrt 2 ≤ 2 := by
      calc
        Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h1 : matOpNorm (blockTopLeft (false, a₀) (Weven : Matrix _ _ ℂ) - hB.cfc Peven.eval) ≤
      4 * (d : ℝ) * Real.sqrt (ε / α) := by
    calc
      _ ≤ 2 * Real.sqrt 2 * (dEven : ℝ) *
            Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) - B)) :=
          hWeven
      _ ≤ 4 * (d : ℝ) * Real.sqrt (ε / α) := by
          have h1a : 2 * Real.sqrt 2 * (dEven : ℝ) ≤ 4 * (d : ℝ) :=
            mul_le_mul h2sqrt2 hdEven_le (Nat.cast_nonneg _) (by norm_num)
          exact mul_le_mul h1a hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have h2 : matOpNorm (blockTopLeft (false, a₀) (Wodd : Matrix _ _ ℂ) - hB.cfc Podd.eval) ≤
      4 * (d : ℝ) * Real.sqrt (ε / α) := by
    calc
      _ ≤ 2 * Real.sqrt 2 * (dOdd : ℝ) *
            Real.sqrt (matOpNorm (blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) - B)) :=
          hWodd
      _ ≤ 4 * (d : ℝ) * Real.sqrt (ε / α) := by
          have h2a : 2 * Real.sqrt 2 * (dOdd : ℝ) ≤ 4 * (d : ℝ) :=
            mul_le_mul h2sqrt2 hdOdd_le (Nat.cast_nonneg _) (by norm_num)
          exact mul_le_mul h2a hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hadd := matOpNorm_add_le
    (blockTopLeft (false, a₀) (Weven : Matrix _ _ ℂ) - hB.cfc Peven.eval)
    (blockTopLeft (false, a₀) (Wodd : Matrix _ _ ℂ) - hB.cfc Podd.eval)
  linarith

/-- Exact-encoding specialization of Lemma 1 (`ε = 0`): given an exact block encoding `U` of
Hermitian `A` (`‖A‖ ≤ 1`), there exists an exact `(Bool × Bool × ι_a)`-ancilla block encoding of
`hA.cfc P.eval`. -/
theorem lemma_theorem56_exact {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    {A : Matrix ι_s ι_s ℂ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ) (hU : IsExactBlockEncoding a₀ U A)
    (P : ℝ[X]) (hbound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |P.eval x| ≤ 1 / 2) :
    ∃ Utilde : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (false, false, a₀) Utilde (hA.cfc P.eval) := by
  obtain ⟨Utilde, hUt⟩ := lemma_theorem56 a₀ hA (α := 1) (ε := 0) (by norm_num)
    hU.opNorm_le_one U hU.to_isBlockEncoding (d := P.natDegree) P le_rfl hbound
  refine ⟨Utilde, ?_⟩
  rw [isBlockEncoding_iff] at hUt
  rcases hUt with ⟨_, _, hnorm⟩
  simp only [zero_div, Real.sqrt_zero, mul_zero, Complex.ofReal_one, one_smul] at hnorm
  have h0 : matOpNorm (hA.cfc (fun x ↦ P.eval (x / 1)) -
      blockTopLeft (false, false, a₀) (Utilde : Matrix _ _ ℂ)) = 0 :=
    le_antisymm hnorm (matOpNorm_nonneg _)
  have heq := (sub_eq_zero.mp (matOpNorm_eq_zero_iff.mp h0)).symm
  have hdiv1 : (fun x : ℝ ↦ P.eval (x / 1)) = P.eval := by ext x; simp
  rw [hdiv1] at heq
  exact isExactBlockEncoding_of_entry_eq fun i j ↦ by
    simpa [blockTopLeft_apply] using congr_fun (congr_fun heq i) j

/-- Diagonal specialization of Lemma 1 (used in Sections 2–4): given an exact block encoding of
`diag(x)` (`∀ i, |x i| ≤ 1`) and a polynomial `P ∈ ℝ[X]` with `|P| ≤ 1/2` on `[-1, 1]`, there
exists an exact `(Bool × Bool × ι_a)`-ancilla block encoding of `diag(P(x_i))`. -/
theorem lemma_theorem56_diagonal {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a) (x : ι_s → ℝ)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : IsExactBlockEncoding a₀ U (Matrix.diagonal (fun i ↦ (x i : ℂ))))
    (P : ℝ[X]) (hbound : ∀ t : ℝ, t ∈ Set.Icc (-1) 1 → |P.eval t| ≤ 1 / 2) :
    ∃ Utilde : Matrix.unitaryGroup ((Bool × Bool × ι_a) × ι_s) ℂ,
      IsExactBlockEncoding (false, false, a₀) Utilde
        (Matrix.diagonal (fun i ↦ ((P.eval (x i) : ℝ) : ℂ))) := by
  have hH : (Matrix.diagonal (fun i ↦ (x i : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]
  obtain ⟨Utilde, hUt⟩ := lemma_theorem56_exact a₀ hH U hU P hbound
  exact ⟨Utilde, by rwa [isHermitian_cfc_diagonal x P.eval hH] at hUt⟩

end Papers.arxiv_2503_18696

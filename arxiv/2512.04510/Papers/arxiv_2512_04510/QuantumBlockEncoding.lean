module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_04510.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive QRAM Block-Encoding, Qubitization, and LCU (`arXiv:2512.04510`, Lemma 3)

Provides constructive, standard-Lean-axioms formalizations of the unitary block-encoding
infrastructure underlying Lemma 3 (`lem: block1`, `main.tex:681-690`):

## Main definitions

- `blockExtract`, `IsBlockEncoding`: canonical `(α, anc, ε)`-block-encoding specification using
  unitary matrices in `Matrix.unitaryGroup (anc × sys) ℂ`.
- `frobeniusSq`, `frobeniusNorm`: matrix Frobenius norm `‖B‖_F`.
- `kpLevelUnitary`, `kpSignUnitary`, `kpStatePrep`: exact KP-tree QRAM state preparation on `q`
  qubits via `q + 1` QRAM level-rotation and leaf-sign unitaries.
- `qramBlockEncoding`, `padNewtonMatrix`: exact `(‖B‖_F, p, 0)`-block-encoding from `2(p + 1)`
  KP-tree QRAM level queries, and zero-padded Newton matrix embedding.
- `hermitianDilation`, `ancillaReflect`, `qubitizationWalk`: Hermitian unitary dilation `Ũ` and
  qubitization walk operator `W = (2 Π - I) Ũ`.
- `householderPrep`, `lcuBlockEncoding`: real Householder state preparation and exact Linear
  Combination of Unitaries (LCU) block-encoding.

## Main results

- `kpStatePrep_apply_zero`: `kpStatePrep v` prepares `|v⟩` exactly from `|0^q⟩`.
- `lemma_block1_part1_qramBlockEncoding`, `lemma_block1_part1_newtonMatrix`: Lemma 3, bullet 1
  (`main.tex:684`), giving an exact `(‖B‖_F, p, 0)`-block-encoding in `2(p + 1)` QRAM queries.
- `qubitizationWalk_pow_blockExtract`: `(⟨0| ⊗ I) W^k (|0⟩ ⊗ I) = T_k(H)` identically for all
  `k : ℕ`.
- `lcuBlockEncoding_blockExtract`: exact LCU top-left block extraction identity.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset

/-! ### Part 1: Block-Encoding Specification -/

/-- Extract the top-left `sys × sys` block `(⟨zeroAnc| ⊗ I) U (|zeroAnc⟩ ⊗ I)` of a matrix
acting on `anc × sys`. -/
def blockExtract {anc sys : Type*} (zeroAnc : anc)
    (U : Matrix (anc × sys) (anc × sys) ℂ) : Matrix sys sys ℂ :=
  Matrix.of fun i j ↦ U (zeroAnc, i) (zeroAnc, j)

@[simp]
theorem blockExtract_apply {anc sys : Type*} (zeroAnc : anc)
    (U : Matrix (anc × sys) (anc × sys) ℂ) (i j : sys) :
    blockExtract zeroAnc U i j = U (zeroAnc, i) (zeroAnc, j) := by rfl

/-- Canonical `(α, anc, ε)`-block-encoding of `M : Matrix sys sys ℂ` by a unitary
`U ∈ U(anc × sys)`: `α > 0` and `‖M - α · (⟨zeroAnc| ⊗ I) U (|zeroAnc⟩ ⊗ I)‖₂ ≤ ε`. -/
def IsBlockEncoding {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (zeroAnc : anc)
    (U : Matrix.unitaryGroup (anc × sys) ℂ) (α ε : ℝ) (M : Matrix sys sys ℂ) : Prop :=
  0 < α ∧ ∀ v : EuclideanSpace ℂ sys,
    ‖(M - (α : ℂ) • blockExtract zeroAnc U.1).toEuclideanLin v‖ ≤ ε * ‖v‖

theorem isBlockEncoding_iff {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (zeroAnc : anc)
    (U : Matrix.unitaryGroup (anc × sys) ℂ) (α ε : ℝ) (M : Matrix sys sys ℂ) :
    IsBlockEncoding zeroAnc U α ε M ↔
      0 < α ∧ ∀ v : EuclideanSpace ℂ sys,
        ‖(M - (α : ℂ) • blockExtract zeroAnc U.1).toEuclideanLin v‖ ≤ ε * ‖v‖ := Iff.rfl

/-- Exact `(α, anc, 0)`-block-encoding from entrywise equality `blockExtract = α⁻¹ • M`. -/
theorem isBlockEncoding_zero_of_eq {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] {zeroAnc : anc}
    {U : Matrix.unitaryGroup (anc × sys) ℂ} {α : ℝ} (hα : 0 < α) {M : Matrix sys sys ℂ}
    (hblock : ∀ i j, blockExtract zeroAnc U.1 i j = (α : ℂ)⁻¹ * M i j) :
    IsBlockEncoding zeroAnc U α 0 M := by
  refine ⟨hα, fun v ↦ ?_⟩
  have hzero : M - (α : ℂ) • blockExtract zeroAnc U.1 = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hblock i j, Matrix.zero_apply]
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    field_simp [hαC]
    ring
  rw [hzero, map_zero, LinearMap.zero_apply, norm_zero, zero_mul]

/-! ### Part 2: KP-Tree QRAM State Preparation (`q + 1` Level Queries) -/

/-- Squared Frobenius norm of a real matrix `B : Matrix ι κ ℝ`. -/
def frobeniusSq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (B i j) ^ 2

/-- Frobenius norm `‖B‖_F = √(∑_{i, j} B_{ij}²)`. -/
noncomputable def frobeniusNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) : ℝ :=
  √(frobeniusSq B)

theorem frobeniusSq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    frobeniusSq B = ∑ i : ι, ∑ j : κ, (B i j) ^ 2 := by rfl

theorem frobeniusNorm_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    frobeniusNorm B = √(frobeniusSq B) := by rfl

theorem frobeniusSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    0 ≤ frobeniusSq B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    0 ≤ frobeniusNorm B :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) :
    frobeniusNorm B ^ 2 = frobeniusSq B :=
  Real.sq_sqrt (frobeniusSq_nonneg B)

/-- KP-tree subtree squared-norm weight at depth `d` for prefix matching `x` on bits `< d`. -/
def kpWeight {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : ℕ) (x : Fin q → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin q → Bool ↦ ∀ k : Fin q, k.1 < d → y k = x k),
    (v y) ^ 2

private theorem kpWeight_nonneg {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : ℕ) (x : Fin q → Bool) :
    0 ≤ kpWeight v d x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem kpWeight_zero {q : ℕ} (v : (Fin q → Bool) → ℝ) (x : Fin q → Bool) :
    kpWeight v 0 x = ∑ y : Fin q → Bool, (v y) ^ 2 := by
  simp [kpWeight]

private theorem kpWeight_full {q : ℕ} (v : (Fin q → Bool) → ℝ) (x : Fin q → Bool) :
    kpWeight v q x = (v x) ^ 2 := by
  unfold kpWeight
  have hfilt : Finset.univ.filter (fun y : Fin q → Bool ↦ ∀ k : Fin q, k.1 < q → y k = x k) =
      {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun k ↦ h k k.2, fun h k _ ↦ h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

private theorem kpWeight_congr {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : ℕ)
    {x₁ x₂ : Fin q → Bool} (h : ∀ k : Fin q, k.1 < d → x₁ k = x₂ k) :
    kpWeight v d x₁ = kpWeight v d x₂ := by
  unfold kpWeight
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy k hk ↦ (hy k hk).trans (h k hk), fun hy k hk ↦ (hy k hk).trans (h k hk).symm⟩

private theorem kpWeight_split {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q) (x : Fin q → Bool) :
    kpWeight v d.1 x =
      kpWeight v (d.1 + 1) (Function.update x d false) +
        kpWeight v (d.1 + 1) (Function.update x d true) := by
  classical
  unfold kpWeight
  let S := Finset.univ.filter (fun y : Fin q → Bool ↦ ∀ k : Fin q, k.1 < d.1 → y k = x k)
  let S0 := Finset.univ.filter
    (fun y : Fin q → Bool ↦ ∀ k : Fin q, k.1 < d.1 + 1 → y k = Function.update x d false k)
  let S1 := Finset.univ.filter
    (fun y : Fin q → Bool ↦ ∀ k : Fin q, k.1 < d.1 + 1 → y k = Function.update x d true k)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro y h0 h1
    have hf := (Finset.mem_filter.mp h0).2 d (Nat.lt_succ_self d.1)
    have ht := (Finset.mem_filter.mp h1).2 d (Nat.lt_succ_self d.1)
    simp only [Function.update_self] at hf ht
    rw [hf] at ht
    exact Bool.false_ne_true ht
  have hunion : S0 ∪ S1 = S := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, S0, S1]
    constructor
    · rintro (h0 | h1) k hk
      · have := h0 k (Nat.lt_succ_of_lt hk)
        rwa [Function.update_of_ne (Fin.ne_of_lt hk)] at this
      · have := h1 k (Nat.lt_succ_of_lt hk)
        rwa [Function.update_of_ne (Fin.ne_of_lt hk)] at this
    · intro hy
      cases hby : y d with
      | false =>
        left; intro k hk
        by_cases hkd : k = d
        · subst hkd; simp [hby]
        · rw [Function.update_of_ne hkd]
          exact hy k (by have : k.1 ≠ d.1 := fun h ↦ hkd (Fin.ext h); omega)
      | true =>
        right; intro k hk
        by_cases hkd : k = d
        · subst hkd; simp [hby]
        · rw [Function.update_of_ne hkd]
          exact hy k (by have : k.1 ≠ d.1 := fun h ↦ hkd (Fin.ext h); omega)
  rw [← Finset.sum_union hdisj, hunion]

/-- Cosine rotation amplitude at KP-tree level `d`. -/
private noncomputable def kpCos {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q)
    (x : Fin q → Bool) : ℝ :=
  if kpWeight v d.1 x = 0 then 1
  else √(kpWeight v (d.1 + 1) (Function.update x d false) / kpWeight v d.1 x)

/-- Sine rotation amplitude at KP-tree level `d`. -/
private noncomputable def kpSin {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q)
    (x : Fin q → Bool) : ℝ :=
  if kpWeight v d.1 x = 0 then 0
  else √(kpWeight v (d.1 + 1) (Function.update x d true) / kpWeight v d.1 x)

private theorem kpCos_update_self {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q)
    (x : Fin q → Bool) (b : Bool) :
    kpCos v d (Function.update x d b) = kpCos v d x := by
  have hw : kpWeight v d.1 (Function.update x d b) = kpWeight v d.1 x :=
    kpWeight_congr v d.1 fun k hk ↦ Function.update_of_ne (Fin.ne_of_lt hk) _ _
  simp only [kpCos, hw, Function.update_idem]

private theorem kpSin_update_self {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q)
    (x : Fin q → Bool) (b : Bool) :
    kpSin v d (Function.update x d b) = kpSin v d x := by
  have hw : kpWeight v d.1 (Function.update x d b) = kpWeight v d.1 x :=
    kpWeight_congr v d.1 fun k hk ↦ Function.update_of_ne (Fin.ne_of_lt hk) _ _
  simp only [kpSin, hw, Function.update_idem]

private theorem kpCos_sq_add_kpSin_sq {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q)
    (x : Fin q → Bool) :
    kpCos v d x ^ 2 + kpSin v d x ^ 2 = 1 := by
  unfold kpCos kpSin
  split_ifs with h0
  · norm_num
  · have hpos : 0 < kpWeight v d.1 x := lt_of_le_of_ne (kpWeight_nonneg v d.1 x) (Ne.symm h0)
    rw [Real.sq_sqrt (div_nonneg (kpWeight_nonneg _ _ _) hpos.le),
      Real.sq_sqrt (div_nonneg (kpWeight_nonneg _ _ _) hpos.le),
      ← add_div, ← kpWeight_split, div_self h0]

/-- Single QRAM level-`d` controlled rotation matrix on `q` qubits. -/
private noncomputable def kpLevelMatrix {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun y x ↦
    if ∀ k : Fin q, k ≠ d → y k = x k then
      match y d, x d with
      | false, false => (kpCos v d x : ℂ)
      | false, true => -(kpSin v d x : ℂ)
      | true, false => (kpSin v d x : ℂ)
      | true, true => (kpCos v d x : ℂ)
    else 0

/-- Single QRAM level-`d` controlled rotation unitary in `U(2^q)`. -/
noncomputable def kpLevelUnitary {q : ℕ} (v : (Fin q → Bool) → ℝ) (d : Fin q) :
    Matrix.unitaryGroup (Fin q → Bool) ℂ := by
  refine ⟨kpLevelMatrix v d, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  by_cases hagree : ∀ k : Fin q, k ≠ d → y k = z k
  · let xF := Function.update y d false
    let xT := Function.update y d true
    have hneFT : xF ≠ xT := fun h ↦ by
      have := congrFun h d; simp [xF, xT] at this
    have hsupp : ∀ x : Fin q → Bool, x ∉ ({xF, xT} : Finset (Fin q → Bool)) →
        kpLevelMatrix v d y x * star (kpLevelMatrix v d z x) = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hnot : ¬ (∀ k : Fin q, k ≠ d → y k = x k) := by
        intro hall
        cases hxd : x d with
        | false =>
          apply hx.1; funext k
          by_cases hkd : k = d
          · subst hkd; simp [xF, hxd]
          · simp [xF, Function.update_of_ne hkd, hall k hkd]
        | true =>
          apply hx.2; funext k
          by_cases hkd : k = d
          · subst hkd; simp [xT, hxd]
          · simp [xT, Function.update_of_ne hkd, hall k hkd]
      simp [kpLevelMatrix, hnot]
    rw [← Finset.sum_subset (Finset.subset_univ ({xF, xT} : Finset _))
      (fun x _ hx ↦ hsupp x hx), Finset.sum_pair hneFT]
    have hF_y : ∀ k, k ≠ d → y k = xF k := fun k hk ↦ by simp [xF, Function.update_of_ne hk]
    have hT_y : ∀ k, k ≠ d → y k = xT k := fun k hk ↦ by simp [xT, Function.update_of_ne hk]
    have hF_z : ∀ k, k ≠ d → z k = xF k := fun k hk ↦ (hagree k hk).symm.trans (hF_y k hk)
    have hT_z : ∀ k, k ≠ d → z k = xT k := fun k hk ↦ (hagree k hk).symm.trans (hT_y k hk)
    have hcF : kpCos v d xF = kpCos v d y := kpCos_update_self v d y false
    have hcT : kpCos v d xT = kpCos v d y := kpCos_update_self v d y true
    have hsF : kpSin v d xF = kpSin v d y := kpSin_update_self v d y false
    have hsT : kpSin v d xT = kpSin v d y := kpSin_update_self v d y true
    have hpyth : (kpCos v d y : ℂ) ^ 2 + (kpSin v d y : ℂ) ^ 2 = 1 := by
      exact_mod_cast kpCos_sq_add_kpSin_sq v d y
    have hmat (a b : Fin q → Bool) (hab : ∀ k, k ≠ d → a k = b k) :
        kpLevelMatrix v d a b =
          match a d, b d with
          | false, false => (kpCos v d b : ℂ)
          | false, true => -(kpSin v d b : ℂ)
          | true, false => (kpSin v d b : ℂ)
          | true, true => (kpCos v d b : ℂ) := by
      dsimp only [kpLevelMatrix]
      rw [Matrix.of_apply]
      split_ifs
      rfl
    have hxFd : xF d = false := Function.update_self d false y
    have hxTd : xT d = true := Function.update_self d true y
    have hyz_iff : y = z ↔ y d = z d :=
      ⟨fun h ↦ h ▸ rfl, fun hd ↦ funext fun k ↦ if hk : k = d then hk ▸ hd else hagree k hk⟩
    cases hyd : y d <;> cases hzd : z d
    · have hyz : y = z := hyz_iff.mpr (by rw [hyd, hzd])
      rw [hmat y xF hF_y, hmat z xF hF_z, hmat y xT hT_y, hmat z xT hT_z,
        hyd, hzd, hxFd, hxTd, hcF, hcT, hsF, hsT]
      subst hyz
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_neg]
      linear_combination hpyth
    · have hyz : y ≠ z := fun h ↦ Bool.false_ne_true (by rw [← hyd, ← hzd, h])
      rw [hmat y xF hF_y, hmat z xF hF_z, hmat y xT hT_y, hmat z xT hT_z,
        hyd, hzd, hxFd, hxTd, hcF, hcT, hsF, hsT]
      simp only [hyz, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      ring
    · have hyz : y ≠ z := fun h ↦ Bool.false_ne_true (by rw [← hzd, ← hyd, h])
      rw [hmat y xF hF_y, hmat z xF hF_z, hmat y xT hT_y, hmat z xT hT_z,
        hyd, hzd, hxFd, hxTd, hcF, hcT, hsF, hsT]
      simp only [hyz, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_neg]
      ring
    · have hyz : y = z := hyz_iff.mpr (by rw [hyd, hzd])
      rw [hmat y xF hF_y, hmat z xF hF_z, hmat y xT hT_y, hmat z xT hT_z,
        hyd, hzd, hxFd, hxTd, hcF, hcT, hsF, hsT]
      subst hyz
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      linear_combination hpyth
  · have hyz : y ≠ z := fun h ↦ hagree (fun k _ ↦ h ▸ rfl)
    simp only [hyz, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hyx : ∀ k, k ≠ d → y k = x k
    · have hzx : ¬ (∀ k, k ≠ d → z k = x k) := fun h ↦
        hagree fun k hk ↦ (hyx k hk).trans (h k hk).symm
      simp [kpLevelMatrix, hzx]
    · simp [kpLevelMatrix, hyx]

/-- Leaf sign unitary `diag(sign(v_x)) ∈ U(2^q)` (1 QRAM leaf-sign query). -/
noncomputable def kpSignUnitary {q : ℕ} (v : (Fin q → Bool) → ℝ) :
    Matrix.unitaryGroup (Fin q → Bool) ℂ := by
  refine ⟨Matrix.diagonal fun x ↦ if v x < 0 then (-1 : ℂ) else 1, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro x _ hxy; simp [hxy.symm]
    · intro h; exact absurd (Finset.mem_univ y) h
  · simp only [hyz, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxy : y = x
    · subst hxy; simp [Ne.symm hyz]
    · simp [hxy]

/-- Product of the first `d ≤ q` KP-tree QRAM level-rotation unitaries. -/
noncomputable def kpPrefixUnitary {q : ℕ} (v : (Fin q → Bool) → ℝ) :
    (d : ℕ) → d ≤ q → Matrix.unitaryGroup (Fin q → Bool) ℂ
  | 0, _ => 1
  | d + 1, hd => kpLevelUnitary v ⟨d, hd⟩ * kpPrefixUnitary v d (Nat.le_of_succ_le hd)

/-- Complete KP-tree QRAM state-preparation unitary `kpStatePrep v ∈ U(2^q)` using `q + 1`
QRAM level queries (`q` internal rotation levels + `1` leaf sign layer). -/
noncomputable def kpStatePrep {q : ℕ} (v : (Fin q → Bool) → ℝ) :
    Matrix.unitaryGroup (Fin q → Bool) ℂ :=
  kpSignUnitary v * kpPrefixUnitary v q le_rfl

/-- Exact telescoping amplitude formula after `d ≤ q` KP-tree QRAM level queries. -/
private theorem kpPrefixUnitary_apply_zero {q : ℕ} (v : (Fin q → Bool) → ℝ)
    (hnorm : 0 < ∑ y : Fin q → Bool, (v y) ^ 2) :
    ∀ (d : ℕ) (hd : d ≤ q) (x : Fin q → Bool),
      (kpPrefixUnitary v d hd).1 x (fun _ ↦ false) =
        if ∀ k : Fin q, d ≤ k.1 → x k = false then
          (√(kpWeight v d x / ∑ y : Fin q → Bool, (v y) ^ 2) : ℂ)
        else 0 := by
  intro d hd
  induction d with
  | zero =>
    intro x
    simp only [kpPrefixUnitary, Submonoid.coe_one, Matrix.one_apply, kpWeight_zero,
      div_self hnorm.ne', Real.sqrt_one, Complex.ofReal_one]
    have hiff : x = (fun _ ↦ false) ↔ ∀ k : Fin q, 0 ≤ k.1 → x k = false :=
      ⟨fun h k _ ↦ h ▸ rfl, fun h ↦ funext fun k ↦ h k (Nat.zero_le _)⟩
    by_cases hx : x = fun _ ↦ false
    · subst hx; simp
    · simp only [hx, mt hiff.mpr hx, ↓reduceIte]
  | succ d ih =>
    intro x
    set df : Fin q := ⟨d, hd⟩
    have hd' : d ≤ q := Nat.le_of_succ_le hd
    change ((kpLevelUnitary v df).1 * (kpPrefixUnitary v d hd').1) x (fun _ ↦ false) = _
    rw [Matrix.mul_apply]
    let xF := Function.update x df false
    let xT := Function.update x df true
    have hneFT : xF ≠ xT := fun h ↦ by have := congrFun h df; simp [xF, xT] at this
    have hsupp : ∀ z : Fin q → Bool, z ∉ ({xF, xT} : Finset _) →
        (kpLevelUnitary v df).1 x z * (kpPrefixUnitary v d hd').1 z (fun _ ↦ false) = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hnot : ¬ (∀ k : Fin q, k ≠ df → x k = z k) := by
        intro hall
        cases hzd : z df with
        | false =>
          apply hz.1; funext k
          by_cases hkd : k = df
          · subst hkd; simp [xF, hzd]
          · simp [xF, Function.update_of_ne hkd, hall k hkd]
        | true =>
          apply hz.2; funext k
          by_cases hkd : k = df
          · subst hkd; simp [xT, hzd]
          · simp [xT, Function.update_of_ne hkd, hall k hkd]
      simp [kpLevelUnitary, kpLevelMatrix, hnot]
    rw [← Finset.sum_subset (Finset.subset_univ ({xF, xT} : Finset _)) (fun z _ hz ↦ hsupp z hz),
      Finset.sum_pair hneFT]
    -- `xT` has bit `d` equal to `true`, so `(kpPrefixUnitary v d hd') xT 0 = 0`.
    have hT0 : (kpPrefixUnitary v d hd').1 xT (fun _ ↦ false) = 0 := by
      rw [ih hd' xT]
      have hnot : ¬ (∀ k : Fin q, d ≤ k.1 → xT k = false) := fun h ↦ by
        have := h df le_rfl; simp [xT] at this
      simp only [hnot, ↓reduceIte]
    rw [hT0, mul_zero, add_zero, ih hd' xF]
    have hcond_iff : (∀ k : Fin q, d ≤ k.1 → xF k = false) ↔
        (∀ k : Fin q, d + 1 ≤ k.1 → x k = false) := by
      constructor
      · intro h k hk
        have hne : k ≠ df := fun heq ↦ by have := congrArg Fin.val heq; dsimp [df] at this; omega
        have hk' := h k (by omega)
        dsimp only [xF] at hk'
        rwa [Function.update_of_ne hne] at hk'
      · intro h k hk
        by_cases hkd : k = df
        · subst hkd; simp [xF]
        · dsimp only [xF]
          rw [Function.update_of_ne hkd]
          exact h k (by have : k.1 ≠ d := fun heq ↦ hkd (Fin.ext heq); omega)
    by_cases htail : ∀ k : Fin q, d + 1 ≤ k.1 → x k = false
    · have htailF : ∀ k : Fin q, d ≤ k.1 → xF k = false := hcond_iff.mpr htail
      rw [show (if ∀ k : Fin q, d ≤ k.1 → xF k = false then
          (√(kpWeight v d xF / ∑ y, (v y) ^ 2) : ℂ) else 0) =
          (√(kpWeight v d xF / ∑ y, (v y) ^ 2) : ℂ) by split_ifs; rfl,
        show (if ∀ k : Fin q, d + 1 ≤ k.1 → x k = false then
          (√(kpWeight v (d + 1) x / ∑ y, (v y) ^ 2) : ℂ) else 0) =
          (√(kpWeight v (d + 1) x / ∑ y, (v y) ^ 2) : ℂ) by split_ifs; rfl]
      have hF_agree : ∀ k : Fin q, k ≠ df → x k = xF k := fun k hk ↦
        (Function.update_of_ne hk false x).symm
      have hw_eq : kpWeight v d xF = kpWeight v d x :=
        kpWeight_congr v d fun k hk ↦ Function.update_of_ne (Fin.ne_of_lt hk) _ _
      have hc_eq : kpCos v df xF = kpCos v df x := kpCos_update_self v df x false
      have hs_eq : kpSin v df xF = kpSin v df x := kpSin_update_self v df x false
      have hstep_real (b : Bool) (hxb : x df = b) :
          (if b = false then kpCos v df x else kpSin v df x) *
            √(kpWeight v d x / ∑ y, (v y) ^ 2) =
            √(kpWeight v (d + 1) x / ∑ y, (v y) ^ 2) := by
        have hupd : Function.update x df b = x := by
          funext k
          by_cases hkd : k = df
          · subst hkd; simp [hxb]
          · simp [Function.update_of_ne hkd]
        by_cases hw0 : kpWeight v d x = 0
        · have hw1 : kpWeight v (d + 1) x = 0 := by
            have hs := kpWeight_split v df x
            rw [hw0] at hs
            have h0 := kpWeight_nonneg v (d + 1) (Function.update x df false)
            have h1 := kpWeight_nonneg v (d + 1) (Function.update x df true)
            cases b
            · rw [← hupd]; linarith
            · rw [← hupd]; linarith
          simp [hw0, hw1]
        · have hwpos : 0 < kpWeight v d x :=
            lt_of_le_of_ne (kpWeight_nonneg v d x) (Ne.symm hw0)
          cases b
          · simp only [↓reduceIte, kpCos, df, hw0, hupd]
            rw [← Real.sqrt_mul (div_nonneg (kpWeight_nonneg _ _ _) hwpos.le),
              div_mul_div_cancel₀ hw0]
          · simp only [Bool.true_eq_false, ↓reduceIte, kpSin, df, hw0, hupd]
            rw [← Real.sqrt_mul (div_nonneg (kpWeight_nonneg _ _ _) hwpos.le),
              div_mul_div_cancel₀ hw0]
      have hxFd : xF df = false := Function.update_self df false x
      cases hxd : x df with
      | false =>
        have hmat : (kpLevelUnitary v df).1 x xF = (kpCos v df x : ℂ) := by
          change kpLevelMatrix v df x xF = _
          dsimp only [kpLevelMatrix]
          rw [Matrix.of_apply]
          split_ifs
          rw [hxd, hxFd, hc_eq]
        rw [hmat, hw_eq, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (by simpa using hstep_real false hxd)
      | true =>
        have hmat : (kpLevelUnitary v df).1 x xF = (kpSin v df x : ℂ) := by
          change kpLevelMatrix v df x xF = _
          dsimp only [kpLevelMatrix]
          rw [Matrix.of_apply]
          split_ifs
          rw [hxd, hxFd, hs_eq]
        rw [hmat, hw_eq, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (by simpa using hstep_real true hxd)
    · have htailF : ¬ ∀ k : Fin q, d ≤ k.1 → xF k = false := mt hcond_iff.mp htail
      split_ifs; simp

/-- **Exact KP-tree QRAM state preparation**: `kpStatePrep v` prepares `|v⟩` exactly from `|0^q⟩`
using `q + 1` QRAM level queries. -/
theorem kpStatePrep_apply_zero {q : ℕ} (v : (Fin q → Bool) → ℝ)
    (hnorm : 0 < ∑ y : Fin q → Bool, (v y) ^ 2) (x : Fin q → Bool) :
    (kpStatePrep v).1 x (fun _ ↦ false) =
      ((v x / √(∑ y : Fin q → Bool, (v y) ^ 2) : ℝ) : ℂ) := by
  change ((kpSignUnitary v).1 * (kpPrefixUnitary v q le_rfl).1) x (fun _ ↦ false) = _
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [kpPrefixUnitary_apply_zero v hnorm q le_rfl x]
    have hvac : ∀ k : Fin q, q ≤ k.1 → x k = false := fun k hk ↦ absurd hk (not_le_of_gt k.2)
    rw [show (if ∀ k : Fin q, q ≤ k.1 → x k = false then
        (√(kpWeight v q x / ∑ y, (v y) ^ 2) : ℂ) else 0) =
        (√(kpWeight v q x / ∑ y, (v y) ^ 2) : ℂ) by split_ifs; rfl,
      kpWeight_full]
    have hsqrt : √((v x) ^ 2 / ∑ y, (v y) ^ 2) = |v x| / √(∑ y, (v y) ^ 2) := by
      rw [Real.sqrt_div (sq_nonneg (v x)), Real.sqrt_sq_eq_abs]
    rw [hsqrt]
    simp only [kpSignUnitary, Matrix.diagonal_apply_eq]
    by_cases hneg : v x < 0
    · simp only [hneg, ↓reduceIte, abs_of_neg hneg]
      push_cast; ring
    · simp only [hneg, ↓reduceIte, abs_of_nonneg (not_lt.mp hneg)]
      push_cast; ring
  · intro z _ hzx
    simp [kpSignUnitary, Matrix.diagonal_apply_ne _ hzx.symm]
  · intro h; exact absurd (Finset.mem_univ x) h

/-! ### Part 3: Exact KP-Tree Block-Encoding (Lemma 3, Bullet 1, `main.tex:684`) -/

/-- Exact KP-tree QRAM block-encoding `qramBlockEncoding B = SWAP · V_rowᴴ · V_norm` of a real
matrix `B` indexed by `Fin p → Bool`, using `2(p + 1)` QRAM level queries (`p + 1` for `V_row`
and `p + 1` for `V_norm`). -/
noncomputable def qramBlockEncoding {p : ℕ}
    (B : Matrix (Fin p → Bool) (Fin p → Bool) ℝ) :
    Matrix.unitaryGroup ((Fin p → Bool) × (Fin p → Bool)) ℂ := by
  let Vrow : Matrix.unitaryGroup ((Fin p → Bool) × (Fin p → Bool)) ℂ := by
    refine ⟨Matrix.of fun a b ↦ if a.1 = b.1 then (kpStatePrep (B a.1)).1 a.2 b.2 else 0, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext a c
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases h1 : a.1 = c.1
    · rw [Finset.sum_eq_single a.1]
      · simp only [h1, ↓reduceIte]
        have hu := Matrix.mem_unitaryGroup_iff.mp (kpStatePrep (B c.1)).2
        have h2 := congrFun (congrFun hu a.2) c.2
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at h2
        rw [h2]
        by_cases h2' : a.2 = c.2 <;> simp [h2', Prod.ext_iff, h1]
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : a ≠ c := fun h ↦ h1 (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hab : a.1 = b
      · subst hab; simp [Ne.symm h1]
      · simp [hab]
  let rowNorms : (Fin p → Bool) → ℝ := fun i ↦ √(∑ j : Fin p → Bool, (B i j) ^ 2)
  let Vnorm : Matrix.unitaryGroup ((Fin p → Bool) × (Fin p → Bool)) ℂ := by
    refine ⟨Matrix.of fun a b ↦ if a.2 = b.2 then (kpStatePrep rowNorms).1 a.1 b.1 else 0, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext a c
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases h2 : a.2 = c.2
    · rw [Finset.sum_comm, Finset.sum_eq_single a.2]
      · simp only [h2, ↓reduceIte]
        have hu := Matrix.mem_unitaryGroup_iff.mp (kpStatePrep rowNorms).2
        have h1 := congrFun (congrFun hu a.1) c.1
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at h1
        rw [h1]
        by_cases h1' : a.1 = c.1 <;> simp [h1', Prod.ext_iff, h2]
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : a ≠ c := fun h ↦ h2 (congrArg Prod.snd h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hab : a.2 = b
      · subst hab; simp [Ne.symm h2]
      · simp [hab]
  let swapU : Matrix.unitaryGroup ((Fin p → Bool) × (Fin p → Bool)) ℂ := by
    refine ⟨Matrix.of fun a b ↦ if a.1 = b.2 ∧ a.2 = b.1 then (1 : ℂ) else 0, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext a c
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a.2]
    · rw [Finset.sum_eq_single a.1]
      · by_cases hac : a = c
        · subst hac; simp
        · simp only [hac, ↓reduceIte]
          have hne : ¬ (c.1 = a.1 ∧ c.2 = a.2) := fun ⟨h1, h2⟩ ↦
            hac (Prod.ext h1.symm h2.symm)
          simp [hne]
      · intro b2 _ hb2; simp [hb2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b1 _ hb1; refine Finset.sum_eq_zero fun b2 _ ↦ ?_; simp [hb1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact swapU * star Vrow * Vnorm

/-- **Lemma 3, bullet 1 (`lem: block1`, `main.tex:684`)**:
for any nonzero matrix `B` indexed by `Fin p → Bool`, `qramBlockEncoding B` is an exact
`(‖B‖_F, p, 0)`-block-encoding of `B`, constructed from `2(p + 1) = O(log N)` KP-tree QRAM
level queries. -/
theorem lemma_block1_part1_qramBlockEncoding {p : ℕ}
    (B : Matrix (Fin p → Bool) (Fin p → Bool) ℝ) (hB : 0 < frobeniusNorm B) :
    IsBlockEncoding (fun _ : Fin p ↦ false) (qramBlockEncoding B) (frobeniusNorm B) 0
      (B.map Complex.ofReal) := by
  apply isBlockEncoding_zero_of_eq hB
  intro i j
  have hFsq_pos : 0 < frobeniusSq B := by
    have := frobeniusNorm_sq B
    nlinarith
  let rowNorms : (Fin p → Bool) → ℝ := fun r ↦ √(∑ c : Fin p → Bool, (B r c) ^ 2)
  have hrowNorms_sq : ∑ r : Fin p → Bool, (rowNorms r) ^ 2 = frobeniusSq B := by
    refine Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  -- Expand `(SWAP * Vrowᴴ * Vnorm) ((0, i), (0, j))`.
  simp only [blockExtract_apply, qramBlockEncoding, Submonoid.coe_mul, Unitary.coe_star,
    Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hswap : ∀ r c : Fin p → Bool,
      (∑ x : Fin p → Bool, ∑ y : Fin p → Bool,
        (if (fun _ ↦ false) = y ∧ i = x then (1 : ℂ) else 0) *
          star (if r = x then (kpStatePrep (B r)).1 c y else 0)) =
      if r = i then star ((kpStatePrep (B i)).1 c (fun _ ↦ false)) else 0 := by
    intro r c
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single (fun _ : Fin p ↦ false)]
      · by_cases hri : r = i
        · subst hri; simp
        · simp [hri]
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrew : ∑ r : Fin p → Bool, ∑ c : Fin p → Bool,
      (∑ x : Fin p → Bool, ∑ y : Fin p → Bool,
        (if (fun _ ↦ false) = y ∧ i = x then (1 : ℂ) else 0) *
          star (if r = x then (kpStatePrep (B r)).1 c y else 0)) *
        (if c = j then (kpStatePrep rowNorms).1 r (fun _ ↦ false) else 0) =
      ∑ r : Fin p → Bool, ∑ c : Fin p → Bool,
        (if r = i then star ((kpStatePrep (B i)).1 c (fun _ ↦ false)) else 0) *
          (if c = j then (kpStatePrep rowNorms).1 r (fun _ ↦ false) else 0) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hswap r c]
  rw [hrew, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hvnorm := kpStatePrep_apply_zero rowNorms (by rw [hrowNorms_sq]; exact hFsq_pos) i
      rw [hrowNorms_sq] at hvnorm
      rw [hvnorm]
      by_cases hrow0 : ∑ c : Fin p → Bool, (B i c) ^ 2 = 0
      · have hBij0 : B i j = 0 := by
          have hsq0 : (B i j) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrow0 j
              (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp hsq0
        have hr0 : rowNorms i = 0 := by simp [rowNorms, hrow0]
        simp [hr0, hBij0]
      · have hrow_pos : 0 < ∑ c : Fin p → Bool, (B i c) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hrow0)
        have hvrow := kpStatePrep_apply_zero (B i) hrow_pos j
        rw [hvrow]
        simp only [Complex.star_def, Complex.conj_ofReal, Matrix.map_apply]
        rw [← Complex.ofReal_mul]
        have hrne : √(∑ c : Fin p → Bool, (B i c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrow_pos).ne'
        have hFne : frobeniusNorm B ≠ 0 := hB.ne'
        have hreal : B i j / √(∑ c, (B i c) ^ 2) * (rowNorms i / √(frobeniusSq B)) =
            (frobeniusNorm B)⁻¹ * B i j := by
          dsimp only [rowNorms, frobeniusNorm]
          field_simp [hrne, hFne]
        rw [hreal, Complex.ofReal_mul, Complex.ofReal_inv]
    · intro c _ hcj; simp [hcj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hri; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hri]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embed the `(n + m) × (n + m)` Newton matrix `M = [[S², Aᵀ], [A, 0]]` into `2^p × 2^p`
by zero-padding (faithful when `n + m ≤ 2^p`). -/
noncomputable def padNewtonMatrix {m n : ℕ} (p : ℕ) (lp : StandardLP m n) (s : Fin n → ℝ) :
    Matrix (Fin p → Bool) (Fin p → Bool) ℝ :=
  let e : (Fin p → Bool) ≃ Fin (2 ^ p) :=
    Fintype.equivFinOfCardEq (by simp)
  Matrix.of fun a b ↦
    if ha : (e a).1 < n + m then
      if hb : (e b).1 < n + m then
        let ia : Fin n ⊕ Fin m :=
          if h : (e a).1 < n then Sum.inl ⟨(e a).1, h⟩ else Sum.inr ⟨(e a).1 - n, by omega⟩
        let ib : Fin n ⊕ Fin m :=
          if h : (e b).1 < n then Sum.inl ⟨(e b).1, h⟩ else Sum.inr ⟨(e b).1 - n, by omega⟩
        lp.newtonMatrix s ia ib
      else 0
    else 0

/-- Faithful embedding of every entry of `lp.newtonMatrix s` inside `padNewtonMatrix p lp s`
whenever `n + m ≤ 2 ^ p`. -/
theorem padNewtonMatrix_embed_eq {m n : ℕ} (p : ℕ) (lp : StandardLP m n) (s : Fin n → ℝ)
    (hpad : n + m ≤ 2 ^ p) (i j : Fin n ⊕ Fin m) :
    let e : (Fin p → Bool) ≃ Fin (2 ^ p) := Fintype.equivFinOfCardEq (by simp)
    let toIdx : Fin n ⊕ Fin m → Fin p → Bool
      | Sum.inl k => e.symm ⟨k.1, by omega⟩
      | Sum.inr r => e.symm ⟨n + r.1, by omega⟩
    padNewtonMatrix p lp s (toIdx i) (toIdx j) = lp.newtonMatrix s i j := by
  intro e toIdx
  have hlt (x : Fin n ⊕ Fin m) : (e (toIdx x)).1 < n + m := by
    cases x with
    | inl k =>
      have hk : (e (toIdx (Sum.inl k))).1 = k.1 := by simp [toIdx]
      omega
    | inr r =>
      have hr : (e (toIdx (Sum.inr r))).1 = n + r.1 := by simp [toIdx]
      omega
  have hidx (x : Fin n ⊕ Fin m) :
      (if h : (e (toIdx x)).1 < n then Sum.inl ⟨(e (toIdx x)).1, h⟩
        else Sum.inr ⟨(e (toIdx x)).1 - n, by have := hlt x; omega⟩) = x := by
    cases x with
    | inl k =>
      have hk : (e (toIdx (Sum.inl k))).1 = k.1 := by simp [toIdx]
      have hkn : (e (toIdx (Sum.inl k))).1 < n := by rw [hk]; exact k.2
      simp only [hkn, ↓reduceDIte]
      congr 1; exact Fin.ext hk
    | inr r =>
      have hr : (e (toIdx (Sum.inr r))).1 = n + r.1 := by simp [toIdx]
      have hnot : ¬ (e (toIdx (Sum.inr r))).1 < n := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  change (if ha : (e (toIdx i)).1 < n + m then
    if hb : (e (toIdx j)).1 < n + m then
      lp.newtonMatrix s
        (if h : (e (toIdx i)).1 < n then Sum.inl ⟨(e (toIdx i)).1, h⟩
          else Sum.inr ⟨(e (toIdx i)).1 - n, by omega⟩)
        (if h : (e (toIdx j)).1 < n then Sum.inl ⟨(e (toIdx j)).1, h⟩
          else Sum.inr ⟨(e (toIdx j)).1 - n, by omega⟩)
    else 0 else 0) = lp.newtonMatrix s i j
  simp only [hlt i, hlt j, ↓reduceDIte]
  rw [hidx i, hidx j]

/-- **Lemma 3, bullet 1 specialized to the saddle-point Newton matrix `M`** (`main.tex:684`):
when `M` is nonzero and padded to `2^p` (`n + m ≤ 2^p`), `padNewtonMatrix p lp s` faithfully
embeds `lp.newtonMatrix s` and `qramBlockEncoding` yields an exact `(‖M‖_F, p, 0)`-block-encoding
using `2(p + 1) = O(log(n + m))` QRAM level queries. -/
theorem lemma_block1_part1_newtonMatrix {m n : ℕ} (p : ℕ) (lp : StandardLP m n) (s : Fin n → ℝ)
    (hpad : n + m ≤ 2 ^ p) (hpos : 0 < frobeniusNorm (padNewtonMatrix p lp s)) :
    let e : (Fin p → Bool) ≃ Fin (2 ^ p) := Fintype.equivFinOfCardEq (by simp)
    let toIdx : Fin n ⊕ Fin m → Fin p → Bool
      | Sum.inl k => e.symm ⟨k.1, by omega⟩
      | Sum.inr r => e.symm ⟨n + r.1, by omega⟩
    (∀ i j : Fin n ⊕ Fin m, padNewtonMatrix p lp s (toIdx i) (toIdx j) = lp.newtonMatrix s i j) ∧
    IsBlockEncoding (fun _ : Fin p ↦ false)
      (qramBlockEncoding (padNewtonMatrix p lp s))
      (frobeniusNorm (padNewtonMatrix p lp s)) 0
      ((padNewtonMatrix p lp s).map Complex.ofReal) :=
  ⟨fun i j ↦ padNewtonMatrix_embed_eq p lp s hpad i j,
    lemma_block1_part1_qramBlockEncoding (padNewtonMatrix p lp s) hpos⟩

/-! ### Part 4: Hermitian Dilation and 3-Line Algebraic Qubitization (`P W^k P = T_k(H)`) -/

/-- Underlying matrix of the Hermitian unitary dilation
`Ũ = (1/2) [[U + Uᴴ, Uᴴ - U], [U - Uᴴ, -(U + Uᴴ)]]`. -/
private noncomputable def hermitianDilationMat {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (U : Matrix.unitaryGroup (anc × sys) ℂ) :
    Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ :=
  Matrix.of fun p q ↦
    match p.1.1, q.1.1 with
    | false, false => (1 / 2 : ℂ) * (U.1 (p.1.2, p.2) (q.1.2, q.2) +
        U.1ᴴ (p.1.2, p.2) (q.1.2, q.2))
    | false, true => (1 / 2 : ℂ) * (U.1ᴴ (p.1.2, p.2) (q.1.2, q.2) -
        U.1 (p.1.2, p.2) (q.1.2, q.2))
    | true, false => (1 / 2 : ℂ) * (U.1 (p.1.2, p.2) (q.1.2, q.2) -
        U.1ᴴ (p.1.2, p.2) (q.1.2, q.2))
    | true, true => -(1 / 2 : ℂ) * (U.1 (p.1.2, p.2) (q.1.2, q.2) +
        U.1ᴴ (p.1.2, p.2) (q.1.2, q.2))

private theorem hermitianDilationMat_isHermitian {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (U : Matrix.unitaryGroup (anc × sys) ℂ) :
    (hermitianDilationMat U)ᴴ = hermitianDilationMat U := by
  ext p q
  simp only [Matrix.conjTranspose_apply, hermitianDilationMat, Matrix.of_apply]
  cases hp : p.1.1 <;> cases hq : q.1.1 <;> simp <;> ring

private theorem hermitianDilationMat_sq {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (U : Matrix.unitaryGroup (anc × sys) ℂ) :
    hermitianDilationMat U * hermitianDilationMat U = 1 := by
  have hUU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hU'U : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply]
  let e : (Bool × anc) × sys ≃ Bool × (anc × sys) := Equiv.prodAssoc Bool anc sys
  rw [Fintype.sum_equiv e (fun x ↦ hermitianDilationMat U p x * hermitianDilationMat U x q)
    (fun y ↦ hermitianDilationMat U p (e.symm y) * hermitianDilationMat U (e.symm y) q)
    (fun x ↦ by simp [e])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 := congrFun (congrFun hUU (p.1.2, p.2)) (q.1.2, q.2)
  have h2 := congrFun (congrFun hU'U (p.1.2, p.2)) (q.1.2, q.2)
  simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h2
  have heq_iff : p = q ↔ p.1.1 = q.1.1 ∧ (p.1.2, p.2) = (q.1.2, q.2) := by
    rcases p with ⟨⟨b1, a1⟩, s1⟩; rcases q with ⟨⟨b2, a2⟩, s2⟩
    simp [Prod.ext_iff, and_assoc]
  rw [← Finset.sum_add_distrib]
  cases hp : p.1.1 <;> cases hq : q.1.1
  · have hcomb : ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) =
        (1 / 2 : ℂ) * (∑ r, U.1 (p.1.2, p.2) r * U.1ᴴ r (q.1.2, q.2) +
          ∑ r, U.1ᴴ (p.1.2, p.2) r * U.1 r (q.1.2, q.2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hermitianDilationMat, Matrix.of_apply, hp, hq]
      ring
    change ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) = _
    rw [hcomb, h1, h2]
    by_cases hrest : (p.1.2, p.2) = (q.1.2, q.2)
    · simp [hrest, heq_iff, hp, hq]; ring
    · simp [hrest, heq_iff, hp, hq]
  · have hcomb : ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) =
        (1 / 2 : ℂ) * (∑ r, U.1 (p.1.2, p.2) r * U.1ᴴ r (q.1.2, q.2) -
          ∑ r, U.1ᴴ (p.1.2, p.2) r * U.1 r (q.1.2, q.2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hermitianDilationMat, Matrix.of_apply, hp, hq]
      ring
    change ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) = _
    rw [hcomb, h1, h2]
    have hne : p ≠ q := fun h ↦ by rw [heq_iff, hp, hq] at h; exact Bool.false_ne_true h.1
    simp [hne]
  · have hcomb : ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) =
        (1 / 2 : ℂ) * (∑ r, U.1 (p.1.2, p.2) r * U.1ᴴ r (q.1.2, q.2) -
          ∑ r, U.1ᴴ (p.1.2, p.2) r * U.1 r (q.1.2, q.2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hermitianDilationMat, Matrix.of_apply, hp, hq]
      ring
    change ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) = _
    rw [hcomb, h1, h2]
    have hne : p ≠ q := fun h ↦ by rw [heq_iff, hp, hq] at h; exact Bool.false_ne_true h.1.symm
    simp [hne]
  · have hcomb : ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) =
        (1 / 2 : ℂ) * (∑ r, U.1 (p.1.2, p.2) r * U.1ᴴ r (q.1.2, q.2) +
          ∑ r, U.1ᴴ (p.1.2, p.2) r * U.1 r (q.1.2, q.2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [hermitianDilationMat, Matrix.of_apply, hp, hq]
      ring
    change ∑ r : anc × sys,
        (hermitianDilationMat U p ((true, r.1), r.2) *
            hermitianDilationMat U ((true, r.1), r.2) q +
          hermitianDilationMat U p ((false, r.1), r.2) *
            hermitianDilationMat U ((false, r.1), r.2) q) = _
    rw [hcomb, h1, h2]
    by_cases hrest : (p.1.2, p.2) = (q.1.2, q.2)
    · simp [hrest, heq_iff, hp, hq]; ring
    · simp [hrest, heq_iff, hp, hq]

/-- Hermitian unitary dilation `Ũ = (1/2) [[U + Uᴴ, Uᴴ - U], [U - Uᴴ, -(U + Uᴴ)]]` on one extra
ancilla qubit: satisfies `Ũᴴ = Ũ`, `Ũ² = 1`, and top-left block `(H + Hᴴ) / 2`. -/
noncomputable def hermitianDilation {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (U : Matrix.unitaryGroup (anc × sys) ℂ) :
    Matrix.unitaryGroup ((Bool × anc) × sys) ℂ :=
  ⟨hermitianDilationMat U, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hermitianDilationMat_isHermitian]
    exact hermitianDilationMat_sq U⟩

theorem hermitianDilation_sq {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (U : Matrix.unitaryGroup (anc × sys) ℂ) :
    (hermitianDilation U).1 * (hermitianDilation U).1 = 1 :=
  hermitianDilationMat_sq U

theorem hermitianDilation_blockExtract {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (zeroAnc : anc) (U : Matrix.unitaryGroup (anc × sys) ℂ)
    (hH : (blockExtract zeroAnc U.1).IsHermitian) :
    blockExtract (false, zeroAnc) (hermitianDilation U).1 = blockExtract zeroAnc U.1 := by
  ext i j
  have hij := congrFun (congrFun hH i) j
  simp only [blockExtract_apply, Matrix.conjTranspose_apply] at hij
  change hermitianDilationMat U ((false, zeroAnc), i) ((false, zeroAnc), j) = _
  simp only [hermitianDilationMat, Matrix.of_apply, Matrix.conjTranspose_apply, blockExtract_apply]
  rw [hij]
  ring

/-- Ancilla reflection `R = 2 |zeroAnc⟩⟨zeroAnc| ⊗ I - I ∈ U(anc × sys)`. -/
noncomputable def ancillaReflect {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (zeroAnc : anc) :
    Matrix.unitaryGroup (anc × sys) ℂ := by
  refine ⟨Matrix.diagonal fun p ↦ if p.1 = zeroAnc then (1 : ℂ) else -1, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ p) h
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hpr : p = r
    · subst hpr; simp [Ne.symm hpq]
    · simp [hpr]

/-- Qubitization walk operator `W = R · Ũ` for a block-encoding `U`. -/
noncomputable def qubitizationWalk {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (zeroAnc : anc) (U : Matrix.unitaryGroup (anc × sys) ℂ) :
    Matrix.unitaryGroup ((Bool × anc) × sys) ℂ :=
  ancillaReflect (false, zeroAnc) * hermitianDilation U

/-- **3-Line Algebraic Qubitization Theorem**:
for ANY unitary `U` whose top-left block `H = blockExtract zeroAnc U.1` is Hermitian, the
`k`-th power of the walk operator `W = R · Ũ` is an exact `(1, Bool × anc, 0)`-block-encoding
of the `k`-th Chebyshev polynomial `T_k(H)`. -/
theorem qubitizationWalk_pow_blockExtract {anc sys : Type*} [Fintype anc] [DecidableEq anc]
    [Fintype sys] [DecidableEq sys] (zeroAnc : anc) (U : Matrix.unitaryGroup (anc × sys) ℂ)
    (hH : (blockExtract zeroAnc U.1).IsHermitian) :
    ∀ k : ℕ,
      blockExtract (false, zeroAnc) ((qubitizationWalk zeroAnc U).1 ^ k) =
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).aeval (blockExtract zeroAnc U.1) := by
  set z0 : Bool × anc := (false, zeroAnc)
  set H : Matrix sys sys ℂ := blockExtract zeroAnc U.1
  set Utilde : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ := (hermitianDilation U).1
  set R : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ := (ancillaReflect z0).1
  set W : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ := R * Utilde
  set P : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ :=
    Matrix.diagonal fun p ↦ if p.1 = z0 then (1 : ℂ) else 0
  have hPR : P * R = P := by
    ext p q
    simp only [P, R, ancillaReflect, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hR_eq : R = (2 : ℂ) • P - 1 := by
    ext p q
    simp only [R, P, ancillaReflect, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; split_ifs <;> norm_num
    · simp [hpq]
  have hUtilde_sq : Utilde * Utilde = 1 := hermitianDilation_sq U
  have hP_extract (A B : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ) :
      blockExtract z0 (A * P * B) = blockExtract z0 A * blockExtract z0 B := by
    ext i j
    simp only [blockExtract_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hAP (a : Bool × anc) (s : sys) :
        (A * P) (z0, i) (a, s) = if a = z0 then A (z0, i) (z0, s) else 0 := by
      rw [show P = Matrix.diagonal (fun p : (Bool × anc) × sys ↦ if p.1 = z0 then (1 : ℂ) else 0)
        from rfl, Matrix.mul_diagonal]
      by_cases ha : a = z0
      · subst ha; simp
      · simp [ha]
    rw [Finset.sum_eq_single z0]
    · refine Finset.sum_congr rfl fun s _ ↦ by simp [hAP z0 s]
    · intro a _ ha
      refine Finset.sum_eq_zero fun s _ ↦ by simp [hAP a s, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_left (A : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ) :
      blockExtract z0 (P * A) = blockExtract z0 A := by
    ext i j
    simp only [blockExtract_apply, Matrix.mul_apply, P, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (z0, i)]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Core recurrence: `blockExtract z0 (W^(k+2)) = 2 • (H * blockExtract z0 (W^(k+1))) - ...`.
  have hrec (k : ℕ) :
      blockExtract z0 (W ^ (k + 2)) =
        (2 : ℂ) • (H * blockExtract z0 (W ^ (k + 1))) - blockExtract z0 (W ^ k) := by
    have hW2 : P * W ^ (k + 2) =
        (2 : ℂ) • ((P * Utilde) * P * (W ^ (k + 1))) - P * W ^ k := by
      have h1 : P * W ^ (k + 2) = P * Utilde * R * Utilde * W ^ k := by
        calc P * W ^ (k + 2) = P * (W * (W * W ^ k)) := by rw [pow_succ', pow_succ']
          _ = (P * R) * Utilde * (R * Utilde) * W ^ k := by simp only [W, Matrix.mul_assoc]
          _ = P * Utilde * R * Utilde * W ^ k := by rw [hPR]; simp only [Matrix.mul_assoc]
      have h2 : P * (Utilde * W ^ k) = P * W ^ (k + 1) := by
        calc P * (Utilde * W ^ k) = (P * R) * (Utilde * W ^ k) := by rw [hPR]
          _ = P * ((R * Utilde) * W ^ k) := by simp only [Matrix.mul_assoc]
          _ = P * W ^ (k + 1) := by rw [pow_succ']
      calc P * W ^ (k + 2)
          = P * Utilde * ((2 : ℂ) • P - 1) * Utilde * W ^ k := by rw [h1, hR_eq]
        _ = (2 : ℂ) • (P * Utilde * P * (Utilde * W ^ k)) -
              P * (Utilde * Utilde) * W ^ k := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
        _ = (2 : ℂ) • (P * Utilde * (P * (Utilde * W ^ k))) - P * W ^ k := by
            rw [hUtilde_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (2 : ℂ) • (P * Utilde * (P * W ^ (k + 1))) - P * W ^ k := by rw [h2]
        _ = (2 : ℂ) • ((P * Utilde) * P * W ^ (k + 1)) - P * W ^ k := by
            simp only [Matrix.mul_assoc]
    have hex := congrArg (blockExtract z0) hW2
    have hsub (A B : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ) :
        blockExtract z0 (A - B) = blockExtract z0 A - blockExtract z0 B := by ext i j; rfl
    have hsmul (c : ℂ) (A : Matrix ((Bool × anc) × sys) ((Bool × anc) × sys) ℂ) :
        blockExtract z0 (c • A) = c • blockExtract z0 A := by ext i j; rfl
    rw [hP_left, hsub, hsmul, hP_extract, hP_left, hP_left,
      hermitianDilation_blockExtract zeroAnc U hH] at hex
    exact hex
  -- Strong induction matching `Polynomial.Chebyshev.T`.
  have hW_def : (qubitizationWalk zeroAnc U).1 = W := rfl
  intro k
  rw [hW_def]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      simp only [pow_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, map_one]
      ext i j; simp [blockExtract_apply, Matrix.one_apply]
    | 1 =>
      simp only [pow_one, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X]
      have h1 : blockExtract z0 W = blockExtract z0 Utilde := by
        rw [← hP_left W]
        have : P * W = P * Utilde := by rw [← Matrix.mul_assoc, hPR]
        rw [this, hP_left]
      exact h1.trans (hermitianDilation_blockExtract zeroAnc U hH)
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega), ih m (by omega)]
      have hT : Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℂ (m : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)
        push_cast at h ⊢
        exact h
      rw [hT, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
      simp only [two_smul, two_mul, add_mul]

/-! ### Part 5: Real Householder Preparation & Exact LCU Block-Encoding -/

/-- Real Householder state-preparation unitary `H_u ∈ U(Fin (m + 1))` mapping `e_0 ↦ u` for any
real unit vector `u` (used as `PREP` in LCU without power-of-2 padding). -/
noncomputable def householderPrep {m : ℕ} (u : Fin (m + 1) → ℝ) :
    Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
  let e0 : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 1 else 0
  let v : Fin (m + 1) → ℝ := fun i ↦ u i - e0 i
  let vSq : ℝ := ∑ i : Fin (m + 1), (v i) ^ 2
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    if vSq = 0 then 1
    else Matrix.of fun i j ↦
      (((if i = j then (1 : ℝ) else 0) - (2 / vSq) * v i * v j : ℝ) : ℂ)
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  by_cases hv0 : vSq = 0
  · simp [M, hv0]
  · ext i j
    simp only [M, hv0, ↓reduceIte, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Complex.star_def,
      Complex.conj_ofReal]
    have hreal : ∑ k : Fin (m + 1),
        ((if i = k then (1 : ℝ) else 0) - (2 / vSq) * v i * v k) *
        ((if j = k then (1 : ℝ) else 0) - (2 / vSq) * v j * v k) =
        if i = j then 1 else 0 := by
      have hexp : ∀ k : Fin (m + 1),
          ((if i = k then (1 : ℝ) else 0) - (2 / vSq) * v i * v k) *
          ((if j = k then (1 : ℝ) else 0) - (2 / vSq) * v j * v k) =
          (if i = k then (if j = k then (1 : ℝ) else 0) else 0) -
          (if i = k then (2 / vSq) * v j * v k else 0) -
          (if j = k then (2 / vSq) * v i * v k else 0) +
          (4 / vSq ^ 2) * v i * v j * (v k) ^ 2 := fun k ↦ by
        split_ifs <;> ring
      have hsum : ∑ k : Fin (m + 1),
          ((if i = k then (1 : ℝ) else 0) - (2 / vSq) * v i * v k) *
          ((if j = k then (1 : ℝ) else 0) - (2 / vSq) * v j * v k) =
          (if i = j then (1 : ℝ) else 0) - (2 / vSq) * v j * v i - (2 / vSq) * v i * v j +
            (4 / vSq ^ 2) * v i * v j * vSq := by
        rw [Finset.sum_congr rfl fun k _ ↦ hexp k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        have s1 : ∑ k : Fin (m + 1), (if i = k then (if j = k then (1 : ℝ) else 0) else 0) =
            if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
          · intro k _ hk; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have s2 : ∑ k : Fin (m + 1), (if i = k then (2 / vSq) * v j * v k else 0) =
            (2 / vSq) * v j * v i := by
          rw [Finset.sum_eq_single i]; · simp
          · intro k _ hk; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have s3 : ∑ k : Fin (m + 1), (if j = k then (2 / vSq) * v i * v k else 0) =
            (2 / vSq) * v i * v j := by
          rw [Finset.sum_eq_single j]; · simp
          · intro k _ hk; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [s1, s2, s3]
      rw [hsum]
      field_simp [hv0]
      ring
    have hcast := congrArg Complex.ofReal hreal
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero] using hcast

theorem householderPrep_apply_zero {m : ℕ} (u : Fin (m + 1) → ℝ)
    (hu_norm : ∑ i : Fin (m + 1), (u i) ^ 2 = 1) (i : Fin (m + 1)) :
    (householderPrep u).1 i 0 = (u i : ℂ) := by
  let e0 : Fin (m + 1) → ℝ := fun k ↦ if k = 0 then 1 else 0
  let v : Fin (m + 1) → ℝ := fun k ↦ u k - e0 k
  let vSq : ℝ := ∑ k : Fin (m + 1), (v k) ^ 2
  have hvSq_eq : vSq = 2 * (1 - u 0) := by
    have h : ∑ k : Fin (m + 1), (u k - e0 k) ^ 2 =
        ∑ k : Fin (m + 1), (u k) ^ 2 - 2 * ∑ k : Fin (m + 1), u k * e0 k +
          ∑ k : Fin (m + 1), (e0 k) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have he1 : ∑ k : Fin (m + 1), u k * e0 k = u 0 := by
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [e0]
      · intro k _ hk; simp [e0, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have he2 : ∑ k : Fin (m + 1), (e0 k) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [e0]
      · intro k _ hk; simp [e0, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [vSq, v]; rw [h, hu_norm, he1, he2]; ring
  change (if vSq = 0 then (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    else Matrix.of fun a b ↦
      (((if a = b then (1 : ℝ) else 0) - (2 / vSq) * v a * v b : ℝ) : ℂ)) i 0 = (u i : ℂ)
  by_cases hv0 : vSq = 0
  · have hvi0 : ∀ k, v k = 0 := fun k ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv0 k (Finset.mem_univ k))
    have hui : u i = e0 i := sub_eq_zero.mp (hvi0 i)
    simp only [hv0, ↓reduceIte, Matrix.one_apply, hui, e0]
    split_ifs <;> simp
  · simp only [hv0, ↓reduceIte, Matrix.of_apply]
    have hreal : (if i = 0 then (1 : ℝ) else 0) - (2 / vSq) * v i * v 0 = u i := by
      have hv0_val : v 0 = u 0 - 1 := by simp [v, e0]
      rw [hvSq_eq, hv0_val]
      have hne : 1 - u 0 ≠ 0 := fun h ↦ hv0 (by rw [hvSq_eq, h]; norm_num)
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, v, e0]; field_simp [hne]; ring
      · simp only [hi0, ↓reduceIte, v, e0]; field_simp [hne]; ring
    exact congrArg Complex.ofReal hreal

/-- **LCU (Linear Combination of Unitaries) Block-Encoding**:
given `m + 1` real weights `w` with `β = ∑ j, |w j| > 0` and unitaries `V : Fin (m + 1) → U(D)`,
constructs `(PREPᴴ ⊗ I) · SELECT · (PREP ⊗ I) ∈ U(Fin (m + 1) × D)` whose top-left block is
EXACTLY `(1 / β) ∑ j, w j • V j`. -/
noncomputable def lcuBlockEncoding {m : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (w : Fin (m + 1) → ℝ)
    (V : Fin (m + 1) → Matrix.unitaryGroup D ℂ) :
    Matrix.unitaryGroup (Fin (m + 1) × D) ℂ := by
  let β : ℝ := ∑ j : Fin (m + 1), |w j|
  let u : Fin (m + 1) → ℝ := fun j ↦ √(|w j| / β)
  let P : Matrix.unitaryGroup (Fin (m + 1)) ℂ := householderPrep u
  let prepI : Matrix.unitaryGroup (Fin (m + 1) × D) ℂ := by
    refine ⟨Matrix.of fun a b ↦ if a.2 = b.2 then P.1 a.1 b.1 else 0, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext a c
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases h2 : a.2 = c.2
    · rw [Finset.sum_comm, Finset.sum_eq_single a.2]
      · simp only [h2, ↓reduceIte]
        have hu := Matrix.mem_unitaryGroup_iff.mp P.2
        have h1 := congrFun (congrFun hu a.1) c.1
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at h1
        rw [h1]
        by_cases h1' : a.1 = c.1 <;> simp [h1', Prod.ext_iff, h2]
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : a ≠ c := fun h ↦ h2 (congrArg Prod.snd h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases had : a.2 = d
      · subst had; simp [Ne.symm h2]
      · simp [had]
  let selectU : Matrix.unitaryGroup (Fin (m + 1) × D) ℂ := by
    refine ⟨Matrix.of fun a b ↦
      if a.1 = b.1 then (if w a.1 < 0 then (-1 : ℂ) else 1) * (V a.1).1 a.2 b.2 else 0, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff]
    ext a c
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases h1 : a.1 = c.1
    · rw [Finset.sum_eq_single a.1]
      · simp only [h1, ↓reduceIte]
        have hsign : (if w c.1 < 0 then (-1 : ℂ) else 1) *
            star (if w c.1 < 0 then (-1 : ℂ) else 1) = 1 := by split_ifs <;> simp
        have hsum : ∑ d : D,
            ((if w c.1 < 0 then (-1 : ℂ) else 1) * (V c.1).1 a.2 d) *
              star ((if w c.1 < 0 then (-1 : ℂ) else 1) * (V c.1).1 c.2 d) =
            ∑ d : D, (V c.1).1 a.2 d * star ((V c.1).1 c.2 d) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [star_mul]
          calc ((if w c.1 < 0 then (-1 : ℂ) else 1) * (V c.1).1 a.2 d) *
                (star ((V c.1).1 c.2 d) * star (if w c.1 < 0 then (-1 : ℂ) else 1))
              = ((if w c.1 < 0 then (-1 : ℂ) else 1) *
                  star (if w c.1 < 0 then (-1 : ℂ) else 1)) *
                ((V c.1).1 a.2 d * star ((V c.1).1 c.2 d)) := by ring
            _ = (V c.1).1 a.2 d * star ((V c.1).1 c.2 d) := by rw [hsign, one_mul]
        rw [hsum]
        have hu := Matrix.mem_unitaryGroup_iff.mp (V c.1).2
        have h2 := congrFun (congrFun hu a.2) c.2
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] at h2
        rw [h2]
        by_cases h2' : a.2 = c.2 <;> simp [h2', Prod.ext_iff, h1]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : a ≠ c := fun h ↦ h1 (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hak : a.1 = k
      · subst hak; simp [Ne.symm h1]
      · simp [hak]
  exact star prepI * selectU * prepI

/-- Exact LCU block-extraction identity:
`blockExtract 0 (lcuBlockEncoding w V).1 = (1 / ∑ |w_j|) • ∑ j, (w_j : ℂ) • (V j).1`. -/
theorem lcuBlockEncoding_blockExtract {m : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (w : Fin (m + 1) → ℝ) (hβ : 0 < ∑ j : Fin (m + 1), |w j|)
    (V : Fin (m + 1) → Matrix.unitaryGroup D ℂ) (d₁ d₂ : D) :
    blockExtract (0 : Fin (m + 1)) (lcuBlockEncoding w V).1 d₁ d₂ =
      ((∑ j : Fin (m + 1), |w j| : ℝ) : ℂ)⁻¹ *
        ∑ j : Fin (m + 1), (w j : ℂ) * (V j).1 d₁ d₂ := by
  set β : ℝ := ∑ j : Fin (m + 1), |w j|
  let u : Fin (m + 1) → ℝ := fun j ↦ √(|w j| / β)
  have hu_norm : ∑ j : Fin (m + 1), (u j) ^ 2 = 1 := by
    have h : ∑ j : Fin (m + 1), (u j) ^ 2 = ∑ j : Fin (m + 1), |w j| / β :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (div_nonneg (abs_nonneg _) hβ.le)
    rw [h, ← Finset.sum_div, div_self hβ.ne']
  simp only [blockExtract_apply, lcuBlockEncoding, Submonoid.coe_mul, Unitary.coe_star,
    Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hinner (j : Fin (m + 1)) (x : D) :
      (∑ k : Fin (m + 1), ∑ y : D,
        star (if y = d₁ then (householderPrep u).1 k 0 else 0) *
          (if k = j then (if w k < 0 then (-1 : ℂ) else 1) * (V k).1 y x else 0)) =
      star ((householderPrep u).1 j 0) *
        ((if w j < 0 then (-1 : ℂ) else 1) * (V j).1 d₁ x) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single d₁]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrew : ∑ j : Fin (m + 1), ∑ x : D,
      (∑ k : Fin (m + 1), ∑ y : D,
        star (if y = d₁ then (householderPrep u).1 k 0 else 0) *
          (if k = j then (if w k < 0 then (-1 : ℂ) else 1) * (V k).1 y x else 0)) *
        (if x = d₂ then (householderPrep u).1 j 0 else 0) =
      ∑ j : Fin (m + 1), ∑ x : D,
        (star ((householderPrep u).1 j 0) *
          ((if w j < 0 then (-1 : ℂ) else 1) * (V j).1 d₁ x)) *
          (if x = d₂ then (householderPrep u).1 j 0 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [hinner j x]
  rw [hrew]
  have hcollapse : ∑ j : Fin (m + 1), ∑ x : D,
      (star ((householderPrep u).1 j 0) *
        ((if w j < 0 then (-1 : ℂ) else 1) * (V j).1 d₁ x)) *
      (if x = d₂ then (householderPrep u).1 j 0 else 0) =
      ∑ j : Fin (m + 1),
        (star ((householderPrep u).1 j 0) *
          ((if w j < 0 then (-1 : ℂ) else 1) * (V j).1 d₁ d₂)) *
        (householderPrep u).1 j 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single d₂]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcollapse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [householderPrep_apply_zero u hu_norm j, Complex.star_def, Complex.conj_ofReal]
  have hu_sq : (u j : ℂ) * (u j : ℂ) = ((|w j| / β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq]
    exact congrArg Complex.ofReal (Real.sq_sqrt (div_nonneg (abs_nonneg _) hβ.le))
  have hsign : (if w j < 0 then (-1 : ℂ) else 1) * ((|w j| : ℝ) : ℂ) = (w j : ℂ) := by
    by_cases hw : w j < 0
    · simp only [hw, ↓reduceIte, abs_of_neg hw, Complex.ofReal_neg]; ring
    · simp only [hw, ↓reduceIte, abs_of_nonneg (not_lt.mp hw)]; ring
  calc (u j : ℂ) * ((if w j < 0 then (-1 : ℂ) else 1) * (V j).1 d₁ d₂) * (u j : ℂ)
      = ((if w j < 0 then (-1 : ℂ) else 1) * ((u j : ℂ) * (u j : ℂ))) * (V j).1 d₁ d₂ := by ring
    _ = ((if w j < 0 then (-1 : ℂ) else 1) * ((((|w j| : ℝ) : ℂ) / (β : ℂ)))) * (V j).1 d₁ d₂ := by
        rw [hu_sq, Complex.ofReal_div]
    _ = (β : ℂ)⁻¹ *
          (((if w j < 0 then (-1 : ℂ) else 1) * ((|w j| : ℝ) : ℂ)) * (V j).1 d₁ d₂) := by ring
    _ = (β : ℂ)⁻¹ * ((w j : ℂ) * (V j).1 d₁ d₂) := by rw [hsign]

end Papers.arxiv_2512_04510

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.SpectralAnalysis

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CBS Constant, Wielandt Inequality, and Schur-Complement Conditioning

Formalization of the Cauchy–Bunyakowski–Schwarz (CBS) constant, Schur-complement Rayleigh-quotient
conditioning bounds, Wielandt inequality, and condition-number bound for approximate
preconditioning in face (`arXiv:2507.00617`, Section 5, Definition 5.3, Lemma 5.4, Theorem 5.5,
and Theorem 5.6) under standard Lean axioms:

1. **CBS subspaces and CBS constant** (Definition 5.3, `theo:cbs`, `main.tex:787-797`):
   subspaces `cbsW1` and `cbsW2`, CBS constant `cbsConstant`, original-coordinate specialization
   `cbsConstantBlocks`, subspace characterization `cbsConstant_eq_sSup_subspaces`, bounds
   `0 ≤ cbsConstant hA < 1`, and off-diagonal Cauchy–Bunyakowski–Schwarz inequality
   `abs_dotProduct_mulVec_le_cbsConstant`.
2. **Schur-complement Rayleigh-quotient conditioning** (Lemma 5.4, `theo:schurcond`,
   `main.tex:800-807`): two-sided bounds `rayleigh_faceSchurComplement_bounds` and
   `rayleigh_faceSchurComplement_bounds_blocks`, sharpness of the upper bound
   `exists_rayleigh_faceSchurComplement_eq_inv_one_sub_cbs_sq`, and sharpness of the lower bound
   `exists_rayleigh_faceSchurComplement_eq_one_of_ker_nontrivial`.
3. **Wielandt inequality and CBS bound** (Theorem 5.5, `theo:wielandt`, `main.tex:813-819`):
   `wielandt_ineq`, condition-number form `wielandt_ineq_l2CondNumber`, and consequences
   `cbsConstant_sq_le_wielandt` and `inv_one_sub_cbsConstant_sq_le`.
4. **Effective conditioning of approximate preconditioning in face** (Theorem 5.6, `theo:precond`,
   `main.tex:825-847`): `effectiveCondNumber_le_cbs`, `effectiveCondNumber_le_via_cbs`, and
   original-coordinate bound `effectiveCondNumberBlocks_le_via_cbs`.
5. **Non-vacuity witness on `Fin 2 ⊕ Fin 1`**: concrete `3 × 3` SPD block matrix exercising
   `cbsConstant`, Lemma 5.4, and Theorem 5.6.

## Main declarations

- `Papers.arxiv_2507_00617.cbsW1`, `Papers.arxiv_2507_00617.cbsW2`,
  `Papers.arxiv_2507_00617.cbsConstant`, `Papers.arxiv_2507_00617.cbsConstantBlocks`,
  `Papers.arxiv_2507_00617.cbsConstant_eq_sSup_subspaces`,
  `Papers.arxiv_2507_00617.cbsConstant_nonneg`,
  `Papers.arxiv_2507_00617.cbsConstant_lt_one`,
  `Papers.arxiv_2507_00617.abs_dotProduct_mulVec_le_cbsConstant`.
- `Papers.arxiv_2507_00617.rayleigh_faceSchurComplement_bounds`,
  `Papers.arxiv_2507_00617.rayleigh_faceSchurComplement_bounds_blocks`,
  `Papers.arxiv_2507_00617.exists_rayleigh_faceSchurComplement_eq_inv_one_sub_cbs_sq`,
  `Papers.arxiv_2507_00617.exists_rayleigh_faceSchurComplement_eq_one_of_ker_nontrivial`.
- `Papers.arxiv_2507_00617.wielandt_ineq`,
  `Papers.arxiv_2507_00617.wielandt_ineq_l2CondNumber`,
  `Papers.arxiv_2507_00617.cbsConstant_sq_le_wielandt`,
  `Papers.arxiv_2507_00617.inv_one_sub_cbsConstant_sq_le`.
- `Papers.arxiv_2507_00617.effectiveCondNumber_le_cbs`,
  `Papers.arxiv_2507_00617.effectiveCondNumber_le_via_cbs`,
  `Papers.arxiv_2507_00617.effectiveCondNumberBlocks_le_via_cbs`.
- `Papers.arxiv_2507_00617.exists_fin2_fin1_cbs_conditioning_witness`.
-/

public section

namespace Papers.arxiv_2507_00617

open Matrix Set

section CBSConstant

private lemma transpose_eq_of_fromBlocks_posDef {F A : Type*}
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    A_FA = A_AFᵀ := by
  have hsymm : (fromBlocks A_FF A_FA A_AF A_AA)ᵀ = fromBlocks A_FF A_FA A_AF A_AA :=
    hA.isHermitian.isSymm.eq
  rw [fromBlocks_transpose] at hsymm
  ext i j
  exact (congrFun (congrFun hsymm (Sum.inl i)) (Sum.inr j)).symm

private lemma dotProduct_elim_fromBlocks_inl_inl {F A : Type*} [Fintype F] [Fintype A]
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (vF : F → ℝ) :
    Sum.elim vF (0 : A → ℝ) ⬝ᵥ
        (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim vF (0 : A → ℝ)) =
      vF ⬝ᵥ (A_FF *ᵥ vF) := by
  simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type]

private lemma dotProduct_elim_fromBlocks_inr_inr {F A : Type*} [Fintype F] [Fintype A]
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (vA : A → ℝ) :
    Sum.elim (0 : F → ℝ) vA ⬝ᵥ
        (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim (0 : F → ℝ) vA) =
      vA ⬝ᵥ (A_AA *ᵥ vA) := by
  simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type]

private lemma dotProduct_elim_fromBlocks_inl_inr {F A : Type*} [Fintype F] [Fintype A]
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (vF : F → ℝ) (vA : A → ℝ) :
    Sum.elim vF (0 : A → ℝ) ⬝ᵥ
        (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim (0 : F → ℝ) vA) =
      vF ⬝ᵥ (A_FA *ᵥ vA) := by
  simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type]

private lemma dotProduct_mulVec_pos_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv

private lemma dotProduct_mulVec_nonneg_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix n m ℝ) (u : m → ℝ) (v : n → ℝ) :
    v ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (Bᵀ *ᵥ v) := by
  rw [dotProduct_mulVec, dotProduct_comm, mulVec_transpose]

private lemma cauchySchwarz_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (u v : ι → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hd : 0 < v ⬝ᵥ (M *ᵥ v) := dotProduct_mulVec_pos_of_posDef hM hv
    set a := u ⬝ᵥ (M *ᵥ u)
    set b := u ⬝ᵥ (M *ᵥ v)
    set d := v ⬝ᵥ (M *ᵥ v)
    set t := -(b / d)
    have hvu : v ⬝ᵥ (M *ᵥ u) = b := by
      rw [dotProduct_transpose_mulVec, hM.isHermitian.isSymm.eq]
    have hnn : 0 ≤ (u + t • v) ⬝ᵥ (M *ᵥ (u + t • v)) :=
      dotProduct_mulVec_nonneg_of_posDef hM (u + t • v)
    have hexpand : (u + t • v) ⬝ᵥ (M *ᵥ (u + t • v)) = a + 2 * t * b + t ^ 2 * d := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, a, b, d, hvu]
      ring
    have hid : a + 2 * t * b + t ^ 2 * d = a - b ^ 2 / d := by
      simp only [t]; field_simp; ring
    rw [hexpand, hid] at hnn
    exact (div_le_iff₀ hd).mp (sub_nonneg.mp hnn)

private lemma abs_dotProduct_mulVec_lt_sqrt_of_fromBlocks_posDef {F A : Type*} [Fintype F]
    [Fintype A] {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ}
    {A_AA : Matrix A A ℝ} (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef)
    {vF : F → ℝ} (hvF : vF ≠ 0) {vA : A → ℝ} (hvA : vA ≠ 0) :
    |vF ⬝ᵥ (A_FA *ᵥ vA)| < Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
  have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
  have hd : 0 < vA ⬝ᵥ (A_AA *ᵥ vA) := dotProduct_mulVec_pos_of_posDef hAA hvA
  set a := vF ⬝ᵥ (A_FF *ᵥ vF)
  set b := vF ⬝ᵥ (A_FA *ᵥ vA)
  set d := vA ⬝ᵥ (A_AA *ᵥ vA)
  set t := -(b / d)
  set w : F ⊕ A → ℝ := Sum.elim vF (t • vA)
  have hw : w ≠ 0 := fun h0 ↦ hvF (funext fun i ↦ by simpa [w] using congrFun h0 (Sum.inl i))
  have hpos := dotProduct_mulVec_pos_of_posDef hA hw
  have hFA : A_FA = A_AFᵀ := transpose_eq_of_fromBlocks_posDef hA
  have hAF : vA ⬝ᵥ (A_AF *ᵥ vF) = b := by rw [dotProduct_transpose_mulVec, ← hFA]
  have hexpand : w ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ w) = a + 2 * t * b + t ^ 2 * d := by
    have hmul : fromBlocks A_FF A_FA A_AF A_AA *ᵥ w =
        Sum.elim (A_FF *ᵥ vF + t • (A_FA *ᵥ vA)) (A_AF *ᵥ vF + t • (A_AA *ᵥ vA)) := by
      simp [w, fromBlocks_mulVec, Matrix.mulVec_smul]
    rw [hmul]
    simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ x : F, vF x * ((A_FF *ᵥ vF) x + t * (A_FA *ᵥ vA) x)) = a + t * b := by
      calc (∑ x : F, vF x * ((A_FF *ᵥ vF) x + t * (A_FA *ᵥ vA) x))
          = ∑ x : F, (vF x * (A_FF *ᵥ vF) x + t * (vF x * (A_FA *ᵥ vA) x)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = a + t * b := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have h2 : (∑ x : A, t * vA x * ((A_AF *ᵥ vF) x + t * (A_AA *ᵥ vA) x)) = t * b + t ^ 2 * d := by
      calc (∑ x : A, t * vA x * ((A_AF *ᵥ vF) x + t * (A_AA *ᵥ vA) x))
          = ∑ x : A, (t * (vA x * (A_AF *ᵥ vF) x) + t ^ 2 * (vA x * (A_AA *ᵥ vA) x)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = t * (∑ x : A, vA x * (A_AF *ᵥ vF) x) + t ^ 2 * (∑ x : A, vA x * (A_AA *ᵥ vA) x) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = t * (vA ⬝ᵥ (A_AF *ᵥ vF)) + t ^ 2 * d := rfl
        _ = t * b + t ^ 2 * d := by rw [hAF]
    rw [h1, h2]; ring
  have hid : a + 2 * t * b + t ^ 2 * d = a - b ^ 2 / d := by simp only [t]; field_simp; ring
  rw [hexpand, hid] at hpos
  have hsq : b ^ 2 < a * d := (div_lt_iff₀ hd).mp (sub_pos.mp hpos)
  rw [← Real.sqrt_sq (abs_nonneg b), sq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq

/-- First CBS subspace $W_1 = \{ (v_{\mathcal{F}}, 0)^T \}$ in `F ⊕ A → ℝ`
(`arXiv:2507.00617`, Section 5, Definition 5.3, `theo:cbs`). -/
@[expose] def cbsW1 (F A : Type*) : Submodule ℝ (F ⊕ A → ℝ) where
  carrier := {w | ∃ vF : F → ℝ, w = Sum.elim vF (0 : A → ℝ)}
  add_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₁ + v₂, by ext (i | j) <;> simp⟩
  zero_mem' := ⟨(0 : F → ℝ), by ext (i | j) <;> rfl⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, by ext (i | j) <;> simp⟩

theorem cbsW1_def (F A : Type*) :
    (cbsW1 F A : Set (F ⊕ A → ℝ)) = {w | ∃ vF : F → ℝ, w = Sum.elim vF (0 : A → ℝ)} := rfl

theorem mem_cbsW1_iff (F A : Type*) (w : F ⊕ A → ℝ) :
    w ∈ cbsW1 F A ↔ ∃ vF : F → ℝ, w = Sum.elim vF (0 : A → ℝ) := Iff.rfl

@[simp]
theorem sum_elim_zero_mem_cbsW1 {F A : Type*} (vF : F → ℝ) :
    Sum.elim vF (0 : A → ℝ) ∈ cbsW1 F A := ⟨vF, rfl⟩

/-- Second CBS subspace $W_2 = \{ (0, v_{\mathcal{A}})^T \}$ in `F ⊕ A → ℝ`
(`arXiv:2507.00617`, Section 5, Definition 5.3, `theo:cbs`). -/
@[expose] def cbsW2 (F A : Type*) : Submodule ℝ (F ⊕ A → ℝ) where
  carrier := {w | ∃ vA : A → ℝ, w = Sum.elim (0 : F → ℝ) vA}
  add_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₁ + v₂, by ext (i | j) <;> simp⟩
  zero_mem' := ⟨(0 : A → ℝ), by ext (i | j) <;> rfl⟩
  smul_mem' := by rintro c _ ⟨v, rfl⟩; exact ⟨c • v, by ext (i | j) <;> simp⟩

theorem cbsW2_def (F A : Type*) :
    (cbsW2 F A : Set (F ⊕ A → ℝ)) = {w | ∃ vA : A → ℝ, w = Sum.elim (0 : F → ℝ) vA} := rfl

theorem mem_cbsW2_iff (F A : Type*) (w : F ⊕ A → ℝ) :
    w ∈ cbsW2 F A ↔ ∃ vA : A → ℝ, w = Sum.elim (0 : F → ℝ) vA := Iff.rfl

@[simp]
theorem zero_sum_elim_mem_cbsW2 {F A : Type*} (vA : A → ℝ) :
    Sum.elim (0 : F → ℝ) vA ∈ cbsW2 F A := ⟨vA, rfl⟩

/-- The Cauchy–Bunyakowski–Schwarz (CBS) constant $\gamma$ between the free block and the active
block of a symmetric positive definite block matrix `fromBlocks A_FF A_FA A_AF A_AA`
(`arXiv:2507.00617`, Section 5, Definition 5.3, `theo:cbs`). -/
@[expose] noncomputable def cbsConstant
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (_hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) : ℝ :=
  sSup {r : ℝ | ∃ (vF : F → ℝ) (vA : A → ℝ), vF ≠ 0 ∧ vA ≠ 0 ∧
    r = (Sum.elim vF 0 ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim 0 vA)) /
      Real.sqrt ((Sum.elim vF 0 ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim vF 0)) *
        (Sum.elim 0 vA ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim 0 vA)))}

theorem cbsConstant_def
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    cbsConstant hA =
      sSup {r : ℝ | ∃ (vF : F → ℝ) (vA : A → ℝ), vF ≠ 0 ∧ vA ≠ 0 ∧
        r = (Sum.elim vF 0 ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim 0 vA)) /
          Real.sqrt ((Sum.elim vF 0 ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim vF 0)) *
            (Sum.elim 0 vA ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim 0 vA)))} := rfl

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- Original-coordinate CBS constant between the free and active blocks of `A` at `x ∈ boxSet l u`
(`arXiv:2507.00617`, Section 5, Definition 5.3, `theo:cbs`). -/
@[expose] noncomputable def cbsConstantBlocks
    {ι : Type*} [Fintype ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : ℝ :=
  cbsConstant (posDef_fromBlocks_freeActive hx hA)

theorem cbsConstantBlocks_def
    {ι : Type*} [Fintype ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    cbsConstantBlocks hx hA = cbsConstant (posDef_fromBlocks_freeActive hx hA) := rfl

/-- Subspace characterization of `cbsConstant` over nonzero vectors `w₁ ∈ cbsW1 F A` and
`w₂ ∈ cbsW2 F A` (`arXiv:2507.00617`, Section 5, Definition 5.3, `theo:cbs`). -/
theorem cbsConstant_eq_sSup_subspaces
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    cbsConstant hA =
      sSup {r : ℝ | ∃ w₁ ∈ cbsW1 F A, ∃ w₂ ∈ cbsW2 F A, w₁ ≠ 0 ∧ w₂ ≠ 0 ∧
        r = (w₁ ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ w₂)) /
          Real.sqrt ((w₁ ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ w₁)) *
            (w₂ ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ w₂)))} := by
  rw [cbsConstant_def]; congr 1; ext r; constructor
  · rintro ⟨vF, vA, hvF, hvA, rfl⟩
    exact ⟨Sum.elim vF 0, sum_elim_zero_mem_cbsW1 vF, Sum.elim 0 vA, zero_sum_elim_mem_cbsW2 vA,
      fun h0 ↦ hvF (funext fun i ↦ by simpa using congrFun h0 (Sum.inl i)),
      fun h0 ↦ hvA (funext fun j ↦ by simpa using congrFun h0 (Sum.inr j)), rfl⟩
  · rintro ⟨w₁, ⟨vF, rfl⟩, w₂, ⟨vA, rfl⟩, hw₁, hw₂, rfl⟩
    exact ⟨vF, vA, fun h0 ↦ hw₁ (by subst h0; ext (i | j) <;> simp),
      fun h0 ↦ hw₂ (by subst h0; ext (i | j) <;> simp), rfl⟩

private lemma cbsConstant_eq_sSup_reduced
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    cbsConstant hA =
      sSup {r : ℝ | ∃ (vF : F → ℝ) (vA : A → ℝ), vF ≠ 0 ∧ vA ≠ 0 ∧
        r = (vF ⬝ᵥ (A_FA *ᵥ vA)) /
          Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA)))} := by
  rw [cbsConstant_def]; congr 1; ext r
  simp only [dotProduct_elim_fromBlocks_inl_inr, dotProduct_elim_fromBlocks_inl_inl,
    dotProduct_elim_fromBlocks_inr_inr]

private lemma cbsQuotient_bddAbove
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    BddAbove {r : ℝ | ∃ (vF : F → ℝ) (vA : A → ℝ), vF ≠ 0 ∧ vA ≠ 0 ∧
      r = (vF ⬝ᵥ (A_FA *ᵥ vA)) /
        Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA)))} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨vF, vA, hvF, hvA, rfl⟩
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
  have hden := Real.sqrt_pos.mpr (mul_pos (dotProduct_mulVec_pos_of_posDef hFF hvF)
    (dotProduct_mulVec_pos_of_posDef hAA hvA))
  exact (div_le_one hden).mpr
    ((le_abs_self _).trans (abs_dotProduct_mulVec_lt_sqrt_of_fromBlocks_posDef hA hvF hvA).le)

private lemma cbsQuotient_scale
    {F A : Type*} [Fintype F] [Fintype A]
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AA : Matrix A A ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (vF : F → ℝ) (vA : A → ℝ) :
    ((α • vF) ⬝ᵥ (A_FA *ᵥ (β • vA))) /
        Real.sqrt (((α • vF) ⬝ᵥ (A_FF *ᵥ (α • vF))) *
          ((β • vA) ⬝ᵥ (A_AA *ᵥ (β • vA)))) =
      (vF ⬝ᵥ (A_FA *ᵥ vA)) / Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
  have hnum : (α • vF) ⬝ᵥ (A_FA *ᵥ (β • vA)) = (α * β) * (vF ⬝ᵥ (A_FA *ᵥ vA)) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hprod : ((α • vF) ⬝ᵥ (A_FF *ᵥ (α • vF))) * ((β • vA) ⬝ᵥ (A_AA *ᵥ (β • vA))) =
      (α * β) ^ 2 * ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [hnum, hprod, Real.sqrt_mul (sq_nonneg (α * β)), Real.sqrt_sq (mul_pos hα hβ).le]
  exact mul_div_mul_left _ _ (mul_pos hα hβ).ne'

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have h' : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert has
    rw [h']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Continuous (fun p : (m → ℝ) × (n → ℝ) ↦ p.1 ⬝ᵥ (M *ᵥ p.2)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finset_sum_real Finset.univ _ fun i _ ↦
    (continuous_apply i |>.comp continuous_fst).mul
      (continuous_finset_sum_real Finset.univ _ fun j _ ↦
        continuous_const.mul (continuous_apply j |>.comp continuous_snd))

private lemma ne_zero_of_mem_sphere_one {E : Type*} [NormedAddCommGroup E] {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) : u ≠ 0 := fun h0 ↦ by
  have hnorm := mem_sphere_zero_iff_norm.mp hu; simp [h0] at hnorm

private lemma exists_cbsConstant_attained
    {F A : Type*} [Fintype F] [Fintype A] [Nonempty F] [Nonempty A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    ∃ (vF : F → ℝ) (vA : A → ℝ), vF ≠ 0 ∧ vA ≠ 0 ∧
      cbsConstant hA = (vF ⬝ᵥ (A_FA *ᵥ vA)) /
        Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
  classical
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
  let g : (F → ℝ) × (A → ℝ) → ℝ := fun p ↦
    (p.1 ⬝ᵥ (A_FA *ᵥ p.2)) / Real.sqrt ((p.1 ⬝ᵥ (A_FF *ᵥ p.1)) * (p.2 ⬝ᵥ (A_AA *ᵥ p.2)))
  let SF : Set (F → ℝ) := Metric.sphere (0 : F → ℝ) 1
  let SA : Set (A → ℝ) := Metric.sphere (0 : A → ℝ) 1
  have hSF_ne : SF.Nonempty := ⟨Pi.single (Classical.arbitrary F) 1, by simp [SF, Pi.norm_single]⟩
  have hSA_ne : SA.Nonempty := ⟨Pi.single (Classical.arbitrary A) 1, by simp [SA, Pi.norm_single]⟩
  have hnum_cont : Continuous (fun p : (F → ℝ) × (A → ℝ) ↦ p.1 ⬝ᵥ (A_FA *ᵥ p.2)) :=
    continuous_dotProduct_mulVec A_FA
  have hden_cont : Continuous (fun p : (F → ℝ) × (A → ℝ) ↦
      Real.sqrt ((p.1 ⬝ᵥ (A_FF *ᵥ p.1)) * (p.2 ⬝ᵥ (A_AA *ᵥ p.2)))) :=
    Continuous.sqrt (Continuous.mul
      ((continuous_dotProduct_mulVec A_FF).comp (continuous_fst.prodMk continuous_fst))
      ((continuous_dotProduct_mulVec A_AA).comp (continuous_snd.prodMk continuous_snd)))
  have hg_cont : ContinuousOn g (SF ×ˢ SA) :=
    ContinuousOn.div hnum_cont.continuousOn hden_cont.continuousOn fun p hp ↦
      (Real.sqrt_pos.mpr (mul_pos
        (dotProduct_mulVec_pos_of_posDef hFF (ne_zero_of_mem_sphere_one hp.1))
        (dotProduct_mulVec_pos_of_posDef hAA (ne_zero_of_mem_sphere_one hp.2)))).ne'
  obtain ⟨⟨vF₀, vA₀⟩, hv_mem, hv_max⟩ :=
    ((isCompact_sphere (0 : F → ℝ) 1).prod (isCompact_sphere (0 : A → ℝ) 1)).exists_isMaxOn
      (hSF_ne.prod hSA_ne) hg_cont
  have hvF₀ : vF₀ ≠ 0 := ne_zero_of_mem_sphere_one hv_mem.1
  have hvA₀ : vA₀ ≠ 0 := ne_zero_of_mem_sphere_one hv_mem.2
  refine ⟨vF₀, vA₀, hvF₀, hvA₀, ?_⟩
  rw [cbsConstant_eq_sSup_reduced hA]
  refine le_antisymm ?_ (le_csSup (cbsQuotient_bddAbove hA) ⟨vF₀, vA₀, hvF₀, hvA₀, rfl⟩)
  refine csSup_le ⟨g (vF₀, vA₀), vF₀, vA₀, hvF₀, hvA₀, rfl⟩ ?_
  rintro _ ⟨vF, vA, hvF, hvA, rfl⟩
  have huF : ‖vF‖⁻¹ • vF ∈ SF := by
    simp [SF, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvF)]
  have huA : ‖vA‖⁻¹ • vA ∈ SA := by
    simp [SA, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvA)]
  rw [← cbsQuotient_scale A_FF A_FA A_AA (inv_pos.mpr (norm_pos_iff.mpr hvF))
    (inv_pos.mpr (norm_pos_iff.mpr hvA)) vF vA]
  exact hv_max (Set.mk_mem_prod huF huA)

private lemma cbsConstant_eq_zero_of_not_nonempty
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) (h : ¬ Nonempty F ∨ ¬ Nonempty A) :
    cbsConstant hA = 0 := by
  rw [cbsConstant_eq_sSup_reduced hA]
  have hempty : {r : ℝ | ∃ (vF : F → ℝ) (vA : A → ℝ), vF ≠ 0 ∧ vA ≠ 0 ∧
      r = (vF ⬝ᵥ (A_FA *ᵥ vA)) /
        Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA)))} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro vF vA hvF hvA _
    rcases h with hF | hA_ne
    · have : IsEmpty F := not_nonempty_iff.mp hF; exact hvF (Subsingleton.elim vF 0)
    · have : IsEmpty A := not_nonempty_iff.mp hA_ne; exact hvA (Subsingleton.elim vA 0)
  rw [hempty, Real.sSup_empty]

/-- Nonnegativity of the CBS constant: `0 ≤ cbsConstant hA`
(`arXiv:2507.00617`, Section 5, `main.tex:849`). -/
theorem cbsConstant_nonneg
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    0 ≤ cbsConstant hA := by
  by_cases h : Nonempty F ∧ Nonempty A
  · obtain ⟨⟨i⟩, ⟨j⟩⟩ := h
    classical
    let vF : F → ℝ := Pi.single i 1
    let vA : A → ℝ := Pi.single j 1
    have hvF : vF ≠ 0 := fun h0 ↦ by simpa [vF] using congrFun h0 i
    have hvA : vA ≠ 0 := fun h0 ↦ by simpa [vA] using congrFun h0 j
    rw [cbsConstant_eq_sSup_reduced hA]
    set r := (vF ⬝ᵥ (A_FA *ᵥ vA)) /
      Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA)))
    rcases le_total 0 r with hr | hr
    · exact hr.trans (le_csSup (cbsQuotient_bddAbove hA) ⟨vF, vA, hvF, hvA, rfl⟩)
    · have hneg : -r = ((-vF) ⬝ᵥ (A_FA *ᵥ vA)) /
          Real.sqrt (((-vF) ⬝ᵥ (A_FF *ᵥ (-vF))) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
        simp only [r, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, neg_div]
      exact (neg_nonneg.mpr hr).trans
        (le_csSup (cbsQuotient_bddAbove hA) ⟨-vF, vA, neg_ne_zero.mpr hvF, hvA, hneg⟩)
  · rw [cbsConstant_eq_zero_of_not_nonempty hA (not_and_or.mp h)]

/-- Strict upper bound on the CBS constant for a symmetric positive definite block matrix:
`cbsConstant hA < 1` (`arXiv:2507.00617`, Section 5, `main.tex:849`). -/
theorem cbsConstant_lt_one
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    cbsConstant hA < 1 := by
  by_cases h : Nonempty F ∧ Nonempty A
  · obtain ⟨hF, hA_ne⟩ := h
    obtain ⟨vF, vA, hvF, hvA, heq⟩ := exists_cbsConstant_attained hA
    have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
    have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
    have hden : 0 < Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) :=
      Real.sqrt_pos.mpr (mul_pos (dotProduct_mulVec_pos_of_posDef hFF hvF)
        (dotProduct_mulVec_pos_of_posDef hAA hvA))
    rw [heq]
    exact (div_lt_one hden).mpr
      ((le_abs_self _).trans_lt (abs_dotProduct_mulVec_lt_sqrt_of_fromBlocks_posDef hA hvF hvA))
  · rw [cbsConstant_eq_zero_of_not_nonempty hA (not_and_or.mp h)]
    exact zero_lt_one

/-- Strengthened Cauchy–Bunyakowski–Schwarz inequality for the off-diagonal coupling block:
$|v_{\mathcal{F}}^T A_{\mathcal{F}\mathcal{A}} v_{\mathcal{A}}| \le \gamma
\sqrt{(v_{\mathcal{F}}^T A_{\mathcal{F}\mathcal{F}} v_{\mathcal{F}})
(v_{\mathcal{A}}^T A_{\mathcal{A}\mathcal{A}} v_{\mathcal{A}})}$
(`arXiv:2507.00617`, Section 5, Definition 5.3). -/
theorem abs_dotProduct_mulVec_le_cbsConstant
    {F A : Type*} [Fintype F] [Fintype A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) (vF : F → ℝ) (vA : A → ℝ) :
    |vF ⬝ᵥ (A_FA *ᵥ vA)| ≤
      cbsConstant hA * Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
  by_cases hvF : vF = 0
  · subst hvF; simp
  · by_cases hvA : vA = 0
    · subst hvA; simp
    · have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
      have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
      have hden : 0 < Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) :=
        Real.sqrt_pos.mpr (mul_pos (dotProduct_mulVec_pos_of_posDef hFF hvF)
          (dotProduct_mulVec_pos_of_posDef hAA hvA))
      have hpos : (vF ⬝ᵥ (A_FA *ᵥ vA)) /
          Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) ≤ cbsConstant hA := by
        rw [cbsConstant_eq_sSup_reduced hA]
        exact le_csSup (cbsQuotient_bddAbove hA) ⟨vF, vA, hvF, hvA, rfl⟩
      have hneg : (-(vF ⬝ᵥ (A_FA *ᵥ vA))) /
          Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) ≤ cbsConstant hA := by
        rw [cbsConstant_eq_sSup_reduced hA]
        have heq : (-(vF ⬝ᵥ (A_FA *ᵥ vA))) /
            Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) =
            ((-vF) ⬝ᵥ (A_FA *ᵥ vA)) /
              Real.sqrt (((-vF) ⬝ᵥ (A_FF *ᵥ (-vF))) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
          simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
        exact le_csSup (cbsQuotient_bddAbove hA) ⟨-vF, vA, neg_ne_zero.mpr hvF, hvA, heq⟩
      have h1 : vF ⬝ᵥ (A_FA *ᵥ vA) ≤
          cbsConstant hA * Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) :=
        (div_le_iff₀ hden).mp hpos
      have h2 : -(vF ⬝ᵥ (A_FA *ᵥ vA)) ≤
          cbsConstant hA * Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) :=
        (div_le_iff₀ hden).mp hneg
      exact abs_le.mpr ⟨by linarith, h1⟩

end CBSConstant

section SchurComplementConditioning

private lemma schurComplement_quadForm_eq
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) (vF : F → ℝ) :
    let vA := A_AA⁻¹ *ᵥ (A_AF *ᵥ vF)
    vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF) =
      vF ⬝ᵥ (A_FF *ᵥ vF) - vA ⬝ᵥ (A_AA *ᵥ vA) ∧
    vF ⬝ᵥ (A_FA *ᵥ vA) = vA ⬝ᵥ (A_AA *ᵥ vA) := by
  have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
  have hAA_mul : A_AA * A_AA⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A_AA ((Matrix.isUnit_iff_isUnit_det A_AA).mp hAA.isUnit)
  have hFA : A_FA = A_AFᵀ := transpose_eq_of_fromBlocks_posDef hA
  set vA : A → ℝ := A_AA⁻¹ *ᵥ (A_AF *ᵥ vF)
  have hvA_eq : A_AA *ᵥ vA = A_AF *ᵥ vF := by
    dsimp only [vA]
    rw [Matrix.mulVec_mulVec, hAA_mul, Matrix.one_mulVec]
  have hcross : vF ⬝ᵥ (A_FA *ᵥ vA) = vA ⬝ᵥ (A_AA *ᵥ vA) := by
    rw [dotProduct_transpose_mulVec, hFA, Matrix.transpose_transpose, ← hvA_eq,
      dotProduct_transpose_mulVec, hAA.isHermitian.isSymm.eq]
  have hschur : vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF) =
      vF ⬝ᵥ (A_FF *ᵥ vF) - vA ⬝ᵥ (A_AA *ᵥ vA) := by
    rw [faceSchurComplement_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change vF ⬝ᵥ (A_FF *ᵥ vF) - vF ⬝ᵥ (A_FA *ᵥ vA) =
      vF ⬝ᵥ (A_FF *ᵥ vF) - vA ⬝ᵥ (A_AA *ᵥ vA)
    rw [hcross]
  exact ⟨hschur, hcross⟩

/-- **Lemma 5.4 (`theo:schurcond`, `main.tex:800-807`)**: for every nonzero $v_{\mathcal{F}}$,
$$1 \le \frac{v_{\mathcal{F}}^T A_{\mathcal{F}\mathcal{F}} v_{\mathcal{F}}}
{v_{\mathcal{F}}^T S v_{\mathcal{F}}} \le \frac{1}{1 - \gamma^2}.$$ -/
theorem rayleigh_faceSchurComplement_bounds
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) {vF : F → ℝ} (hvF : vF ≠ 0) :
    1 ≤ (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) ∧
      (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) ≤
        1 / (1 - (cbsConstant hA) ^ 2) := by
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
  have hS : (faceSchurComplement A_FF A_FA A_AF A_AA).PosDef := posDef_faceSchurComplement hA
  have hS_pos : 0 < vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF) :=
    dotProduct_mulVec_pos_of_posDef hS hvF
  have hF_pos : 0 < vF ⬝ᵥ (A_FF *ᵥ vF) := dotProduct_mulVec_pos_of_posDef hFF hvF
  obtain ⟨hschur, hcross⟩ := schurComplement_quadForm_eq hA vF
  set vA : A → ℝ := A_AA⁻¹ *ᵥ (A_AF *ᵥ vF)
  have hvA_nn : 0 ≤ vA ⬝ᵥ (A_AA *ᵥ vA) := dotProduct_mulVec_nonneg_of_posDef hAA vA
  have h1 : 1 ≤ (vF ⬝ᵥ (A_FF *ᵥ vF)) /
      (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) :=
    (one_le_div hS_pos).mpr (by linarith)
  have hcbs_bound : vA ⬝ᵥ (A_AA *ᵥ vA) ≤ (cbsConstant hA) ^ 2 * (vF ⬝ᵥ (A_FF *ᵥ vF)) := by
    by_cases hvA_0 : vA ⬝ᵥ (A_AA *ᵥ vA) = 0
    · rw [hvA_0]; exact mul_nonneg (sq_nonneg _) hF_pos.le
    · have hvA_pos : 0 < vA ⬝ᵥ (A_AA *ᵥ vA) := lt_of_le_of_ne hvA_nn (Ne.symm hvA_0)
      have hcbs := abs_dotProduct_mulVec_le_cbsConstant hA vF vA
      rw [hcross, abs_of_nonneg hvA_nn] at hcbs
      have hsq := pow_le_pow_left₀ hvA_nn hcbs 2
      rw [mul_pow, Real.sq_sqrt (mul_pos hF_pos hvA_pos).le] at hsq
      exact le_of_mul_le_mul_right (by nlinarith) hvA_pos
  have hden_ge : (1 - (cbsConstant hA) ^ 2) * (vF ⬝ᵥ (A_FF *ᵥ vF)) ≤
      vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF) := by rw [hschur]; linarith
  have hγ_nn := cbsConstant_nonneg hA
  have hγ_lt := cbsConstant_lt_one hA
  have h1mγ_pos : 0 < 1 - (cbsConstant hA) ^ 2 := by nlinarith
  exact ⟨h1, by rw [div_le_div_iff₀ hS_pos h1mγ_pos, one_mul]; linarith⟩

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- Original-coordinate form of Lemma 5.4 (`theo:schurcond`, `main.tex:800-807`) at
`x ∈ boxSet l u`. -/
theorem rayleigh_faceSchurComplement_bounds_blocks
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {vF : FreeIdx l u x → ℝ} (hvF : vF ≠ 0) :
    1 ≤ (vF ⬝ᵥ (freeFreeBlock l u x A *ᵥ vF)) /
        (vF ⬝ᵥ (faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A) *ᵥ vF)) ∧
      (vF ⬝ᵥ (freeFreeBlock l u x A *ᵥ vF)) /
        (vF ⬝ᵥ (faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A) *ᵥ vF)) ≤
        1 / (1 - (cbsConstantBlocks hx hA) ^ 2) :=
  rayleigh_faceSchurComplement_bounds (posDef_fromBlocks_freeActive hx hA) hvF

/-- Sharpness of the right-hand inequality in Lemma 5.4 (`theo:schurcond`, `main.tex:806`):
there exists $v_{\mathcal{F}} \neq 0$ attaining $1 / (1 - \gamma^2)$. -/
theorem exists_rayleigh_faceSchurComplement_eq_inv_one_sub_cbs_sq
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq A] [Nonempty F]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    ∃ vF : F → ℝ, vF ≠ 0 ∧
      (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) =
        1 / (1 - (cbsConstant hA) ^ 2) := by
  classical
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
  obtain ⟨i⟩ := ‹Nonempty F›
  by_cases hA_ne : Nonempty A
  · obtain ⟨vF, vA, hvF, hvA, heq⟩ := exists_cbsConstant_attained hA
    by_cases hγ : cbsConstant hA = 0
    · have hFA0 : A_FA = 0 := by
        ext r c
        have h := abs_dotProduct_mulVec_le_cbsConstant hA (Pi.single r 1) (Pi.single c 1)
        rw [hγ, zero_mul, abs_nonpos_iff] at h
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
      have hAF0 : A_AF = 0 := by
        have hFA := transpose_eq_of_fromBlocks_posDef hA
        rw [hFA0] at hFA
        exact Matrix.transpose_eq_zero.mp hFA.symm
      have hS_eq : faceSchurComplement A_FF A_FA A_AF A_AA = A_FF := by
        simp [faceSchurComplement_def, hFA0, hAF0]
      have hpi_ne : (Pi.single i (1 : ℝ) : F → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 i
      have hF_pos := dotProduct_mulVec_pos_of_posDef hFF hpi_ne
      refine ⟨Pi.single i 1, hpi_ne, ?_⟩
      rw [hS_eq, hγ, div_self hF_pos.ne']; norm_num
    · have hγ_pos : 0 < cbsConstant hA := lt_of_le_of_ne (cbsConstant_nonneg hA) (Ne.symm hγ)
      have hF_pos : 0 < vF ⬝ᵥ (A_FF *ᵥ vF) := dotProduct_mulVec_pos_of_posDef hFF hvF
      have hA_pos : 0 < vA ⬝ᵥ (A_AA *ᵥ vA) := dotProduct_mulVec_pos_of_posDef hAA hvA
      have hden : 0 < Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) :=
        Real.sqrt_pos.mpr (mul_pos hF_pos hA_pos)
      have hnum_pos : 0 < vF ⬝ᵥ (A_FA *ᵥ vA) := by
        rw [heq] at hγ_pos; exact (div_pos_iff_of_pos_right hden).mp hγ_pos
      set wStar : A → ℝ := A_AA⁻¹ *ᵥ (A_AF *ᵥ vF)
      have hFA : A_FA = A_AFᵀ := transpose_eq_of_fromBlocks_posDef hA
      have hAA_mul : A_AA * A_AA⁻¹ = 1 :=
        Matrix.mul_nonsing_inv A_AA ((Matrix.isUnit_iff_isUnit_det A_AA).mp hAA.isUnit)
      have hAA_w : A_AA *ᵥ wStar = A_AF *ᵥ vF := by
        dsimp only [wStar]; rw [Matrix.mulVec_mulVec, hAA_mul, Matrix.one_mulVec]
      obtain ⟨hschur, hcross⟩ := schurComplement_quadForm_eq hA vF
      have hwStar_ne : wStar ≠ 0 := fun h0 ↦ by
        have hAF0 : A_AF *ᵥ vF = 0 := by rw [← hAA_w, h0, Matrix.mulVec_zero]
        have hnum0 : vF ⬝ᵥ (A_FA *ᵥ vA) = 0 := by
          rw [dotProduct_transpose_mulVec, hFA, Matrix.transpose_transpose, hAF0, dotProduct_zero]
        linarith
      have hwStar_pos : 0 < wStar ⬝ᵥ (A_AA *ᵥ wStar) :=
        dotProduct_mulVec_pos_of_posDef hAA hwStar_ne
      have hvA_dot : vF ⬝ᵥ (A_FA *ᵥ vA) = wStar ⬝ᵥ (A_AA *ᵥ vA) := by
        rw [dotProduct_transpose_mulVec, hFA, Matrix.transpose_transpose, ← hAA_w,
          dotProduct_transpose_mulVec, hAA.isHermitian.isSymm.eq]
      have hcs := cauchySchwarz_posDef hAA wStar vA
      rw [← hvA_dot] at hcs
      have hγ_le_w : (cbsConstant hA) ^ 2 ≤ (wStar ⬝ᵥ (A_AA *ᵥ wStar)) / (vF ⬝ᵥ (A_FF *ᵥ vF)) := by
        have hγ_sq : (cbsConstant hA) ^ 2 =
            (vF ⬝ᵥ (A_FA *ᵥ vA)) ^ 2 / ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
          rw [heq, div_pow, Real.sq_sqrt (mul_pos hF_pos hA_pos).le]
        rw [hγ_sq]
        have h1 := div_le_div_of_nonneg_right hcs (mul_pos hF_pos hA_pos).le
        rwa [mul_div_mul_right _ _ hA_pos.ne'] at h1
      have hw_le_γ : (wStar ⬝ᵥ (A_AA *ᵥ wStar)) / (vF ⬝ᵥ (A_FF *ᵥ vF)) ≤ (cbsConstant hA) ^ 2 := by
        have hcbs_w := abs_dotProduct_mulVec_le_cbsConstant hA vF wStar
        rw [hcross, abs_of_pos hwStar_pos] at hcbs_w
        have hsq := pow_le_pow_left₀ hwStar_pos.le hcbs_w 2
        rw [mul_pow, Real.sq_sqrt (mul_pos hF_pos hwStar_pos).le] at hsq
        exact (div_le_iff₀ hF_pos).mpr (le_of_mul_le_mul_right (by nlinarith) hwStar_pos)
      have hw_eq := (div_eq_iff hF_pos.ne').mp (le_antisymm hw_le_γ hγ_le_w)
      refine ⟨vF, hvF, ?_⟩
      rw [hschur, hw_eq]
      have h1mγ_ne : 1 - (cbsConstant hA) ^ 2 ≠ 0 := by
        have := cbsConstant_nonneg hA; have := cbsConstant_lt_one hA; nlinarith
      field_simp [hF_pos.ne', h1mγ_ne]
  · have hγ0 : cbsConstant hA = 0 := cbsConstant_eq_zero_of_not_nonempty hA (Or.inr hA_ne)
    have : IsEmpty A := not_nonempty_iff.mp hA_ne
    have hS_eq : faceSchurComplement A_FF A_FA A_AF A_AA = A_FF := by
      ext r c; simp [Matrix.mul_apply]
    have hpi_ne : (Pi.single i (1 : ℝ) : F → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 i
    have hF_pos := dotProduct_mulVec_pos_of_posDef hFF hpi_ne
    refine ⟨Pi.single i 1, hpi_ne, ?_⟩
    rw [hS_eq, hγ0, div_self hF_pos.ne']; norm_num

/-- Sharpness of the left-hand inequality in Lemma 5.4 (`theo:schurcond`, `main.tex:806`):
when $\ker(A_{\mathcal{A}\mathcal{F}})$ is nontrivial, there exists $v_{\mathcal{F}} \neq 0$
attaining Rayleigh quotient `1`. -/
theorem exists_rayleigh_faceSchurComplement_eq_one_of_ker_nontrivial
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef)
    (hker : ∃ vF : F → ℝ, vF ≠ 0 ∧ A_AF *ᵥ vF = 0) :
    ∃ vF : F → ℝ, vF ≠ 0 ∧
      (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) = 1 := by
  obtain ⟨vF, hvF, hAFvF⟩ := hker
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hF_pos : 0 < vF ⬝ᵥ (A_FF *ᵥ vF) := dotProduct_mulVec_pos_of_posDef hFF hvF
  have hS_mul : faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF = A_FF *ᵥ vF := by
    rw [faceSchurComplement_def, Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hAFvF, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
  refine ⟨vF, hvF, ?_⟩
  rw [hS_mul, div_self hF_pos.ne']

end SchurComplementConditioning

section WielandtInequality

private lemma eigenvalues₀_last_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idxMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig : hA.isHermitian.eigenvalues₀ idxMin = hA.isHermitian.eigenvalues (e idxMin) := by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rw [heig]
  exact hA.eigenvalues_pos (e idxMin)

private lemma l2CondNumber_eq_eigenvalues₀_div {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber =
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set idxMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have heig : ∀ k : Fin (Fintype.card ι),
      hA.isHermitian.eigenvalues (e k) = hA.isHermitian.eigenvalues₀ k := fun k ↦ by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  have hspec := hA.isHermitian.spectrum_real_eq_range_eigenvalues
  have hmin : IsLeast (spectrum ℝ A) (hA.isHermitian.eigenvalues₀ idxMin) := by
    rw [hspec]
    refine ⟨⟨e idxMin, heig idxMin⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i, heig]
    exact hA.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idxMin]; omega)
  have hmax : IsGreatest (spectrum ℝ A) (hA.isHermitian.eigenvalues₀ idxMax) := by
    rw [hspec]
    refine ⟨⟨e idxMax, heig idxMax⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i, heig]
    exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
  exact hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax

private lemma l2CondNumber_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    {A : Matrix β β ℝ} (hA : A.PosDef) (e : α ≃ β) :
    (A.submatrix e e).l2CondNumber = A.l2CondNumber := by
  have hsub : (A.submatrix e e).PosDef := hA.submatrix e.injective
  rw [l2CondNumber_eq_eigenvalues₀_div hsub, l2CondNumber_eq_eigenvalues₀_div hA]
  have hre : A.submatrix e e = Matrix.reindex e.symm e.symm A := by
    rw [Matrix.reindex_apply, Equiv.symm_symm]
  have heig_re : ∀ i : Fin (Fintype.card α),
      hsub.isHermitian.eigenvaluesInc i =
        hA.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_congr e.symm).symm i) := by
    intro i
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hre hsub.isHermitian
      (hA.isHermitian.reindex e.symm)]
    exact hA.isHermitian.eigenvaluesInc_reindex e.symm i
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  have hmin : hsub.isHermitian.eigenvalues₀
      ⟨Fintype.card α - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      hA.isHermitian.eigenvalues₀
        ⟨Fintype.card β - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    have hi := heig_re ⟨0, Fintype.card_pos⟩
    simp only [Matrix.IsHermitian.eigenvaluesInc_def] at hi
    rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α)).rev =
        ⟨Fintype.card α - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Fin.ext (by simp),
      show (Fin.cast (Fintype.card_congr e.symm).symm ⟨0, Fintype.card_pos⟩).rev =
        ⟨Fintype.card β - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
        Fin.ext (by simp)] at hi
    exact hi
  have hmax : hsub.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hi := heig_re ⟨Fintype.card α - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    simp only [Matrix.IsHermitian.eigenvaluesInc_def] at hi
    rw [show (⟨Fintype.card α - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
          Fin (Fintype.card α)).rev = ⟨0, Fintype.card_pos⟩ from
          Fin.ext (by simp; omega),
      show (Fin.cast (Fintype.card_congr e.symm).symm
          ⟨Fintype.card α - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).rev =
          ⟨0, Fintype.card_pos⟩ from Fin.ext (by simp [hcard]; omega)] at hi
    exact hi
  rw [hmax, hmin]

private lemma wielandt_unit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {x y : ι → ℝ}
    (hxx : x ⬝ᵥ x = 1) (hyy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤
      ((hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
        hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) /
        (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
          hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) ^ 2 *
        (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  set lamMin := hA.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set p := x ⬝ᵥ (A *ᵥ x)
  set q := x ⬝ᵥ (A *ᵥ y)
  set r := y ⬝ᵥ (A *ᵥ y)
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hxx
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hyy
  have hp_pos : 0 < p := dotProduct_mulVec_pos_of_posDef hA hx0
  have hr_pos : 0 < r := dotProduct_mulVec_pos_of_posDef hA hy0
  have hsymm : Aᵀ = A := hA.isHermitian.isSymm.eq
  have hyx_dot : y ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxy]
  have hyAx : y ⬝ᵥ (A *ᵥ x) = q := by rw [dotProduct_transpose_mulVec, hsymm]
  have hlin : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • x + b • y ≠ 0 := by
    intro a b hab h0
    have hdx : (a • x + b • y) ⬝ᵥ x = 0 := by rw [h0, zero_dotProduct]
    have hdy : (a • x + b • y) ⬝ᵥ y = 0 := by rw [h0, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hxx, hyx_dot, hxy, hyy, mul_one,
      mul_zero, add_zero, zero_add] at hdx hdy
    exact hab.elim (fun ha ↦ ha hdx) (fun hb ↦ hb hdy)
  have hquad_pos : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → 0 < a ^ 2 * p + 2 * a * b * q + b ^ 2 * r := by
    intro a b hab
    have hpos := dotProduct_mulVec_pos_of_posDef hA (hlin a b hab)
    have hexp : (a • x + b • y) ⬝ᵥ (A *ᵥ (a • x + b • y)) =
        a ^ 2 * p + 2 * a * b * q + b ^ 2 * r := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, p, q, r, hyAx]
      ring
    rwa [hexp] at hpos
  have hdet_pos : 0 < p * r - q ^ 2 := by
    have hpos := hquad_pos r (-q) (Or.inl hr_pos.ne')
    rw [show r ^ 2 * p + 2 * r * (-q) * q + (-q) ^ 2 * r = r * (p * r - q ^ 2) by ring] at hpos
    exact pos_of_mul_pos_right hpos hr_pos.le
  by_cases hq0 : q = 0
  · change q ^ 2 ≤ ((lamMin - lamMax) / (lamMin + lamMax)) ^ 2 * p * r
    rw [hq0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hp_pos.le) hr_pos.le
  · set D := (p - r) ^ 2 + 4 * q ^ 2
    have hD_nn : 0 ≤ D := by positivity
    set μ₁ := (p + r - Real.sqrt D) / 2
    set μ₂ := (p + r + Real.sqrt D) / 2
    have hμ_le : μ₁ ≤ μ₂ := by
      have hsq_nn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      dsimp only [μ₁, μ₂]; linarith
    have hμ_sum : μ₁ + μ₂ = p + r := by simp only [μ₁, μ₂]; ring
    have hμ_sub : μ₂ - μ₁ = Real.sqrt D := by simp only [μ₁, μ₂]; ring
    have hμ_sq_sub : (μ₂ - μ₁) ^ 2 = D := by rw [hμ_sub, Real.sq_sqrt hD_nn]
    have hroot : ∀ μ : ℝ, μ = μ₁ ∨ μ = μ₂ → (μ - p) * (μ - r) = q ^ 2 := by
      intro μ hμ
      have hsqD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_nn
      have hquad : μ ^ 2 - (p + r) * μ + (p * r - q ^ 2) = 0 := by
        rcases hμ with rfl | rfl <;>
          nlinarith [show D = (p - r) ^ 2 + 4 * q ^ 2 from rfl]
      linarith
    have hray_μ : ∀ μ : ℝ, μ = μ₁ ∨ μ = μ₂ → lamMin ≤ μ ∧ μ ≤ lamMax := by
      intro μ hμ
      set z : ι → ℝ := q • x + (μ - p) • y
      have hz0 : z ≠ 0 := hlin q (μ - p) (Or.inl hq0)
      have hz_dot : z ⬝ᵥ z = q ^ 2 + (μ - p) ^ 2 := by
        simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hxx, hyy, hxy, hyx_dot]; ring
      have hz_Az : z ⬝ᵥ (A *ᵥ z) = q ^ 2 * p + 2 * q * (μ - p) * q + (μ - p) ^ 2 * r := by
        simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, p, q, r, hyAx]; ring
      have hnum_eq : q ^ 2 * p + 2 * q * (μ - p) * q + (μ - p) ^ 2 * r =
          μ * (q ^ 2 + (μ - p) ^ 2) := by
        have hrt := hroot μ hμ
        nlinarith [show (μ - p) * (q ^ 2 - (μ - p) * (μ - r)) = 0 by rw [hrt, sub_self, mul_zero]]
      have hz_pos : 0 < q ^ 2 + (μ - p) ^ 2 := by positivity
      have hray_eq : Matrix.rayleighQuotient A z = μ := by
        rw [Matrix.rayleighQuotient_def, hz_Az, hz_dot, hnum_eq, mul_div_cancel_right₀ _ hz_pos.ne']
      have hlo := hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hz0
      have hhi := hA.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hz0
      rw [hray_eq] at hlo hhi
      have hmin_eq : hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = lamMin :=
        congrArg hA.isHermitian.eigenvalues₀ (Fin.ext (by simp))
      have hmax_eq : hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = lamMax :=
        congrArg hA.isHermitian.eigenvalues₀ (Fin.ext (by simp; omega))
      exact ⟨hmin_eq ▸ hlo, hmax_eq ▸ hhi⟩
    obtain ⟨hlamMin_le_μ1, hμ1_le_lamMax⟩ := hray_μ μ₁ (Or.inl rfl)
    obtain ⟨hlamMin_le_μ2, hμ2_le_lamMax⟩ := hray_μ μ₂ (Or.inr rfl)
    have hmin_pos : 0 < lamMin := eigenvalues₀_last_pos hA
    have hμ1_pos : 0 < μ₁ := hmin_pos.trans_le hlamMin_le_μ1
    have hμ2_pos : 0 < μ₂ := hμ1_pos.trans_le hμ_le
    have hmax_pos : 0 < lamMax := hμ2_pos.trans_le hμ2_le_lamMax
    have hratio_le : (μ₂ - μ₁) / (μ₁ + μ₂) ≤ (lamMax - lamMin) / (lamMin + lamMax) := by
      rw [div_le_div_iff₀ (add_pos hμ1_pos hμ2_pos) (add_pos hmin_pos hmax_pos)]
      have hcross : lamMin * μ₂ ≤ μ₁ * lamMax :=
        mul_le_mul hlamMin_le_μ1 hμ2_le_lamMax hμ2_pos.le hμ1_pos.le
      linarith
    have hratio_sq :
        ((μ₂ - μ₁) / (μ₁ + μ₂)) ^ 2 ≤ ((lamMin - lamMax) / (lamMin + lamMax)) ^ 2 := by
      have h0 : 0 ≤ (μ₂ - μ₁) / (μ₁ + μ₂) :=
        div_nonneg (sub_nonneg.mpr hμ_le) (add_pos hμ1_pos hμ2_pos).le
      have hsq := pow_le_pow_left₀ h0 hratio_le 2
      rwa [show ((lamMax - lamMin) / (lamMin + lamMax)) ^ 2 =
        ((lamMin - lamMax) / (lamMin + lamMax)) ^ 2 by ring] at hsq
    have hid_alg : p * r * (μ₂ - μ₁) ^ 2 - q ^ 2 * (μ₁ + μ₂) ^ 2 =
        (p * r - q ^ 2) * (p - r) ^ 2 := by
      rw [hμ_sq_sub, hμ_sum]; simp only [D]; ring
    have halg_nn : 0 ≤ p * r * (μ₂ - μ₁) ^ 2 - q ^ 2 * (μ₁ + μ₂) ^ 2 := by
      rw [hid_alg]; exact mul_nonneg hdet_pos.le (sq_nonneg _)
    have hq_le : q ^ 2 ≤ ((μ₂ - μ₁) / (μ₁ + μ₂)) ^ 2 * p * r := by
      have hsum_pos : 0 < (μ₁ + μ₂) ^ 2 := sq_pos_of_pos (add_pos hμ1_pos hμ2_pos)
      rw [div_pow, mul_assoc, ← mul_div_right_comm]
      exact (le_div_iff₀ hsum_pos).mpr (by linarith)
    exact hq_le.trans (by nlinarith [mul_pos hp_pos hr_pos])

/-- **Theorem 5.5 (`theo:wielandt`, `main.tex:813-819`, Wielandt inequality)**: for a positive
definite matrix `A` and orthogonal vectors `x ⬝ᵥ y = 0`,
$|x^T A y|^2 \le \left(\frac{\lambda_{\min} - \lambda_{\max}}{\lambda_{\min} + \lambda_{\max}}
\right)^2 (x^T A x)(y^T A y)$. -/
theorem wielandt_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {x y : ι → ℝ} (hxy : x ⬝ᵥ y = 0) :
    |x ⬝ᵥ (A *ᵥ y)| ^ 2 ≤
      ((hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
        hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) /
        (hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
          hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) ^ 2 *
        (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  rw [sq_abs]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · have hxx_pos : 0 < x ⬝ᵥ x := by
        simpa only [Matrix.one_mulVec] using
          dotProduct_mulVec_pos_of_posDef (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef) hx0
      have hyy_pos : 0 < y ⬝ᵥ y := by
        simpa only [Matrix.one_mulVec] using
          dotProduct_mulVec_pos_of_posDef (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef) hy0
      set α := Real.sqrt (x ⬝ᵥ x)
      set β := Real.sqrt (y ⬝ᵥ y)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr hxx_pos
      have hβ_pos : 0 < β := Real.sqrt_pos.mpr hyy_pos
      set x' := α⁻¹ • x
      set y' := β⁻¹ • y
      have hx'x' : x' ⬝ᵥ x' = 1 := by
        simp only [x', smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [hα_pos.ne']
        exact (Real.sq_sqrt hxx_pos.le).symm
      have hy'y' : y' ⬝ᵥ y' = 1 := by
        simp only [y', smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [hβ_pos.ne']
        exact (Real.sq_sqrt hyy_pos.le).symm
      have hx'y' : x' ⬝ᵥ y' = 0 := by
        simp only [x', y', smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy, mul_zero]
      have hunit := wielandt_unit hA hx'x' hy'y' hx'y'
      have h1 : (x' ⬝ᵥ (A *ᵥ y')) ^ 2 = (α ^ 2 * β ^ 2)⁻¹ * (x ⬝ᵥ (A *ᵥ y)) ^ 2 := by
        simp only [x', y', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have h2 : x' ⬝ᵥ (A *ᵥ x') = (α ^ 2)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) := by
        simp only [x', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      have h3 : y' ⬝ᵥ (A *ᵥ y') = (β ^ 2)⁻¹ * (y ⬝ᵥ (A *ᵥ y)) := by
        simp only [y', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      set C := ((hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
          hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) /
          (hA.isHermitian.eigenvalues₀
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
            hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) ^ 2
      change (x' ⬝ᵥ (A *ᵥ y')) ^ 2 ≤ C * (x' ⬝ᵥ (A *ᵥ x')) * (y' ⬝ᵥ (A *ᵥ y')) at hunit
      rw [h1, h2, h3, show C * ((α ^ 2)⁻¹ * (x ⬝ᵥ (A *ᵥ x))) * ((β ^ 2)⁻¹ * (y ⬝ᵥ (A *ᵥ y))) =
        (α ^ 2 * β ^ 2)⁻¹ * (C * (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y))) by ring] at hunit
      exact le_of_mul_le_mul_left hunit
        (inv_pos.mpr (mul_pos (sq_pos_of_pos hα_pos) (sq_pos_of_pos hβ_pos)))

/-- Condition-number form of the Wielandt inequality (Theorem 5.5, `theo:wielandt`,
`main.tex:813-819`):
$|x^T A y|^2 \le \left(\frac{\kappa(A) - 1}{\kappa(A) + 1}\right)^2 (x^T A x)(y^T A y)$. -/
theorem wielandt_ineq_l2CondNumber {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {x y : ι → ℝ} (hxy : x ⬝ᵥ y = 0) :
    |x ⬝ᵥ (A *ᵥ y)| ^ 2 ≤
      ((A.l2CondNumber - 1) / (A.l2CondNumber + 1)) ^ 2 *
        (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have hmin_pos := eigenvalues₀_last_pos hA
  have hcond := l2CondNumber_eq_eigenvalues₀_div hA
  set lamMin := hA.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hratio : ((A.l2CondNumber - 1) / (A.l2CondNumber + 1)) ^ 2 =
      ((lamMin - lamMax) / (lamMin + lamMax)) ^ 2 := by
    rw [hcond]
    have hmax_pos : 0 < lamMax :=
      hmin_pos.trans_le (hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
    have hsum_pos : 0 < lamMin + lamMax := add_pos hmin_pos hmax_pos
    field_simp [hmin_pos.ne', hsum_pos.ne']
    ring
  rw [hratio]
  exact wielandt_ineq hA hxy

/-- Bound on the square of the CBS constant via the Wielandt inequality (`arXiv:2507.00617`,
Section 5, `main.tex:841`):
$\gamma^2 \le \left(\frac{\kappa(A) - 1}{\kappa(A) + 1}\right)^2$. -/
theorem cbsConstant_sq_le_wielandt
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    (cbsConstant hA) ^ 2 ≤
      (((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber - 1) /
        ((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber + 1)) ^ 2 := by
  by_cases h : Nonempty F ∧ Nonempty A
  · obtain ⟨hF, hA_ne⟩ := h
    have : Nonempty (F ⊕ A) := ⟨Sum.inl (Classical.arbitrary F)⟩
    have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
    have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
    obtain ⟨vF, vA, hvF, hvA, heq⟩ := exists_cbsConstant_attained hA
    have hortho : Sum.elim vF (0 : A → ℝ) ⬝ᵥ Sum.elim (0 : F → ℝ) vA = 0 := by
      simp [dotProduct, Fintype.sum_sum_type]
    have hw := wielandt_ineq_l2CondNumber hA hortho
    rw [dotProduct_elim_fromBlocks_inl_inr, dotProduct_elim_fromBlocks_inl_inl,
      dotProduct_elim_fromBlocks_inr_inr, sq_abs, mul_assoc] at hw
    have hprod_pos := mul_pos (dotProduct_mulVec_pos_of_posDef hFF hvF)
      (dotProduct_mulVec_pos_of_posDef hAA hvA)
    rw [heq, div_pow, Real.sq_sqrt hprod_pos.le]
    exact (div_le_iff₀ hprod_pos).mpr hw
  · rw [cbsConstant_eq_zero_of_not_nonempty hA (not_and_or.mp h), zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Consequent upper bound on $(1 - \gamma^2)^{-1}$ (`arXiv:2507.00617`, Section 5,
`main.tex:845`):
$\frac{1}{1 - \gamma^2} \le \frac{(\kappa(A) + 1)^2}{4\kappa(A)}$. -/
theorem inv_one_sub_cbsConstant_sq_le
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] [Nonempty (F ⊕ A)]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    1 / (1 - (cbsConstant hA) ^ 2) ≤
      ((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber + 1) ^ 2 /
        (4 * (fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber) := by
  set M := fromBlocks A_FF A_FA A_AF A_AA
  have hκ : 1 ≤ M.l2CondNumber := Matrix.one_le_l2CondNumber hA.isUnit
  have hid : 1 - ((M.l2CondNumber - 1) / (M.l2CondNumber + 1)) ^ 2 =
      4 * M.l2CondNumber / (M.l2CondNumber + 1) ^ 2 := by
    have hsum : M.l2CondNumber + 1 ≠ 0 := by linarith
    field_simp [hsum]; ring
  have hden_le : 4 * M.l2CondNumber / (M.l2CondNumber + 1) ^ 2 ≤ 1 - (cbsConstant hA) ^ 2 := by
    linarith [hid, cbsConstant_sq_le_wielandt hA]
  have hle := one_div_le_one_div_of_le (by positivity) hden_le
  rwa [one_div_div] at hle

end WielandtInequality

section Theorem5_6

/-- **Theorem 5.6 (`theo:precond`, `main.tex:837`)**, CBS bound:
$\kappa_{\mathrm{eff}}(M^{-1} A) \le \frac{1}{1 - \gamma^2}$. -/
theorem effectiveCondNumber_le_cbs
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] [Nonempty F]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    effectiveCondNumber hA ≤ 1 / (1 - (cbsConstant hA) ^ 2) := by
  obtain ⟨vF, hvF, hvF_eq⟩ := exists_rayleigh_faceSchurComplement_eq_max_eig hA
  have hmax_le : approxPrecondEigenvaluesInc hA
      ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      1 / (1 - (cbsConstant hA) ^ 2) := by
    rw [← hvF_eq]
    exact (rayleigh_faceSchurComplement_bounds hA hvF).2
  exact (effectiveCondNumber_le_max_eigenvalue hA).trans hmax_le

/-- **Theorem 5.6 (`theo:precond`, `main.tex:825-847`)**, block form:
$\kappa_{\mathrm{eff}}(M^{-1} A) \le \frac{(\kappa(A) + 1)^2}{4\kappa(A)}$. -/
theorem effectiveCondNumber_le_via_cbs
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] [Nonempty F]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    effectiveCondNumber hA ≤
      ((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber + 1) ^ 2 /
        (4 * (fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber) :=
  (effectiveCondNumber_le_cbs hA).trans (inv_one_sub_cbsConstant_sq_le hA)

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- **Theorem 5.6 (`theo:precond`, `main.tex:825-847`)**, original-coordinate form at
`x ∈ boxSet l u`:
$\kappa_{\mathrm{eff}}(M^{-1} A) \le \frac{(\kappa(A) + 1)^2}{4\kappa(A)}$. -/
theorem effectiveCondNumberBlocks_le_via_cbs
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) [Nonempty (FreeIdx l u x)] :
    effectiveCondNumberBlocks hx hA ≤
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  have : Nonempty ι := ⟨(Classical.arbitrary (FreeIdx l u x)).1⟩
  have hle := effectiveCondNumber_le_via_cbs (posDef_fromBlocks_freeActive hx hA)
  have hcond : (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
      (activeFreeBlock l u x A) (activeActiveBlock l u x A)).l2CondNumber = A.l2CondNumber := by
    rw [← reorderedMatrix_eq_fromBlocks hx A]
    exact l2CondNumber_submatrix_equiv hA (freeActiveEquiv hx)
  rw [effectiveCondNumberBlocks_def]
  rwa [hcond] at hle

end Theorem5_6

section NonVacuityWitness

/-- Concrete non-vacuity witness on `Fin 2 ⊕ Fin 1` exercising Definition 5.3 (`cbsConstant`),
Lemma 5.4 (`rayleigh_faceSchurComplement_bounds` and both sharpness statements), and Theorem 5.6
(`effectiveCondNumber_le_cbs` and `effectiveCondNumber_le_via_cbs`): for the `3 × 3` symmetric
positive definite tridiagonal matrix with $A_{\mathcal{F}\mathcal{F}} = \begin{pmatrix} 2 & -1 \\
-1 & 2 \end{pmatrix}$, $A_{\mathcal{F}\mathcal{A}} = \begin{pmatrix} 0 \\ -1 \end{pmatrix}$,
$A_{\mathcal{A}\mathcal{F}} = \begin{pmatrix} 0 & -1 \end{pmatrix}$, and
$A_{\mathcal{A}\mathcal{A}} = (2)$, we have $\gamma = 1/\sqrt{3} \in (0, 1)$, Rayleigh quotient
`1` at `(1, 0)`, Rayleigh quotient `3/2 = 1/(1 - γ²)` at `(1, 2)`, and the Theorem 5.6 condition
number chain. -/
theorem exists_fin2_fin1_cbs_conditioning_witness :
    ∃ (A_FF : Matrix (Fin 2) (Fin 2) ℝ) (A_FA : Matrix (Fin 2) (Fin 1) ℝ)
      (A_AF : Matrix (Fin 1) (Fin 2) ℝ) (A_AA : Matrix (Fin 1) (Fin 1) ℝ)
      (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef),
      0 < cbsConstant hA ∧ cbsConstant hA < 1 ∧ cbsConstant hA = 1 / Real.sqrt 3 ∧
      (![(1 : ℝ), 0] ⬝ᵥ (A_FF *ᵥ ![1, 0])) /
        (![(1 : ℝ), 0] ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ ![1, 0])) = 1 ∧
      (![(1 : ℝ), 2] ⬝ᵥ (A_FF *ᵥ ![1, 2])) /
        (![(1 : ℝ), 2] ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ ![1, 2])) =
          1 / (1 - (cbsConstant hA) ^ 2) ∧
      effectiveCondNumber hA ≤ 1 / (1 - (cbsConstant hA) ^ 2) ∧
      1 / (1 - (cbsConstant hA) ^ 2) ≤
        ((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber + 1) ^ 2 /
          (4 * (fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber) := by
  let A_FF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  let A_FA : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![-1]]
  let A_AF : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -1]]
  let A_AA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  have hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [A_FF]
      · fin_cases i <;> fin_cases j <;> simp [A_FA, A_AF]
      · fin_cases i; fin_cases j <;> simp [A_FA, A_AF]
      · fin_cases i; fin_cases j; simp [A_AA]
    · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, mulVec, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, A_FF, A_FA, A_AF, A_AA, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
        by_contra h0; push Not at h0; apply hv; ext (i | i)
        · fin_cases i <;> simp [h0.1, h0.2.1]
        · fin_cases i; simp [h0.2.2]
      have hsq :
          v (Sum.inl 0) * (2 * v (Sum.inl 0) + -1 * v (Sum.inl 1) + 0 * v (Sum.inr 0)) +
          v (Sum.inl 1) * (-1 * v (Sum.inl 0) + 2 * v (Sum.inl 1) + -1 * v (Sum.inr 0)) +
          v (Sum.inr 0) * (0 * v (Sum.inl 0) + -1 * v (Sum.inl 1) + 2 * v (Sum.inr 0)) =
          v (Sum.inl 0) ^ 2 + (v (Sum.inl 0) - v (Sum.inl 1)) ^ 2 +
          (v (Sum.inl 1) - v (Sum.inr 0)) ^ 2 + v (Sum.inr 0) ^ 2 := by ring
      rw [hsq]
      rcases hne with h0 | h1 | h2
      · nlinarith [mul_self_pos.mpr h0, sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1)),
          sq_nonneg (v (Sum.inl 1) - v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]
      · nlinarith [mul_self_pos.mpr h1, sq_nonneg (v (Sum.inl 0)),
          sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1)),
          sq_nonneg (v (Sum.inl 1) - v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]
      · nlinarith [mul_self_pos.mpr h2, sq_nonneg (v (Sum.inl 0)),
          sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1)), sq_nonneg (v (Sum.inl 1) - v (Sum.inr 0))]
  have hnum12 : ![(1 : ℝ), 2] ⬝ᵥ (A_FF *ᵥ ![1, 2]) = 6 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, A_FF]; ring
  have hv12_ne : (![(1 : ℝ), 2] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hv1_ne : (![(-1 : ℝ)] : Fin 1 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hval : (![(1 : ℝ), 2] ⬝ᵥ (A_FA *ᵥ ![-1])) /
      Real.sqrt ((![(1 : ℝ), 2] ⬝ᵥ (A_FF *ᵥ ![1, 2])) *
        (![-1] ⬝ᵥ (A_AA *ᵥ ![-1]))) = 1 / Real.sqrt 3 := by
    have hnum : ![(1 : ℝ), 2] ⬝ᵥ (A_FA *ᵥ ![-1]) = 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, A_FA]
    have h2 : ![-1] ⬝ᵥ (A_AA *ᵥ ![-1]) = 2 := by simp [dotProduct, mulVec, A_AA]
    rw [hnum, hnum12, h2, show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    field_simp
  have hcbs_eq : cbsConstant hA = 1 / Real.sqrt 3 := by
    rw [cbsConstant_eq_sSup_reduced hA]
    refine le_antisymm (csSup_le ⟨_, ![1, 2], ![-1], hv12_ne, hv1_ne, rfl⟩ ?_) ?_
    · rintro _ ⟨vF, vA, hvF, hvA, rfl⟩
      have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
      have hAA : A_AA.PosDef := by simpa using hA.toBlocks₂₂
      have hden_pos : 0 < Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) :=
        Real.sqrt_pos.mpr (mul_pos (dotProduct_mulVec_pos_of_posDef hFF hvF)
          (dotProduct_mulVec_pos_of_posDef hAA hvA))
      have hsq_le : 3 * (vF ⬝ᵥ (A_FA *ᵥ vA)) ^ 2 ≤
          (vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA)) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_one, A_FF, A_FA, A_AA,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg ((2 * vF 0 - vF 1) * vA 0)]
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs] at hrt
      have hnum_le : vF ⬝ᵥ (A_FA *ᵥ vA) ≤
          (1 / Real.sqrt 3) * Real.sqrt ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vA ⬝ᵥ (A_AA *ᵥ vA))) := by
        have h3pos : (0 : ℝ) < Real.sqrt 3 := by positivity
        rw [one_div, inv_mul_eq_div]
        exact (le_abs_self _).trans ((le_div_iff₀' h3pos).mpr hrt)
      exact (div_le_iff₀ hden_pos).mpr hnum_le
    · rw [← hval]
      exact le_csSup (cbsQuotient_bddAbove hA) ⟨![1, 2], ![-1], hv12_ne, hv1_ne, rfl⟩
  have hAA_inv : A_AA⁻¹ = Matrix.of ![![1 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [A_AA, Matrix.mul_apply]
  have hS_eval : faceSchurComplement A_FF A_FA A_AF A_AA = Matrix.of ![![2, -1], ![-1, 3 / 2]] := by
    rw [faceSchurComplement_def, hAA_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_FF, A_FA, A_AF]; norm_num
  have hray1 : (![(1 : ℝ), 0] ⬝ᵥ (A_FF *ᵥ ![1, 0])) /
      (![(1 : ℝ), 0] ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ ![1, 0])) = 1 := by
    rw [hS_eval]; simp [dotProduct, mulVec, Fin.sum_univ_two, A_FF]
  have hray2 : (![(1 : ℝ), 2] ⬝ᵥ (A_FF *ᵥ ![1, 2])) /
      (![(1 : ℝ), 2] ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ ![1, 2])) =
        1 / (1 - (cbsConstant hA) ^ 2) := by
    rw [hS_eval, hcbs_eq, hnum12]
    have hden : ![(1 : ℝ), 2] ⬝ᵥ (Matrix.of ![![2, -1], ![-1, 3 / 2]] *ᵥ ![1, 2]) = 4 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hden, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨A_FF, A_FA, A_AF, A_AA, hA, ?_, cbsConstant_lt_one hA, hcbs_eq, hray1, hray2,
    effectiveCondNumber_le_cbs hA, inv_one_sub_cbsConstant_sq_le hA⟩
  rw [hcbs_eq]; positivity

end NonVacuityWitness

end Papers.arxiv_2507_00617

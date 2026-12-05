module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14871.SylvesterBlocks
public import Papers.arxiv_2512_14871.BlockEquation
public import Papers.arxiv_2512_14871.UnipotentGenerators

/-!
# Alternating-Form Solution Subgroups, Semidirect Product, and Unipotent Nilpotency (Lemma 3.3)

Subgroup structure of Toeplitz alternating-form solutions `𝕏 = {X ∈ 𝕋^{α,μ} | ℱ Xᵀ ℱ ℬ X = ℬ}`
from Lemma 3.3 of Section 3 of `arXiv:2512.14871v1`, under standard Lean axioms:

- `altFormSubgroup`: the subgroup `𝕏 ⊂ 𝕋^{α,μ}` solving `ℱ Xᵀ ℱ ℬ X = ℬ`.
- `altFormDiagSubgroup`, `altFormUnipotentSubgroup`, `altFormUnipotentSubgroup_normal`: the
  block-diagonal subgroup `𝕆`, the normal unipotent subgroup `𝕍`, and their exact criteria.
- `altFormSemidirectProductEquiv_of_diagClosed` and `altFormSemidirectProductEquiv`: semidirect
  product `𝕍 ⋊ 𝕆 ≃* 𝕏` for constant alternating coefficients `ℬ` (and conditional on diagonal
  projection closure for general `ℬ`).
- `pow_two_mul_alphaZero_sub_one_eq_zero_of_mem_altFormUnipotentSubgroup`: sharp nilpotency bound
  `(V - 1) ^ (2 * α_0 - 1) = 0`.
- `errata_counterexample_lemauni_diag_nonconstant` and
  `errata_counterexample_lemauni_unipotent_order`: verified counterexamples to the two
  over-generalizations in the printed statement of Lemma 3.3 (`README.md`
  `## Formalization Notes`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

variable {N : ℕ} {α μ : Fin N → ℕ}

/-! ### 1. Solution subgroup `𝕏 ⊂ 𝕋^{α,μ}` and block-diagonal / unipotent subgroups `𝕆, 𝕍` -/

private lemma altForm_mul_mem_aux {B : AltFormFamily α μ}
    {X Y : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hX : altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X = altFormMatrix B)
    (hY : altFlipMatrix α μ * Yᵀ * altFlipMatrix α μ * altFormMatrix B * Y = altFormMatrix B) :
    altFlipMatrix α μ * (X * Y)ᵀ * altFlipMatrix α μ * altFormMatrix B * (X * Y) =
      altFormMatrix B := by
  have hF : ∀ M : Matrix (Fin (sumDims fun r => α r * μ r))
      (Fin (sumDims fun r => α r * μ r)) ℂ,
      altFlipMatrix α μ * (altFlipMatrix α μ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.one_mul]
  calc altFlipMatrix α μ * (X * Y)ᵀ * altFlipMatrix α μ * altFormMatrix B * (X * Y)
      = altFlipMatrix α μ * Yᵀ *
          (altFlipMatrix α μ * (altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X)) *
          Y := by simp only [Matrix.transpose_mul, Matrix.mul_assoc, hF]
    _ = altFlipMatrix α μ * Yᵀ * altFlipMatrix α μ * altFormMatrix B * Y := by
        rw [hX]; simp only [Matrix.mul_assoc]
    _ = altFormMatrix B := hY

private lemma altForm_inv_mem_aux {B : AltFormFamily α μ}
    {X Xinv : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hXX : X * Xinv = 1)
    (hX : altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X = altFormMatrix B) :
    altFlipMatrix α μ * Xinvᵀ * altFlipMatrix α μ * altFormMatrix B * Xinv = altFormMatrix B := by
  have hF : ∀ M : Matrix (Fin (sumDims fun r => α r * μ r))
      (Fin (sumDims fun r => α r * μ r)) ℂ,
      altFlipMatrix α μ * (altFlipMatrix α μ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.one_mul]
  have hXT : Xinvᵀ * Xᵀ = 1 := by rw [← Matrix.transpose_mul, hXX, Matrix.transpose_one]
  calc altFlipMatrix α μ * Xinvᵀ * altFlipMatrix α μ * altFormMatrix B * Xinv
      = altFlipMatrix α μ * Xinvᵀ * altFlipMatrix α μ *
          (altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X) * Xinv := by rw [hX]
    _ = altFlipMatrix α μ * (Xinvᵀ * Xᵀ) * altFlipMatrix α μ * altFormMatrix B * (X * Xinv) := by
        simp only [Matrix.mul_assoc, hF]
    _ = altFormMatrix B := by
        rw [hXT, hXX, Matrix.mul_one, Matrix.mul_one, altFlipMatrix_mul_self, Matrix.one_mul]

/-- Subgroup `𝕏 ⊂ 𝕋^{α,μ}` of invertible Toeplitz matrices solving `ℱ Xᵀ ℱ ℬ X = ℬ`. -/
def altFormSubgroup (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ) :
    Subgroup (toeplitzBlockGroup α μ hα) where
  carrier := {X | altFlipMatrix α μ * X.1.valᵀ * altFlipMatrix α μ * altFormMatrix B *
    X.1.val = altFormMatrix B}
  mul_mem' hX hY := altForm_mul_mem_aux hX hY
  one_mem' := by simp
  inv_mem' {X} hX := altForm_inv_mem_aux (Units.mul_inv X.1) hX

/-- Membership characterization for `altFormSubgroup`. -/
@[simp]
theorem mem_altFormSubgroup_iff (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ)
    (X : toeplitzBlockGroup α μ hα) :
    X ∈ altFormSubgroup α μ hα B ↔
      altFlipMatrix α μ * X.1.valᵀ * altFlipMatrix α μ * altFormMatrix B * X.1.val =
        altFormMatrix B := by rfl

/-- Subgroup `𝕆 ⊂ 𝕏` of block-diagonal solutions in `altFormSubgroup`. -/
def altFormDiagSubgroup (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ) :
    Subgroup (altFormSubgroup α μ hα B) where
  carrier := {X | X.1.1 ∈ toeplitzDiagSubgroup α μ hα}
  mul_mem' hX hY := (toeplitzDiagSubgroup α μ hα).mul_mem hX hY
  one_mem' := (toeplitzDiagSubgroup α μ hα).one_mem
  inv_mem' hX := (toeplitzDiagSubgroup α μ hα).inv_mem hX

/-- Membership characterization for `altFormDiagSubgroup`. -/
@[simp]
theorem mem_altFormDiagSubgroup_iff (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ)
    (X : altFormSubgroup α μ hα B) :
    X ∈ altFormDiagSubgroup α μ hα B ↔ X.1.1 ∈ toeplitzDiagSubgroup α μ hα := by rfl

private lemma blockDiag_const_quadForm_apply (Q : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (B : AltFormFamily α μ) (r : Fin N) :
    (blockAntiDiagId (α r) (μ r) : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) *
        (upperToeplitz fun j : Fin (α r) => if (j : ℕ) = 0 then Q r else 0)ᵀ *
        (blockAntiDiagId (α r) (μ r) : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) *
        altUpperToeplitz (B r) *
        (upperToeplitz fun j : Fin (α r) => if (j : ℕ) = 0 then Q r else 0) =
      altUpperToeplitz fun j : Fin (α r) => (Q r)ᵀ * B r j * Q r := by
  have hflip : (blockAntiDiagId (α r) (μ r) : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) *
      (upperToeplitz fun j : Fin (α r) => if (j : ℕ) = 0 then Q r else 0)ᵀ *
      (blockAntiDiagId (α r) (μ r) : Matrix (Fin (α r * μ r)) (Fin (α r * μ r)) ℂ) =
      hBlockMatrix fun j k : Fin (α r) => if j = k then (Q r)ᵀ else 0 := by
    rw [upperToeplitz_def, blockAntiDiagId_def, hBlockMatrix_transpose,
      hBlockMatrix_mul, hBlockMatrix_mul]
    congr 1; funext j k; rw [Finset.sum_eq_single k.rev]
    · simp only; rw [Finset.sum_eq_single j.rev]
      · simp only [Fin.rev_rev]; by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (k.rev : ℕ) ≠ j.rev := fun h => hjk (Fin.rev_inj.mp (Fin.ext h)).symm
          have hjrev : (j.rev : ℕ) = α r - (j : ℕ) - 1 := Fin.val_rev j
          have hkrev : (k.rev : ℕ) = α r - (k : ℕ) - 1 := Fin.val_rev k
          simp only [hjk, ↓reduceIte]; split_ifs with hle h0 <;> [ (exfalso; omega); simp; simp]
      · intro b _ hb; simp [hb.symm]
      · simp
    · intro b _ hb; simp [show b.rev ≠ k from fun h => hb (by rw [← h, Fin.rev_rev])]
    · simp
  have hr : (upperToeplitz fun j : Fin (α r) => if (j : ℕ) = 0 then Q r else 0) =
      hBlockMatrix fun j k : Fin (α r) => if j = k then Q r else 0 := by
    rw [upperToeplitz_def]; congr 1; funext j k; by_cases hjk : j = k
    · subst hjk; simp
    · have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
      simp only [hjk, ↓reduceIte]; split_ifs with hle h0 <;> [(exfalso; omega); rfl; rfl]
  rw [hflip, hr, altUpperToeplitz_def, altUpperToeplitz_def, hBlockMatrix_mul, hBlockMatrix_mul]
  congr 1; funext a c
  rw [Finset.sum_eq_single c] <;> [skip; (intro b _ hb; simp [hb]); simp]
  rw [Finset.sum_eq_single a] <;> [skip; (intro b _ hb; simp [hb.symm]); simp]
  simp only [↓reduceIte]; by_cases hac : (a : ℕ) ≤ c <;> simp [hac, Matrix.mul_assoc]

private lemma altUpperToeplitz_inj {αr mr ms : ℕ} :
    Function.Injective (altUpperToeplitz (α := αr) (mr := mr) (ms := ms) (R := ℂ)) := by
  intro A₁ A₂ h; ext d x y
  have h0 := congr_fun (congr_fun
    (hBlockMatrix_ext (by simpa [altUpperToeplitz_def] using h) ⟨0, Nat.zero_lt_of_lt d.2⟩ d) x) y
  have hle : (⟨0, Nat.zero_lt_of_lt d.2⟩ : Fin αr) ≤ d := Nat.zero_le _
  simpa [hle] using h0

/-- Exact characterization of `altFormDiagSubgroup`: block-diagonal `toeplitzDiagMatrix Q`
satisfying `(Q r)ᵀ * B r j * Q r = B r j` for all `r` and `j : Fin (α r)`. -/
theorem mem_altFormDiagSubgroup_eq_toeplitzDiagMatrix (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (B : AltFormFamily α μ) (X : altFormSubgroup α μ hα B) :
    X ∈ altFormDiagSubgroup α μ hα B ↔
      ∃ Q : ∀ r, Matrix (Fin (μ r)) (Fin (μ r)) ℂ,
        (∀ r (j : Fin (α r)), (Q r)ᵀ * B r j * Q r = B r j) ∧
        X.1.1.val = toeplitzDiagMatrix α μ Q := by
  rw [mem_altFormDiagSubgroup_iff, mem_toeplitzDiagSubgroup_iff]
  constructor
  · rintro ⟨Q, hQ⟩; refine ⟨Q, fun r => ?_, hQ⟩
    have hsol := X.2; rw [mem_altFormSubgroup_iff, hQ, toeplitzDiagMatrix_def, altFlipMatrix_def,
      altFormMatrix_def, blockDiagFin_transpose, blockDiagFin_mul, blockDiagFin_mul,
      blockDiagFin_mul, blockDiagFin_mul] at hsol
    rw [blockDiagFin_eq_blockMatrixFin, blockDiagFin_eq_blockMatrixFin] at hsol
    have hr := blockMatrixFin_ext hsol r r
    simp only [↓reduceDIte] at hr
    rw [blockDiag_const_quadForm_apply] at hr
    exact fun j => congr_fun (altUpperToeplitz_inj hr) j
  · rintro ⟨Q, _, hQ⟩; exact ⟨Q, hQ⟩

/-- For constant alternating coefficients `constAltFormCoeffs α μ B₀`, `X ∈ altFormDiagSubgroup`
iff `X` is `toeplitzDiagMatrix α μ Q` with `(Q r)ᵀ * B₀ r * Q r = B₀ r` for all `r`. -/
theorem altFormDiagSubgroup_const_iff (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (B₀ : ∀ r, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (hα0 : ∀ r, 0 < α r)
    (X : toeplitzBlockGroup α μ hα) :
    (∃ hX : X ∈ altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀),
        (⟨X, hX⟩ : altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀)) ∈
          altFormDiagSubgroup α μ hα (constAltFormCoeffs α μ B₀)) ↔
      ∃ Q : ∀ r, Matrix (Fin (μ r)) (Fin (μ r)) ℂ,
        (∀ r, (Q r)ᵀ * B₀ r * Q r = B₀ r) ∧ X.1.val = toeplitzDiagMatrix α μ Q := by
  constructor
  · rintro ⟨hX, hd⟩
    obtain ⟨Q, hQB, hXQ⟩ := (mem_altFormDiagSubgroup_eq_toeplitzDiagMatrix α μ hα
      (constAltFormCoeffs α μ B₀) ⟨X, hX⟩).mp hd
    exact ⟨Q, fun r => by simpa [constAltFormCoeffs_zero _ _ _ r (hα0 r)] using hQB r ⟨0, hα0 r⟩,
      hXQ⟩
  · rintro ⟨Q, hQB, hXQ⟩
    have hsol : altFlipMatrix α μ * X.1.valᵀ * altFlipMatrix α μ *
        altFormMatrix (constAltFormCoeffs α μ B₀) * X.1.val =
        altFormMatrix (constAltFormCoeffs α μ B₀) := by
      rw [hXQ, toeplitzDiagMatrix_def, altFlipMatrix_def, altFormMatrix_def, blockDiagFin_transpose,
        blockDiagFin_mul, blockDiagFin_mul, blockDiagFin_mul, blockDiagFin_mul]
      congr 1; funext r; rw [blockDiag_const_quadForm_apply]; congr 1; funext j
      rw [constAltFormCoeffs_def]; split_ifs with hj
      · exact hQB r
      · simp
    exact ⟨hsol, by rw [mem_altFormDiagSubgroup_iff, mem_toeplitzDiagSubgroup_iff]; exact ⟨Q, hXQ⟩⟩

/-- Subgroup `𝕍 ⊂ 𝕏` of unipotent elements (those in `toeplitzUnipotentSubgroup`). -/
def altFormUnipotentSubgroup (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ) :
    Subgroup (altFormSubgroup α μ hα B) where
  carrier := {X | X.1.1 ∈ toeplitzUnipotentSubgroup α μ hα}
  mul_mem' hX hY := (toeplitzUnipotentSubgroup α μ hα).mul_mem hX hY
  one_mem' := (toeplitzUnipotentSubgroup α μ hα).one_mem
  inv_mem' hX := (toeplitzUnipotentSubgroup α μ hα).inv_mem hX

/-- Membership characterization for `altFormUnipotentSubgroup`. -/
@[simp]
theorem mem_altFormUnipotentSubgroup_iff (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (B : AltFormFamily α μ) (X : altFormSubgroup α μ hα B) :
    X ∈ altFormUnipotentSubgroup α μ hα B ↔
      ∀ r (h0 : 0 < α r), toeplitzDiagZero α μ X.1.1.val r h0 = 1 := by
  change (X.1.1 ∈ toeplitzUnipotentSubgroup α μ hα) ↔ _
  rw [mem_toeplitzUnipotentSubgroup_iff]
  exact ⟨fun h => h.2, fun h => ⟨(mem_toeplitzBlockGroup_iff α μ hα X.1.1).mp X.1.2, h⟩⟩

/-- Lemma 3.3: `𝕍` is a normal subgroup of `𝕏`. -/
theorem altFormUnipotentSubgroup_normal (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (B : AltFormFamily α μ) : (altFormUnipotentSubgroup α μ hα B).Normal :=
  ⟨fun _ hu x => conj_mem_toeplitzUnipotentSubgroup hα x.1.2 hu⟩

/-- Conjugation action of `𝕆` on `𝕍` (`d ↦ (v ↦ d * v * d⁻¹)`). -/
def altFormConjAction (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ) :
    altFormDiagSubgroup α μ hα B →* MulAut (altFormUnipotentSubgroup α μ hα B) where
  toFun d :=
    { toFun := fun v => ⟨d.1 * v.1 * d.1⁻¹,
        (altFormUnipotentSubgroup_normal α μ hα B).conj_mem v.1 v.2 d.1⟩
      invFun := fun v => ⟨d.1⁻¹ * v.1 * d.1, by
        simpa using (altFormUnipotentSubgroup_normal α μ hα B).conj_mem v.1 v.2 d.1⁻¹⟩
      left_inv := fun _ => Subtype.ext (by group)
      right_inv := fun _ => Subtype.ext (by group)
      map_mul' := fun _ _ => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := MulEquiv.ext fun _ => Subtype.ext (by simp)
  map_mul' d₁ d₂ := MulEquiv.ext fun v => Subtype.ext (by
    change (d₁.1 * d₂.1) * v.1 * (d₁.1 * d₂.1)⁻¹ = d₁.1 * (d₂.1 * v.1 * d₂.1⁻¹) * d₁.1⁻¹
    group)

private noncomputable def diagProjMatrix {N : ℕ} (α μ : Fin N → ℕ)
    (X : Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ) :
    Matrix (Fin (sumDims fun r => α r * μ r)) (Fin (sumDims fun r => α r * μ r)) ℂ :=
  toeplitzDiagMatrix α μ (fun r => if h0 : 0 < α r then toeplitzDiagZero α μ X r h0 else 1)

private noncomputable def diagProjGL {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (x : toeplitzBlockGroup α μ hα) : toeplitzDiagSubgroup α μ hα :=
  let D : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ := fun r =>
    if h0 : 0 < α r then toeplitzDiagZero α μ x.1.val r h0 else 1
  have hD_unit : ∀ r (h0 : 0 < α r), IsUnit (toeplitzDiagZero α μ x.1.val r h0).det :=
    fun r h0 => (isUnit_det_and_inv_mem_of_isBlockUpperToeplitz hα
      ((mem_toeplitzBlockGroup_iff α μ hα x.1).mp x.2)).1.mp
      (isUnit_iff_exists_inv.mpr ⟨x.1⁻¹.val.det, by
        rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩) r h0
  let Dinv : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ := fun r =>
    if 0 < α r then (D r)⁻¹ else 1
  let g : GL (Fin (sumDims fun r => α r * μ r)) ℂ :=
    { val := toeplitzDiagMatrix α μ D
      inv := toeplitzDiagMatrix α μ Dinv
      val_inv := by
        rw [toeplitzDiagMatrix_mul, ← toeplitzDiagMatrix_one α μ]; congr 1; funext r
        dsimp only [D, Dinv]; split_ifs with h0
        exacts [Matrix.mul_nonsing_inv _ (hD_unit r h0), Matrix.mul_one 1]
      inv_val := by
        rw [toeplitzDiagMatrix_mul, ← toeplitzDiagMatrix_one α μ]; congr 1; funext r
        dsimp only [D, Dinv]; split_ifs with h0
        exacts [Matrix.nonsing_inv_mul _ (hD_unit r h0), Matrix.mul_one 1] }
  ⟨g, (mem_toeplitzDiagSubgroup_iff α μ hα g).mpr ⟨D, rfl⟩⟩

private lemma diagProjGL_val_eq {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (x : toeplitzBlockGroup α μ hα) :
    (diagProjGL α μ hα x).1.val = diagProjMatrix α μ x.1.val := rfl

private lemma diagProjGL_mul {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (x y : toeplitzBlockGroup α μ hα) :
    (diagProjGL α μ hα (x * y)).1 = (diagProjGL α μ hα x).1 * (diagProjGL α μ hα y).1 := by
  apply Units.ext
  simp only [Units.val_mul, diagProjGL_val_eq, diagProjMatrix, toeplitzDiagMatrix_mul]
  congr 1; funext r; split_ifs with h0
  · exact toeplitzDiagZero_mul hα ((mem_toeplitzBlockGroup_iff α μ hα x.1).mp x.2)
      ((mem_toeplitzBlockGroup_iff α μ hα y.1).mp y.2) r h0
  · exact (Matrix.mul_one 1).symm

private lemma diagProjGL_of_diag_mem {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    {d : GL (Fin (sumDims fun r => α r * μ r)) ℂ} (hd : d ∈ toeplitzDiagSubgroup α μ hα) :
    (diagProjGL α μ hα ⟨d, toeplitzDiagSubgroup_le α μ hα hd⟩).1 = d := by
  obtain ⟨D, hD⟩ := (mem_toeplitzDiagSubgroup_iff α μ hα d).mp hd
  apply Units.ext; rw [diagProjGL_val_eq, hD]; simp only [diagProjMatrix]; ext i j
  obtain ⟨⟨r, p⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective i
  obtain ⟨⟨s, q⟩, rfl⟩ := (blockFinEquiv fun u => α u * μ u).surjective j
  obtain ⟨⟨ja, _⟩, _⟩ := (mulFinEquiv (α r) (μ r)).surjective p
  have hr0 : 0 < α r := Nat.zero_lt_of_lt ja.2
  simp only [toeplitzDiagMatrix_def, blockDiagFin_apply]; split_ifs with hrs
  · subst hrs; simp [← toeplitzDiagMatrix_def, toeplitzDiagZero_toeplitzDiagMatrix α μ D r hr0]
  · rfl

private lemma diagProjGL_of_uni_mul_diag {N : ℕ} (α μ : Fin N → ℕ) (hα : StrictAnti α)
    {u d : GL (Fin (sumDims fun r => α r * μ r)) ℂ}
    (hu : u ∈ toeplitzUnipotentSubgroup α μ hα) (hd : d ∈ toeplitzDiagSubgroup α μ hα) :
    (diagProjGL α μ hα ⟨u * d, (toeplitzBlockGroup α μ hα).mul_mem
      (toeplitzUnipotentSubgroup_le α μ hα hu) (toeplitzDiagSubgroup_le α μ hα hd)⟩).1 = d := by
  have hu_mem := toeplitzUnipotentSubgroup_le α μ hα hu
  have hd_mem := toeplitzDiagSubgroup_le α μ hα hd
  have hproj_u : (diagProjGL α μ hα ⟨u, hu_mem⟩).1 = 1 := by
    apply Units.ext
    rw [diagProjGL_val_eq, diagProjMatrix, Units.val_one, ← toeplitzDiagMatrix_one α μ]
    congr 1; funext r; split_ifs with h0
    · exact ((mem_toeplitzUnipotentSubgroup_iff α μ hα u).mp hu).2 r h0
    · rfl
  have hmul := diagProjGL_mul α μ hα ⟨u, hu_mem⟩ ⟨d, hd_mem⟩
  change (diagProjGL α μ hα ⟨u * d, _⟩).1 =
      (diagProjGL α μ hα ⟨u, hu_mem⟩).1 * (diagProjGL α μ hα ⟨d, hd_mem⟩).1 at hmul
  rw [hmul, hproj_u, diagProjGL_of_diag_mem α μ hα hd, one_mul]

/-- Conditional semidirect product `𝕍 ⋊ 𝕆 ≃* 𝕏` for general `B` whenever the diagonal
projection `toeplitzDiagMatrix α μ (fun r => toeplitzDiagZero α μ X r h0)` preserves `𝕏`. -/
noncomputable def altFormSemidirectProductEquiv_of_diagClosed (α μ : Fin N → ℕ)
    (hα : StrictAnti α) (B : AltFormFamily α μ)
    (hclosed : ∀ X : altFormSubgroup α μ hα B,
      ∃ d ∈ altFormDiagSubgroup α μ hα B,
        d.1.1.val = toeplitzDiagMatrix α μ (fun r =>
          if h0 : 0 < α r then toeplitzDiagZero α μ X.1.1.val r h0 else 1)) :
    altFormUnipotentSubgroup α μ hα B ⋊[altFormConjAction α μ hα B]
        altFormDiagSubgroup α μ hα B ≃* altFormSubgroup α μ hα B where
  toFun p := ⟨p.left.1 * p.right.1, (altFormSubgroup α μ hα B).mul_mem p.left.1.2 p.right.1.2⟩
  invFun X :=
    let d := diagProjGL α μ hα X.1
    let d_blk : toeplitzBlockGroup α μ hα := ⟨d.1, toeplitzDiagSubgroup_le α μ hα d.2⟩
    have hdX : d_blk ∈ altFormSubgroup α μ hα B := by
      rcases hclosed X with ⟨d', _, hd'_val⟩
      have hd_eq : d_blk = d'.1 := Subtype.ext (Units.ext (by
        change (diagProjGL α μ hα X.1).1.val = d'.1.1.val
        rw [diagProjGL_val_eq, diagProjMatrix, hd'_val]))
      rw [hd_eq]; exact d'.2
    let d_sub : altFormDiagSubgroup α μ hα B := ⟨⟨d_blk, hdX⟩, d.2⟩
    let xd_blk : toeplitzBlockGroup α μ hα := X.1 * d_blk⁻¹
    have hxd_uni : xd_blk.1 ∈ toeplitzUnipotentSubgroup α μ hα := by
      rw [mem_toeplitzUnipotentSubgroup_iff]
      refine ⟨(mem_toeplitzBlockGroup_iff α μ hα xd_blk.1).mp xd_blk.2, fun r h0 => ?_⟩
      have hd_inv_mem := toeplitzDiagSubgroup_le α μ hα ((toeplitzDiagSubgroup α μ hα).inv_mem d.2)
      have hX_T := (mem_toeplitzBlockGroup_iff α μ hα X.1.1).mp X.1.2
      have hdi_T := (mem_toeplitzBlockGroup_iff α μ hα d.1⁻¹).mp hd_inv_mem
      have hd_T := (mem_toeplitzBlockGroup_iff α μ hα d.1).mp (toeplitzDiagSubgroup_le α μ hα d.2)
      have hmul_d := toeplitzDiagZero_mul hα hd_T hdi_T r h0
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, toeplitzDiagZero_one] at hmul_d
      have hdz_d : toeplitzDiagZero α μ d.1.val r h0 = toeplitzDiagZero α μ X.1.1.val r h0 := by
        change toeplitzDiagZero α μ (diagProjMatrix α μ X.1.1.val) r h0 = _
        rw [diagProjMatrix, toeplitzDiagZero_toeplitzDiagMatrix]; simp [h0]
      change toeplitzDiagZero α μ (X.1.1.val * d.1⁻¹.val) r h0 = 1
      rw [toeplitzDiagZero_mul hα hX_T hdi_T, ← hdz_d, ← hmul_d]
    let xd_sol : altFormSubgroup α μ hα B :=
      ⟨xd_blk, (altFormSubgroup α μ hα B).mul_mem X.2 ((altFormSubgroup α μ hα B).inv_mem hdX)⟩
    ⟨⟨xd_sol, hxd_uni⟩, d_sub⟩
  left_inv p := by
    have hR := diagProjGL_of_uni_mul_diag α μ hα p.left.2 p.right.2
    refine SemidirectProduct.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_)))
      (Subtype.ext (Subtype.ext (Subtype.ext hR)))
    change (p.left.1.1.1 * p.right.1.1.1) * (diagProjGL α μ hα
      ⟨p.left.1.1.1 * p.right.1.1.1, _⟩).1⁻¹ = p.left.1.1.1
    rw [hR, mul_assoc, mul_inv_cancel, mul_one]
  right_inv X := Subtype.ext (Subtype.ext (by simp))
  map_mul' p₁ p₂ := Subtype.ext (by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul]
    rw [show ((altFormConjAction α μ hα B p₁.right) p₂.left).1.1 =
        p₁.right.1.1 * p₂.left.1.1 * p₁.right.1.1⁻¹ from rfl]
    group)

/-- Lemma 3.3: semidirect product decomposition `𝕏 ≃* 𝕍 ⋊ 𝕆` for constant
alternating coefficients `constAltFormCoeffs α μ B₀`. -/
noncomputable def altFormSemidirectProductEquiv (α μ : Fin N → ℕ) (hα : StrictAnti α)
    (B₀ : ∀ r, Matrix (Fin (μ r)) (Fin (μ r)) ℂ) (hα0 : ∀ r, 0 < α r)
    (hdet : ∀ r, IsUnit (B₀ r).det) (hB₀ : ∀ r, (B₀ r)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B₀ r) :
    altFormUnipotentSubgroup α μ hα (constAltFormCoeffs α μ B₀) ⋊[altFormConjAction α μ hα
        (constAltFormCoeffs α μ B₀)]
      altFormDiagSubgroup α μ hα (constAltFormCoeffs α μ B₀) ≃*
        altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀) :=
  altFormSemidirectProductEquiv_of_diagClosed α μ hα (constAltFormCoeffs α μ B₀) fun X => by
    have hsol := X.2; rw [mem_altFormSubgroup_iff] at hsol
    have hT := (mem_toeplitzBlockGroup_iff α μ hα X.1.1).mp X.1.2
    have hB := altFormCoeffs_constAltFormCoeffs hα0 hdet hB₀
    obtain ⟨A₀, _, _, hA₀, _, _, hXeq⟩ := (lemma_eqT_iff hα hB hB X.1.1.val).mp ⟨hT, hsol⟩
    have hD0 : ∀ r, (toeplitzDiagZero α μ X.1.1.val r (hα0 r))ᵀ * B₀ r *
        toeplitzDiagZero α μ X.1.1.val r (hα0 r) = B₀ r := fun r => by
      have h0_eq : toeplitzDiagZero α μ X.1.1.val r (hα0 r) = A₀ r := by
        rw [hXeq, solveAltFormMatrix_def, blockToeplitzSeq_def, toeplitzDiagZero_blockMatrixFin,
          solveAltFormBlocks_diag_zero hα _ _ _ _ _ r (hα0 r)]
      rw [h0_eq]; simpa [constAltFormCoeffs_zero α μ B₀ r (hα0 r)] using hA₀ r
    let d := diagProjGL α μ hα X.1
    let d_blk : toeplitzBlockGroup α μ hα := ⟨d.1, toeplitzDiagSubgroup_le α μ hα d.2⟩
    have hd_val : d.1.val = toeplitzDiagMatrix α μ (fun r =>
        toeplitzDiagZero α μ X.1.1.val r (hα0 r)) := by
      rw [diagProjGL_val_eq, diagProjMatrix]; congr 1; funext r; simp [hα0 r]
    have hd_spec := (altFormDiagSubgroup_const_iff α μ hα B₀ hα0 d_blk).mpr
      ⟨fun r => toeplitzDiagZero α μ X.1.1.val r (hα0 r), hD0, hd_val⟩
    exact ⟨⟨d_blk, hd_spec.1⟩, hd_spec.2, by
      change d.1.val = _; rw [hd_val]; congr 1; funext r; simp [hα0 r]⟩

private lemma ce_B00_skew :
    (![![0, 1], ![-1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
      ((-1 : ℂ) ^ (2 - 1)) • ![![0, 1], ![-1, 0]] := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![-1, 0]]
  change Mᵀ = ((-1 : ℂ) ^ (2 - 1)) • M
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, neg_one_smul]; ext x y
  rw [Matrix.transpose_apply, Matrix.neg_apply]; fin_cases x <;> fin_cases y <;> simp [M]

/-- Errata counterexample for Lemma 3.3: for non-constant `B`, `Qᵀ B₀ Q = B₀` does not imply
`toeplitzDiagMatrix α μ Q ∈ 𝕏`. -/
theorem errata_counterexample_lemauni_diag_nonconstant :
    let α : Fin 1 → ℕ := fun _ => 2
    let μ : Fin 1 → ℕ := fun _ => 2
    let J0 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![-1, 0]]
    let B : AltFormFamily α μ := fun _ j => if (j : ℕ) = 0 then J0 else 1
    let Q : ∀ r : Fin 1, Matrix (Fin (μ r)) (Fin (μ r)) ℂ :=
      fun _ => ![![(2 : ℂ), 0], ![0, 1 / 2]]
    let hα : StrictAnti α := fun a b h => absurd h (by omega)
    AltFormCoeffs α μ B ∧
      (∀ r : Fin 1, (Q r)ᵀ * B r ⟨0, by decide⟩ * Q r = B r ⟨0, by decide⟩) ∧
      ∃ (g : GL (Fin (sumDims fun r => α r * μ r)) ℂ) (hg : g ∈ toeplitzDiagSubgroup α μ hα),
        g.val = toeplitzDiagMatrix α μ Q ∧
        (⟨g, toeplitzDiagSubgroup_le α μ hα hg⟩ : toeplitzBlockGroup α μ hα) ∉
          altFormSubgroup α μ hα B := by
  intro α μ J0 B Q hα
  have hB : AltFormCoeffs α μ B := by
    rw [altFormCoeffs_def]
    refine ⟨fun _ => by decide, fun r h0 => ?_, fun r j => ?_⟩
    · change IsUnit J0.det; rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [J0]
    · fin_cases j <;> [exact ce_B00_skew; (ext x y; fin_cases x <;> fin_cases y <;> simp [B, α])]
  have hQT : !![(2 : ℂ), 0; 0, 1 / 2]ᵀ = !![(2 : ℂ), 0; 0, 1 / 2] := by
    ext x y; fin_cases x <;> fin_cases y <;> rfl
  have hQ0 : ∀ r : Fin 1, (Q r)ᵀ * B r ⟨0, by decide⟩ * Q r = B r ⟨0, by decide⟩ := fun r => by
    change (!![(2 : ℂ), 0; 0, 1 / 2])ᵀ * !![(0 : ℂ), 1; -1, 0] * !![(2 : ℂ), 0; 0, 1 / 2] =
      !![(0 : ℂ), 1; -1, 0]
    rw [hQT, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext x y; fin_cases x <;> fin_cases y <;> norm_num
  let Qinv : ∀ r : Fin 1, Matrix (Fin (μ r)) (Fin (μ r)) ℂ :=
    fun _ => ![![(1 / 2 : ℂ), 0], ![0, 2]]
  have hQQinv : (fun r => Q r * Qinv r) = fun _ => 1 := funext fun r => by
    change !![(2 : ℂ), 0; 0, 1 / 2] * !![(1 / 2 : ℂ), 0; 0, 2] = 1
    rw [Matrix.mul_fin_two]; ext x y; fin_cases x <;> fin_cases y <;> norm_num
  have hQinvQ : (fun r => Qinv r * Q r) = fun _ => 1 := funext fun r => by
    change !![(1 / 2 : ℂ), 0; 0, 2] * !![(2 : ℂ), 0; 0, 1 / 2] = 1
    rw [Matrix.mul_fin_two]; ext x y; fin_cases x <;> fin_cases y <;> norm_num
  let g : GL (Fin (sumDims fun r => α r * μ r)) ℂ :=
    { val := toeplitzDiagMatrix α μ Q, inv := toeplitzDiagMatrix α μ Qinv
      val_inv := by rw [toeplitzDiagMatrix_mul, hQQinv, toeplitzDiagMatrix_one]
      inv_val := by rw [toeplitzDiagMatrix_mul, hQinvQ, toeplitzDiagMatrix_one] }
  have hg := (mem_toeplitzDiagSubgroup_iff α μ hα g).mpr ⟨Q, rfl⟩
  refine ⟨hB, hQ0, g, hg, rfl, fun hmem => ?_⟩
  obtain ⟨Q', hQ'B, hQ'eq⟩ :=
    (mem_altFormDiagSubgroup_eq_toeplitzDiagMatrix α μ hα B
      ⟨⟨g, toeplitzDiagSubgroup_le α μ hα hg⟩, hmem⟩).mp
      ((mem_altFormDiagSubgroup_iff α μ hα B _).mpr hg)
  have h00 : Q 0 = Q' 0 := by
    simpa only [g, toeplitzDiagZero_toeplitzDiagMatrix] using
      congrArg (fun M => toeplitzDiagZero α μ M 0 (by decide)) hQ'eq
  have h1 := hQ'B 0 ⟨1, by decide⟩; rw [← h00] at h1
  have h1' : !![(2 : ℂ), 0; 0, 1 / 2]ᵀ * 1 * !![(2 : ℂ), 0; 0, 1 / 2] = 1 := h1
  rw [hQT, Matrix.mul_one, Matrix.mul_fin_two] at h1'
  have h00_entry := congr_fun (congr_fun h1' 0) 0; norm_num at h00_entry

/-! ### 2. Sharp nilpotency bound `(V - 1)^(2 α₀ - 1) = 0` and counterexample to `α₀` -/

/-- Lemma 3.3: sharp nilpotency bound `(V - 1)^(2 α₀ - 1) = 0` for `V ∈ 𝕍`. -/
theorem pow_two_mul_alphaZero_sub_one_eq_zero_of_mem_altFormUnipotentSubgroup
    (α μ : Fin N → ℕ) (hα : StrictAnti α) (B : AltFormFamily α μ)
    (hB : AltFormCoeffs α μ B) (hN : 0 < N)
    {V : altFormSubgroup α μ hα B} (hV : V ∈ altFormUnipotentSubgroup α μ hα B) :
    ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (2 * α ⟨0, hN⟩ - 1) = 0 := by
  have h00 : 0 < α ⟨0, hN⟩ := ((altFormCoeffs_def α μ B).mp hB).1 ⟨0, hN⟩
  have hmax : (if h : 0 < N then max 1 (2 * α ⟨0, h⟩ - 1) else 1) = 2 * α ⟨0, hN⟩ - 1 := by
    simp only [hN, ↓reduceDIte]; omega
  rw [← hmax]
  exact pow_sub_one_eq_zero_of_diag_eq_one hα ((mem_toeplitzBlockGroup_iff α μ hα V.1.1).mp V.1.2)
    (fun r h0 => (mem_altFormUnipotentSubgroup_iff α μ hα B V).mp hV r h0)

private lemma ce_hdiag_H_helper {N : ℕ} {α μ : Fin N → ℕ}
    (B₀ : ∀ r : Fin N, Matrix (Fin (μ r)) (Fin (μ r)) ℂ)
    (p t : Fin N) (hpt : p < t) (k : ℕ) (F : Matrix (Fin (μ t)) (Fin (μ p)) ℂ)
    (r : Fin N) (h0 : 0 < α r) :
    toeplitzDiagZero α μ (toeplitzUnipotentH α μ B₀ p t hpt k F) r h0 = 1 := by
  ext x y; rw [toeplitzDiagZero_def, Matrix.of_apply]
  by_cases hrp : r = p
  · subst hrp; rw [toeplitzUnipotentH_def, blockMatrixFin_apply]
    simp only [↓reduceDIte, Matrix.submatrix_apply, finCongr_refl]
    exact toeplitzUnipotentHDiagBlock_diag_zero (α r) (μ r) (2 * k + (α r - α t)) k (B₀ r)
      (Fᵀ * B₀ t * F * (B₀ r)⁻¹) ⟨0, h0⟩ x y
  · by_cases hrt : r = t
    · subst hrt; rw [toeplitzUnipotentH_def, blockMatrixFin_apply]
      simp only [hpt.ne', ↓reduceDIte, Matrix.submatrix_apply, finCongr_refl]
      exact toeplitzUnipotentHDiagBlock_diag_zero (α r) (μ r) (2 * k + (α p - α r)) k (B₀ r)
        (B₀ r * F * (B₀ p)⁻¹ * Fᵀ) ⟨0, h0⟩ x y
    · rw [toeplitzUnipotentH_block_outside α μ B₀ p t hpt k F (Or.inl ⟨hrp, hrt⟩)]
      simp only [↓reduceDIte, Matrix.one_apply, (mulFinEquiv (α r) (μ r)).injective.eq_iff,
        Prod.mk.injEq, true_and]

private abbrev ce_alpha : Fin 2 → ℕ := fun r => if (r : ℕ) = 0 then 2 else 1
private abbrev ce_mu : Fin 2 → ℕ := fun r => if (r : ℕ) = 0 then 2 else 1

private def ce_B0 : ∀ r : Fin 2, Matrix (Fin (ce_mu r)) (Fin (ce_mu r)) ℂ
  | ⟨0, _⟩ => ![![0, 1], ![-1, 0]]
  | ⟨1, _⟩ => 1

private def ce_F : Matrix (Fin (ce_mu 1)) (Fin (ce_mu 0)) ℂ := ![![(1 : ℂ), 0]]

private def ce_B00_inv : Matrix (Fin (ce_mu 0)) (Fin (ce_mu 0)) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0

private lemma ce_sum_mu0 (f : Fin (ce_mu 0) → ℂ) :
    ∑ k, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := Fin.sum_univ_two f

private lemma ce_sum_mu1 (f : Fin (ce_mu 1) → ℂ) : ∑ k, f k = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

private lemma ce_B00_inv_eq : (ce_B0 0)⁻¹ = ce_B00_inv := by
  refine Matrix.inv_eq_right_inv ?_; ext u v; rw [Matrix.mul_apply, ce_sum_mu0]
  have hmod : (1 : ℕ) % ce_mu 0 = 1 := rfl
  fin_cases u <;> fin_cases v <;> simp [ce_B0, ce_B00_inv, hmod]

private lemma ce_H_sq_ne_zero :
    (toeplitzUnipotentH ce_alpha ce_mu ce_B0 0 1 (by decide) 0 ce_F - 1) ^ 2 ≠ 0 := by
  set H := toeplitzUnipotentH ce_alpha ce_mu ce_B0 0 1 (by decide) 0 ce_F
  let idx : ∀ r : Fin 2, Fin (ce_alpha r) → Fin (ce_mu r) →
      Fin (sumDims fun s => ce_alpha s * ce_mu s) :=
    fun r j x => blockFinEquiv (fun s => ce_alpha s * ce_mu s) ⟨r, mulFinEquiv _ _ (j, x)⟩
  set r0 := idx 0 ⟨0, by decide⟩ ⟨1, by decide⟩
  set c0 := idx 0 ⟨1, by decide⟩ ⟨0, by decide⟩
  set m0 := idx 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have hne01 : ∀ j x, idx 0 j x ≠ m0 := fun j x h =>
    (by decide : (0 : ℕ) ≠ 1)
      (congrArg Fin.val (congrArg Sigma.fst ((blockFinEquiv _).injective h)))
  have hinj0 : ∀ {j₁ j₂ : Fin (ce_alpha 0)} {x₁ x₂ : Fin (ce_mu 0)},
      (j₁ : ℕ) ≠ (j₂ : ℕ) ∨ (x₁ : ℕ) ≠ (x₂ : ℕ) → idx 0 j₁ x₁ ≠ idx 0 j₂ x₂ := fun hne h => by
    have hs := (blockFinEquiv _).injective h
    have hp := (mulFinEquiv _ _).injective (eq_of_heq (Sigma.ext_iff.mp hs).2)
    rcases hne with hj | hx <;> [exact hj (congrArg (fun q => (q.1 : ℕ)) hp);
      exact hx (congrArg (fun q => (q.2 : ℕ)) hp)]
  have hstep : 2 * 0 + (ce_alpha 0 - ce_alpha 1) = 1 := rfl
  have hK_entry : ∀ a b : Fin (ce_mu 0),
      ((ce_B0 0)⁻¹ * (ce_Fᵀ * ce_B0 1 * ce_F * (ce_B0 0)⁻¹) * ce_B0 0) a b =
        if (a : ℕ) = 1 ∧ (b : ℕ) = 0 then 1 else 0 := fun a b => by
    have hBdet : IsUnit (ce_B0 0).det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [ce_B0]
    have hmat : (ce_B0 0)⁻¹ * (ce_Fᵀ * ce_B0 1 * ce_F * (ce_B0 0)⁻¹) * ce_B0 0 =
        ce_B00_inv * (ce_Fᵀ * ce_F) := by
      rw [Matrix.mul_assoc _ _ (ce_B0 0), Matrix.mul_assoc (ce_Fᵀ * ce_B0 1 * ce_F),
        Matrix.nonsing_inv_mul _ hBdet, Matrix.mul_one, show ce_B0 1 = 1 from rfl, Matrix.mul_one,
        ce_B00_inv_eq]
    rw [hmat, Matrix.mul_apply, ce_sum_mu0]
    have hFTF : ∀ u v : Fin (ce_mu 0), (ce_Fᵀ * ce_F) u v =
        if (u : ℕ) = 0 ∧ (v : ℕ) = 0 then 1 else 0 := fun u v => by
      rw [Matrix.mul_apply, ce_sum_mu1, Matrix.transpose_apply]
      fin_cases u <;> fin_cases v <;> simp [ce_F]
    simp only [hFTF, ce_B00_inv, Matrix.of_apply]; fin_cases a <;> fin_cases b <;> norm_num
  have hdiag_block : ∀ (j : Fin (ce_alpha 0)) (x : Fin (ce_mu 0)), (H - 1) r0 (idx 0 j x) =
      if (j : ℕ) = 1 ∧ (x : ℕ) = 0 then -(1 / 2 : ℂ) else 0 := fun j x => by
    rw [Matrix.sub_apply]
    have hH0 : H r0 (idx 0 j x) =
        toeplitzUnipotentHDiagBlock (ce_alpha 0) (ce_mu 0) (2 * 0 + (ce_alpha 0 - ce_alpha 1)) 0
          (ce_B0 0) (ce_Fᵀ * ce_B0 1 * ce_F * (ce_B0 0)⁻¹)
          (mulFinEquiv _ _ (⟨0, by decide⟩, ⟨1, by decide⟩)) (mulFinEquiv _ _ (j, x)) := by
      dsimp only [H, r0, idx]; rw [toeplitzUnipotentH_def, blockMatrixFin_apply]
      simp only [↓reduceDIte, Matrix.submatrix_apply, finCongr_refl, Equiv.refl_apply]
    rw [hH0]; fin_cases j <;> fin_cases x
    · rw [Matrix.one_apply_ne (hinj0 (Or.inr (by decide))).symm, sub_zero,
        toeplitzUnipotentHDiagBlock_diag_zero]; simp
    · rw [Matrix.one_apply_eq, toeplitzUnipotentHDiagBlock_diag_zero]; simp
    · rw [Matrix.one_apply_ne (hinj0 (Or.inl (by decide))), sub_zero]
      have hblk := toeplitzUnipotentHDiagBlock_step (mr := ce_mu 0) (k := 0) Nat.zero_lt_one
        (by decide : 1 < ce_alpha 0) (ce_B0 0) (ce_Fᵀ * ce_B0 1 * ce_F * (ce_B0 0)⁻¹)
        ⟨1, by decide⟩ ⟨0, by decide⟩
      simp only [hstep] at hblk ⊢
      rw [hblk, Matrix.smul_apply, smul_eq_mul, pow_zero, mul_one,
        hK_entry ⟨1, by decide⟩ ⟨0, by decide⟩]; simp
    · rw [Matrix.one_apply_ne (hinj0 (Or.inl (by decide))), sub_zero]
      have hblk := toeplitzUnipotentHDiagBlock_step (mr := ce_mu 0) (k := 0) Nat.zero_lt_one
        (by decide : 1 < ce_alpha 0) (ce_B0 0) (ce_Fᵀ * ce_B0 1 * ce_F * (ce_B0 0)⁻¹)
        ⟨1, by decide⟩ ⟨1, by decide⟩
      simp only [hstep] at hblk ⊢
      rw [hblk, Matrix.smul_apply, smul_eq_mul, hK_entry ⟨1, by decide⟩ ⟨1, by decide⟩]; simp
  have hr0_1 : (H - 1) r0 m0 = -1 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (hne01 ⟨0, by decide⟩ ⟨1, by decide⟩), sub_zero]
    have hH1 : H r0 m0 = (rectUpperToeplitz (ce_alpha 0) (ce_alpha 1) (ce_mu 0) (ce_mu 1) fun j =>
        if (j : ℕ) = 0 then ((-1 : ℂ) ^ (0 + 1)) • ((ce_B0 0)⁻¹ * ce_Fᵀ * ce_B0 1) else 0)
        (mulFinEquiv _ _ (⟨0, by decide⟩, ⟨1, by decide⟩))
        (mulFinEquiv _ _ (⟨0, by decide⟩, ⟨0, by decide⟩)) := by
      dsimp only [H, r0, m0, idx]; rw [toeplitzUnipotentH_def, blockMatrixFin_apply]; rfl
    rw [hH1, rectUpperToeplitz_block_apply]
    simp only [show ¬ (ce_alpha 0 ≤ ce_alpha 1) by decide, ↓reduceDIte, Nat.zero_le, Nat.sub_zero,
      ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    have hval : ((ce_B0 0)⁻¹ * ce_Fᵀ * ce_B0 1) ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := by
      rw [show ce_B0 1 = 1 from rfl, Matrix.mul_one, ce_B00_inv_eq, Matrix.mul_apply, ce_sum_mu0]
      simp [ce_B00_inv, ce_F, show (1 : ℕ) % ce_mu 0 = 1 from rfl]; rfl
    rw [hval, mul_one]; norm_num
  have hc0_c0 : (H - 1) c0 c0 = 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    have hHcc : H c0 c0 =
        toeplitzUnipotentHDiagBlock (ce_alpha 0) (ce_mu 0) (2 * 0 + (ce_alpha 0 - ce_alpha 1)) 0
          (ce_B0 0) (ce_Fᵀ * ce_B0 1 * ce_F * (ce_B0 0)⁻¹)
          (mulFinEquiv _ _ (⟨1, by decide⟩, ⟨0, by decide⟩))
          (mulFinEquiv _ _ (⟨1, by decide⟩, ⟨0, by decide⟩)) := by
      dsimp only [H, c0, idx]; rw [toeplitzUnipotentH_def, blockMatrixFin_apply]
      simp only [↓reduceDIte, Matrix.submatrix_apply, finCongr_refl, Equiv.refl_apply]
    rw [hHcc, toeplitzUnipotentHDiagBlock_diag_zero]; simp
  have hm0_c0 : (H - 1) m0 c0 = 1 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (hne01 ⟨1, by decide⟩ ⟨0, by decide⟩).symm, sub_zero]
    have hH2 : H m0 c0 = (rectUpperToeplitz (ce_alpha 1) (ce_alpha 0) (ce_mu 1) (ce_mu 0) fun j =>
        if (j : ℕ) = 0 then ce_F else 0)
        (mulFinEquiv _ _ (⟨0, by decide⟩, ⟨0, by decide⟩))
        (mulFinEquiv _ _ (⟨1, by decide⟩, ⟨0, by decide⟩)) := by
      dsimp only [H, m0, c0, idx]; rw [toeplitzUnipotentH_def, blockMatrixFin_apply]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte, Matrix.submatrix_apply,
        finCongr_refl, Equiv.refl_apply]
    rw [hH2, rectUpperToeplitz_block_apply]
    simp only [show ce_alpha 1 ≤ ce_alpha 0 by decide,
      show 0 + (ce_alpha 0 - ce_alpha 1) ≤ 1 by decide, ↓reduceDIte,
      show (1 : ℕ) - 0 - (ce_alpha 0 - ce_alpha 1) = 0 from rfl, ↓reduceIte]; norm_num [ce_F]
  have hne_cm : m0 ≠ c0 := (hne01 ⟨1, by decide⟩ ⟨0, by decide⟩).symm
  have hr0_apply : ∀ k, (H - 1) r0 k =
      if k = c0 then -(1 / 2 : ℂ) else if k = m0 then -1 else 0 := fun k => by
    obtain ⟨⟨rk, pk⟩, rfl⟩ := (blockFinEquiv (fun r => ce_alpha r * ce_mu r)).surjective k
    fin_cases rk
    · obtain ⟨⟨jk, xk⟩, rfl⟩ := (mulFinEquiv (ce_alpha 0) (ce_mu 0)).surjective pk
      change (H - 1) r0 (idx 0 jk xk) =
        if idx 0 jk xk = c0 then -(1 / 2 : ℂ) else if idx 0 jk xk = m0 then -1 else 0
      rw [hdiag_block jk xk, ite_eq_right_iff.mpr (fun h => absurd h (hne01 jk xk))]
      fin_cases jk <;> fin_cases xk
      · have hne : idx 0 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ c0 :=
          hinj0 (j₁ := ⟨0, by decide⟩) (j₂ := ⟨1, by decide⟩) (Or.inl (by decide))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
      · have hne : idx 0 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ c0 :=
          hinj0 (j₁ := ⟨0, by decide⟩) (j₂ := ⟨1, by decide⟩) (Or.inl (by decide))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
      · have heq : idx 0 ⟨1, by decide⟩ ⟨0, by decide⟩ = c0 := rfl
        rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]; simp
      · have hne : idx 0 ⟨1, by decide⟩ ⟨1, by decide⟩ ≠ c0 :=
          hinj0 (x₁ := ⟨1, by decide⟩) (x₂ := ⟨0, by decide⟩) (Or.inr (by decide))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
    · obtain ⟨⟨jk, xk⟩, rfl⟩ := (mulFinEquiv (ce_alpha 1) (ce_mu 1)).surjective pk
      fin_cases jk; fin_cases xk
      change (H - 1) r0 m0 = if m0 = c0 then -(1 / 2 : ℂ) else if m0 = m0 then -1 else 0
      simp [hr0_1, hne_cm]
  have h_entry : ((H - 1) ^ 2 : Matrix _ _ ℂ) r0 c0 = -1 := by
    rw [sq, Matrix.mul_apply]; simp_rw [hr0_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_cm, Finset.mem_univ m0⟩), ← add_assoc]
    simp only [↓reduceIte, hne_cm, hc0_c0, hm0_c0, mul_zero, mul_one, zero_add]
    rw [Finset.sum_eq_zero fun k hk => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simp [hk.1, hk.2],
      add_zero]
  intro hsq; have hz := congr_fun (congr_fun hsq r0) c0
  rw [h_entry, Matrix.zero_apply] at hz; norm_num at hz

private lemma ce_alpha_strictAnti : StrictAnti ce_alpha := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [ce_alpha]

/-- Counterexample for Lemma 3.3: for `N = 2`, `α = ![2, 1]`, `μ = ![2, 1]`, a generator
`H_{0,1,0}(F) ∈ 𝕍` satisfies `(H - 1) ^ (α 0) ≠ 0` (i.e. `(H - 1)^2 ≠ 0`), proving `2 * α_0 - 1`
is sharp rather than the printed `≤ α_1 - 1`. -/
theorem errata_counterexample_lemauni_unipotent_order :
    let α : Fin 2 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
    let μ : Fin 2 → ℕ := fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
    let B₀ : ∀ r : Fin 2, Matrix (Fin (μ r)) (Fin (μ r)) ℂ := fun
      | ⟨0, _⟩ => ![![0, 1], ![-1, 0]]
      | ⟨1, _⟩ => 1
    let F : Matrix (Fin (μ 1)) (Fin (μ 0)) ℂ := ![![(1 : ℂ), 0]]
    let H := toeplitzUnipotentH α μ B₀ 0 1 (by decide) 0 F
    let hα : StrictAnti α := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [α]
    let _hB : AltFormCoeffs α μ (constAltFormCoeffs α μ B₀) :=
      altFormCoeffs_constAltFormCoeffs (fun r => by fin_cases r <;> decide)
        (fun r => by
          fin_cases r <;> [ (rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [B₀]); simp [B₀]])
        (fun r => by
          fin_cases r <;> [exact ce_B00_skew; (ext x y; fin_cases x; fin_cases y; simp [B₀, α])])
    ∃ V : altFormSubgroup α μ hα (constAltFormCoeffs α μ B₀),
      V ∈ altFormUnipotentSubgroup α μ hα (constAltFormCoeffs α μ B₀) ∧
      (V.1.1.val : Matrix _ _ ℂ) = H ∧
      ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (α 0) ≠ 0 ∧
      ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (2 * α 0 - 1) = 0 := by
  intro α μ B₀ F H hα _hB
  have hcast : ∀ (α' μ' : Fin 2 → ℕ) (hα' : StrictAnti α')
      (B' : ∀ r : Fin 2, Matrix (Fin (μ' r)) (Fin (μ' r)) ℂ)
      (hα_e : α' = ce_alpha) (hμ_e : μ' = ce_mu)
      (hB_e : ∀ r : Fin 2, HEq (B' r) (ce_B0 r))
      (F' : Matrix (Fin (μ' 1)) (Fin (μ' 0)) ℂ) (hF_e : HEq F' ce_F),
      ∃ V : altFormSubgroup α' μ' hα' (constAltFormCoeffs α' μ' B'),
        V ∈ altFormUnipotentSubgroup α' μ' hα' (constAltFormCoeffs α' μ' B') ∧
        (V.1.1.val : Matrix _ _ ℂ) = toeplitzUnipotentH α' μ' B' 0 1 (by decide) 0 F' ∧
        ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (α' 0) ≠ 0 ∧
        ((V.1.1.val : Matrix _ _ ℂ) - 1) ^ (2 * α' 0 - 1) = 0 := by
    rintro _ _ hα' B' rfl rfl hB_e F' hF_e
    have hB' : B' = ce_B0 := funext fun r => eq_of_heq (hB_e r)
    have hF' : F' = ce_F := eq_of_heq hF_e
    subst hB' hF'
    have hh : hα' = ce_alpha_strictAnti := Subsingleton.elim _ _
    subst hh
    set H0 := toeplitzUnipotentH ce_alpha ce_mu ce_B0 0 1 (by decide) 0 ce_F
    have hT := isBlockUpperToeplitz_toeplitzUnipotentH ce_alpha ce_mu ce_B0 0 1 (by decide) 0 ce_F
    have hdiag := ce_hdiag_H_helper (α := ce_alpha) ce_B0 0 1 (by decide) 0 ce_F
    have hnil : IsNilpotent (H0 - 1) :=
      ⟨_, pow_sub_one_eq_zero_of_diag_eq_one ce_alpha_strictAnti hT hdiag⟩
    have hunit : IsUnit H0 := (show 1 + (H0 - 1) = H0 by abel) ▸ hnil.isUnit_one_add
    let gH : GL (Fin (sumDims fun r => ce_alpha r * ce_mu r)) ℂ := hunit.unit
    have hdet_ce : ∀ r, IsUnit (ce_B0 r).det := fun r => by
      fin_cases r <;> [ (rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [ce_B0]); simp [ce_B0]]
    have hskew_ce : ∀ r, (ce_B0 r)ᵀ = ((-1 : ℂ) ^ (ce_alpha r - 1)) • ce_B0 r := fun r => by
      fin_cases r
      · exact ce_B00_skew
      · ext x y; fin_cases x; fin_cases y; simp [ce_B0, ce_alpha]
    have hB0_c :=
      altFormCoeffs_constAltFormCoeffs (fun r => by fin_cases r <;> decide) hdet_ce hskew_ce
    have hH_sol := toeplitzUnipotentH_solves_altForm (by decide) (by decide)
      (fun r => by fin_cases r <;> decide) hdet_ce hskew_ce 0 ce_F
    let V : altFormSubgroup ce_alpha ce_mu ce_alpha_strictAnti
        (constAltFormCoeffs ce_alpha ce_mu ce_B0) :=
      ⟨⟨gH, (mem_toeplitzBlockGroup_iff ce_alpha ce_mu ce_alpha_strictAnti gH).mpr hT⟩, hH_sol⟩
    have hV : V ∈ altFormUnipotentSubgroup ce_alpha ce_mu ce_alpha_strictAnti
        (constAltFormCoeffs ce_alpha ce_mu ce_B0) :=
      (mem_altFormUnipotentSubgroup_iff ce_alpha ce_mu ce_alpha_strictAnti _ V).mpr hdiag
    exact ⟨V, hV, rfl, ce_H_sq_ne_zero,
      pow_two_mul_alphaZero_sub_one_eq_zero_of_mem_altFormUnipotentSubgroup ce_alpha ce_mu
        ce_alpha_strictAnti _ hB0_c (by decide) hV⟩
  refine hcast α μ hα B₀ (funext fun r => by fin_cases r <;> rfl)
    (funext fun r => by fin_cases r <;> rfl) (fun r => ?_) F ?_
  · fin_cases r
    · simp only [B₀, ce_B0]; rfl
    · simp only [B₀, ce_B0]; cases (by simp [μ, ce_mu] : μ 1 = ce_mu 1); rfl
  · cases (by simp [μ, ce_mu] : μ 0 = ce_mu 0); cases (by simp [μ, ce_mu] : μ 1 = ce_mu 1); rfl

end Papers.arxiv_2512_14871

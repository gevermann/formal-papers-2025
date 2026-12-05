module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.QubitGeometry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Local Unitary Alignment (`arXiv:2509.20350`, Appendix C)

This module formalizes Lemma `mgs-local-unitary` of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`):
given three `4 × 4` traceless binary observables `A, B, C` with `‖{A, B}‖_2 ≤ ε`, `‖[A, C]‖_2 ≤ ε`,
and `‖[B, C]‖_2 ≤ ε`, there exists a `4 × 4` unitary `U` such that `U A Uᴴ = Z ⊗ I`,
`‖U B Uᴴ - X ⊗ I‖_2 ≤ 2 ε`, and `‖U C Uᴴ - I ⊗ X‖_2 ≤ 15 ε`.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Two-qubit local unitary alignment (`mgs-local-unitary`, Appendix C) -/

section TwoQubitLocalUnitary

/-- Helper: extracting the `(a, b)` `2 × 2` block of a `4 × 4` matrix on `Fin 2 × Fin 2`. -/
private def block2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => M (a, i) (b, j)

private theorem normFrob_sq_eq_sum_blocks (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    normFrob M ^ 2 = (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2, normFrob (block2 M a b) ^ 2 := by
  simp only [normFrob_sq_eq_sum_norm_sq, block2, Fintype.card_prod, Fintype.card_fin,
    Fintype.sum_prod_type]
  have h1 : ∀ a : Fin 2, ∑ i : Fin 2, ∑ b : Fin 2, ∑ j : Fin 2, ‖M (a, i) (b, j)‖ ^ 2 =
      ∑ b : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, ‖M (a, i) (b, j)‖ ^ 2 := fun _ => Finset.sum_comm
  simp_rw [h1, ← Finset.mul_sum]
  push_cast
  ring

private theorem block2_mul (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 2) :
    block2 (M * N) a b = block2 M a 0 * block2 N 0 b + block2 M a 1 * block2 N 1 b := by
  ext i j
  simp only [block2, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem block2_conjTranspose (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 2) :
    block2 Mᴴ a b = (block2 M b a)ᴴ := by
  ext i j; rfl

private theorem block2_ext {M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ∀ a b : Fin 2, block2 M a b = block2 N a b) : M = N := by
  ext ⟨a, i⟩ ⟨b, j⟩
  exact congrFun (congrFun (h a b) i) j

private theorem pauliZ₂_entry (a b : Fin 2) :
    pauliZ₂ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> (rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num)

private theorem pauliX₂_entry (a b : Fin 2) :
    pauliX₂ a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> (rw [pauliX₂_eq, TauCeti.pauli_apply]; norm_num)

/-- Any `4 × 4` traceless binary observable is unitarily equivalent to `Z ⊗ I`. -/
private theorem exists_unitary_conj_eq_Z_kron_one
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : IsTracelessBinary A) :
    ∃ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ,
      U * A * Uᴴ = pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ↑hA.isBinary.isHermitian.eigenvectorUnitary
  have hV : V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
    hA.isBinary.isHermitian.eigenvectorUnitary.property
  have hVHV : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
  set lam : Fin 2 × Fin 2 → ℝ := hA.isBinary.isHermitian.eigenvalues
  have hspec : A = V * diagonal (fun p => (lam p : ℂ)) * Vᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hA.isBinary.isHermitian.spectral_theorem
  have hlam_sq (p : Fin 2 × Fin 2) : lam p = 1 ∨ lam p = -1 := by
    have h1 : diagonal (fun q => (lam q : ℂ)) * diagonal (fun q => (lam q : ℂ)) = 1 := by
      have h2 := congrArg (fun M => Vᴴ * M * V) hA.isBinary.mul_self
      rw [hspec, Matrix.mul_one, hVHV] at h2
      have h3 : Vᴴ * (V * diagonal (fun q => (lam q : ℂ)) * Vᴴ *
          (V * diagonal (fun q => (lam q : ℂ)) * Vᴴ)) * V =
          diagonal (fun q => (lam q : ℂ)) * diagonal (fun q => (lam q : ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul,
          ← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul, Matrix.mul_one]
      rwa [h3] at h2
    have hp := congrFun (congrFun h1 p) p
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq] at hp
    have hre : lam p ^ 2 = 1 := by
      have := congrArg Complex.re hp
      simpa [sq] using this
    exact sq_eq_one_iff.mp hre
  have hsum_lam : ∑ p : Fin 2 × Fin 2, lam p = 0 := by
    have htr : A.trace = ∑ p : Fin 2 × Fin 2, (lam p : ℂ) := by
      rw [hspec, trace_mul_cycle, hVHV, Matrix.one_mul, trace_diagonal]
    rw [hA.trace_eq_zero] at htr
    have hre := congrArg Complex.re htr
    simpa only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] using hre.symm
  set Spos := Finset.univ.filter fun p : Fin 2 × Fin 2 => lam p = 1
  set Sneg := Finset.univ.filter fun p : Fin 2 × Fin 2 => lam p = -1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Spos, Sneg]
    exact hlam_sq p
  have hcard_sum : Spos.card + Sneg.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hsum_split : (Spos.card : ℝ) - (Sneg.card : ℝ) = 0 := by
    have h1 : ∑ p : Fin 2 × Fin 2, lam p = ∑ p ∈ Spos, lam p + ∑ p ∈ Sneg, lam p := by
      rw [← Finset.sum_union hdisj, hunion]
    have h2 : ∑ p ∈ Spos, lam p = Spos.card := by
      calc ∑ p ∈ Spos, lam p = ∑ _ ∈ Spos, (1 : ℝ) :=
            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
        _ = Spos.card := by simp
    have h3 : ∑ p ∈ Sneg, lam p = -(Sneg.card : ℝ) := by
      calc ∑ p ∈ Sneg, lam p = ∑ _ ∈ Sneg, (-1 : ℝ) :=
            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
        _ = -(Sneg.card : ℝ) := by simp
    linarith
  have hcpos : Spos.card = 2 := by
    have h4 : (Spos.card : ℝ) + (Sneg.card : ℝ) = 4 := by exact_mod_cast hcard_sum
    have h2r : (Spos.card : ℝ) = 2 := by linarith
    exact_mod_cast h2r
  have hcneg : Sneg.card = 2 := by omega
  obtain ⟨ePos⟩ := Fintype.truncEquivFinOfCardEq (by simpa [Fintype.card_coe] using hcpos :
    Fintype.card { p : Fin 2 × Fin 2 // p ∈ Spos } = 2)
  obtain ⟨eNeg⟩ := Fintype.truncEquivFinOfCardEq (by simpa [Fintype.card_coe] using hcneg :
    Fintype.card { p : Fin 2 × Fin 2 // p ∈ Sneg } = 2)
  let perm : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun q => if q.1 = 0 then (ePos.symm q.2).val else (eNeg.symm q.2).val
      invFun := fun p =>
        if hp : p ∈ Spos then (0, ePos ⟨p, hp⟩)
        else (1, eNeg ⟨p, by
          have := Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ p)
          exact this.resolve_left hp⟩)
      left_inv := fun ⟨a, b⟩ => by
        by_cases ha : a = 0
        · subst ha
          have hmem : (ePos.symm b).val ∈ Spos := (ePos.symm b).2
          simp [hmem]
        · have ha1 : a = 1 := Fin.ext (by omega)
          subst ha1
          have hnot : (eNeg.symm b).val ∉ Spos :=
            Finset.disjoint_right.mp hdisj (eNeg.symm b).2
          simp [hnot]
      right_inv := fun p => by
        by_cases hp : p ∈ Spos
        · simp [hp]
        · simp [hp] }
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun q p => if perm q = p then 1 else 0
  have hP_apply (q p : Fin 2 × Fin 2) : P q p = if perm q = p then 1 else 0 := rfl
  have hP : P ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [conjTranspose_apply, hP_apply]
    rw [Finset.sum_eq_single (perm.symm a)]
    · simp [perm.apply_symm_apply]
    · intro q _ hq
      have hne : perm q ≠ a := fun h => hq (by rw [← h, perm.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU : P * Vᴴ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    have hV' : Vᴴ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hV
    exact (unitaryGroup (Fin 2 × Fin 2) ℂ).mul_mem hP hV'
  refine ⟨P * Vᴴ, hU, ?_⟩
  have hconj : (P * Vᴴ) * A * (P * Vᴴ)ᴴ = P * diagonal (fun p => (lam p : ℂ)) * Pᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul,
      ← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul]
  rw [hconj]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.mul_apply, kroneckerMap_apply, pauliZ₂_entry, Matrix.one_apply]
  simp_rw [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, hP_apply]
  rw [Finset.sum_eq_single (perm (a₁, a₂))]
  · rw [Finset.sum_eq_single (perm (a₁, a₂))]
    · simp only [ite_true, one_mul]
      by_cases hab : (a₁, a₂) = (b₁, b₂)
      · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        simp only [ite_true, star_one, mul_one]
        by_cases ha : a₁ = 0
        · subst ha
          have h1 : lam (perm (0, a₂)) = 1 := (Finset.mem_filter.mp (ePos.symm a₂).2).2
          simp [h1]
        · have ha1 : a₁ = 1 := Fin.ext (by omega)
          subst ha1
          have h1 : lam (perm (1, a₂)) = -1 := (Finset.mem_filter.mp (eNeg.symm a₂).2).2
          simp [h1]
      · have hne : perm (b₁, b₂) ≠ perm (a₁, a₂) := fun h => hab (perm.injective h).symm
        simp only [hne, ite_false, star_zero, mul_zero]
        by_cases h1 : a₁ = b₁
        · subst h1
          have h2 : a₂ ≠ b₂ := fun e => hab (congrArg (a₁, ·) e)
          simp [h2]
        · simp [h1]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have hsum0 : (∑ r : Fin 2 × Fin 2,
        (if perm (a₁, a₂) = r then (1 : ℂ) else 0) * (if r = q then (lam r : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h : perm (a₁, a₂) = r
      · have hrq : r ≠ q := fun e => hq (e ▸ h.symm)
        simp [hrq]
      · simp [h]
    rw [hsum0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Step 2 of `lemma_mgs_local_unitary`: given `Z1 = Z ⊗ I` and binary Hermitian `B₁` with
`‖{Z1, B₁}‖_2 ≤ ε`, find a block-diagonal unitary `U₁` commuting with `Z1` such that
`‖U₁ B₁ U₁ᴴ - X ⊗ I‖_2 ≤ 2 ε`. -/
private theorem polar_align_offdiag {B₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hB₁_herm : B₁.IsHermitian) (hB₁_sq : B₁ * B₁ = 1)
    (hZ1_B₁ : normFrob (matAnticomm (pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) B₁) ≤ ε) :
    ∃ U₁ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ,
      U₁ * (pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U₁ᴴ =
        pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      normFrob (U₁ * B₁ * U₁ᴴ - pauliX₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ 2 * ε := by
  set Z1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ₂ ⊗ₖ 1
  set X1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX₂ ⊗ₖ 1
  set X : Matrix (Fin 2) (Fin 2) ℂ := block2 B₁ 0 1
  obtain ⟨W, hW, hWX⟩ := Matrix.exists_unitary_polar X
  have hW' : Wᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hW
  have hWHW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
  have hWWH : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW
  set H : Matrix (Fin 2) (Fin 2) ℂ := CFC.sqrt (Xᴴ * X)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hH_sq : H * H = Xᴴ * X :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg
  have hWhX : Wᴴ * X = H := by rw [← hWX, ← Matrix.mul_assoc, hWHW, Matrix.one_mul]
  let U₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q =>
      if p.1 = q.1 then (if p.1 = 0 then Wᴴ p.2 q.2 else (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2)
      else 0
  have hU₁_apply (p q : Fin 2 × Fin 2) :
      U₁ p q = if p.1 = q.1 then (if p.1 = 0 then Wᴴ p.2 q.2
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2) else 0 := rfl
  have hU₁_00 : block2 U₁ 0 0 = Wᴴ := by ext i j; simp [block2, hU₁_apply]
  have hU₁_01 : block2 U₁ 0 1 = 0 := by ext i j; simp [block2, hU₁_apply]
  have hU₁_10 : block2 U₁ 1 0 = 0 := by ext i j; simp [block2, hU₁_apply]
  have hU₁_11 : block2 U₁ 1 1 = 1 := by ext i j; simp [block2, hU₁_apply]
  have hZ1_00 : block2 Z1 0 0 = 1 := by
    ext i j; simp [block2, Z1, kroneckerMap_apply, pauliZ₂_entry, Matrix.one_apply]
  have hZ1_01 : block2 Z1 0 1 = 0 := by
    ext i j; simp [block2, Z1, kroneckerMap_apply, pauliZ₂_entry]
  have hZ1_10 : block2 Z1 1 0 = 0 := by
    ext i j; simp [block2, Z1, kroneckerMap_apply, pauliZ₂_entry]
  have hZ1_11 : block2 Z1 1 1 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block2, Z1, kroneckerMap_apply, pauliZ₂_entry]
  have h1_00 : block2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 0 0 = 1 := by
    ext i j; simp [block2, Matrix.one_apply]
  have h1_01 : block2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 0 1 = 0 := by
    ext i j; simp [block2]
  have h1_10 : block2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 1 0 = 0 := by
    ext i j; simp [block2]
  have h1_11 : block2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 1 1 = 1 := by
    ext i j; simp [block2, Matrix.one_apply]
  have hU₁ : U₁ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    refine block2_ext fun a b => ?_
    rw [block2_mul, block2_conjTranspose, block2_conjTranspose]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp [hU₁_00, hU₁_10, h1_00, hWWH]
    · subst ha; have hb1 : b = 1 := Fin.ext (by omega); subst hb1
      simp [hU₁_01, hU₁_10, h1_01]
    · subst hb; have ha1 : a = 1 := Fin.ext (by omega); subst ha1
      simp [hU₁_01, hU₁_10, h1_10]
    · have ha1 : a = 1 := Fin.ext (by omega); have hb1 : b = 1 := Fin.ext (by omega)
      subst ha1; subst hb1; simp [hU₁_01, hU₁_11, h1_11]
  have hU₁_Z : U₁ * Z1 * U₁ᴴ = Z1 := by
    refine block2_ext fun a b => ?_
    rw [block2_mul, block2_mul, block2_mul, block2_conjTranspose, block2_conjTranspose]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp [hU₁_00, hU₁_01, hZ1_00, hZ1_01, hWHW]
    · subst ha; have hb1 : b = 1 := Fin.ext (by omega); subst hb1
      simp [hU₁_01, hU₁_10, hZ1_01]
    · subst hb; have ha1 : a = 1 := Fin.ext (by omega); subst ha1
      simp [hU₁_01, hU₁_10, hZ1_10]
    · have ha1 : a = 1 := Fin.ext (by omega); have hb1 : b = 1 := Fin.ext (by omega)
      subst ha1; subst hb1; simp [hU₁_10, hU₁_11, hZ1_10, hZ1_11]
  refine ⟨U₁, hU₁, hU₁_Z, ?_⟩
  have hBdiag : normFrob (block2 B₁ 0 0) ^ 2 + normFrob (block2 B₁ 1 1) ^ 2 ≤ ε ^ 2 / 2 := by
    have hblk := normFrob_sq_eq_sum_blocks (matAnticomm Z1 B₁)
    have hb00 : block2 (matAnticomm Z1 B₁) 0 0 = (2 : ℂ) • block2 B₁ 0 0 := by
      ext i j; simp only [matAnticomm_eq, block2, Matrix.add_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Z1, kroneckerMap_apply, pauliZ₂_entry,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hb11 : block2 (matAnticomm Z1 B₁) 1 1 = (-2 : ℂ) • block2 B₁ 1 1 := by
      ext i j; simp only [matAnticomm_eq, block2, Matrix.add_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Z1, kroneckerMap_apply, pauliZ₂_entry,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hsq : normFrob (matAnticomm Z1 B₁) ^ 2 ≤ ε ^ 2 :=
      (sq_le_sq₀ (normFrob_nonneg _) hε).mpr hZ1_B₁
    rw [hblk, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hb00, hb11,
      normFrob_smul, normFrob_smul] at hsq
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hm2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [h2n, hm2n] at hsq
    nlinarith [sq_nonneg (normFrob (block2 (matAnticomm Z1 B₁) 0 1)),
      sq_nonneg (normFrob (block2 (matAnticomm Z1 B₁) 1 0))]
  have hb2_00 : block2 (U₁ * B₁ * U₁ᴴ) 0 0 = Wᴴ * block2 B₁ 0 0 * W := by
    simp only [block2_mul, block2_conjTranspose, hU₁_00, hU₁_01, conjTranspose_conjTranspose,
      conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hb2_11 : block2 (U₁ * B₁ * U₁ᴴ) 1 1 = block2 B₁ 1 1 := by
    simp only [block2_mul, block2_conjTranspose, hU₁_10, hU₁_11, conjTranspose_one,
      conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      zero_add]
  have hb2_01 : block2 (U₁ * B₁ * U₁ᴴ) 0 1 = H := by
    rw [← hWhX]
    simp only [X, block2_mul, block2_conjTranspose, hU₁_00, hU₁_01, hU₁_10, hU₁_11,
      conjTranspose_one, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
      add_zero, zero_add]
  have hb2_10 : block2 (U₁ * B₁ * U₁ᴴ) 1 0 = H := by
    have hB₂_herm : (U₁ * B₁ * U₁ᴴ).IsHermitian := by
      change (U₁ * B₁ * U₁ᴴ)ᴴ = U₁ * B₁ * U₁ᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB₁_herm.eq,
        Matrix.mul_assoc]
    rw [← hH_psd.isHermitian.eq, ← hb2_01, ← block2_conjTranspose, hB₂_herm.eq]
  have hX1_00 : block2 X1 0 0 = 0 := by
    ext i j; simp [X1, block2, kroneckerMap_apply, pauliX₂_entry]
  have hX1_11 : block2 X1 1 1 = 0 := by
    ext i j; simp [X1, block2, kroneckerMap_apply, pauliX₂_entry]
  have hX1_01 : block2 X1 0 1 = 1 := by
    ext i j; simp [X1, block2, kroneckerMap_apply, pauliX₂_entry, Matrix.one_apply]
  have hX1_10 : block2 X1 1 0 = 1 := by
    ext i j; simp [X1, block2, kroneckerMap_apply, pauliX₂_entry, Matrix.one_apply]
  have hH_close : normFrob (H - 1) ≤ normFrob (block2 B₁ 1 1) := by
    have h11_sq : Xᴴ * X + block2 B₁ 1 1 * block2 B₁ 1 1 = 1 := by
      have h := block2_mul B₁ B₁ 1 1
      rw [hB₁_sq, h1_11] at h
      have h10 : block2 B₁ 1 0 = Xᴴ := by rw [← block2_conjTranspose, hB₁_herm.eq]
      rw [h10] at h
      exact h.symm
    have hH2_sub : H * H - 1 = -(block2 B₁ 1 1 * block2 B₁ 1 1) := by
      rw [hH_sq, ← h11_sq]; abel
    have hB11_obs : IsObservable (block2 B₁ 1 1) := by
      refine ⟨by change (block2 B₁ 1 1)ᴴ = _; rw [← block2_conjTranspose, hB₁_herm.eq], ?_⟩
      have heq : 1 - block2 B₁ 1 1 * block2 B₁ 1 1 = Xᴴ * X := by rw [← h11_sq]; abel
      rw [heq]; exact posSemidef_conjTranspose_mul_self X
    calc normFrob (H - 1)
        ≤ normFrob (H * H - 1) := normFrob_sub_one_le_sq_sub_one_of_posSemidef hH_psd
      _ = normFrob (block2 B₁ 1 1 * block2 B₁ 1 1) := by rw [hH2_sub, normFrob_neg]
      _ ≤ normFrob (block2 B₁ 1 1) := normFrob_mul_le_of_isObservable_left hB11_obs _
  rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity), normFrob_sq_eq_sum_blocks,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsub_blk (a b : Fin 2) : block2 (U₁ * B₁ * U₁ᴴ - X1) a b =
      block2 (U₁ * B₁ * U₁ᴴ) a b - block2 X1 a b := rfl
  simp_rw [hsub_blk, hb2_00, hb2_11, hb2_01, hb2_10, hX1_00, hX1_11, hX1_01, hX1_10, sub_zero]
  have h00_norm : normFrob (Wᴴ * block2 B₁ 0 0 * W) = normFrob (block2 B₁ 0 0) := by
    have := normFrob_conj_unitary hW' (block2 B₁ 0 0)
    simpa only [conjTranspose_conjTranspose] using this
  rw [h00_norm]
  have hH2_le : normFrob (H - 1) ^ 2 ≤ normFrob (block2 B₁ 1 1) ^ 2 :=
    (sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _)).mpr hH_close
  nlinarith [sq_nonneg (normFrob (block2 B₁ 0 0)), sq_nonneg (normFrob (block2 B₁ 1 1))]

/-- Step 3 of `lemma_mgs_local_unitary`: given a `4 × 4` traceless binary `C₂` approximately
commuting with `Z ⊗ I` (within `ε`) and `X ⊗ I` (within `5 ε`), find `V₂ ∈ U(2)` such that
`‖(I ⊗ V₂) C₂ (I ⊗ V₂)ᴴ - I ⊗ X‖_2 ≤ 15 ε`. -/
private theorem align_second_register {C₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hC₂ : IsTracelessBinary C₂)
    (hZ1_C₂ : normFrob (matComm (pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) C₂) ≤ ε)
    (hX1_C₂ : normFrob (matComm (pauliX₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) C₂) ≤ 5 * ε) :
    ∃ V₂ ∈ unitaryGroup (Fin 2) ℂ,
      normFrob (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂) * C₂ *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂)ᴴ -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX₂) ≤ 15 * ε := by
  set Z1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ₂ ⊗ₖ 1
  set X1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX₂ ⊗ₖ 1
  have hC₂_herm : C₂.IsHermitian := hC₂.isBinary.isHermitian
  have hC₂_sq : C₂ * C₂ = 1 := hC₂.isBinary.mul_self
  have hC₂_tr : C₂.trace = 0 := hC₂.trace_eq_zero
  have hCoff : normFrob (block2 C₂ 0 1) ^ 2 + normFrob (block2 C₂ 1 0) ^ 2 ≤ ε ^ 2 / 2 := by
    have hblk := normFrob_sq_eq_sum_blocks (matComm Z1 C₂)
    have hb01 : block2 (matComm Z1 C₂) 0 1 = (2 : ℂ) • block2 C₂ 0 1 := by
      ext i j; simp only [matComm_eq, block2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Z1, kroneckerMap_apply, pauliZ₂_entry,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hb10 : block2 (matComm Z1 C₂) 1 0 = (-2 : ℂ) • block2 C₂ 1 0 := by
      ext i j; simp only [matComm_eq, block2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Z1, kroneckerMap_apply, pauliZ₂_entry,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hsq : normFrob (matComm Z1 C₂) ^ 2 ≤ ε ^ 2 :=
      (sq_le_sq₀ (normFrob_nonneg _) hε).mpr hZ1_C₂
    rw [hblk, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hb01, hb10,
      normFrob_smul, normFrob_smul] at hsq
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hm2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [h2n, hm2n] at hsq
    nlinarith [sq_nonneg (normFrob (block2 (matComm Z1 C₂) 0 0)),
      sq_nonneg (normFrob (block2 (matComm Z1 C₂) 1 1))]
  have hCdiag_diff : normFrob (block2 C₂ 0 0 - block2 C₂ 1 1) ≤ 5 * ε := by
    have hblk := normFrob_sq_eq_sum_blocks (matComm X1 C₂)
    have hb01 : block2 (matComm X1 C₂) 0 1 = block2 C₂ 1 1 - block2 C₂ 0 0 := by
      ext i j; simp only [matComm_eq, block2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, X1, kroneckerMap_apply, pauliX₂_entry,
        Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hb10 : block2 (matComm X1 C₂) 1 0 = block2 C₂ 0 0 - block2 C₂ 1 1 := by
      ext i j; simp only [matComm_eq, block2, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, X1, kroneckerMap_apply, pauliX₂_entry,
        Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hsq : normFrob (matComm X1 C₂) ^ 2 ≤ (5 * ε) ^ 2 :=
      (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hX1_C₂
    rw [hblk, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hb01, hb10,
      normFrob_sub_comm (block2 C₂ 1 1)] at hsq
    have hle : normFrob (block2 C₂ 0 0 - block2 C₂ 1 1) ^ 2 ≤ (5 * ε) ^ 2 := by
      nlinarith [sq_nonneg (normFrob (block2 (matComm X1 C₂) 0 0)),
        sq_nonneg (normFrob (block2 (matComm X1 C₂) 1 1))]
    exact (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mp hle
  set M : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • (block2 C₂ 0 0 + block2 C₂ 1 1)
  have hM_herm : M.IsHermitian := by
    have h0 : (block2 C₂ 0 0).IsHermitian := by
      change (block2 C₂ 0 0)ᴴ = _; rw [← block2_conjTranspose, hC₂_herm.eq]
    have h1 : (block2 C₂ 1 1).IsHermitian := by
      change (block2 C₂ 1 1)ᴴ = _; rw [← block2_conjTranspose, hC₂_herm.eq]
    change (((2 : ℂ)⁻¹) • (block2 C₂ 0 0 + block2 C₂ 1 1))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, h0.eq, h1.eq]; simp [M]
  have hM_tr : M.trace = 0 := by
    simp only [M, trace_smul, trace_add, smul_eq_mul]
    have hsum_tr : (block2 C₂ 0 0).trace + (block2 C₂ 1 1).trace = C₂.trace := by
      simp [block2, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsum_tr, hC₂_tr, mul_zero]
  have hC₂_M : normFrob (C₂ - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) ≤ 3 * ε := by
    rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity), normFrob_sq_eq_sum_blocks,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hb00 : block2 (C₂ - 1 ⊗ₖ M) 0 0 = ((2 : ℂ)⁻¹) • (block2 C₂ 0 0 - block2 C₂ 1 1) := by
      ext i j; simp [block2, M, kroneckerMap_apply]; ring
    have hb11 : block2 (C₂ - 1 ⊗ₖ M) 1 1 = ((-2 : ℂ)⁻¹) • (block2 C₂ 0 0 - block2 C₂ 1 1) := by
      ext i j; simp [block2, M, kroneckerMap_apply]; ring
    have hb01 : block2 (C₂ - 1 ⊗ₖ M) 0 1 = block2 C₂ 0 1 := by
      ext i j; simp [block2, kroneckerMap_apply]
    have hb10 : block2 (C₂ - 1 ⊗ₖ M) 1 0 = block2 C₂ 1 0 := by
      ext i j; simp [block2, kroneckerMap_apply]
    rw [hb00, hb11, hb01, hb10, normFrob_smul, normFrob_smul]
    have hn1 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    have hn2 : ‖(-2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hn1, hn2]
    have hd_sq : normFrob (block2 C₂ 0 0 - block2 C₂ 1 1) ^ 2 ≤ 25 * ε ^ 2 := by
      have := (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hCdiag_diff
      nlinarith
    nlinarith
  set v := TauCeti.pauliCoord M
  have hMp : M = TauCeti.pauli v := (TauCeti.pauli_pauliCoord hM_herm hM_tr).symm
  have hM_sq_close : normFrob (M * M - 1) ≤ 6 * ε := by
    have hM_norm_le : normFrob M ≤ 1 := by
      have h00_le : normFrob (block2 C₂ 0 0) ≤ 1 := by
        have h1 : (1 - block2 C₂ 0 0 * block2 C₂ 0 0).PosSemidef := by
          have h := block2_mul C₂ C₂ 0 0
          rw [hC₂_sq] at h
          have h10 : block2 C₂ 1 0 = (block2 C₂ 0 1)ᴴ := by
            rw [← block2_conjTranspose, hC₂_herm.eq]
          have h1blk : block2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 0 0 = 1 := by
            ext i j; simp [block2, Matrix.one_apply]
          rw [h10, h1blk] at h
          have heq : 1 - block2 C₂ 0 0 * block2 C₂ 0 0 = block2 C₂ 0 1 * (block2 C₂ 0 1)ᴴ := by
            rw [h]; abel
          rw [heq]; exact posSemidef_self_mul_conjTranspose _
        exact IsObservable.normFrob_le_one
          ⟨by change (block2 C₂ 0 0)ᴴ = _; rw [← block2_conjTranspose, hC₂_herm.eq], h1⟩
      have h11_le : normFrob (block2 C₂ 1 1) ≤ 1 := by
        have h1 : (1 - block2 C₂ 1 1 * block2 C₂ 1 1).PosSemidef := by
          have h := block2_mul C₂ C₂ 1 1
          rw [hC₂_sq] at h
          have h01 : block2 C₂ 0 1 = (block2 C₂ 1 0)ᴴ := by
            rw [← block2_conjTranspose, hC₂_herm.eq]
          have h1blk : block2 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) 1 1 = 1 := by
            ext i j; simp [block2, Matrix.one_apply]
          rw [h01, h1blk] at h
          have heq : 1 - block2 C₂ 1 1 * block2 C₂ 1 1 = block2 C₂ 1 0 * (block2 C₂ 1 0)ᴴ := by
            rw [h]; abel
          rw [heq]; exact posSemidef_self_mul_conjTranspose _
        exact IsObservable.normFrob_le_one
          ⟨by change (block2 C₂ 1 1)ᴴ = _; rw [← block2_conjTranspose, hC₂_herm.eq], h1⟩
      calc normFrob M = ‖(2 : ℂ)⁻¹‖ * normFrob (block2 C₂ 0 0 + block2 C₂ 1 1) := normFrob_smul _ _
        _ ≤ (2 : ℝ)⁻¹ * (normFrob (block2 C₂ 0 0) + normFrob (block2 C₂ 1 1)) := by
            have hn : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
            rw [hn]; exact mul_le_mul_of_nonneg_left (normFrob_add_le _ _) (by norm_num)
        _ ≤ 1 := by linarith
    have hv_le : v ⬝ᵥ v ≤ 1 := by
      rw [← normFrob_pauli_sq, ← hMp]
      nlinarith [normFrob_nonneg M]
    have h1M_o : IsObservable ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) := by
      refine ⟨(by
        change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M)ᴴ = _
        rw [conjTranspose_kronecker, conjTranspose_one, hM_herm.eq]), ?_⟩
      rw [← mul_kronecker_mul, Matrix.one_mul, hMp, TauCeti.pauli_mul_self]
      have hsub : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (((v ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ((1 - v ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        rw [← one_kronecker_one]
        ext ⟨p, q⟩ ⟨r, s⟩
        simp only [Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub]
      exact PosSemidef.one.smul (by
        rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by linarith, rfl⟩)
    have hC₂o : IsObservable C₂ := hC₂.isBinary.isObservable
    have hkron_sq : normFrob ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (M * M - 1)) =
        normFrob (M * M - 1) := by
      rw [normFrob_kronecker, normFrob_one, one_mul]
    rw [← hkron_sq]
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (M * M - 1) =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * (1 ⊗ₖ M) - C₂ * C₂ := by
      rw [hC₂_sq, ← mul_kronecker_mul, Matrix.one_mul, ← one_kronecker_one]
      ext ⟨p, q⟩ ⟨r, s⟩; simp only [Matrix.sub_apply, kroneckerMap_apply]; ring
    rw [heq]
    calc normFrob (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * (1 ⊗ₖ M) - C₂ * C₂)
        ≤ normFrob (1 ⊗ₖ M - C₂) + normFrob (1 ⊗ₖ M - C₂) :=
          fact_approx_multiply h1M_o hC₂o
      _ = 2 * normFrob (C₂ - 1 ⊗ₖ M) := by rw [normFrob_sub_comm]; ring
      _ ≤ 6 * ε := by linarith
  set r := normFrob M
  have hr_sq : r ^ 2 = v ⬝ᵥ v := by rw [← normFrob_pauli_sq, ← hMp]
  have hM2_dist : |r ^ 2 - 1| ≤ 6 * ε := by
    have h1 : M * M - 1 = ((r ^ 2 - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hMp, TauCeti.pauli_mul_self, ← hr_sq, Complex.ofReal_sub, Complex.ofReal_one,
        sub_smul, one_smul]
    rw [h1, normFrob_smul, normFrob_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at hM_sq_close
    exact hM_sq_close
  by_cases hr0 : r = 0
  · have h16 : (1 : ℝ) ≤ 6 * ε := by
      rw [hr0] at hM2_dist; norm_num at hM2_dist; exact hM2_dist
    refine ⟨1, (unitaryGroup (Fin 2) ℂ).one_mem, ?_⟩
    rw [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    calc normFrob (C₂ - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX₂)
        ≤ normFrob C₂ + normFrob (-((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX₂)) := by
          rw [sub_eq_add_neg]; exact normFrob_add_le _ _
      _ ≤ 1 + 1 := by
          rw [normFrob_neg, normFrob_kronecker, normFrob_one, one_mul]
          have hC₂_n : normFrob C₂ = 1 := by
            rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, one_pow, normFrob_sq, hsInner_eq,
              hC₂_herm.eq, hC₂_sq, normTrace_one, Complex.one_re]
          have hX_n : normFrob pauliX₂ = 1 := by
            rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, one_pow, pauliX₂_eq,
              normFrob_pauli_sq]; norm_num [dotProduct, Fin.sum_univ_three]
          rw [hC₂_n, hX_n]
      _ ≤ 15 * ε := by linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne (normFrob_nonneg M) (Ne.symm hr0)
    set Munit : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (r⁻¹ • v)
    have hMunit : IsTracelessBinary Munit := by
      refine ⟨⟨TauCeti.isHermitian_pauli _, ?_⟩, TauCeti.trace_pauli _⟩
      rw [TauCeti.pauli_mul_self]
      have hdot : (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1 := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        simp only [dotProduct, Fin.sum_univ_three] at hr_sq
        have h1 : r⁻¹ * v 0 * (r⁻¹ * v 0) + r⁻¹ * v 1 * (r⁻¹ * v 1) + r⁻¹ * v 2 * (r⁻¹ * v 2) =
            (r ^ 2)⁻¹ * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by ring
        rw [h1, ← hr_sq, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      rw [hdot, Complex.ofReal_one, one_smul]
    obtain ⟨V₂, hV₂, hV₂M⟩ := exists_unitary_conj_eq_pauliX hMunit
    have hV₂' : V₂ᴴ * V₂ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV₂
    have hU₂ : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul, hV₂', one_kronecker_one]
    have hM_dist : normFrob (M - Munit) ≤ 6 * ε := by
      have hdiff : M - Munit = ((r - 1 : ℝ) : ℂ) • Munit := by
        have h1 : M = (r : ℂ) • Munit := by
          rw [hMp]
          have h2 : TauCeti.pauli v = r • TauCeti.pauli (r⁻¹ • v) := by
            rw [← map_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          rw [h2]; ext p q; simp [Complex.real_smul, Munit]
        rw [h1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hdiff, normFrob_smul, Complex.norm_real, Real.norm_eq_abs]
      have hMu_n : normFrob Munit = 1 := by
        rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, one_pow, normFrob_sq, hsInner_eq,
          hMunit.isBinary.isHermitian.eq, hMunit.isBinary.mul_self, normTrace_one, Complex.one_re]
      rw [hMu_n, mul_one]
      have hr1 : |r - 1| ≤ |r ^ 2 - 1| := by
        have hfac : |r ^ 2 - 1| = |r - 1| * |r + 1| := by rw [← abs_mul]; congr 1; ring
        rw [hfac, abs_of_pos (by linarith : 0 < r + 1)]
        nlinarith [abs_nonneg (r - 1)]
      exact hr1.trans hM2_dist
    refine ⟨V₂, hV₂, ?_⟩
    have hU₂M : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Munit) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂)ᴴ = 1 ⊗ₖ pauliX₂ := by
      simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.mul_one, hV₂M]
    have heq : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂) * C₂ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂)ᴴ - 1 ⊗ₖ pauliX₂ =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂) * (C₂ - 1 ⊗ₖ Munit) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂)ᴴ := by
      rw [mul_sub, sub_mul, hU₂M]
    rw [heq, normFrob_conj_unitary hU₂]
    calc normFrob (C₂ - 1 ⊗ₖ Munit)
        ≤ normFrob (C₂ - 1 ⊗ₖ M) + normFrob (1 ⊗ₖ M - 1 ⊗ₖ Munit) := normFrob_sub_le _ _ _
      _ = normFrob (C₂ - 1 ⊗ₖ M) + normFrob (M - Munit) := by
          congr 1
          have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M - 1 ⊗ₖ Munit = 1 ⊗ₖ (M - Munit) := by
            ext ⟨p, q⟩ ⟨r, s⟩; simp only [Matrix.sub_apply, kroneckerMap_apply]; ring
          rw [hsub, normFrob_kronecker, normFrob_one, one_mul]
      _ ≤ 3 * ε + 6 * ε := add_le_add hC₂_M hM_dist
      _ ≤ 15 * ε := by linarith

/-- **Two-qubit local unitary alignment** (`mgs-local-unitary`, Appendix C):
if `A, B, C` are `4 × 4` traceless binary observables with `‖{A, B}‖_2 ≤ ε`, `‖[A, C]‖_2 ≤ ε`,
and `‖[B, C]‖_2 ≤ ε` (`ε ≥ 0`), then there exists `U ∈ U(4)` such that
`U A Uᴴ = Z ⊗ I`, `‖U B Uᴴ - X ⊗ I‖_2 ≤ 2 ε`, and `‖U C Uᴴ - I ⊗ X‖_2 ≤ 15 ε`. -/
theorem lemma_mgs_local_unitary
    {A B C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : IsTracelessBinary A) (hB : IsTracelessBinary B) (hC : IsTracelessBinary C)
    (hAB : normFrob (matAnticomm A B) ≤ ε)
    (hAC : normFrob (matComm A C) ≤ ε)
    (hBC : normFrob (matComm B C) ≤ ε) :
    ∃ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ,
      U * A * Uᴴ = pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      normFrob (U * B * Uᴴ - pauliX₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤ 2 * ε ∧
      normFrob (U * C * Uᴴ - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX₂) ≤ 15 * ε := by
  set Z1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ₂ ⊗ₖ 1
  set X1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX₂ ⊗ₖ 1
  obtain ⟨U₀, hU₀, hU₀A⟩ := exists_unitary_conj_eq_Z_kron_one hA
  have hU₀' : U₀ᴴ * U₀ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU₀
  have hU₀_mul : U₀ * U₀ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU₀
  have hB₁_herm : (U₀ * B * U₀ᴴ).IsHermitian := by
    change (U₀ * B * U₀ᴴ)ᴴ = U₀ * B * U₀ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hB.isBinary.isHermitian.eq, Matrix.mul_assoc]
  have hB₁_sq : (U₀ * B * U₀ᴴ) * (U₀ * B * U₀ᴴ) = 1 := by
    calc U₀ * B * U₀ᴴ * (U₀ * B * U₀ᴴ)
        = U₀ * (B * B) * U₀ᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul]
      _ = 1 := by rw [hB.isBinary.mul_self, Matrix.mul_one, hU₀_mul]
  have hZ1_B₁ : normFrob (matAnticomm Z1 (U₀ * B * U₀ᴴ)) ≤ ε := by
    have heq : matAnticomm Z1 (U₀ * B * U₀ᴴ) = U₀ * matAnticomm A B * U₀ᴴ := by
      simp only [Z1, ← hU₀A, matAnticomm_eq, mul_add, add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul,
        ← Matrix.mul_assoc U₀ᴴ U₀, hU₀', Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hU₀]; exact hAB
  obtain ⟨U₁, hU₁, hU₁_Z, hB₂_X1⟩ := polar_align_offdiag hε hB₁_herm hB₁_sq hZ1_B₁
  set W := U₁ * U₀
  have hW : W ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := (unitaryGroup _ ℂ).mul_mem hU₁ hU₀
  have hW' : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
  have hW_mul : W * Wᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW
  have hWA : W * A * Wᴴ = Z1 := by
    calc (U₁ * U₀) * A * (U₁ * U₀)ᴴ
        = U₁ * (U₀ * A * U₀ᴴ) * U₁ᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Z1 := by rw [hU₀A, hU₁_Z]
  have hWB : normFrob (W * B * Wᴴ - X1) ≤ 2 * ε := by
    have heq : W * B * Wᴴ = U₁ * (U₀ * B * U₀ᴴ) * U₁ᴴ := by
      rw [conjTranspose_mul]; simp only [W, Matrix.mul_assoc]
    rw [heq]; exact hB₂_X1
  have hC₂ : IsTracelessBinary (W * C * Wᴴ) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (W * C * Wᴴ)ᴴ = W * C * Wᴴ
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hC.isBinary.isHermitian.eq,
        Matrix.mul_assoc]
    · calc W * C * Wᴴ * (W * C * Wᴴ)
          = W * (C * C) * Wᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul]
        _ = 1 := by rw [hC.isBinary.mul_self, Matrix.mul_one, hW_mul]
    · rw [trace_mul_cycle, hW', Matrix.one_mul, hC.trace_eq_zero]
  have hZ1_C₂ : normFrob (matComm Z1 (W * C * Wᴴ)) ≤ ε := by
    have heq : matComm Z1 (W * C * Wᴴ) = W * matComm A C * Wᴴ := by
      rw [← hWA, matComm_eq, matComm_eq]
      simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul,
        ← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hW]; exact hAC
  have hB₂_C₂ : normFrob (matComm (W * B * Wᴴ) (W * C * Wᴴ)) ≤ ε := by
    have heq : matComm (W * B * Wᴴ) (W * C * Wᴴ) = W * matComm B C * Wᴴ := by
      rw [matComm_eq, matComm_eq]
      simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul,
        ← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hW]; exact hBC
  have hX1_C₂ : normFrob (matComm X1 (W * C * Wᴴ)) ≤ 5 * ε := by
    have hC₂o : IsObservable (W * C * Wᴴ) := hC₂.isBinary.isObservable
    have hsplit : matComm X1 (W * C * Wᴴ) =
        matComm (W * B * Wᴴ) (W * C * Wᴴ) + (X1 - W * B * Wᴴ) * (W * C * Wᴴ) +
        (W * C * Wᴴ) * (W * B * Wᴴ - X1) := by
      simp only [matComm_eq, sub_mul, mul_sub]; abel
    rw [hsplit]
    have h1 : normFrob ((X1 - W * B * Wᴴ) * (W * C * Wᴴ)) ≤ 2 * ε :=
      (normFrob_mul_le_of_isObservable_right hC₂o _).trans (by rw [normFrob_sub_comm]; exact hWB)
    have h2 : normFrob ((W * C * Wᴴ) * (W * B * Wᴴ - X1)) ≤ 2 * ε :=
      (normFrob_mul_le_of_isObservable_left hC₂o _).trans hWB
    calc normFrob (matComm (W * B * Wᴴ) (W * C * Wᴴ) +
            (X1 - W * B * Wᴴ) * (W * C * Wᴴ) + (W * C * Wᴴ) * (W * B * Wᴴ - X1))
        ≤ normFrob (matComm (W * B * Wᴴ) (W * C * Wᴴ) + (X1 - W * B * Wᴴ) * (W * C * Wᴴ)) +
            normFrob ((W * C * Wᴴ) * (W * B * Wᴴ - X1)) := normFrob_add_le _ _
      _ ≤ normFrob (matComm (W * B * Wᴴ) (W * C * Wᴴ)) +
            normFrob ((X1 - W * B * Wᴴ) * (W * C * Wᴴ)) +
            normFrob ((W * C * Wᴴ) * (W * B * Wᴴ - X1)) :=
          add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ ε + 2 * ε + 2 * ε := by linarith
      _ = 5 * ε := by ring
  obtain ⟨V₂, hV₂, hV₂C⟩ := align_second_register hε hC₂ hZ1_C₂ hX1_C₂
  have hV₂' : V₂ᴴ * V₂ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV₂
  have hV₂V₂ : V₂ * V₂ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV₂
  set U₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ V₂
  have hU₂ : U₂ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hV₂', one_kronecker_one]
  have hU₂_Z : U₂ * Z1 * U₂ᴴ = Z1 := by
    simp only [U₂, Z1, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hV₂V₂]
  have hU₂_X : U₂ * X1 * U₂ᴴ = X1 := by
    simp only [U₂, X1, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hV₂V₂]
  refine ⟨U₂ * W, (unitaryGroup _ ℂ).mul_mem hU₂ hW, ?_, ?_, ?_⟩
  · calc (U₂ * W) * A * (U₂ * W)ᴴ
        = U₂ * (W * A * Wᴴ) * U₂ᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Z1 := by rw [hWA, hU₂_Z]
  · have heq : (U₂ * W) * B * (U₂ * W)ᴴ - X1 = U₂ * (W * B * Wᴴ - X1) * U₂ᴴ := by
      rw [mul_sub, sub_mul, hU₂_X, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [heq, normFrob_conj_unitary hU₂]
    exact hWB
  · have heq : (U₂ * W) * C * (U₂ * W)ᴴ = U₂ * (W * C * Wᴴ) * U₂ᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [heq]; exact hV₂C

end TwoQubitLocalUnitary

end Papers.arxiv_2509_20350

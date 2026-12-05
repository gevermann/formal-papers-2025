module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27071.MainTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases

/-!
# Section 3.3 Core: Helper, Corollary 3.3 `(16, 8, 6)`, and Corollary 3.4 `(18, 8, 6)`

This module provides:
1. Reusable multilevel constant-dimension lifting helpers (`dropLeftCols_isFDRMC_app`,
   `exists_isFDRMC_zero`, `insertQuasiPending`, `componentOfVec`, `ncard_componentOfVec`) for
   Table 3 (`n_len = 17`) and Table 4 (`n_len = 19`), allowing different quasi-pending prefix
   lengths and MRD components across `A`, `B`, `C₁..C₈`, and `C₉..C₁₀`.
2. **Corollary 3.3 (`\label{coro1686}`, lines 817–827)**: lower bound on $\overline{A}_q(16, 8, 6)$.
3. **Corollary 3.4 (`\label{coro1886}`, lines 831–865)**: lower bound on $\overline{A}_q(18, 8, 6)$
   by adjoining $\nu_1 = (000011101000001010)$ and $\nu_2 = (000011010100000101)$ to Theorem 3.2.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Generic Helper for Table 3 / Table 4 Multilevel Constructions -/

private lemma binVec_of_list_apply {n : ℕ} (l : List (Fin 2)) (hl : l.length = n) (j : Fin n) :
    (fun k : Fin n ↦ l.get ⟨k.val, hl ▸ k.isLt⟩) j = l.get ⟨j.val, hl ▸ j.isLt⟩ := rfl

/-- Helper embedding an $m \times (n - d)$ matrix into $m \times n$ by zero-padding `d` leftmost
columns, lifting an FDRMC after dropping `d` leftmost columns. -/
lemma dropLeftCols_isFDRMC_app {F : Type*} [Field F] {m n k δ : ℕ}
    (D : RectFerrersDiagram m n) (d : ℕ) (hd : d ≤ n)
    (hC : ∃ C, IsFDRMC F (D.dropLeftCols d) k δ C) :
    ∃ C, IsFDRMC F D k δ C := by
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff] at hC
  let φ : Matrix (Fin m) (Fin (n - d)) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun A i j ↦ if hj : d ≤ j.val then A i ⟨j.val - d, by have := j.isLt; omega⟩ else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hj : d ≤ j.val then (A + B) _ _ else 0) =
          (if hj : d ≤ j.val then A _ _ else 0) + (if hj : d ≤ j.val then B _ _ else 0)
        by_cases hj : d ≤ j.val <;> simp [hj]
      map_smul' := fun c A ↦ by
        ext i j; change (if hj : d ≤ j.val then (c • A) _ _ else 0) =
          c • (if hj : d ≤ j.val then A _ _ else 0)
        by_cases hj : d ≤ j.val <;> simp [hj] }
  have hφ_apply (A : Matrix (Fin m) (Fin (n - d)) F) (i : Fin m) (j : Fin n) :
      φ A i j = if hj : d ≤ j.val then A i ⟨j.val - d, by have := j.isLt; omega⟩ else 0 := rfl
  have hφ_inj : Function.Injective φ := by
    intro A B h; ext i j
    have hv := congr_fun (congr_fun h i) ⟨d + j.val, by have := j.isLt; omega⟩
    rw [hφ_apply, hφ_apply] at hv
    simpa [Nat.le_add_right d j.val] using hv
  have hφ_rank (A : Matrix (Fin m) (Fin (n - d)) F) : (φ A).rank = A.rank := by
    have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
        M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
      rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
      rw [Matrix.mulVecLin_transpose]
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker (φ A).vecMulLinear
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
    rw [← hrk] at hrn₁ hrn₂
    have hker : LinearMap.ker (φ A).vecMulLinear = LinearMap.ker A.vecMulLinear := by
      ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* φ A = 0 ↔ u ᵥ* A = 0
      refine ⟨fun h ↦ funext fun c ↦ by
        simpa [Matrix.vecMul, dotProduct, hφ_apply, Nat.le_add_right d c.val] using
          congr_fun h ⟨d + c.val, by have := c.isLt; omega⟩,
        fun h ↦ funext fun c ↦ ?_⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      by_cases hc : c.val < d
      · exact Finset.sum_eq_zero fun r _ ↦ by
          rw [hφ_apply]; simp [not_le.mpr hc]
      · have hce : d ≤ c.val := not_lt.mp hc
        rw [show (∑ r : Fin m, u r * φ A r c) = (u ᵥ* A) ⟨c.val - d, by have := c.isLt; omega⟩ by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [hφ_apply, hce], h, Pi.zero_apply]
    rw [hker] at hrn₁; omega
  refine ⟨C.map φ, ?_⟩; rw [isFDRMC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij; rw [hφ_apply]
    split_ifs with hj
    · refine hC.1 hA i ⟨j.val - d, by have := j.isLt; omega⟩ ?_
      rw [RectFerrersDiagram.colHeight_dropLeftCols]
      have hjeq : (⟨d + (j.val - d), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rwa [hjeq]
    · rfl
  · exact (Submodule.equivMapOfInjective φ hφ_inj C).symm.finrank_eq.trans hC.2.1
  · rintro _ ⟨A, hA, rfl⟩ hne
    rw [hφ_rank]; exact hC.2.2 A hA fun h0 ↦ hne (by simp [h0])

/-- Cast a `0`-dimensional FDRMC `⊥` for any rectangular diagram. -/
lemma exists_isFDRMC_zero {F : Type*} [Field F] {m n δ : ℕ} (D : RectFerrersDiagram m n) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsFDRMC F D 0 δ C :=
  ⟨⊥, bot_le, finrank_bot F _, fun _ hA hne ↦ absurd ((Submodule.mem_bot F).mp hA) hne⟩

/-- Insert an `r₁ × c₁` quasi-pending block matrix `Q` and a residual `k_wt × (n_len - k_wt - d)`
matrix `R` into `k_wt × (n_len - k_wt)` (with zero padding in the remaining `(k_wt - r₁) × d`
entries beneath `Q`), matching `combineQuasiPendingMatrix` in generality over `d`. -/
@[expose] def insertQuasiPending {F : Type*} [Zero F] {k_wt n_len : ℕ} (d r₁ c₁ : ℕ)
    (Q : Matrix (Fin r₁) (Fin c₁) F)
    (R : Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F) :
    Matrix (Fin k_wt) (Fin (n_len - k_wt)) F := fun i j ↦
  if hj : j.val < d then
    if hi : i.val < r₁ then
      if hc : d - c₁ ≤ j.val then
        Q ⟨i.val, hi⟩ ⟨j.val - (d - c₁), by omega⟩
      else 0
    else 0
  else R i ⟨j.val - d, by have := j.isLt; omega⟩

@[simp] lemma insertQuasiPending_apply {F : Type*} [Zero F] {k_wt n_len : ℕ} (d r₁ c₁ : ℕ)
    (Q : Matrix (Fin r₁) (Fin c₁) F)
    (R : Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F)
    (i : Fin k_wt) (j : Fin (n_len - k_wt)) :
    insertQuasiPending d r₁ c₁ Q R i j =
      if hj : j.val < d then
        if hi : i.val < r₁ then
          if hc : d - c₁ ≤ j.val then
            Q ⟨i.val, hi⟩ ⟨j.val - (d - c₁), by omega⟩
          else 0
        else 0
      else R i ⟨j.val - d, by have := j.isLt; omega⟩ := rfl

lemma rank_sub_insertQuasiPending_eq_rank_sub_res {F : Type*} [Field F] {k_wt n_len d r₁ c₁ : ℕ}
    (hd : d ≤ n_len - k_wt) (Q : Matrix (Fin r₁) (Fin c₁) F)
    (R₁ R₂ : Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F) :
    (insertQuasiPending d r₁ c₁ Q R₁ - insertQuasiPending d r₁ c₁ Q R₂).rank = (R₁ - R₂).rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker
    (insertQuasiPending d r₁ c₁ Q R₁ - insertQuasiPending d r₁ c₁ Q R₂).vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker (R₁ - R₂).vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker
      (insertQuasiPending d r₁ c₁ Q R₁ - insertQuasiPending d r₁ c₁ Q R₂).vecMulLinear =
      LinearMap.ker (R₁ - R₂).vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change u ᵥ* (insertQuasiPending d r₁ c₁ Q R₁ - insertQuasiPending d r₁ c₁ Q R₂) = 0 ↔
      u ᵥ* (R₁ - R₂) = 0
    have hdiff : ∀ i j,
        (insertQuasiPending d r₁ c₁ Q R₁ - insertQuasiPending d r₁ c₁ Q R₂) i j =
          if hj : j.val < d then 0 else (R₁ - R₂) i ⟨j.val - d, by have := j.isLt; omega⟩ := by
      intro i j; dsimp [insertQuasiPending]; split_ifs <;> simp
    refine ⟨fun h ↦ funext fun c ↦ ?_, fun h ↦ funext fun c ↦ ?_⟩
    · have hc_val := congr_fun h ⟨d + c.val, by have := c.isLt; omega⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hc_val ⊢
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hc_val
      have := hdiff r ⟨d + c.val, by have := c.isLt; omega⟩
      simp only [show ¬ d + c.val < d by omega, Nat.add_sub_cancel_left] at this
      exact congrArg (u r * ·) this.symm
    · simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      by_cases hc : c.val < d
      · exact Finset.sum_eq_zero fun r _ ↦ by simp [hdiff r c, hc]
      · rw [show (∑ r : Fin k_wt, u r *
            (insertQuasiPending d r₁ c₁ Q R₁ - insertQuasiPending d r₁ c₁ Q R₂) r c) =
            (u ᵥ* (R₁ - R₂)) ⟨c.val - d, by have := c.isLt; omega⟩ by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [hdiff r c, hc], h, Pi.zero_apply]
  rw [hker] at hrn₁; omega

lemma insertQuasiPending_injective {F : Type*} [Zero F] {k_wt n_len : ℕ}
    (d r₁ c₁ : ℕ) (Q : Matrix (Fin r₁) (Fin c₁) F) :
    Function.Injective (insertQuasiPending (F := F) (k_wt := k_wt) (n_len := n_len) d r₁ c₁ Q) := by
  intro R₁ R₂ h; ext i j
  have hv := congr_fun (congr_fun h i) ⟨d + j.val, by
    have := j.isLt
    by_contra hnot
    have : n_len - k_wt < d := by omega
    omega⟩
  dsimp [insertQuasiPending] at hv
  simpa [show ¬ d + j.val < d by omega] using hv

lemma insertQuasiPending_mem_matrixSpace {F : Type*} [Semiring F] {k_wt n_len : ℕ}
    (v : Fin n_len → Fin 2) (hv : binWeight v = k_wt) (d r₁ c₁ : ℕ)
    (hcol_ge : ∀ j : Fin (n_len - binWeight v), d - c₁ ≤ j.val → j.val < d →
      r₁ ≤ (ferrersDiagramOfVec v).colHeight j)
    (Q : Matrix (Fin r₁) (Fin c₁) F)
    {R : Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F}
    (hR : R ∈ (((ferrersDiagramOfVec v).castDim hv (by rw [hv])).dropLeftCols d).matrixSpace F) :
    ((insertQuasiPending d r₁ c₁ Q R).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))) ∈
      (ferrersDiagramOfVec v).matrixSpace F := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff]
  intro i j hij
  dsimp only [Matrix.submatrix_apply, insertQuasiPending, Fin.cast]
  by_cases hj : j.val < d
  · simp only [hj, ↓reduceDIte]
    split_ifs with hi hc
    · exfalso; have := hcol_ge j hc hj; omega
    · rfl
    · rfl
  · simp only [hj, ↓reduceDIte]
    have hj_lt : j.val - d < n_len - k_wt - d := by
      have := j.isLt; rw [← hv]; omega
    refine hR ⟨i.val, by have := i.isLt; rw [← hv]; exact this⟩ ⟨j.val - d, hj_lt⟩ ?_
    rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
    have hjeq : (Fin.cast (by rw [hv]) ⟨d + (j.val - d), by rw [← hv]; have := j.isLt; omega⟩ :
        Fin (n_len - binWeight v)) = j := Fin.ext (by dsimp; omega)
    rw [hjeq]; exact hij

/-- Subspace code component constructed from a single identifying vector `v` of weight `k_wt`, a
fixed `r₁ × c₁` quasi-pending block matrix `Q` padded to `d` leftmost columns, and an FDRMC `C` on
the remaining `(n_len - k_wt - d)` columns of `(ferrersDiagramOfVec v).dropLeftCols d`. -/
@[expose] def componentOfVec {F : Type*} [Field F] {k_wt n_len : ℕ}
    (v : Fin n_len → Fin 2) (hv : binWeight v = k_wt) (d r₁ c₁ : ℕ)
    (Q : Matrix (Fin r₁) (Fin c₁) F)
    (C : Submodule F (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F)) :
    Set (Submodule F (Fin n_len → F)) :=
  echelonLiftedCode v
    ((fun R : Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F ↦
        (insertQuasiPending d r₁ c₁ Q R).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))) ''
      (C : Set (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F)))

lemma componentOfVec_def {F : Type*} [Field F] {k_wt n_len : ℕ}
    (v : Fin n_len → Fin 2) (hv : binWeight v = k_wt) (d r₁ c₁ : ℕ)
    (Q : Matrix (Fin r₁) (Fin c₁) F)
    (C : Submodule F (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F)) :
    componentOfVec v hv d r₁ c₁ Q C = echelonLiftedCode v
      ((fun R ↦ (insertQuasiPending d r₁ c₁ Q R).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))) ''
        (C : Set (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F))) := rfl

@[simp] lemma mem_componentOfVec_iff {F : Type*} [Field F] {k_wt n_len : ℕ}
    {v : Fin n_len → Fin 2} {hv : binWeight v = k_wt} {d r₁ c₁ : ℕ}
    {Q : Matrix (Fin r₁) (Fin c₁) F}
    {C : Submodule F (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F)}
    {U : Submodule F (Fin n_len → F)} :
    U ∈ componentOfVec v hv d r₁ c₁ Q C ↔ ∃ R ∈ C, echelonLift v
      ((insertQuasiPending d r₁ c₁ Q R).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))) = U := by
  change U ∈ echelonLiftedCode v
    ((fun R ↦ (insertQuasiPending d r₁ c₁ Q R).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))) ''
      (C : Set (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F))) ↔ _
  simp only [mem_echelonLiftedCode_iff, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨_, ⟨R, hR, rfl⟩, hU⟩ ↦ ⟨R, hR, hU⟩, fun ⟨R, hR, hU⟩ ↦ ⟨_, ⟨R, hR, rfl⟩, hU⟩⟩

/-- Cardinality of `componentOfVec v hv d r₁ c₁ Q C` equals `(Fintype.card F) ^ dim`. -/
lemma ncard_componentOfVec {F : Type*} [Field F] [Fintype F] {k_wt n_len : ℕ}
    {v : Fin n_len → Fin 2} (hv : binWeight v = k_wt) (d r₁ c₁ : ℕ)
    (Q : Matrix (Fin r₁) (Fin c₁) F)
    {C : Submodule F (Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F)}
    {dim : ℕ} (hdim : Module.finrank F C = dim) :
    (componentOfVec v hv d r₁ c₁ Q C).ncard = Fintype.card F ^ dim := by
  classical
  let φ : Matrix (Fin k_wt) (Fin (n_len - k_wt - d)) F →
      Matrix (Fin (binWeight v)) (Fin (n_len - binWeight v)) F :=
    fun R ↦ (insertQuasiPending d r₁ c₁ Q R).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))
  have hinj₁ : Function.Injective φ := by
    intro R₁ R₂ h
    have h' : insertQuasiPending d r₁ c₁ Q R₁ = insertQuasiPending d r₁ c₁ Q R₂ := by
      ext i j
      have hv1 : i.val < binWeight v := by rw [hv]; exact i.isLt
      have hv2 : j.val < n_len - binWeight v := by rw [hv]; exact j.isLt
      exact congr_fun (congr_fun h ⟨i.val, hv1⟩) ⟨j.val, hv2⟩
    exact insertQuasiPending_injective d r₁ c₁ Q h'
  have hcomp : componentOfVec v hv d r₁ c₁ Q C = echelonLiftedCode v (φ '' (C : Set _)) := rfl
  rw [hcomp, echelonLiftedCode_def,
    Set.ncard_image_of_injective _ (echelonLift_injective v),
    Set.ncard_image_of_injective _ hinj₁, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact (Module.card_eq_pow_finrank (K := F) (V := C)).trans (by rw [hdim])

/-! ### 2. Corollary 3.3 -/

/-- **Corollary 3.3 (`\label{coro1686}`, lines 817–827)**: lower bound on $\overline{A}_q(16, 8, 6)$
for every finite field $F$, obtained by specializing Theorem 3.2(2) to $n = 5, t = 2$. -/
theorem maxLMRDCodeCard_16_8_6_ge (F : Type*) [Field F] [Finite F] :
    let _ : Fintype F := Fintype.ofFinite F
    (if 3 ≤ Fintype.card F then
      Fintype.card F ^ 30 + Fintype.card F ^ 18 + Fintype.card F ^ 14 + Fintype.card F ^ 12 +
        7 * Fintype.card F ^ 10 + 2 * Fintype.card F ^ 9 + Fintype.card F ^ 8 +
        Fintype.card F ^ 6 + 2 * Fintype.card F ^ 4 + Fintype.card F ^ 2 + 1
    else
      Fintype.card F ^ 30 + Fintype.card F ^ 18 + Fintype.card F ^ 14 + Fintype.card F ^ 12 +
        5 * Fintype.card F ^ 10 + Fintype.card F ^ 8 + Fintype.card F ^ 6 +
        2 * Fintype.card F ^ 4 + Fintype.card F ^ 2 + 1) ≤
      maxLMRDCodeCard F 16 8 6 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  have hs : 5 ≤ Fintype.card F ^ (2 * 2) := by
    calc 5 ≤ 2 ^ (2 * 2) := by decide
      _ ≤ Fintype.card F ^ (2 * 2) := Nat.pow_le_pow_left hq2 4
  have hT := maxLMRDCodeCard_ge_of_eq_five F (t := 2) (by decide) le_rfl hs
  refine le_trans (le_of_eq ?_) hT
  change (if 3 ≤ Fintype.card F then _ else _) = mainBoundEqFive 2 (Fintype.card F)
  rfl

/-! ### 3. Corollary 3.4 -/

private def cor34Nu1 : Fin 18 → Fin 2 := ![0,0,0,0,1,1,1,0,1,0,0,0,0,0,1,0,1,0]
private def cor34Nu2 : Fin 18 → Fin 2 := ![0,0,0,0,1,1,0,1,0,1,0,0,0,0,0,1,0,1]

private lemma binWeight_cor34Nu1 : binWeight cor34Nu1 = 6 := by decide
private lemma binWeight_cor34Nu2 : binWeight cor34Nu2 = 6 := by decide
private lemma hammingDist_cor34Nu1_cor34Nu2 : hammingDist cor34Nu1 cor34Nu2 = 8 := by decide

private lemma colHeight_ferrersDiagramOfVec_cor34Nu_elem {v : Fin 18 → Fin 2}
    (c : Fin (18 - binWeight v)) (h : ℕ)
    (hlt : c.val + h < 18) (hv0 : v ⟨c.val + h, hlt⟩ = 0)
    (hpiv : ((Finset.univ.filter fun j : Fin 18 ↦ v j = 1).filter (· < ⟨c.val + h, hlt⟩)).card =
      h) :
    (ferrersDiagramOfVec v).colHeight c = h := by
  refine (nonPivotOrderEmb_and_colHeight_eq c h hlt hv0 ?_).2
  simpa [pivotFinset_def] using hpiv

private lemma colHeight_ferrersDiagramOfVec_cor34Nu1
    (c : Fin 12) :
    (ferrersDiagramOfVec cor34Nu1).colHeight
      (Fin.cast (by rw [binWeight_cor34Nu1]) c) =
        (![0, 0, 0, 0, 3, 4, 4, 4, 4, 4, 5, 6] : Fin 12 → ℕ) c := by
  fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_cor34Nu_elem _ _ (by decide) (by decide) (by decide)

private lemma colHeight_ferrersDiagramOfVec_cor34Nu2
    (c : Fin 12) :
    (ferrersDiagramOfVec cor34Nu2).colHeight
      (Fin.cast (by rw [binWeight_cor34Nu2]) c) =
        (![0, 0, 0, 0, 2, 3, 4, 4, 4, 4, 4, 5] : Fin 12 → ℕ) c := by
  fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_cor34Nu_elem _ _ (by decide) (by decide) (by decide)

private def diagCor34Nu1Drop4 : RectFerrersDiagram 6 8 where
  colHeight := ![3, 4, 4, 4, 4, 4, 5, 6]
  colHeight_le j := by fin_cases j <;> decide
  colHeight_mono i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

private def diagCor34Nu2Drop4 : RectFerrersDiagram 6 8 where
  colHeight := ![2, 3, 4, 4, 4, 4, 4, 5]
  colHeight_le j := by fin_cases j <;> decide
  colHeight_mono i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

private lemma dropLeftCols_cor34Nu1_eq :
    ((ferrersDiagramOfVec cor34Nu1).castDim binWeight_cor34Nu1
      (by rw [binWeight_cor34Nu1])).dropLeftCols 4 = diagCor34Nu1Drop4 := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  have h0 := colHeight_ferrersDiagramOfVec_cor34Nu1 ⟨4 + j.val, by have := j.isLt; omega⟩
  change (ferrersDiagramOfVec cor34Nu1).colHeight
      (Fin.cast (by rw [binWeight_cor34Nu1]) ⟨4 + j.val, by have := j.isLt; omega⟩) = _
  rw [h0]; fin_cases j <;> rfl

private lemma dropLeftCols_cor34Nu2_eq :
    ((ferrersDiagramOfVec cor34Nu2).castDim binWeight_cor34Nu2
      (by rw [binWeight_cor34Nu2])).dropLeftCols 4 = diagCor34Nu2Drop4 := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  have h0 := colHeight_ferrersDiagramOfVec_cor34Nu2 ⟨4 + j.val, by have := j.isLt; omega⟩
  change (ferrersDiagramOfVec cor34Nu2).colHeight
      (Fin.cast (by rw [binWeight_cor34Nu2]) ⟨4 + j.val, by have := j.isLt; omega⟩) = _
  rw [h0]; fin_cases j <;> rfl

private lemma exists_isOptimalFDRMC_cor34Nu1 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 12) F),
      IsFDRMC F ((ferrersDiagramOfVec cor34Nu1).castDim binWeight_cor34Nu1
        (by rw [binWeight_cor34Nu1])) 10 4 C := by
  refine dropLeftCols_isFDRMC_app _ 4 (by omega) ?_
  rw [dropLeftCols_cor34Nu1_eq, ← exists_isFDRMC_transpose_iff diagCor34Nu1Drop4 10 4]
  have hcol : ∀ j : Fin 6, 6 - (4 - 1) ≤ j.val → 6 ≤ diagCor34Nu1Drop4.transpose.colHeight j := by
    intro j hj
    have hjv : j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
    rcases hjv with h | h | h <;> have hje : j = ⟨j.val, j.isLt⟩ := rfl
    · have : j = 3 := Fin.ext h; rw [this]; decide
    · have : j = 4 := Fin.ext h; rw [this]; decide
    · have : j = 5 := Fin.ext h; rw [this]; decide
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F diagCor34Nu1Drop4.transpose
    (by decide) (by omega : 1 ≤ 4) (by omega : 4 ≤ 6) hcol
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      diagCor34Nu1Drop4.transpose.colHeight j) = 10 := by decide
  exact ⟨C, hsum ▸ hC⟩

private lemma exists_isOptimalFDRMC_cor34Nu2 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 12) F),
      IsFDRMC F ((ferrersDiagramOfVec cor34Nu2).castDim binWeight_cor34Nu2
        (by rw [binWeight_cor34Nu2])) 7 4 C := by
  refine dropLeftCols_isFDRMC_app _ 4 (by omega) ?_
  rw [dropLeftCols_cor34Nu2_eq, ← exists_isFDRMC_transpose_iff diagCor34Nu2Drop4 7 4]
  have hcol : ∀ j : Fin 6, 6 - (4 - 1) ≤ j.val → 6 ≤ diagCor34Nu2Drop4.transpose.colHeight j := by
    intro j hj
    have hjv : j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
    rcases hjv with h | h | h
    · have : j = 3 := Fin.ext h; rw [this]; decide
    · have : j = 4 := Fin.ext h; rw [this]; decide
    · have : j = 5 := Fin.ext h; rw [this]; decide
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F diagCor34Nu2Drop4.transpose
    (by decide) (by omega : 1 ≤ 4) (by omega : 4 ≤ 6) hcol
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      diagCor34Nu2Drop4.transpose.colHeight j) = 7 := by decide
  exact ⟨C, hsum ▸ hC⟩

private lemma hammingDist_cor34Nu_idVecA :
    8 ≤ hammingDist cor34Nu1 (idVecA 6 2) ∧ 8 ≤ hammingDist cor34Nu2 (idVecA 6 2) := by
  refine ⟨?_, ?_⟩ <;> decide

private lemma hammingDist_cor34Nu_idVecC :
    ∀ m : Fin 8, 8 ≤ hammingDist cor34Nu1 (idVecC 6 2 m) ∧
      8 ≤ hammingDist cor34Nu2 (idVecC 6 2 m) := fun m ↦ by
  fin_cases m <;> refine ⟨?_, ?_⟩ <;> decide

private lemma hammingDist_cor34Nu_idVecB :
    ∀ v ∈ weightTwoVectors 6,
      8 ≤ hammingDist cor34Nu1 (idVecB 6 2 v) ∧ 8 ≤ hammingDist cor34Nu2 (idVecB 6 2 v) := by
  intro v hv
  have hwt := mem_weightTwoVectors_iff.mp hv
  change 8 ≤ hammingDist cor34Nu1 (idVecB 6 2 v) ∧
    8 ≤ hammingDist cor34Nu2 (idVecB 6 2 v)
  have hall : ∀ (u : Fin 6 → Fin 2), binWeight u = 2 →
      8 ≤ hammingDist cor34Nu1 (idVecB 6 2 u) ∧
      8 ≤ hammingDist cor34Nu2 (idVecB 6 2 u) := by decide
  exact hall v hwt

/-- **Corollary 3.4 (`\label{coro1886}`, lines 831–865)**: lower bound on $\overline{A}_q(18, 8, 6)$
for every finite field $F$, obtained by adjoining the optimal FDRMCs of
$\nu_1 = (000011101000001010)$ (`dim = 10`) and $\nu_2 = (000011010100000101)$ (`dim = 7`) to the
Theorem 3.2(1) code at $n = 6, t = 2$. -/
theorem maxLMRDCodeCard_18_8_6_ge (F : Type*) [Field F] [Finite F] :
    let _ : Fintype F := Fintype.ofFinite F
    (if 3 ≤ Fintype.card F then
      Fintype.card F ^ 36 + Fintype.card F ^ 24 + Fintype.card F ^ 20 +
        2 * Fintype.card F ^ 18 + 3 * Fintype.card F ^ 17 + 4 * Fintype.card F ^ 16 +
        Fintype.card F ^ 15 + Fintype.card F ^ 14 + 2 * Fintype.card F ^ 12 +
        2 * Fintype.card F ^ 10 + 2 * Fintype.card F ^ 8 + Fintype.card F ^ 7 +
        Fintype.card F ^ 6 + 2 * Fintype.card F ^ 4 + Fintype.card F ^ 2 + 1
    else
      Fintype.card F ^ 36 + Fintype.card F ^ 24 + Fintype.card F ^ 20 +
        2 * Fintype.card F ^ 18 + 3 * Fintype.card F ^ 17 + Fintype.card F ^ 16 +
        Fintype.card F ^ 14 + 2 * Fintype.card F ^ 12 + 2 * Fintype.card F ^ 10 +
        2 * Fintype.card F ^ 8 + Fintype.card F ^ 7 + Fintype.card F ^ 6 +
        2 * Fintype.card F ^ 4 + Fintype.card F ^ 2 + 1) ≤
      maxLMRDCodeCard F 18 8 6 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  have hw1 : binWeight cor34Nu1 = 6 := binWeight_cor34Nu1
  have hw2 : binWeight cor34Nu2 = 6 := binWeight_cor34Nu2
  have hs : numClasses 6 ≤ Fintype.card F ^ (2 * 2) := by
    have hnum : numClasses 6 = 5 := by decide
    rw [hnum]
    calc 5 ≤ 2 ^ (2 * 2) := by decide
      _ ≤ Fintype.card F ^ (2 * 2) := Nat.pow_le_pow_left hq2 4
  obtain ⟨D_code, hdimD, hdistD, hlmrdD, hcardD, hvecD⟩ :=
    exists_constructedCodeD_witness F (n := 6) (t := 2) (by omega) (by decide) le_rfl hs
  obtain ⟨C₁, hC₁⟩ := exists_isOptimalFDRMC_cor34Nu1 F
  obtain ⟨C₂, hC₂⟩ := exists_isOptimalFDRMC_cor34Nu2 F
  have hC₁_sub : ∀ A ∈ C₁, A.submatrix (Fin.cast hw1)
      (Fin.cast (by rw [hw1])) ∈ (ferrersDiagramOfVec cor34Nu1).matrixSpace F := by
    intro A hA i j hij
    exact hC₁.1 hA ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [Fin.cast] using hij)
  have hC₂_sub : ∀ A ∈ C₂, A.submatrix (Fin.cast hw2)
      (Fin.cast (by rw [hw2])) ∈ (ferrersDiagramOfVec cor34Nu2).matrixSpace F := by
    intro A hA i j hij
    exact hC₂.1 hA ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [Fin.cast] using hij)
  let Φ₁ (A : Matrix (Fin 6) (Fin 12) F) : Matrix (Fin (binWeight cor34Nu1))
      (Fin (18 - binWeight cor34Nu1)) F :=
    A.submatrix (Fin.cast hw1) (Fin.cast (by rw [hw1]))
  let Φ₂ (A : Matrix (Fin 6) (Fin 12) F) : Matrix (Fin (binWeight cor34Nu2))
      (Fin (18 - binWeight cor34Nu2)) F :=
    A.submatrix (Fin.cast hw2) (Fin.cast (by rw [hw2]))
  have hΦ₁_inj : Function.Injective Φ₁ := fun A B h ↦ by
    ext i j; exact congr_fun (congr_fun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  have hΦ₂_inj : Function.Injective Φ₂ := fun A B h ↦ by
    ext i j; exact congr_fun (congr_fun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  let S₁ : Set (Submodule F (Fin 18 → F)) := echelonLiftedCode cor34Nu1 (Φ₁ '' (C₁ : Set _))
  let S₂ : Set (Submodule F (Fin 18 → F)) := echelonLiftedCode cor34Nu2 (Φ₂ '' (C₂ : Set _))
  let D' : Set (Submodule F (Fin 18 → F)) := D_code ∪ S₁ ∪ S₂
  have hdimD' : SubspaceCode.IsConstantDimCode 6 D' := by
    rintro U ((hU | hU) | hU)
    · exact hdimD U hU
    · rcases hU with ⟨_, ⟨A, _, rfl⟩, rfl⟩
      rw [finrank_echelonLift, hw1]
    · rcases hU with ⟨_, ⟨A, _, rfl⟩, rfl⟩
      rw [finrank_echelonLift, hw2]
  have hid₁ : ∀ U ∈ S₁, identifyingVec U = cor34Nu1 := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact identifyingVec_echelonLift _ (hC₁_sub A hA)
  have hid₂ : ∀ U ∈ S₂, identifyingVec U = cor34Nu2 := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact identifyingVec_echelonLift _ (hC₂_sub A hA)
  have hd_D1 : ∀ U ∈ D_code, 8 ≤ hammingDist cor34Nu1 (identifyingVec U) := by
    intro U hU
    rcases hvecD U hU with hA | ⟨v, hv, hB⟩ | ⟨m, _, hC⟩
    · rw [hA]; exact hammingDist_cor34Nu_idVecA.1
    · rw [hB]; exact (hammingDist_cor34Nu_idVecB v hv).1
    · rw [hC]; exact (hammingDist_cor34Nu_idVecC m).1
  have hd_D2 : ∀ U ∈ D_code, 8 ≤ hammingDist cor34Nu2 (identifyingVec U) := by
    intro U hU
    rcases hvecD U hU with hA | ⟨v, hv, hB⟩ | ⟨m, _, hC⟩
    · rw [hA]; exact hammingDist_cor34Nu_idVecA.2
    · rw [hB]; exact (hammingDist_cor34Nu_idVecB v hv).2
    · rw [hC]; exact (hammingDist_cor34Nu_idVecC m).2
  have hdistD' : SubspaceCode.IsMinDistCode 8 D' := by
    rintro U ((hUD | hU1) | hU2) V ((hVD | hV1) | hV2) hne
    · exact hdistD U hUD V hVD hne
    · rw [SubspaceCode.subspaceDist_comm]
      exact (hd_D1 U hUD).trans (by
        rw [← hid₁ V hV1]; exact hammingDist_identifyingVec_le_subspaceDist V U)
    · rw [SubspaceCode.subspaceDist_comm]
      exact (hd_D2 U hUD).trans (by
        rw [← hid₂ V hV2]; exact hammingDist_identifyingVec_le_subspaceDist V U)
    · exact (hd_D1 V hVD).trans (by
        rw [← hid₁ U hU1]; exact hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases hU1 with ⟨_, ⟨A, hA, rfl⟩, rfl⟩; rcases hV1 with ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
      have hneAB : A ≠ B := fun h ↦ hne (by rw [h])
      have hrk : 4 ≤ (A - B).rank := hC₁.2.2 (A - B) (C₁.sub_mem hA hB) (sub_ne_zero.mpr hneAB)
      have hreq : (Φ₁ A - Φ₁ B).rank = (A - B).rank := by
        have hsub : Φ₁ A - Φ₁ B = (A - B).submatrix
            (Fin.castOrderIso hw1).toEquiv
            (Fin.castOrderIso (by rw [hw1])).toEquiv := by
          ext i j; rfl
        rw [hsub, Matrix.rank_submatrix]
      omega
    · have hd8 : 8 ≤ hammingDist (identifyingVec U) (identifyingVec V) := by
        rw [hid₁ U hU1, hid₂ V hV2]; exact le_of_eq hammingDist_cor34Nu1_cor34Nu2.symm
      exact hd8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · exact (hd_D2 V hVD).trans (by
        rw [← hid₂ U hU2]; exact hammingDist_identifyingVec_le_subspaceDist U V)
    · have hd8 : 8 ≤ hammingDist (identifyingVec U) (identifyingVec V) := by
        rw [hid₂ U hU2, hid₁ V hV1, hammingDist_comm]
        exact le_of_eq hammingDist_cor34Nu1_cor34Nu2.symm
      exact hd8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases hU2 with ⟨_, ⟨A, hA, rfl⟩, rfl⟩; rcases hV2 with ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
      have hneAB : A ≠ B := fun h ↦ hne (by rw [h])
      have hrk : 4 ≤ (A - B).rank := hC₂.2.2 (A - B) (C₂.sub_mem hA hB) (sub_ne_zero.mpr hneAB)
      have hreq : (Φ₂ A - Φ₂ B).rank = (A - B).rank := by
        have hsub : Φ₂ A - Φ₂ B = (A - B).submatrix
            (Fin.castOrderIso hw2).toEquiv
            (Fin.castOrderIso (by rw [hw2])).toEquiv := by
          ext i j; rfl
        rw [hsub, Matrix.rank_submatrix]
      omega
  have hlmrdD' : ContainsLiftedMRDCode F 6 4 D' := by
    rcases hlmrdD with ⟨M, hM, hsub⟩
    exact ⟨M, hM, fun U hU ↦ Or.inl (Or.inl (hsub hU))⟩
  have hle := le_maxLMRDCodeCard (F := F) (n := 18) (d := 8) (k := 6) hdimD' hdistD'
    (by simpa using hlmrdD')
  have hdisj1 : Disjoint D_code S₁ := Set.disjoint_left.mpr fun U hUD hU1 ↦ by
    have h8 := hd_D1 U hUD; rw [hid₁ U hU1, hammingDist_self] at h8; omega
  have hdisj2 : Disjoint (D_code ∪ S₁) S₂ := Set.disjoint_left.mpr fun U hU hU2 ↦ by
    rcases hU with hUD | hU1
    · have h8 := hd_D2 U hUD; rw [hid₂ U hU2, hammingDist_self] at h8; omega
    · have h8 := hammingDist_cor34Nu1_cor34Nu2
      rw [← hid₁ U hU1, hid₂ U hU2, hammingDist_self] at h8; omega
  have hfinD : D_code.Finite := Set.toFinite _
  have hfin1 : S₁.Finite := Set.toFinite _
  have hfin2 : S₂.Finite := Set.toFinite _
  have hcard1 : S₁.ncard = Fintype.card F ^ 10 := by
    rw [show S₁ = echelonLiftedCode cor34Nu1 (Φ₁ '' (C₁ : Set _)) from rfl,
      echelonLiftedCode_def, Set.ncard_image_of_injective _ (echelonLift_injective _),
      Set.ncard_image_of_injective _ hΦ₁_inj, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact (Module.card_eq_pow_finrank (K := F) (V := C₁)).trans (by rw [hC₁.2.1])
  have hcard2 : S₂.ncard = Fintype.card F ^ 7 := by
    rw [show S₂ = echelonLiftedCode cor34Nu2 (Φ₂ '' (C₂ : Set _)) from rfl,
      echelonLiftedCode_def, Set.ncard_image_of_injective _ (echelonLift_injective _),
      Set.ncard_image_of_injective _ hΦ₂_inj, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact (Module.card_eq_pow_finrank (K := F) (V := C₂)).trans (by rw [hC₂.2.1])
  have hcardD' : D'.ncard = D_code.ncard + S₁.ncard + S₂.ncard := by
    rw [show D' = (D_code ∪ S₁) ∪ S₂ from rfl, Set.ncard_union_eq hdisj2 (hfinD.union hfin1) hfin2,
      Set.ncard_union_eq hdisj1 hfinD hfin1]
  rw [hcardD', hcardD, hcard1, hcard2] at hle
  refine le_trans (le_of_eq ?_) hle
  set q := Fintype.card F
  have h62 : 6 ≤ 6 := le_rfl
  have hsum_val :
      (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.Ico (i + 1) 6, q ^ ((6 - i - 2) * 2 + (5 - j) * 4)) =
        q ^ 24 + q ^ 20 + q ^ 16 + q ^ 12 + q ^ 8 + q ^ 18 + q ^ 14 + q ^ 10 + q ^ 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hI1 : Finset.Ico (0 + 1) 6 = {1, 2, 3, 4, 5} := by decide
    have hI2 : Finset.Ico (1 + 1) 6 = {2, 3, 4, 5} := by decide
    rw [hI1, hI2]
    have h1 : (∑ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), q ^ ((6 - 0 - 2) * 2 + (5 - x) * 4)) =
        q ^ 24 + q ^ 20 + q ^ 16 + q ^ 12 + q ^ 8 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have h2 : (∑ x ∈ ({2, 3, 4, 5} : Finset ℕ), q ^ ((6 - 1 - 2) * 2 + (5 - x) * 4)) =
        q ^ 18 + q ^ 14 + q ^ 10 + q ^ 6 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [h1, h2]; ring
  by_cases hq3 : 3 ≤ q
  · simp only [hq3, ↓reduceIte]
    have hB : cardBFormula 6 2 q =
        (∑ i ∈ Finset.range 2,
            ∑ j ∈ Finset.Ico (i + 1) 6, q ^ ((6 - i - 2) * 2 + (5 - j) * 4)) +
          q ^ 12 + q ^ 8 + 2 * q ^ 4 + q ^ 2 + 1 := by
      change (if 6 ≤ 6 then _ else _) = _; simp only [h62, ↓reduceIte]
      have h22 : 2 ^ 2 = 4 := by decide
      simp only [h22]
    have hC : cardCFormula 6 2 q = q ^ 18 + 3 * q ^ 17 + 3 * q ^ 16 + q ^ 15 := by
      change (if 6 ≤ 6 then if 2 = 2 then if 3 ≤ q then _ else _ else _ else _) = _
      simp only [h62, ↓reduceIte, hq3]
    rw [hB, hC, hsum_val]; ring
  · simp only [hq3, ↓reduceIte]
    have hB : cardBFormula 6 2 q =
        (∑ i ∈ Finset.range 2,
            ∑ j ∈ Finset.Ico (i + 1) 6, q ^ ((6 - i - 2) * 2 + (5 - j) * 4)) +
          q ^ 12 + q ^ 8 + 2 * q ^ 4 + q ^ 2 + 1 := by
      change (if 6 ≤ 6 then _ else _) = _; simp only [h62, ↓reduceIte]
      have h22 : 2 ^ 2 = 4 := by decide
      simp only [h22]
    have hC : cardCFormula 6 2 q = q ^ 18 + 3 * q ^ 17 := by
      change (if 6 ≤ 6 then if 2 = 2 then if 3 ≤ q then _ else _ else _ else _) = _
      simp only [h62, ↓reduceIte, hq3]
    rw [hB, hC, hsum_val]; ring

end Papers.arxiv_2510_27071
